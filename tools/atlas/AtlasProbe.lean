/-
The Lean side of the atlas: one JSON line for every declaration of the project.

`atlas.py` prepends `import Lean` and the `import` lines of the project's libraries and compiles
this file with `lake env lean`, so it sees the built project exactly as Lake does. It is kept to
what every Lean from 4.24 on has. It reads `ATLAS_ROOTS`
(comma-separated first components of the project's module names), `ATLAS_OUT` (the file to
write) and, optionally, `ATLAS_NEAR` (first components of the module names of the libraries
the project builds on whose maps are published: the constants of those that a declaration
mentions are named, so that the two maps can be joined).
-/
open Lean Meta

namespace AtlasProbe

/-- The kind of a declaration, in the words a reader would use. A structure's field is a
projection whether it holds data, when Lean makes it a definition, or a proof, when Lean makes
it a theorem. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if (env.getProjectionFnInfo? n).isSome then "projection" else
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if Meta.isInstanceCore env n then "instance"
    else if getReducibilityStatusCore env n == .reducible then "abbrev"
    else "def"

/-- The constants a declaration's value mentions: a proof, a definition's body, an inductive
type's constructors, a constructor's type. -/
def valueConsts : ConstantInfo → Array Name
  | .thmInfo v => v.value.getUsedConstants
  | .defnInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray
  | .ctorInfo v => #[v.induct]
  | _ => #[]

/-- The first `n` characters of a string, marked when the rest was left out. Written with
`String.foldl` and `String.push` alone: what `String.take` returns differs between Lean
versions. -/
def cut (s : String) (n : Nat) : String :=
  if s.length > n then
    (s.foldl (fun (acc : String × Nat) c => if acc.2 < n then (acc.1.push c, acc.2 + 1) else acc)
      ("", 0)).1 ++ " …"
  else s

/-- The module a constant is declared in. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

/-- A constant of a library the project builds on: enough to tell whether someone wrote it. -/
def nearRecord (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let env ← getEnv
  let ranges ← findDeclarationRangesCore? n
  return Json.mkObj [
    ("near", true), ("name", n.toString), ("kind", kindOf env n ci),
    ("module", (moduleOf env n).toString),
    ("line", match ranges with | some r => toJson r.range.pos.line | none => Json.null)]

def record (inScope near : Name → Bool) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let env ← getEnv
  let ranges ← findDeclarationRangesCore? n
  let internal := n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n
  let st := ci.type.getUsedConstants
  let va := valueConsts ci
  let ours (a : Array Name) := toJson ((a.filter inScope).map toString)
  let theirs (a : Array Name) := toJson ((a.filter near).map toString)
  let others (a : Array Name) := (a.filter (fun c => !inScope c)).size
  -- Only a declaration someone wrote is printed: its signature and its docstring.
  let written := ranges.isSome && !internal
  let sig ← if written then
      (try pure (cut ((← PrettyPrinter.ppSignature n).fmt.pretty 100) 1500)
       catch _ => pure "")
    else pure ""
  let doc ← if written then (do pure ((← findDocString? env n).getD "")) else pure ""
  return Json.mkObj [
    ("name", n.toString), ("kind", kindOf env n ci), ("module", (moduleOf env n).toString),
    ("line", match ranges with | some r => toJson r.range.pos.line | none => Json.null),
    ("end_line", match ranges with | some r => toJson r.range.endPos.line | none => Json.null),
    ("internal", internal), ("sig", sig), ("doc", cut doc 1200),
    ("statement_uses", ours st), ("value_uses", ours va),
    ("statement_near", theirs st), ("value_near", theirs va),
    ("statement_external", others st), ("value_external", others va),
    ("sorry", (st ++ va).contains ``sorryAx)]

def run : MetaM Unit := do
  let names (key : String) : IO (List Name) := do
    return (((← IO.getEnv key).getD "").splitOn ",").filter (· ≠ "") |>.map (·.toName)
  let roots ← names "ATLAS_ROOTS"
  let nearRoots ← names "ATLAS_NEAR"
  let some out ← IO.getEnv "ATLAS_OUT" | throwError "ATLAS_OUT is not set"
  let env ← getEnv
  -- One flag for each module, worked out once: the tests below are made a million times.
  let inRoots := env.header.moduleNames.map fun m => roots.contains m.getRoot
  let inNear := env.header.moduleNames.map fun m => nearRoots.contains m.getRoot
  let inScope (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => inRoots[i.toNat]!
    | none => false
  let near (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => inNear[i.toNat]!
    | none => false
  let h ← IO.FS.Handle.mk out .write
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    if inScope n then
      h.putStrLn (← record inScope near n ci).compress
      count := count + 1
    else if near n then
      h.putStrLn (← nearRecord n ci).compress
  h.flush
  IO.println s!"atlas probe: {count} declarations"

end AtlasProbe

set_option maxHeartbeats 0 in
#eval show MetaM Unit from AtlasProbe.run
