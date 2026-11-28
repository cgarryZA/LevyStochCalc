/-
The Lean side of the atlas: one JSON line for every declaration of the project.

`atlas.py` prepends the `import` lines of the project's libraries and compiles this file with
`lake env lean`, so it sees the built project exactly as Lake does. It reads two environment
variables: `ATLAS_ROOTS` (comma-separated first components of the project's module names) and
`ATLAS_OUT` (the file to write).
-/
open Lean Meta

namespace AtlasProbe

/-- The kind of a declaration, in the words a reader would use. -/
def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if (env.getProjectionFnInfo? n).isSome then "projection"
    else if Meta.isInstanceCore env n then "instance"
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

def cut (s : String) (n : Nat) : String :=
  if s.length > n then (s.take n).toString ++ " …" else s

def record (inScope : Name → Bool) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let env ← getEnv
  let ranges ← findDeclarationRangesCore? n
  let internal := n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n
  let st := ci.type.getUsedConstants
  let va := valueConsts ci
  let ours (a : Array Name) := toJson ((a.filter inScope).map toString)
  let others (a : Array Name) := (a.filter (fun c => !inScope c)).size
  -- Only a declaration someone wrote is printed: its signature and its docstring.
  let written := ranges.isSome && !internal
  let sig ← if written then
      (try pure (cut ((← PrettyPrinter.ppSignature n).fmt.pretty 100) 1500)
       catch _ => pure "")
    else pure ""
  let doc ← if written then (do pure ((← findDocString? env n).getD "")) else pure ""
  let module := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => Name.anonymous
  return Json.mkObj [
    ("name", n.toString), ("kind", kindOf env n ci), ("module", module.toString),
    ("line", match ranges with | some r => toJson r.range.pos.line | none => Json.null),
    ("end_line", match ranges with | some r => toJson r.range.endPos.line | none => Json.null),
    ("internal", internal), ("sig", sig), ("doc", cut doc 1200),
    ("statement_uses", ours st), ("value_uses", ours va),
    ("statement_external", others st), ("value_external", others va),
    ("sorry", (st ++ va).contains ``sorryAx)]

def run : MetaM Unit := do
  let roots := ((← IO.getEnv "ATLAS_ROOTS").getD "").splitOn "," |>.map (·.toName)
  let some out ← IO.getEnv "ATLAS_OUT" | throwError "ATLAS_OUT is not set"
  let env ← getEnv
  let inRoots := env.header.moduleNames.map fun m => roots.contains m.getRoot
  let inScope (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => inRoots[i.toNat]!
    | none => false
  let h ← IO.FS.Handle.mk out .write
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    if inScope n then
      h.putStrLn (← record inScope n ci).compress
      count := count + 1
  h.flush
  IO.println s!"atlas probe: {count} declarations"

end AtlasProbe

set_option maxHeartbeats 0 in
#eval show MetaM Unit from AtlasProbe.run
