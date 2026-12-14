#!/usr/bin/env python3
"""Check that the published snippets and fixture match, then verify resolved pins."""
import json
import re
import sys
from pathlib import Path
from html import escape

root = Path(__file__).resolve().parents[1]
fixture = root / "examples/downstream"
readme = (root / "README.md").read_text()
section = readme.split("## Install and use LevyStochCalc", 1)[1].split("\n## ", 1)[0]
site = (root / "tools/atlas/install.html").read_text()
for filename, lang in [("lean-toolchain", "text"), ("lakefile.toml", "toml"),
                       ("Quickstart.lean", "lean")]:
    content = (fixture / filename).read_text().rstrip()
    assert f"```{lang}\n{content}\n```" in section, filename
    assert escape(content, quote=False) in site or escape(content, quote=True).replace("&#x27;", "'") in site, filename

if len(sys.argv) > 1:
    actual = {p["name"]: p["rev"] for p in
              json.loads(Path(sys.argv[1]).read_text())["packages"]}
    expected = {
        "LevyStochCalc": "465d19c284ee54e58620695f554c52c8b02aa16d",
        "mathlib": "81a5d257c8e410db227a6665ed08f64fea08e997",
        "BrownianMotion": "4d52fa776130a29d4ad7d6eda2035a919c0b4696",
        "MathFin": "784a8311f75a1519a23717856df9982bd6a9a370",
    }
    for name, rev in expected.items():
        assert actual.get(name) == rev, (name, actual.get(name), rev)
print("Quickstart documentation and requested dependency checks passed.")
