"""Specialize the already proven symbolic/ordered-real reductions to (3,3,3).
Reads an immutable provider checkout; emits ordinary text Lean modules with
fresh names so their data and proofs can coexist with the original three frames.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
src, dst = map(Path,sys.argv[1:])
pin="503839f7e9f6e21c3e974ed40c065cb310a3411b"
actual=subprocess.check_output(["git","-C",str(src),"rev-parse","HEAD"],text=True).strip()
if actual!=pin:
    raise RuntimeError("unexpected source checkout: "+actual)
base=src/"research/math-fleet/workers/w50/runs/20261204-erdos132/incidence/real-metric-orders/three-spoke-palettes/formal/"
names="Profiles Index NormTapes Conditions Polynomial Sign Screen Binding Seed Program Enumeration Quadratic SignedRows Palette".split()
manifest=[]
for suffix in names:
    orig="ThreeSpoke"+suffix
    files=list(base.rglob(orig+".lean"))
    if len(files)!=1: raise RuntimeError((orig,files))
    raw=files[0].read_bytes()
    text=raw.decode().replace("ThreeSpoke","ThreeSpokeLong").replace("ThreeSpokeLongAlgebra","ThreeSpokeAlgebra")
    if suffix=="Profiles":
        pairs=[
            ("inductive Shape | equilateral | narrow | wide","inductive Shape | equilateral"),
            ("def Shape.r : Shape→ℤ | .wide => 3 | _ => 1","def Shape.r (_ : Shape) : ℤ := 3"),
            ("def Shape.third : Shape→ℤ | .narrow => 3 | _ => 1","def Shape.third (_ : Shape) : ℤ := 3"),
        ]
        for before,after in pairs:
            if text.count(before)!=1: raise RuntimeError((suffix,before))
            text=text.replace(before,after)
    output=dst/("ThreeSpokeLong"+suffix+".lean")
    output.write_text(text,encoding="utf8")
    manifest.append({"source":str(files[0].relative_to(src)),
        "source_sha256":hashlib.sha256(raw).hexdigest(),"output":output.name,
        "output_sha256":hashlib.sha256(output.read_bytes()).hexdigest()})
(dst/"long-frame-sources.json").write_text(json.dumps(manifest,indent=2)+"\n")
