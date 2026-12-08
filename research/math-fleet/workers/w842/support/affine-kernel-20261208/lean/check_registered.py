"""Prepare only the pinned upstream imports, then compile and audit every new module."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

MODULES = ["ParallelClasses","AffineDirections","FieldPalette","DirectionPalette",
           "DivisorPalette","FullDivisor","DivisorExample","RegisteredAffine"]
UPSTREAM = {
    "statements/opg-exact-colorings-of-graphs.lean": "9eaebb11215b51e094fb28ad5d06538766b06780",
    "reductions/opg-exact-colorings-of-graphs.R2.lean": "1bf66b78285f78b885bfdd463d060cb6af5470ea",
    "reductions/opg-exact-colorings-of-graphs.R2.H1.R1.lean": "32cb1c706f3a56bff32507b37aed4762defc0199",
}
ENDPOINTS = ["Erickson.AffineDivisor.registered_from_interval","Erickson.AffineDivisor.registered_example_interval"]

def prepare():
    formal=Path("formal")
    for name,expected in UPSTREAM.items():
        content=Path("canonical",name).read_bytes()
        assert hashlib.sha1(f"blob {len(content)}\0".encode()+content).hexdigest()==expected
        lib,prefix=("OMAStatements","S_") if name.startswith("statements/") else ("OMAReductions","R_")
        module=prefix+re.sub("[^a-zA-Z0-9]","_",Path(name).stem)
        (formal/lib).mkdir(exist_ok=True)
        (formal/lib/(module+".lean")).write_bytes(content)
    with (formal/"lakefile.toml").open("a") as stream:
        for lib in ("OMAStatements","OMAReductions"):
            stream.write(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n')
    groups=[
        (Path("geometry/research/math-fleet/workers/w842/paired/affine-grid/lean/directions"),MODULES[:3]),
        (Path("bridge/research/math-fleet/workers/w842/support/direction-palette"),MODULES[3:4]),
        (Path("evidence",os.environ["PACKAGE"]),MODULES[4:])]
    for folder,modules in groups:
        for module in modules:
            relative=module+".lean"
            shutil.copyfile(folder/relative,formal/relative)
    (formal/"EndpointAudit.lean").write_text("import RegisteredAffine\n"+"".join(f"#print axioms {name}\n" for name in ENDPOINTS))

def check():
    result=Path("../result")
    environment={**os.environ,"LEAN_PATH":".:"+os.environ["LEAN_PATH"]}
    for name in [*MODULES, "EndpointAudit"]:
        source=name+".lean"
        args=["lean","-DwarningAsError=true","-o",name+".olean",source]
        proc=subprocess.run(args,env=environment,capture_output=True,text=True)
        data=dict(sha=os.environ["GITHUB_SHA"],sha256=hashlib.sha256(Path(source).read_bytes()).hexdigest(),
                  command=args,exit=proc.returncode,stdout=proc.stdout,stderr=proc.stderr)
        (result/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
        print(name,proc.returncode,proc.stdout,proc.stderr,flush=True)
        if proc.returncode:
            sys.exit(proc.returncode)
    for endpoint in ENDPOINTS:
        pattern=rf"'{re.escape(endpoint)}' depends on axioms: \[([^\]]+)\]"
        match=re.search(pattern,proc.stdout)
        assert match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
if __name__=="__main__":
    {"prepare":prepare,"check":check}[sys.argv[1]]()
