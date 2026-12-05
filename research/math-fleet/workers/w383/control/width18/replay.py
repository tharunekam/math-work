"""Replay a group of Lean modules and retain exact axioms, source hashes and exits."""
from hashlib import sha256
import json, os, pathlib, subprocess, sys
here=pathlib.Path.cwd()
modes={"setup":["Four18Core"]+[f"Four18Page{i}" for i in range(8)]+["Four18Pages"], "join":["Four18All"]}
mode=sys.argv[1]
if mode=="part":
    shard=int(sys.argv[2])
    names=[f"Four18Section{i}" for i in range(16*shard,16*(shard+1))]
else:
    names=modes[mode]
allowed={"Classical.choice","Quot.sound","propext"}
for name in names:
    source=here/(name+".lean")
    cmd=["lean","-DwarningAsError=true","-j1","-o",name+".olean",source.name]
    print("Checking",name,flush=True)
    r=subprocess.run(cmd,capture_output=True)
    so=(r.stdout+r.stderr).decode(errors="replace"); print(so,flush=True)
    receipt={"source":source.name,"source_sha256":sha256(source.read_bytes()).hexdigest(),"command":cmd,"exit":r.returncode,"stdout":so}
    (here/(name+".receipt.json")).write_text(json.dumps(receipt,indent=2)+"\n")
    if r.returncode!=0 or "error:" in so or "warning:" in so:sys.exit(r.returncode or 1)
    for line in so.splitlines():
        if "depends on axioms:" in line:
            ax=set(line.split("[",1)[1].split("]",1)[0].split(", "))
            assert ax <= allowed, ax
    if name.startswith("Four18Section") or name=="Four18All":
        assert "depends on axioms" in so or "does not depend on any axioms" in so, so
