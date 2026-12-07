"""Run and attest the ordinary Lean kernel for each generated graph augmentation."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    work = Path(sys.argv[1]).resolve()
    selection = int(sys.argv[2])
    if not 0 <= selection < 12:
        raise ValueError("expected a shard in 0..11")
    first, last = 5359+111*selection//12, 5359+111*(selection+1)//12-1
    lean = shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    modules = ["DenseProjection","DenseOrbit"]+[f"DenseTable{i}" for i in range(15)]+["DenseAllSix"]
    modules += [f"DenseRoot{i}" for i in range(first,last+1)]
    env = dict(os.environ, LEAN_PATH=str(work)+os.pathsep+os.environ.get("LEAN_PATH",""))
    receipt = {"compiler":version, "first_root":first, "last_root":last, "modules":{}}
    for module in modules:
        src = work/(module+".lean")
        obj = work/(module+".olean")
        assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b",src.read_text())
        cmd = [lean,"-j1","-o",obj.name,src.name]
        print("+", " ".join(cmd), flush=True)
        proc = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, encoding="utf-8")
        output=proc.stdout+proc.stderr
        print(output, flush=True)
        (work/(module+".log")).write_text(output, encoding="utf-8")
        proc.check_returncode()
        for name in re.findall(r"^#print axioms (\S+)",src.read_text(),re.M):
            assert "'"+name+"' depends on axioms:" in output or "'"+name+"' does not depend on any axioms" in output
        for line in output.splitlines():
            if "depends on axioms:" in line:
                axioms=line.split("depends on axioms:")[1].strip().strip("[]").split(", ")
                assert set(axioms)<= {"propext","Quot.sound","Classical.choice"}
        receipt["modules"][module]={"source_sha256":sha(src),"object_sha256":sha(obj),"command":cmd,
                                    "exit_code":proc.returncode,"stdout":output}
        (work/"orbit-grade.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
