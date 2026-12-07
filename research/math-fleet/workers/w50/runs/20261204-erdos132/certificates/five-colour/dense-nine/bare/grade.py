"""Compile each independent arithmetic proof and preserve its exact kernel output."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

source = Path(__file__).resolve().parent
out = source / "results"
out.mkdir(exist_ok=True)
tool = [shutil.which("lean"), "+leanprover/lean4:v4.33.1"]
version = subprocess.check_output(tool+["--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
cases = [["HexagonFirst.lean","03e006756697ca38f96f5c17aaf8d222f76256c49a8557522a58d136923a786f"],["SpokeWeights.lean","56d92576d19c803fc401ba451b4476fb77b281b5f210200988024d5f08f04bb8"],["BareHexagon.lean","0d0aaa15271d5eaf000b6bb91d863d8833e6bd26fc618e358a67a2c4dc4ac749"],["BareHeptagon.lean","7a3894a440b0398bd09446b602e8cd6ebc82f4a24c7f13ddb3c57380125db6f8"],["../regular/HexagonDiameterArithmetic.lean","61226c998cac8928c210dc45490765eabb2ff96894edc0057fb52ee97ecae4d6"],["../regular/HeptagonAxisArithmetic.lean","550b8652b85a06a3f875c24a90f46c12731ff575e74aa7e8570e61cd443dd571"],["BareFive.lean","1ae1e2151aa5deea446b9d90f2a75a68492143d4104ea5563654c11384b6370a"]]
report = {"compiler":version,"commit":os.environ.get("GITHUB_SHA"),"modules":{}}
failed = False
for name,expected in cases:
    path = source / name
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected
    assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b",path.read_text())
    local = out / path.name
    shutil.copyfile(path,local)
    command = tool+["-j1","-o",local.stem+".olean",local.name]
    print("+"," ".join(command),flush=True)
    start = time.monotonic()
    p = subprocess.run(command,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    print(p.stdout,flush=True)
    (out/(local.stem+".log")).write_text(p.stdout,encoding="utf-8")
    record = {"source_sha256":expected,"command":command,"seconds":round(time.monotonic()-start,3),
              "stdout":p.stdout,"exit_code":p.returncode}
    if p.returncode:
        failed = True
    else:
        record["object_sha256"] = hashlib.sha256((out/(local.stem+".olean")).read_bytes()).hexdigest()
        for decl in re.findall(r"^#print axioms (\S+)",local.read_text(),re.M):
            assert re.search(r"'"+re.escape(decl)+r"' (depends on axioms:|does not depend on any axioms)",p.stdout)
        for axes in re.findall(r"depends on axioms:\s*\[([^\]]+)\]",p.stdout):
            assert set(axes.split(", ")) <= {"propext","Quot.sound","Classical.choice"}
    report["modules"][local.name] = record
    (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
raise SystemExit(int(failed))
