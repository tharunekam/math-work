"""Check the odd polygon deletion averages, finite word data and three circular pins."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

project, work, output = (Path(p).resolve() for p in sys.argv[1:])
packet = Path(__file__).resolve().parent
work.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def load(name):
    oid = git(packet, "rev-parse", "HEAD:./"+name+".lean")
    raw = subprocess.check_output(["git", "-C", str(packet), "cat-file", "blob", oid])
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == oid
    return oid, raw

def digest(raw):
    return sha256(raw).hexdigest()

formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
lean = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
assert git(project, "rev-parse", "HEAD") == formal
assert git(project/".lake/packages/mathlib", "rev-parse", "HEAD") == mathlib
packages = sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",*packages])))
dependencies = {
    "SixColourWords": [],
    "CappedTwelveLookup": ["SixColourWords"],
    "CappedThirteenAverages": [],
    "CappedOddAverages": [],
    "PuncturedPolygonCompletion": [],
}
record = {"lean":lean,"formal":formal,"mathlib":mathlib,"worker_commit":git(packet,"rev-parse","HEAD"),"modules":{}}
verified = set()
for name, imports in dependencies.items():
    oid, source = load(name)
    if name == "SixColourWords":
        assert oid == "62de72515a5fee71d15c97d18b82cf06be9b14d4"
    item = {"git_blob":oid,"source_sha256":digest(source)}
    record["modules"][name] = item
    skipped = set(imports)-verified
    if skipped:
        item["blocked_by"] = sorted(skipped)
    else:
        (work/(name+".lean")).write_bytes(source)
        command = ["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
        print("+", *command, flush=True)
        proc = subprocess.run(command,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (output/(name+".log")).write_bytes(proc.stdout)
        log = proc.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        print(log,flush=True)
        print("EXIT",proc.returncode,name,flush=True)
        item.update(command=command,exit_status=proc.returncode,stdout_sha256=digest(proc.stdout))
        if proc.returncode == 0:
            matches = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
            audits = {decl:[x.strip() for x in axes.split(",") if x.strip()] for decl,axes in matches}
            requested = {line.split()[2] for line in source.decode().splitlines() if line.startswith("#print axioms ")}
            assert requested <= set(audits)
            assert all(set(axes)<={"propext","Classical.choice","Quot.sound"} for axes in audits.values())
            assert not re.search(r"\b(sorryAx|native_decide|admit|sorry)\b",log)
            item.update(axioms=audits,object_sha256=digest((work/(name+".olean")).read_bytes()),
                        warnings=[line for line in log.splitlines() if "warning:" in line])
            folder=output/"verified"
            folder.mkdir(exist_ok=True)
            for file in work.glob(name+".*"):
                if file.is_file():
                    shutil.copyfile(file,folder/file.name)
            verified.add(name)
    (output/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
assert verified == set(dependencies), sorted(set(dependencies)-verified)
