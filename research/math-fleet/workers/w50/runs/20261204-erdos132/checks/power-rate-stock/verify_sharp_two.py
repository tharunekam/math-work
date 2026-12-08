"""Check the joined fixed-cardinality cutoff against the catalogue and stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet = Path(__file__).resolve().parent
project, build, receipts = (Path(x).resolve() for x in sys.argv[1:4])
build.mkdir(parents=True, exist_ok=True)
receipts.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str, [
    build, project / ".lake/build/lib/lean", *sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))
]))


def run(args, cwd):
    return subprocess.check_output(args, cwd=cwd, env=env)


def digest(data):
    return hashlib.sha256(data).hexdigest()


version = run(["lean","--version"],build).decode().strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert run(["git","rev-parse","HEAD"],project).strip() == b"9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert run(["git","rev-parse","HEAD"],project/".lake/packages/mathlib").strip() == b"0df444a360eaa60ab8c11dca51a86af692955474"
pins = {
    "OMAStatements/S_erdos_132":"dbd51d6176978b2a6a89be618e5deb0843295f57",
    "OMAReductions/R_erdos_132_R1":"8251006dc208f183f4ee1af91a1d641a5fd0da69",
    "factory":"d9de9f9f9638b8a56d9d032dafe6e0d455c07161",
    "OMAReductions/R_erdos_132_R2":"9a984fca90f74b4d3a5c99afeb3551e62b563722",
    "OMAReductions/R_erdos_132_R2_H1_R1":"6d05d2f8214b9a5a92fbc45b6ed63fda78a77f0d",
}
cache = build/"upstream.git"
run(["git","init","--bare","--quiet",str(cache)],build)
base = "f375e8523687d2cdeed653cba81a10d9228a38b9"
origin = "https://github.com/lefttosolve2/open-math-agents.git"
run(["git","fetch","--quiet","--no-tags",origin,*pins.values()],cache)
for name, blob in pins.items():
    path = build / (name + ".lean")
    path.parent.mkdir(parents=True,exist_ok=True)
    raw = run(["git","cat-file","blob",blob],cache)
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == blob
    path.write_bytes(raw)
rank = packet.parents[1]/"canonical-second/proofs/erdos-132.R2.H1.R1.H1.lean"
raw = rank.read_bytes().replace(b"\r\n",b"\n")
assert digest(raw) == "263f00c8a75449567c9fabbc81d37135a3b8dc87dfb7be28b7d25bf603011777"
marker = b"theorem OMA.solution :"
assert raw.count(marker) == 1
(build/"RankOneW50.lean").write_bytes(raw.replace(marker,b"theorem OMA.w50RankOne :"))
for name in ["TwoRareCutoff","SharpTwoLayer","SharpTwoJoined"]:
    shutil.copyfile(packet/(name+".lean"),build/(name+".lean"))
names = [*pins, "RankOneW50", "TwoRareCutoff", "SharpTwoLayer", "SharpTwoJoined"]
transcript = {}
accepted = {"propext", "Quot.sound", "Classical.choice"}
for name in names:
    cmd = ["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (receipts/(name.replace("/",".")+".log")).write_bytes(result.stdout)
    stdout = result.stdout.decode("utf-8",errors="replace")
    print(stdout,flush=True)
    print("EXIT",result.returncode,name,flush=True)
    assert result.returncode == 0, (name,result.returncode)
    if name != "OMAStatements/S_erdos_132":
        assert "sorryAx" not in stdout and not re.search(r"declaration uses [`']sorry[`']",stdout)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout,re.M)
    for _, axs in rows:
        assert {s.strip() for s in axs.split(",") if s.strip()} <= accepted
    if name == "SharpTwoJoined":
        assert [n for n,_ in rows] == ["Erdos132W50.Cutoff.two_rare_explicit"]
    transcript[name] = {"command":cmd,"exit_status":0,"source_sha256":digest((build/(name+".lean")).read_bytes()),
                        "olean_sha256":digest((build/(name+".olean")).read_bytes()),"axioms":dict(rows),
                        "stdout_sha256":digest(result.stdout)}
    (receipts/"modules.json").write_text(json.dumps(transcript,indent=2)+"\n",encoding="utf-8")
(receipts/"result.json").write_text(json.dumps({"compiler":version,"catalogue_base":base,
    "rank_one_source":"8fa3e63f98ed7995e7c934904498bb5b8eba3677","commit":os.environ.get("GITHUB_SHA"),
    "theorem":"Erdos132W50.Cutoff.two_rare_explicit","exit_status":0},indent=2)+"\n",encoding="utf-8")
