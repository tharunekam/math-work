"""Compile the real registered trajectory, the common sieve and all 352 certified ranks."""
import base64
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ws = Path(os.environ["GITHUB_WORKSPACE"])
fac = ws / "formal"
canon = ws / "canonical"
repo = ws / "work"
source = repo / "research/math-fleet/workers/w854/lean"
results = ws / "results"
branch = "research/math-fleet/w854"
allowed = {"propext", "Classical.choice", "Quot.sound"}
olean_dir = fac / ".lake/build/lib/lean"


def git(where, *cmd):
    return subprocess.check_output(["git", "-C", str(where), *map(str, cmd)], text=True).strip()


def preserve(label, record):
    record.update(run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                  worker=os.environ["GITHUB_SHA"], base=os.environ["BASE"], formal=os.environ["FCPIN"],
                  mathlib=os.environ["MATHPIN"])
    body = (json.dumps(record, indent=2) + "\n").encode()
    name = os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-" + label + ".json"
    (results / name).write_bytes(body)
    target = "repos/tharunekam/math-work/contents/research/math-fleet/workers/w854/verification/" + name
    payload = {"branch": branch, "message": "A247824 forward record pinned kernel " + label + " [skip ci]",
               "content": base64.b64encode(body).decode()}
    for attempt in range(4):
        result = subprocess.run(["gh", "api", "-X", "PUT", target, "--input", "-"],
                                input=json.dumps(payload), text=True, capture_output=True)
        if result.returncode == 0:
            return
        current = subprocess.run(["gh", "api", target + "?ref=" + branch], capture_output=True, text=True)
        expected = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
        if current.returncode == 0 and json.loads(current.stdout).get("sha") == expected:
            return
        time.sleep(2**attempt)
    raise RuntimeError(result.stderr[-900:])


def run(label, command, sourcefile=None):
    start = time.monotonic()
    with (results / (label + ".stdout")).open("wb") as out, (results / (label + ".stderr")).open("wb") as err:
        result = subprocess.run(command, cwd=fac, stdout=out, stderr=err)
    stdout = (results / (label+".stdout")).read_text(encoding="utf-8", errors="replace")
    stderr = (results / (label+".stderr")).read_text(encoding="utf-8", errors="replace")
    messages = []
    for line in stdout.splitlines():
        try:
            messages.append(json.loads(line))
        except ValueError:
            continue
    errors = [m for m in messages if isinstance(m, dict) and m.get("severity") == "error"]
    reports = [m["data"] for m in messages if isinstance(m, dict) and m.get("severity")=="information"
               and "axioms" in m.get("data","")]
    if sourcefile:
        expected = re.findall(r"^#print axioms ([\w.]+)", sourcefile.read_text(encoding="utf-8"), re.M)
    else:
        expected = []
    verified = {}
    for name in expected:
        text = next((m for m in reports if "'" + name + "'" in m), "")
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
        axioms = {a.strip() for a in match[1].split(",") if a.strip()} if match else set()
        verified[name] = (bool(match) or "does not depend on any axioms" in text) and axioms <= allowed
    ok = result.returncode == 0 and not errors and all(verified.values())
    record = {"command": command, "exit": result.returncode, "seconds": round(time.monotonic()-start,3),
              "accepted": ok, "verified": verified, "reports": reports, "errors": errors,
              "stderr": stderr, "stdout_sha256": hashlib.sha256(stdout.encode()).hexdigest(),
              "lean_version": (results/"lean-version.txt").read_text(encoding="utf-8").strip()}
    if sourcefile:
        record["source_sha256"] = hashlib.sha256(sourcefile.read_bytes()).hexdigest()
    if not ok:
        record["diagnostic_tail"] = stdout[-10000:]
    preserve(label, record)
    print(label, result.returncode, record["seconds"], flush=True)
    if not ok:
        print(json.dumps(record,ensure_ascii=False)[-11000:], flush=True)
        raise SystemExit(1)


def compile_module(name, text):
    path = fac / (name + ".lean")
    path.write_text(text, encoding="utf-8")
    resolved = olean_dir / (name+".olean")
    run(name, ["lake", "env", "lean", "-j1", "-M", "5200", "--json", "-o", str(resolved), path.name], path)


def main():
    results.mkdir(exist_ok=True)
    olean_dir.mkdir(parents=True, exist_ok=True)
    assert git(fac,"rev-parse","HEAD")==os.environ["FCPIN"]
    assert git(fac/".lake/packages/mathlib","rev-parse","HEAD")==os.environ["MATHPIN"]
    assert git(canon,"rev-parse","HEAD")==os.environ["BASE"]
    library = fac/"OMAReductions"
    library.mkdir(exist_ok=True)
    with (fac/"lakefile.toml").open("a",encoding="utf-8") as f:
        f.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    parent = "OeisA247824.conjecture_2.R2.H2.R1"
    for name in ("OeisA247824.conjecture_2.R2",parent):
        p = canon/"reductions"/(name+".lean")
        assert git(canon,"rev-parse","HEAD:reductions/"+p.name)==git(canon,"hash-object",p)
        if name==parent:
            assert git(canon,"hash-object",p)=="3587af24ceed961c4b95d19f214bbf089f3fa1bb"
        shutil.copyfile(p,library/("R_"+name.replace(".","_")+".lean"))
    run("registered-parent",["lake","build","OMAReductions.R_"+parent.replace(".","_")])
    for module in ("Forward","Trajectory","SegmentDonor","RankBlocks","FirstRank"):
        compile_module(module,(source/(module+".lean")).read_text(encoding="utf-8"))
    body = (source/"SmallRanks.lean").read_text(encoding="utf-8")
    chunks = re.split(r"(?=^def q\d+ : List)",body,flags=re.M)
    header, blocks = chunks[0], chunks[1:]
    assert len(blocks)==180
    final = blocks[-1].split("\ntheorem rank16_",1)
    assert len(final)==2
    blocks[-1]=final[0]
    ranks = re.findall(r"^theorem rank(?:16|17)_\d+ : .*",body,re.M)
    assert len(ranks)==352
    for group in range(20):
        lo=group*9
        hi=lo+9
        text=header if group==0 else ("import SmallChunk"+str(group-1)+"\n\nnamespace W854.SmallRanks\n"
            "open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks\n"
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        selected=[r for r in ranks if lo<=int(re.search(r"boundary(\d+) ok",r)[1])<hi]
        text+="\n".join(blocks[lo:hi])+"\n"+"\n".join(selected)+"\nend W854.SmallRanks\n"
        text+="#print axioms W854.SmallRanks.boundary"+str(hi)+"\n"
        if selected:
            text+="#print axioms W854.SmallRanks."+selected[-1].split()[1]+"\n"
        compile_module("SmallChunk"+str(group),text)
    compile_module("SmallRanks","import SmallChunk19\n")
    compile_module("SmallTrajectories",(source/"SmallTrajectories.lean").read_text(encoding="utf-8"))


if __name__=="__main__":
    main()
