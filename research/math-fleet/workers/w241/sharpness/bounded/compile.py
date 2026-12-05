"""Compile one part of the H2 upper-bound proof and verify its immutable inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

NATIVE_LEAN = os.environ.get("W241_NATIVE_LEAN")
LEAN = [NATIVE_LEAN] if NATIVE_LEAN else ["elan", "run", "leanprover/lean4:v4.33.1", "lean"]
REVISION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SHARDS = 12


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_record(build, row):
    record = json.loads((build / "records" / (row["name"] + ".json")).read_bytes())
    if record["name"] != row["name"] or row["name"]+".olean" not in record["objects"] or record["exit"] != 0 or record["source_sha256"] != row["sha256"] or REVISION not in record["lean"]:
        raise ValueError("different compiler or source for " + row["name"])
    for file, expected in record["objects"].items():
        if Path(file).name != file or sha(build/file) != expected:
            raise ValueError("compiled input changed: " + file)


def compile_part(build, phase, evidence):
    build = build.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    records = build / "records"
    records.mkdir(exist_ok=True)
    expected = json.loads((build / "manifest.json").read_bytes())["modules"]
    by_name = {row["name"]:row for row in expected}
    version = subprocess.check_output([*LEAN, "--version"],text=True,encoding="utf-8").strip()
    if REVISION not in version:
        raise ValueError("unexpected Lean compiler")
    for row in expected:
        if sha(build / (row["name"] + ".lean")) != row["sha256"]:
            raise ValueError("source changed: " + row["name"])
    base = [row for row in expected if "Block" not in row["name"] and row["name"] != "Conclusion"]
    blocks = [row for row in expected if "Block" in row["name"]]
    if phase == "base":
        selected = base
    elif phase == "final":
        for row in [*base,*blocks]:
            check_record(build,row)
        selected = [by_name["Conclusion"]]
    else:
        number = int(phase)
        if not 0 <= number < SHARDS:
            raise ValueError("invalid shard")
        for row in base:
            check_record(build,row)
        selected = blocks[number::SHARDS]
    for row in selected:
        name = row["name"]
        for dep in row["imports"]:
            if dep in by_name:
                check_record(build,by_name[dep])
        command = [*LEAN, "-o", name+".olean", name+".lean"]
        begin = time.monotonic()
        result = subprocess.run(command,cwd=build,env={**os.environ,"LEAN_PATH":str(build)},
                                capture_output=True,text=True,encoding="utf-8")
        duration = round(time.monotonic()-begin,3)
        if result.returncode == 0 and ("sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout):
            raise ValueError("unchecked declaration in " + name)
        objects = {path.name:sha(path) for path in sorted(build.glob(name+".olean*"))}
        record = {"name":name,"source_sha256":row["sha256"],"lean":version,"command":command,
                  "exit":result.returncode,"seconds":duration,"stdout":result.stdout,"stderr":result.stderr,
                  "objects":objects}
        saved = records/(name+".json")
        saved.write_text(json.dumps(record,indent=2)+"\n")
        dest = evidence/"records"
        dest.mkdir(exist_ok=True)
        shutil.copy2(saved,dest/saved.name)
        print(name, "exit",result.returncode,"seconds",duration,flush=True)
        if result.stdout: print(result.stdout,flush=True)
        if result.stderr: print(result.stderr,flush=True)
        if result.returncode or name+".olean" not in objects:
            raise ValueError("kernel checking failed for " + name)
        if phase != "base":
            for obj in objects:
                shutil.copy2(build/obj,evidence/obj)
        if phase=="final":
            lines=result.stdout.splitlines()
            declaration="'W241Bounds.bounded_outcome_for_H2'"
            accepted = any(line == declaration+" does not depend on any axioms" or
                           (line.startswith(declaration+" depends on axioms: [") and line.endswith("]") and
                            set(part.strip() for part in line.split("[",1)[1][:-1].split(",")) <=
                            {"propext","Quot.sound","Classical.choice"}) for line in lines)
            if not accepted:
                raise ValueError("missing final axiom audit")
    (evidence/("completed-"+phase+".json")).write_text(json.dumps({"phase":phase,"verified":[r["name"] for r in selected]},indent=2)+"\n")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path)
    parser.add_argument("phase")
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    compile_part(args.build,args.phase,args.out)
