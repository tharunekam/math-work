from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
data = root / "results"
build = data / "build"
build.mkdir(exist_ok=True)
env = os.environ | {"LEAN_PATH": str(build)}
source = Path(__file__).resolve().parent
sequence = [
    root / "dependency" / "research/math-fleet/workers/w383/runs/w383-rule30-frequency-20261205t1301z/temporal/PackedOrbit.lean",
    source / "LeftSeed.lean",
    source / "RowlandSeeds.lean",
    source / "RowlandLater.lean",
]
records = []
for file in sequence:
    dst = build / file.name
    shutil.copyfile(file, dst)
    cmd = ["lean", "-j1", "-DwarningAsError=true", "-o", file.stem+".olean", file.name]
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=build, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2200)
    (data / (file.stem+".log")).write_text(result.stdout)
    print(result.stdout, flush=True)
    assert result.returncode==0, (file.name,result.returncode)
    prints = re.findall(r"^#print axioms ([\w.]+)$", dst.read_text(), re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in prints:
        match = re.search(re.escape("'"+name+"' depends on axioms: [")+"([^\\]]*)"+r"\]", result.stdout)
        if match is None:
            assert ("'"+name+"' does not depend on any axioms") in result.stdout, (name,result.stdout)
        else:
            assert set(re.findall(r"[\w.]+", match.group(1))) <= allowed, (name,match.group(1))
    records.append({"file":file.name,"sha256":hashlib.sha256(dst.read_bytes()).hexdigest(),
                    "command":cmd,"seconds":round(time.monotonic()-start,3),"exit":result.returncode,
                    "printed_axioms":prints,"head":os.environ["GITHUB_SHA"]})
    (data / "kernel-receipts.json").write_text(json.dumps(records,indent=2)+"\n")
    print(file.name, result.returncode, flush=True)
    print(result.stdout, flush=True)
    assert result.returncode==0 and "warning:" not in result.stdout
