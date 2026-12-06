from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time

source, result = (Path(arg).resolve() for arg in sys.argv[1:])
plan = json.loads((source/"modules.json").read_bytes())
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
records = []
for name, specification in plan.items():
    infile = source/(name+".lean")
    assert sha256(infile.read_bytes()).hexdigest()==specification["sha256"]
    obj = result/(name+".olean")
    argv = ["lean","-j1","--root="+str(source),"-o",str(obj),str(infile)]
    start = time.monotonic()
    run = subprocess.run(argv,capture_output=True)
    log = run.stdout+run.stderr
    (result/(name+".log")).write_bytes(log)
    text = log.decode()
    ax = {}
    for declaration in specification["reports"]:
        lines = re.findall("'"+re.escape(declaration)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
        if len(lines)==1:
            ax[declaration] = sorted(w.strip() for w in lines[0].split(",") if w.strip())
    valid = (run.returncode==0 and obj.exists() and set(ax)==set(specification["reports"])
             and all(set(values)<={"propext","Classical.choice","Quot.sound"} for values in ax.values())
             and "uses 'sorry'" not in text)
    row = {"module":name,"kernel":version,"worker":os.environ["GITHUB_SHA"],"argv":argv,"seconds":round(time.monotonic()-start,3),
           "source_sha256":specification["sha256"],"stdout_sha256":sha256(log).hexdigest(),"exit":run.returncode,
           "object_sha256":sha256(obj.read_bytes()).hexdigest() if obj.exists() else None,"axioms":ax,"accepted":valid}
    (result/(name+".json")).write_text(json.dumps(row,indent=2)+"\n")
    records.append(row)
    print(json.dumps(row,separators=(",",":")),flush=True)
    for line in text.splitlines():
        if "error:" in line or "warning:" in line: print(line,flush=True)
(result/"receipt.json").write_text(json.dumps(records,indent=2)+"\n")
if not all(row["accepted"] for row in records): raise RuntimeError("incomplete conditional transfer verification")
