"""Run selected original formula rows against the entire rendered table in the pinned Lean kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from render import HERE,generate

i=int(sys.argv[1]);lean=Path(sys.argv[2]).resolve()
modules=generate(i,None,return_sources=True)
data=modules[f'Case{i}Data']
probe=modules[f'Case{i}Samples'].split('\n',1)[1]
names=re.findall(r'theorem (sample[0-9]+)',probe)
source=data+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+probe+'\n'+''.join(f'#print axioms W386Case{i}.{s}\n' for s in names)
start=time.monotonic()
env=dict(os.environ,LEAN_PATH=str(HERE))
proc=subprocess.run([str(lean),'-j1','-M','1550','--stdin'],input=source,text=True,cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(proc.stdout[-1400:],flush=True)
assert proc.returncode==0 and all(f"'W386Case{i}.{s}' " in proc.stdout for s in names)
for name in names:
    line=next(x for x in proc.stdout.splitlines() if x.startswith(f"'W386Case{i}.{name}' "))
    if 'does not depend on any axioms' not in line:
        m=re.fullmatch(r".* depends on axioms: \[([^\]]*)\]",line)
        assert m and set(m[1].split(', '))<={'propext','Quot.sound','Classical.choice'},line
report=dict(case=i,data_sha256=sha256(data.encode()).hexdigest(),source_sha256=sha256(source.encode()).hexdigest(),
            compiler=subprocess.check_output([str(lean),'--version'],text=True).strip(),seconds=round(time.monotonic()-start,3),
            exit=proc.returncode,stdout=proc.stdout,active_rows=names)
(HERE/f'probe-{i}.json').write_text(json.dumps(report,indent=2)+'\n')
