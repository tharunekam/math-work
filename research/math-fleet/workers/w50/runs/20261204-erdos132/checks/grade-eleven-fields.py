"""Record complete Lean diagnostics even when an independent module fails."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

receipt = Path('../receipt')
modules = sys.argv[1:]
seen = {}
version = subprocess.check_output(['lean','--version'],text=True).strip()
source_commit = (receipt/'source.txt').read_text().strip()
toolchain_commit = (receipt/'formal-project.txt').read_text().strip()
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(Path.cwd()),os.environ.get('LEAN_PATH','')]))
assert '4.33.1' in version and '819816b2' in version, version
for m in modules:
    name = Path(m+'.lean')
    code = name.read_text()
    imports = re.findall(r'^(?:public )?import (\w+)',code,re.M)
    blocked = [k for k in imports if k in modules and seen.get(k) != 'passed']
    if blocked:
        seen[m] = 'blocked by ' + ', '.join(blocked)
        continue
    cmd = ['lean','-j1','-s','65536','-o',m+'.olean',name.name]
    call = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    output = call.stdout
    reports = [s for s in output.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s]
    ok = call.returncode == 0 and not any(s in output for s in ['sorryAx','error:','warning:'])
    ok = ok and len(reports) == code.count('#print axioms')
    for s in reports:
        if 'depends on axioms:' in s:
            axioms = s.partition('depends on axioms:')[2].strip().strip('[]').split(',')
            ok = ok and {a.strip() for a in axioms} <= {'propext','Classical.choice','Quot.sound'}
    data = dict(research_commit=source_commit, formal_project=toolchain_commit, lean=version,
                source_sha256=hashlib.sha256(name.read_bytes()).hexdigest(), command=cmd,
                stdout=output, exit_status=call.returncode, clean=ok)
    (receipt/(m+'.json')).write_text(json.dumps(data,indent=2)+'\n')
    (receipt/(m+'.log')).write_text(output)
    print(m,call.returncode,output,flush=True)
    seen[m] = 'passed' if ok else 'failed'
(receipt/'module-status.json').write_text(json.dumps(seen,indent=2)+'\n')
if any(v != 'passed' for v in seen.values()):
    raise SystemExit(1)
