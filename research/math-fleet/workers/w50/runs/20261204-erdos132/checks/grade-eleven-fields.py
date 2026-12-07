"""Record complete Lean diagnostics even when an independent module fails."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from field_axiom_reports import field_axiom_reports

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
    try:
        report_count = field_axiom_reports(code, output)
        audit_error = None
    except ValueError as error:
        report_count, audit_error = None, str(error)
    ok = call.returncode == 0 and audit_error is None and not any(
        flag in output for flag in ('sorryAx', 'error:', 'warning:'))
    data = dict(research_commit=source_commit, formal_project=toolchain_commit, lean=version,
                source_sha256=hashlib.sha256(name.read_bytes()).hexdigest(), command=cmd,
                stdout=output, axiom_reports=report_count, axiom_audit_error=audit_error, exit_status=call.returncode, clean=ok)
    (receipt/(m+'.json')).write_text(json.dumps(data,indent=2)+'\n')
    (receipt/(m+'.log')).write_text(output)
    print(m,call.returncode,output,flush=True)
    seen[m] = 'passed' if ok else 'failed'
(receipt/f'module-status-{modules[0]}-through-{modules[-1]}.json').write_text(json.dumps(seen,indent=2)+'\n')
(receipt/'module-status.json').write_text(json.dumps(seen,indent=2)+'\n')
if any(v != 'passed' for v in seen.values()):
    raise SystemExit(1)
