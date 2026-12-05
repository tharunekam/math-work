"""Compile each generated verification module and retain small, source-bound receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('directory',type=Path)
p.add_argument('dispatcher',type=Path)
p.add_argument('--bundle',default='w243-single-v1')
a=p.parse_args()
d=a.directory
for module in (d/'modules.txt').read_text().splitlines():
    src=d/(module+'.lean');record=d/(module+'.receipt.json')
    if module=='W243ReplayRules' and not record.exists() and (d/'rules-receipt.json').exists():
        record.write_bytes((d/'rules-receipt.json').read_bytes())
    if record.exists():
        init=json.loads(record.read_text())
        if init.get('exit')==0 and init.get('source_sha256')==hashlib.sha256(src.read_bytes()).hexdigest() and not init.get('stderr'):
            continue
    for attempt in range(20):
        q=subprocess.run([sys.executable,str(a.dispatcher),str(src),'--bundle',a.bundle,'--module',module,
            '--timeout','150','--output',str(record)],capture_output=True,text=True)
        try:
            report=json.loads(record.read_text())
        except (FileNotFoundError,json.JSONDecodeError):
            if 'No space left on device' in q.stderr:
                time.sleep(5)
                continue
            raise RuntimeError(q.stdout+q.stderr)
        if 'No space left on device' not in report.get('stderr',''):
            break
        time.sleep(5)
    else:
        raise RuntimeError('Workspace remained full throughout bounded retries')
    if report['exit']!=0 or report['stderr']:
        print(f'FAILED {module}: {report["stdout"][:2000]} {report["stderr"][:1000]}',flush=True);sys.exit(1)
    messages=[json.loads(l) for l in report['stdout'].splitlines() if l.strip()]
    if any(m['severity']!='information' for m in messages):raise RuntimeError(messages)
    print(f'{module}: {report["elapsed_seconds"]} seconds; {len(messages)} informational diagnostics',flush=True)
