"""Record the already-completed root integration run, not a second integration.
The raw job receipt transcribes the process supervisor's observed exit results.
The integral command itself returns success only after a fresh build and a
byte comparison with the frozen complete interval output.
"""
from datetime import datetime,timezone
from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parents[1];lane=root.parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
raw=json.loads((root/'five-final/completed-batch.json').read_text());tasks=json.loads((root/'checkpoint25-tasks.json').read_text())
for k in raw['result']:
 n=k['coefficient'];mode=f'integrals-{n}';task=tasks[mode];report=root/f'five-final/precise{n}.json'
 assert k['returncode']==0 and k['stderr']==''
 v=json.loads(report.read_bytes());digits=v['decimal_places'];target=lane/f'c/remaining-real-periods/r{n}/periods{digits}.json'
 assert int(v['ratio'])==n and v['recomputed_sha256']==sha(target) and v['intervals']==(16 if n==4 else 18)
 inputs=[*task['extra'],'root/five-final/completed-batch.json','root/five-final/record_completed_batch.py','c/remaining-real-periods/MANIFEST.sha256','c/remaining-real-periods/DEPENDENCIES.sha256']
 for m in ['MANIFEST.sha256','DEPENDENCIES.sha256']:
  d=lane/'c/remaining-real-periods'
  for line in (d/m).read_text().splitlines():
   h,f=line.split(maxsplit=1);p=(d/f).resolve();assert sha(p)==h;inputs.append(str(p.relative_to(lane)))
 out=root/'checkpoint25-replay';(out/(mode+'.stdout')).write_bytes(report.read_bytes());(out/(mode+'.stderr')).write_bytes(b'')
 assert sha(out/(mode+'.stdout'))==sha(report)
 rc=dict(mode=mode,command=raw['command_template'].replace('{coefficient}',str(n)),cwd='root/five-final',batch_started=raw['batch_launched_utc'],
  result_file_timestamp=datetime.fromtimestamp(report.stat().st_mtime,timezone.utc).isoformat(),source_sha256={x:sha(lane/x) for x in sorted(set(inputs))},stdout_sha256=sha(report),stderr_empty=True,returncode=0,original_solved=False,
  scope='Recorded completed native GMP rebuild and byte comparison; timestamp is the result file write, not a claimed CPU duration.')
 (out/(mode+'.receipt.json')).write_text(json.dumps(rc,indent=2)+'\n')
 print(mode,sha(target))
