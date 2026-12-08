"""Follow completed nonoverlapping core batches and check every resulting directed chart farther for a fifth."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--campaign',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--native',type=Path,required=True)
p.add_argument('--q',type=int,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;a.out.mkdir(parents=True,exist_ok=True)
while True:
    status_file=a.campaign/'status.json'
    if not status_file.exists():time.sleep(5);continue
    status=json.loads(status_file.read_bytes());results=[]
    for batch in status['batches']:
        name=batch['name'];tag=a.out/name;receipt=Path(str(tag)+'.receipt.json')
        if not receipt.exists():
            if not batch['totals']['mixed_rectangles']:
                receipt.write_text(json.dumps(dict(empty=True,charts=0,raw_sha256=batch['raw_sha256']))+'\n')
            else:
                subprocess.run([sys.executable,str(here/'asymmetric_direct_input.py'),str(a.campaign/(name+'.raw')),
                                '--native',str(tag)+'.in','--json',str(tag)+'.charts.json'],check=True,stdout=subprocess.DEVNULL)
                subprocess.run([sys.executable,str(here/'asymmetric_direct_run.py'),'--bin',str(a.native),
                                '--inputs',str(tag),'--out',str(tag),str(batch['denominator_limit']+1),str(a.q)],
                               check=True,stdout=subprocess.DEVNULL)
        rec=json.loads(receipt.read_bytes())
        if rec.get('witnesses'):
            (a.out/'WITNESS.json').write_text(json.dumps(rec['witnesses'],indent=2)+'\n')
            print('FIVE',json.dumps(rec['witnesses']),flush=True);sys.exit(0)
        results.append(dict(batch=name,**rec))
    payload=dict(q_upper=a.q,completed_core_batches=len(results),full_campaign_completed=bool(status.get('completed')),
                 witness_count=0,batches=results)
    tmp=a.out/'status.tmp';tmp.write_text(json.dumps(payload,indent=2)+'\n');tmp.replace(a.out/'status.json')
    if status.get('completed'):break
    time.sleep(7)
