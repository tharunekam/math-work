"""Check every receipt of a watched signed submission and join its path to canonical Git."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import argparse
import json
import subprocess
import time
from urllib.request import Request, urlopen

def run(baseline, git_dir, output):
    prior=json.loads(baseline.read_bytes())
    git=['git','--git-dir='+str(git_dir.resolve())]
    subprocess.run([*git,'fetch','--quiet','--depth=1','--filter=tree:0','--no-tags','origin',
                    '+refs/heads/main:refs/remotes/origin/main'],check=True)
    head=subprocess.check_output([*git,'rev-parse','refs/remotes/origin/main'],text=True).strip()
    dest={row['path'] for sub in prior['submissions'] for row in sub['rows']}
    tree=subprocess.check_output([*git,'ls-tree',head,'--',*sorted(dest)],text=True)
    canonical={l.split('\t')[1]:l.split()[2] for l in tree.splitlines()}
    def verify(sub):
        sid=sub['submission']
        url='https://lefttosolve.com/api/submissions/'+sid+'?t='+str(time.time_ns())
        for n in range(3):
            try:
                payload=json.load(urlopen(Request(url,headers={'User-Agent':'Open-Math-Research'}),timeout=18))
                break
            except OSError:
                if n==2:raise
        receipts=payload['receipts']
        assert payload['id']==sid and payload['handle']=='tharunekam' and len(receipts)==len(sub['rows'])
        rows=[]
        for old,live in zip(sorted(sub['rows'],key=lambda x:x['seq']),sorted(receipts,key=lambda x:x['seq']),strict=True):
            for k in ['seq','path','sha256','gitBlob']:assert old[k]==live[k],(sid,k)
            assert live['handle']==payload['handle'] and live['submission']==sid
            row={k:live.get(k) for k in ['seq','state','path','gitBlob','sha256','commit','pr']}
            row['landed_commit']=live.get('landed') or live.get('commit')
            row['canonical_blob']=canonical.get(row['path'])
            rows.append(row)
        return {'submission':sid,'state':payload['state'],'received_at':payload['received_at'],
                'rejected':payload['rejected'],'rows':rows}
    subs=list(ThreadPoolExecutor(4).map(verify,prior['submissions']))
    out={'canonical':head,'as_of':datetime.now(timezone.utc).isoformat(),'submissions':subs}
    output.write_text(json.dumps(out,indent=2)+'\n')
    print('canonical',head,'rows',sum(len(x['rows']) for x in subs),[(x['submission'],[(r['state'],r['pr']) for r in x['rows']]) for x in subs],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('baseline',type=Path);p.add_argument('git_dir',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();run(a.baseline,a.git_dir,a.output)
