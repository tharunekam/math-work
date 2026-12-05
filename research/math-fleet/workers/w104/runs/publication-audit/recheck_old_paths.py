"""Look up all exact destinations and their immediate prerequisites in canonical Git."""
from datetime import datetime, timezone
from pathlib import Path
import argparse,json,subprocess

p=argparse.ArgumentParser()
p.add_argument('--git-dir',type=Path,required=True)
p.add_argument('--baseline',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
cfg=p.parse_args()
baseline=json.loads(cfg.baseline.read_bytes())
git=['git','--git-dir='+str(cfg.git_dir)]
def run(*a):return subprocess.check_output([*git,*a],text=True)
run('fetch','--quiet','--filter=tree:0','--depth=1','--no-tags','origin','+refs/heads/main:refs/remotes/origin/main')
head=run('rev-parse','refs/remotes/origin/main').strip()
records=baseline['records'];old={}
for row in records:
    old[row['path']]=row.get('canonical_blob')
    if row.get('prerequisite'):
        parent=row['prerequisite'];old[parent['path']]=parent.get('canonical_blob')
actual={}
for line in run('ls-tree',head,'--',*sorted(old)).splitlines():
    fields,path=line.split('\t',1);actual[path]=fields.split()[2]
changes=[{'path':p,'previous':o,'current':actual.get(p)} for p,o in old.items() if o!=actual.get(p)]
receipt={'checked_at':datetime.now(timezone.utc).isoformat(),'canonical':head,
         'previous':baseline['upstream_main'],'rows':len(records),'distinct_paths':len(old),
         'source_matched':sum(actual.get(r['path'])==r['blob'] for r in records if r.get('blob')),
         'canonical_count':sum(r['path'] in actual for r in records),'changes':changes}
cfg.output.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
