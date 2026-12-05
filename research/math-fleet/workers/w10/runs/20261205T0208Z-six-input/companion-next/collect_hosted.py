"""Join audited hosted ZIPs. List only missing charts for the next launch."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json

from driver import vecs
from hosted_audit import inspect

def collect(folder, head, run):
    expected = {(level,i,s) for level in (6,7) for i in range(len(vecs(level))) for s in range(4)}
    covered = {}
    candidates = []
    archives = []
    statuses = Counter()
    for path in sorted(folder.glob('[67]-*.json')):
        local=json.loads(path.read_text())
        level,part=local['level'],local['part']
        assert path.stem==f'{level}-{part}' and local['source']==head
        checked=inspect(path.with_suffix('.zip'),local['archive_sha256'],head,level,part)
        assert checked==local
        statuses.update(checked.get('statuses',{}))
        candidates.extend(checked['candidates'])
        for label, value in checked['chart_ids'].items():
            idx,slot=map(int,label.split(':'))
            key=level,idx,slot
            assert key in expected and key not in covered
            covered[key]=value
        archives.append({k:local.get(k) for k in ('level','part','status','manifest_sha256','archive_sha256')})
    missing=sorted(expected-covered.keys())
    retry=defaultdict(list)
    for level,idx,slot in missing:
        retry[level,idx%12].append(f'{idx}:{slot}')
    return dict(run=run,head=head,expected=len(expected),verified=len(covered),
                status='verified_both_shells' if not missing else 'incomplete',
                by_level={level:sum(k[0]==level for k in covered) for level in (6,7)},
                classifications=dict(statuses),six_candidates=candidates,
                archives=archives,retry=[{'level':l,'part':p,'only':v} for (l,p),v in sorted(retry.items())])

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('folder',type=Path)
    arg.add_argument('head')
    arg.add_argument('run',type=int)
    arg.add_argument('output',type=Path)
    opt=arg.parse_args()
    results=collect(opt.folder,opt.head,opt.run)
    opt.output.write_text(json.dumps(results,indent=2)+'\n')
    print(results['status'],results['by_level'],len(results['six_candidates']))
