"""Join each audited rank-lattice row to the independently proved exceptional cases."""
import json,sys
from pathlib import Path
from math import prod
from collections import Counter
root=Path(__file__).resolve().parent
def run(n):
    a=json.loads((root/f'wide-audit-{n}.json').read_bytes())
    e={z['index']:z for z in json.loads((root/'forty-one-exceptions.json').read_bytes())['models']}
    c=Counter({int(k):v for k,v in a['mark_counts'].items()});idx=[]
    for i,abc,*rest in a['unfinished']:
        z=e[i];assert z['abc']==abc and (z['paired'] or z['quartic'])
        assert len(z['marks'])==2 and all(x>0 and y>0 and y*y==prod(1+t*x for t in abc) for x,y in z['marks'])
        assert i not in idx;idx.append(i);c[len(z['marks'])]+=1
    assert a['completed']+len(idx)==sum(c.values())==n and a['index_range']==[0,n]
    out=dict(revision=a['revision'],models=n,counts=c,rank_lattice=a['completed']-len(a.get('effective_norm_rows',[])),effective_norm_rows=a.get('effective_norm_rows',[]),exceptions=idx,unresolved=0,torsion_independence_checks=len(a['supplemental_torsion']),initial_norm_candidates=a['norm_candidates'],maximum_lattice_rank=a['highest_rank'])
    return out
if __name__=='__main__':
    n=int(sys.argv[1]);out=run(n);(root/f'complete-prefix-{n}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(out,flush=True)
