"""Visit all high-priority models first, then the remaining bounded controls if the full box is inexpensive."""
from pathlib import Path
from math import isqrt
from collections import Counter
import json,gzip,sys
here=Path(__file__).resolve().parent;ps=here.parent/'pell-specializations';sys.path.insert(0,str(ps))
from native_driver import run
def main():
    rank=json.loads((here/'ranking.json').read_text())['ranking'];models={r['index']:r for r in json.load(gzip.open(here/'candidates.json.gz')) if r['status']=='projected'}
    assert sum(r['estimated_streams'] for r in rank)<=30000
    rows=[]
    for r in rank:
        m=models[r['index']];done=run(m,ps/'stream_cf',5000)
        assert done['convergent_streams']==r['estimated_streams'] and done['status']=='complete'
        done.update(family=m['family'],parameter=m['parameter'],unwitnessed_dimension=m['unwitnessed_dimension'])
        a,b,c=done['abc']
        for x,y in zip(done['all_x'],done['square_roots']):
            assert x>0 and (a*x+1)*(b*x+1)*(c*x+1)==int(y)**2
        rows.append(done)
        if done['new']:print('ADDITIONAL',done['family'],done['parameter'],done['abc'],done['all_x'],flush=True)
    (here/'receipts.json.gz').write_bytes(gzip.compress(json.dumps(rows,separators=(',',':')).encode(),9,mtime=0))
    s=dict(completed=len(rows),priority=len([r for r in rows if r['unwitnessed_dimension']]),inclusive_upper_bound=str(10**120),counts_by_all_x=dict(Counter(len(r['all_x'])for r in rows)),new=[r for r in rows if r['new']],totals={k:sum(r[k]for r in rows)for k in ('raw_k_count','after_projection','after_local','convergent_streams','convergent_terms','pell_solutions')})
    (here/'summary.json').write_text(json.dumps(s,indent=2)+'\n');print(s,flush=True)
if __name__=='__main__':main()
