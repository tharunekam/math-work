"""Bind the complementary coefficient-shell receipts to one per-presentation coverage table."""
from collections import defaultdict
import argparse,hashlib,json
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--reports',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args()
    by=defaultdict(list);sources=[];extras=defaultdict(int)
    for f in o.reports:
        raw=f.read_bytes();r=json.loads(raw);assert not r['witnesses']
        b,d,h=r['first_three_bound'],r['fourth_bound'],r['inner_bound_excluded']
        n=((2*b+1)**3*(2*d+1)-(2*h+1)**4)//2
        assert r['vectors_per_presentation']==n and r['vectors']==n*len(r['records']) and r.get('selected_fourth') is None
        for k,j,*v in r['records']:by[k,j].append((b,d,h,n,tuple(v)))
        sources.append(dict(filename=f.name,sha256=hashlib.sha256(raw).hexdigest(),presentations=r['presentations'],vectors=r['vectors']))
    assert set(by)=={(i,j) for i in range(3596) for j in range(6)}
    upper=0;tot=[0]*4;duplicates=0
    for lookup,rr in by.items():
        t=max(rr,key=lambda r:r[3])
        assert all(t[0]>=v[0] and t[1]>=v[1] and t[2]==v[2] for v in rr)
        assert t[:3]==((43,17,10) if lookup[1]==0 else (31,11,10))
        for j,v in enumerate(t[-1]):tot[j]+=v
        upper+=t[3];duplicates+=len(rr)-1
    result=dict(catalogue=3596,distinct_presentations=len(by),nested_duplicate_runs=duplicates,distinct_presentation_vectors=upper,
                chosen_counts=dict(zip(['native_survivors','reduced_vectors','exact_evaluations','distinct_recovered_offsets'],tot)),
                sources=sources,witnesses=[])
    o.out.write_text(json.dumps(result,indent=2)+'\n');print(upper,tot,duplicates)
if __name__=='__main__':main()
