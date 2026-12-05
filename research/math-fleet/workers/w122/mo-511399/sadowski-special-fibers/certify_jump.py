"""Check the exact rank-five lower bound by global Kummer classes and finite reductions."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
import json,sys
from integral_classes import kernel,mask,root
from cover_classes import known_classes
from finite_characters import char_map,rank,qmod
def main():
    r=json.loads((root/'fiber-9932-reduced.json').read_text());data=next(x for x in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if x['t']==r['t'])
    from local_rank import bound_roots
    bounds=bound_roots(data['roots'],10**8)
    assert bounds['upper']==5 and bounds['primes']==data['primes'] and bounds['places']==data['places']
    e=data['roots'];S,sel=kernel(data);points=[tuple(map(Q,p)) for p in r['basis']]
    assert all(y*y==prod(x-z for z in e) for x,y in points)
    assert known_classes(e,S,points)==set(sel) and len(sel)==128
    etc=points+[(Q(e[0]),Q(0)),(Q(e[1]),Q(0))]
    rows=[];pieces=[]
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        if len(set(v%p for v in e))<3:continue
        C=char_map(p,tuple(v%p for v in e))
        values=[C[None if x.denominator%p==0 else (qmod(x,p),qmod(y,p))] for x,y in etc]
        for i in range(2):
            v=sum(((q>>i)&1)<<j for j,q in enumerate(values))
            if rank(pieces+[v])>len(pieces):pieces.append(v);rows.append(dict(p=p,character=i,vector=v))
        if len(rows)==7:break
    assert len(rows)==7
    out=dict(parameter=r['t'],points=r['basis'],torsion_roots=e[:2],global_descent_classes=128,independent_completion_primes=rows,rank_lower=5,full_two_descent_upper=5)
    (root/'rank-five-certificate.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['rank_lower'],out['full_two_descent_upper'],rows)
if __name__=='__main__':main()
