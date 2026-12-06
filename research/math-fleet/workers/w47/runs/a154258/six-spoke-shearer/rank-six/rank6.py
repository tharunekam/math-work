"""Exact integer upper bounds for the 56 six-support rank rows.
The screen includes every possible prime <= h*J+1, possibly composites.
See rank15 for the same cyclotomic Lucas upper bound at sizes four/five.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/"prior"))
from rank15 import R,V,prod,combinations
import json
from pathlib import Path
assert 1618034**2-1618034*1000000-1000000**2>0
assert 1618034**10000 < (1<<6943)*1000000**10000
seen=set();rows=[]
assert Path('screen_rank_6.txt').read_bytes()==Path('screen_rank_6_independent.txt').read_bytes()
for l in open('screen_rank_6.txt'):
 mask,m,J,tests,B,bit,cap,hits,*rest=map(int,l.split());U=tuple(q for i,q in enumerate(V) if mask>>i&1);S=frozenset(U)
 assert len(U)==6 and m in (1,3) and J==1000000 and (U,m) not in seen;seen.add((U,m));phi=prod(q-1 for q in U);h=2*m*prod(U)
 assert len(rest)==hits and len(set(rest))==hits and all(p%h==1 and p%5 in (1,4) and h<p<=h*J+1 for p in rest)
 # Do not subtract costs of possibly composite or imprimitive hits. For any
 # number k of genuine small factors, the cheapest possible k are the first
 # k screen hits; the bound is largest at k=hits as each cost <= tail cost.
 N=(6943*phi*(1 if m==1 else 2)+10000*2**6*(1 if m==1 else 2))*16//10000
 tail=h*(J+1)+1;bit=(tail**16).bit_length()-1;cost=sum((p**16).bit_length()-1 for p in rest)
 assert cost<=N and all((p**16).bit_length()-1<=bit for p in rest)
 new=hits+(N-cost)//bit;old=R[S][m==3];assert new<old
 rows.append(dict(S=U,m=m,old=old,new=new,hits=rest,tests=tests,tail=tail,budget=N,tail_cost=bit,hit_cost=cost))
 a=list(R[S]);a[m==3]=new;R[S]=tuple(a)
assert len(seen)==56
Path('rank6_caps.json').write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
print('six-support rank rows',len(rows),'screen tests each',sum(r['tests'] for r in rows),'possible hits',sum(len(r['hits']) for r in rows),'strict improvements',sum(r['old']>r['new'] for r in rows))
