"""Validate polar-space cardinalities and per-system coverage of the rank-six seven-host branch."""
from pathlib import Path
from math import prod
import json
def models(p):
 ls=iter(p.read_text().splitlines())
 for s in ls:
  i,k,b,r,n,w,rad,d=map(int,s.split());rows=[s]+[next(ls)for _ in range(b+r+rad)]
  yield (i,k),(r,n,w,rad),rows
def polar(r,w):
 if r==2*w:return 2*prod(3**i+1 for i in range(1,w))
 if r==2*w+1:return prod(3**i+1 for i in range(1,w+1))
 assert r==2*w+2;return prod(3**i+1 for i in range(2,w+2))
def main():
 systems=dict((i,s)for i,s,_ in models(Path('all-rank-six-seven.txt')))
 small={j:val for j,val in systems.items()if val[0]<=10};big=[(j,v)for j,v,_ in models(Path('seven-r6-R11-0000.in'))]
 files=[Path('seven-R8-exact.tsv'),Path('seven-R9-0000.tsv'),*(Path(f'seven-six-lane-{i}')/'results.tsv'for i in range(3))]
 found=set();stats=[0]*5
 for f in files:
  for s in f.read_text().splitlines():
   v=list(map(int,s.split()))
   if len(v)==6:continue
   j=tuple(v[:2]);r,n,w,rad=small[j];assert j not in found and v[2]==6 and sum(v[3:])==polar(r,w)and v[-1]==0
   found.add(j);stats=[a+b for a,b in zip(stats,v[3:])]
 assert found==set(small)and len(found)==4080
 raw=[l.split() for l in Path('seven-R11-stream.log').read_text().splitlines()]
 assert raw[-1][:3]==['T','1736','12'] and len(raw)==1737 and len(big)==12
 detailed=[list(map(int,r[3:]))for r in raw[:-1]]
 assert all(r[0]=='R'and int(r[1])==j for j,r in enumerate(raw[:-1]))
 cols=list(map(sum,zip(*detailed)));assert cols==list(map(int,raw[-1][3:]))and all(v==0 for v in cols[4::5])
 for j,(pair,(r,n,w,rad))in enumerate(big):assert sum(cols[j*5:j*5+5])==polar(r,w)
 assert set(systems)==set(small)|{p for p,v in big}
 L=[list(map(int,l.split()))for l in Path('project-seven-full.log').read_text().splitlines()];assert len(L)==1152 and all(sum(v[3:])==1093 for v in L)
 P=[list(map(int,l.split()))for l in Path('inside-seven-projected.log').read_text().splitlines()]
 assert len(P)==sum(v[-1]for v in L)==60 and all(v[-1]==0 for v in P)
 print('PASS',len(systems),'distinct systems covered,',sum(stats),'images in nondegenerate ranks 8–10,',sum(cols),'images in rank 11,',sum(stats)+sum(cols),'total, zero candidates.')
 print('PASS 1,152 projective sources × 1,093 contractions,',sum(sum(v[3:])for v in L),'total, 60 retained before testing their pivot; zero viable pivots.')
if __name__=='__main__':main()
