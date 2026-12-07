"""Audit a 39-mark candidate, every actual plane, and hyperplane-count obligations."""
from itertools import combinations
from pathlib import Path
import runpy,sys,json,numpy as np
L=runpy.run_path('hyperplane-heavy-certificates.py');rest=L['rem'];I=L['INC'];R=L['R']
models=[list(map(int,r.split()))for r in Path('twelve-pair-sections.tsv').read_text().splitlines()];inputs=Path('twelve-pivot-domains.tsv').read_text().splitlines();layouts=json.loads(Path('signed-subsystems.json').read_text())
def cells(i):
 src,j,w,z,n,m,*pool=map(int,inputs[i].split());row=models[src];X=row[2:20];Q=[[X[k]for k in q]for q in layouts[j]['blocks']]+[row[20:24],row[24:28]];K=X+sorted(set(row[20:28])-set(X));return z,X,Q,K,pool
def main():
 i=int(sys.argv[1]);z,X,base,K,pool=cells(i);A,lo,hi,need=L['restrictions'](pool,z,K,base)
 if len(sys.argv)>3:Path(sys.argv[3]).write_text(''.join(f'{h} {l} {b}\n' for h,l,b in zip(R,lo,hi)))
 rr=Path(sys.argv[2]).read_text().splitlines();first=rr[0].split();assert int(first[1])==z;h=int(first[3]);S=set(map(int,first[5:]));planes=[tuple(map(int,s.split()[1:]))for s in rr[1:]];assert len(S)==39 and set(K)<=S and S-set(K)<=set(pool)
 O=set();stars=[0]*5;used=[];cap=S|{z};assert not any(cap&set(rest(a,b))for a,b in combinations(cap,2))
 for q in planes:
  assert set(q)<=S;P=set(q)|{y for a,b in combinations(q,2)for y in rest(a,b)};ordinary=P-set(q);assert len(P)==13 and P&cap==set(q)and not O&ordinary;O|=ordinary
  for Q,B in used:assert len(P&B)<=1 and P&B<=set(q)&Q
  used.append((set(q),P));stars=[m+int(x in q)for m,x in zip(stars,X[:5])]
 rad={o for x in S for o in rest(z,x)};assert not O&rad and len(rad)==2*len(S)
 actual=A[:,[x in S for x in pool]].sum(axis=1);badlo=[int(R[k])for k in np.flatnonzero(actual<lo)];badhi=[int(R[k])for k in np.flatnonzero(actual>hi)]
 print('39 nonpivot marks and pivot',z,'satisfy cap; real planes',len(planes),'distinct charged ordinary points',len(O),'stars',stars,'radial ordinary points',len(rad))
 print('fixed-ten-host hyperplane bound violations:',len(badlo),'lower and',len(badhi),'upper; first hyperplane IDs',badlo[:6],badhi[:6])
if __name__=='__main__':main()
