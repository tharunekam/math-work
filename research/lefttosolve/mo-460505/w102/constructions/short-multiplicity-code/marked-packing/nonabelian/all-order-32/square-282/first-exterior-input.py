"""Enumerate all geometrically necessary maximum omissions, then force shared low edges by deletion."""
from itertools import combinations,product
import runpy,json
from pathlib import Path
lib=runpy.run_path('inside-pivot-axes.py');sec=lib['sec'];mask=lib['mask'];plane=lib['plane']
def prep(row):
 v=list(map(int,row.split()));src,orb,t=v[:3];K=v[3:23];loc={x:i for i,x in enumerate(K)};Q=[set(loc[x]for x in v[23+4*i:27+4*i])for i in range(6)]
 H=json.loads(Path('four-max-orbits.json').read_text())[orb][0]
 U=set(range(20));qmarks=set().union(*Q);O={p for b in Q for a,c in combinations(b,2) for p in sec(K[a],K[c])}
 remain={h:sorted(U-set.union(*(b for b in Q if h in b)))for h in H}
 outs=[]
 for skip in product(*(remain[h] for h in H)):
  rays=set(O);high=[];ok=True
  for h,m in zip(H,skip):
   for u in remain[h]:
    if u==m:continue
    a,b=sec(K[h],K[u])
    if a in rays or b in rays:ok=False;break
    rays.update((a,b));high.append((h,u))
   if not ok:break
  if not ok:continue
  D=[];lo=[];hi=[]
  for i in range(20):
   if i in H:lo.append(0);hi.append(0);continue
   w=1 if i<15 else 3;p=sum(i in b for b in Q);s=sum(i==j for h,j in high);cap=3*w-p-s
   hi.append(cap);lo.append(max(0,2*s+3*cap-18))
  if any(l>h for l,h in zip(lo,hi)):continue
  for a,c in combinations(range(20),2):
   if not (hi[a]and hi[c])or any({a,c}<=b for b in Q):continue
   points=set(sec(K[a],K[c]))
   if not points&rays:D.append((a,c,points))
  def possible(lo,hi,D,n=0):
   deg=[0]*20
   for a,c,P in D:deg[a]+=1;deg[c]+=1
   if any(y>x for x,y in zip(deg,lo)) or n+len(D)<sum(initial)-30:return False
   p=min((i for i in range(20)if lo[i]>0),key=lambda i:deg[i]-lo[i],default=None)
   if p is None and n>=sum(initial)-30:return True
   for j,(a,b,P) in enumerate(D):
    if p is not None and p not in (a,b):continue
    delta=[int(i in (a,b))for i in range(20)]
    HH=[v-w for v,w in zip(hi,delta)];LL=[v-w for v,w in zip(lo,delta)]
    T=[(c,d,F)for k,(c,d,F)in enumerate(D)if k!=j and HH[c]>0 and HH[d]>0 and not F&P and not (k<j and (p is None or p in (c,d)))]
    if possible(LL,HH,T,n+1):return True
   return False
  initial=hi
  if not possible(lo,hi,D):continue
  forced=[(a,b)for j,(a,b,_)in enumerate(D)if not possible(lo,hi,D[:j]+D[j+1:])]
  family=high+forced
  sat=H+[i for i in range(15,20)if all(i not in b for b in Q)]
  matched=[h for h in sat if sum(h in f for f in family)==9]
  outs.append(dict(omissions=skip,family=family,always_external=sat,full_match=matched))
 return dict(source_board=src,maximum_orbit=orb,marks=K,planes=list(map(sorted,Q)),patterns=outs)
if __name__=='__main__':
 import sys
 idx=int(sys.argv[1])if len(sys.argv)>1 else 0
 for i,r in enumerate(Path('outside-low.tsv').open()):
  if i==idx:break
 cor=prep(r);assert cor['patterns']
 print('patterns',len(cor['patterns']),'compulsory paired lines / fully matched points',[(len(p['family']),len(p['full_match']))for p in cor['patterns']])
 Path(f'exterior-section-{idx}.json').write_text(json.dumps(cor,separators=(',',':'))+'\n')
 with open(f'exterior-section-{idx}.tsv','w')as out:
  for j,p in enumerate(cor['patterns']):
   print(j,*cor['marks'],*(v for B in cor['planes']for v in B),len(p['family']),*(v for e in p['family']for v in e),len(p['always_external']),*p['always_external'],len(p['full_match']),*p['full_match'],file=out)
