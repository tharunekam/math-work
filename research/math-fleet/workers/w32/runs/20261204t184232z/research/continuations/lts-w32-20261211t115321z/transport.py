"""Research-only transport and separate arithmetic replay. Run coupled.py first."""
import coupled as c
import itertools as it,math,json
from pathlib import Path
b=c.b
def divide(z,v):
 n=b.norm(v);u=b.mul(z,b.conj(v));assert all(x%n==0 for x in u)
 return tuple(x//n for x in u)
def all_palette(A,B):
 a=list(it.chain.from_iterable(A));z=list(it.chain.from_iterable(B))
 if len(set(a))!=len(a) or len(set(z))!=len(z) or set(a)&set(z):return None
 an=[b.norm(x) for x in a];bn=[b.norm(x) for x in z];P=set()
 for u,x in zip(a,an):
  for v,y in zip(z,bn):P.add(x+y-2*c.dot(u,v))
 g=0
 for s in P:g=math.gcd(g,s)
 return len(P),g,max(an+bn)
def replay(d):
 R,S,k,bb=(d[key] for key in ('R','S','k','b'));b.witness=c.factory(math.prod(R),'centered',2*k+2);x=b.construct(R,S,bb,k);A,B=c.coords(x);Q=x['Q'];gs=x['groups'];r0=len(R)+len(S);N=x['N'];assert Q==d['Q']
 assert all_palette(A,B)==tuple(d['baseline'][:3]);m=len(gs)
 def key(g):return tuple(g['h'][:r0+1])
 classes={}
 for h,g in enumerate(gs):classes.setdefault(key(g),[]).append(h)
 normalized=[divide(b.add(g['center'],b.scale(g['V'],k//2+1)),g['V']) for g in gs]
 assert all(len({normalized[h] for h in hs})==1 for hs in classes.values())
 opts={q:{(0,0)} for q in classes};raw=0;verified_edges=0
 for rec in d['checked']:
  h=rec['move'];shift=tuple(rec['shift']);coef=divide(shift,gs[h]['V']);opts[key(gs[h])].add(coef)
  AA=A.copy();BB=B.copy();AA[h]=[b.add(a,shift) for a in A[h]];BB[h]=[b.add(a,shift) for a in B[h]]
  assert all_palette(AA,BB)==tuple(rec['stats'][:3]);raw+=x['n']**2
  ai,bi=rec['edges'];hh,gg=rec['h'],rec['g'];aa=AA[hh][ai//N];ab=AA[hh][bi//N];ba=BB[gg][ai%N];bc=BB[gg][bi%N]
  assert b.norm(aa)+b.norm(ba)-2*c.dot(aa,ba)==b.norm(ab)+b.norm(bc)-2*c.dot(ab,bc)==rec['collision_label'];verified_edges+=2
 changed=[q for q in classes if len(opts[q])>1];print('classes',x['n'],[(q,len(opts[q])) for q in changed],flush=True)
 results=[]
 for coeffs in it.product(*(sorted(opts[q]) for q in changed)):
  if not any(coef!=(0,0) for coef in coeffs):continue
  AA=A.copy();BB=B.copy();moves=[];ok=True
  for q,coef in zip(changed,coeffs):
   if coef==(0,0):continue
   for h in classes[q]:
    shift=b.mul(gs[h]['V'],coef);AA[h]=[b.add(a,shift) for a in A[h]];BB[h]=[b.add(a,shift) for a in B[h]];moves.append(h)
    if not c.valid(x,h,AA[h],BB[h]) or max(map(b.norm,AA[h]+BB[h]))>=Q**4:ok=False;break
   if not ok:break
  if not ok:continue
  st=all_palette(AA,BB)
  if st is None:continue
  assert st[2]<Q**4
  deficit=0;pairs=0
  for h,g in it.product(range(m),repeat=2):
   if gs[h]['type']==gs[g]['type'] or not any(gs[h]['h'][i]!=gs[g]['h'][i] for i in range(r0)):continue
   D={b.norm(a)+b.norm(z)-2*c.dot(a,z) for a in AA[h] for z in BB[g]}
   if len(D)<N*N:pairs+=1;deficit+=N*N-len(D)
  results.append(dict(moved=moves,coeffs=coeffs,stats=st,eligible_colliding_group_pairs=pairs,eligible_deficit=deficit))
 print('transport',x['n'],'valid',len(results),'best',min((r['stats'][0] for r in results),default=None),'max deficit',max((r['eligible_deficit'] for r in results),default=None),flush=True)
 return dict(n=x['n'],baseline=d['baseline'],single_shift_replay_mixed_edges=raw,verified_witness_edges=verified_edges,classes=[dict(key=q,coeffs=sorted(opts[q])) for q in changed],results=results)
if __name__=='__main__':
 out=[]
 for d in json.load(open(Path(__file__).with_name('coupled-results.json'))):
  out.append(replay(d));Path(__file__).with_name('transport-results.json').write_text(json.dumps(out,indent=2)+'\n')
