"""Research only. Exact one-group center shifts; no floating point.
Run with base_construct.py (pinned incidence constructor). Two completed cases.
"""
import base_construct as b
import itertools as it,math,json
from pathlib import Path

def factory(R,mode,L):
 def witness(q,Q0,k,aux):
    p=next(p for p in b.small_split(k+12,set(aux)) if p>2*k and Q0%p)
    r=b.root_small(p); gamma=(b.crt([1,pow(2,-1,p)],[Q0,p]),b.crt([0,-pow(2*r,-1,p)],[Q0,p]))
    assert b.ev(gamma,r,p)==0 and b.ev(gamma,-r,p)==1
    total=2*L if mode=='resonant' and q!=R else L+2*(mode=='nonuniform' and q!=R)
    ee=list(range(k)) if mode=='one-sided' else list(range(total//2-k//2,total//2+k//2+1))
    z=[b.scale(b.prod([gamma]*e+[b.conj(gamma)]*(total-e)),-1) for e in ee]
    assert all((x+1)%Q0==y%Q0==0 for x,y in z)
    w=[((x+1)//q,y//q) for x,y in z];d=k//2
    I=list(it.combinations(range(k),d));J=list(it.combinations(range(k),d+1))
    A=[b.sumz(w[i] for i in T) for T in I];B=[b.sumz(w[i] for i in T) for T in J]
    assert len(set(A))==len(A)==len(B)==len(set(B))
    D={b.norm(b.add((1,0),b.scale(b.sub(x,y),q))) for x in A for y in B}
    return dict(q=q,z=z,w=w,A=A,B=B,ix=I,iy=J,label=b.norm(z[0]),local=len(D),gamma=gamma,exponents=ee,L=total)
 return witness

def dot(a,c):return a[0]*c[0]+a[1]*c[1]
def rot(a):return -a[1],a[0]
def egcd(a,c):
 if c==0:return abs(a),1 if a>=0 else -1,0
 g,x,y=egcd(c,a%c);return g,y,x-a//c*y
def solve(a,c,t):
 g=math.gcd(a,c)
 if not g or t%g:return None
 g,x,y=egcd(a,c)
 x*=t//g;y*=t//g;dx=c//g;dy=-a//g
 den=dx*dx+dy*dy;s=-(x*dx+y*dy);q=(2*s+den)//(2*den)
 return x+q*dx,y+q*dy
def coords(x):
 A=[];B=[]
 for g in x['groups']:
  w=x['witness'][g['type']];V=g['V'];E=b.add(g['center'],b.scale(V,x['k']//2+1))
  A.append([b.add(E,b.mul(V,b.sumz(w['z'][i] for i in I))) for I in w['ix']])
  B.append([b.add(E,b.mul(V,b.sumz(w['z'][i] for i in J))) for J in w['iy']])
 return A,B
def palette(A,B):
 a=list(it.chain.from_iterable(A));z=list(it.chain.from_iterable(B));assert len(set(a))==len(a)==len(set(z))==len(z) and not set(a)&set(z)
 D={(u[0]-v[0])**2+(u[1]-v[1])**2 for u in a for v in z};g=0
 for s in D:g=math.gcd(g,s)
 return len(D),g,max(map(b.norm,a+z)),min(len({b.norm(b.sub(u,v)) for v in z}) for u in a),min(len({b.norm(b.sub(u,v)) for u in a}) for v in z)
def valid(x,h,A,B):
 ps=x['R']+x['S']+[p[0] for p in x['buffer_certificates']];roots=[b.root_small(p) for p in x['R']+x['S']]+[p[1] for p in x['buffer_certificates']];q=x['witness'][x['groups'][h]['type']]['q'];bits=x['groups'][h]['h']
 for i,(p,r) in enumerate(zip(ps,roots)):
  if bits[i]:r=-r
  if any(b.ev(z,r,p) or not b.ev(z,-r,p) or b.norm(z)%(p*p) for z in A):return False
  if q%p==0:
   if any(z[0]%p or z[1]%p or not b.ev((z[0]//p,z[1]//p),r,p) for z in B):return False
  elif any(b.ev(z,r,p) or not b.ev(z,-r,p) or b.norm(z)%(p*p) for z in B):return False
 return True
def experiment(R,S,k,bb):
 b.witness=factory(math.prod(R),'centered',2*k+2)
 x=b.construct(R,S,bb,k);A,B=coords(x);Q=x['Q'];Q0=math.prod(R+S);N=x['N'];gs=x['groups'];r0=len(R)+len(S);base=palette(A,B);assert base[:3]==(x['palette'],x['gcd'],x['radius2'])
 candidates=[];tests=solvable=bounded=0
 for h,g in it.product(range(len(gs)),repeat=2):
  if gs[h]['type']==gs[g]['type'] or not any(gs[h]['h'][i]!=gs[g]['h'][i] for i in range(r0)):continue
  U=b.scale(gs[h]['V'],Q0);V=b.scale(gs[g]['V'],Q0)
  D=[b.sub(a,z) for a in A[h] for z in B[g]]
  for i,j in it.combinations(range(N*N),2):
   if i//N==j//N or i%N==j%N:continue
   W=b.sub(D[i],D[j]);t=b.norm(D[j])-b.norm(D[i]);tests+=1
   if W==(0,0):continue
   for move,M,sgn in [(h,U,1),(g,V,-1)]:
    sol=solve(2*sgn*dot(M,W),2*sgn*dot(rot(M),W),t)
    if sol is None:continue
    solvable+=1;shift=b.mul(M,sol)
    if shift==(0,0):continue
    if b.norm(shift)>4*Q**4:continue
    bounded+=1
    if len(candidates)<100 or b.norm(shift)<candidates[-1][0]:
     candidates.append((b.norm(shift),move,shift,h,g,i,j));candidates.sort();candidates=candidates[:100]
 print('search',x['n'],tests,solvable,bounded,'candidates',len(candidates),flush=True)
 checked=[];seen=set()
 for _,move,shift,h,g,i,j in candidates:
  key=(move,shift)
  if key in seen:continue
  seen.add(key)
  AA=A.copy();BB=B.copy();AA[move]=[b.add(a,shift) for a in A[move]];BB[move]=[b.add(a,shift) for a in B[move]]
  if max(map(b.norm,AA[move]+BB[move]))>=Q**4 or not valid(x,move,AA[move],BB[move]):continue
  if len(set(it.chain.from_iterable(BB)))!=x['n']:continue
  new=[b.norm(b.sub(a,z)) for a in AA[h] for z in BB[g]];assert new[i]==new[j]
  stats=palette(AA,BB);assert stats[2]<Q**4 and math.gcd(stats[1],Q)==1
  checked.append(dict(move=move,shift=shift,h=h,g=g,edges=[i,j],group_palette=len(set(new)),stats=stats,collision_label=new[i]))
  if len(checked)>=(12 if k==3 and len(R)==1 else 2):break
 return dict(R=R,S=S,k=k,b=bb,Q=Q,n=x['n'],N=N,baseline=base,tests=tests,solvable=solvable,bounded=bounded,checked=checked)
if __name__=='__main__':
 out=[]
 for R,S,k,bb in [([5],[13],3,3),([5],[13],5,3)]:
  d=experiment(R,S,k,bb);out.append(d);Path(__file__).with_name('coupled-results.json').write_text(json.dumps(out,indent=2)+'\n');print({k:d[k] for k in ('n','baseline','tests','solvable','bounded')},'valid',len(d['checked']),flush=True)
