"""Research only. Actual first-order p-adic angular-moment distance fingerprints.
All mixed distances counted, not merely residue palettes.
"""
import two_group as t
import itertools as it,math,json,sys
from collections import Counter
from pathlib import Path
b=t.b

def ordp(a,p):
 assert a
 n=0
 while a%p==0:a//=p;n+=1
 return n

def run(R,S,k,bb):
 x,A,B,es=t.setup(R,S,k,bb);ps=R+S;Q0=math.prod(ps);Q=x['Q'];groups=x['groups'];N=x['N'];d=k//2
 w=x['witness'][0];assert w['gamma']==x['witness'][1]['gamma'] and w['exponents']==x['witness'][1]['exponents']
 gamma=w['gamma'];mid=w['L']//2;MI=[sum(w['exponents'][i]-mid for i in I) for I in w['ix']];MJ=[sum(w['exponents'][i]-mid for i in J) for J in w['iy']]
 vs=[ordp(gamma[1],p) for p in ps];mod=[p**s for p,s in zip(ps,vs)];assert all(gamma[0]%p==1 for p in ps)
 # Check the expansion for each actual angular step.
 for p,e in zip(ps,mod):
  for j,z in enumerate(w['z']):
   assert (z[0]+pow(gamma[0],w['L'],e*p))%(e*p)==0
   assert (z[1]+2*(w['exponents'][j]-mid)*gamma[1])%(e*p)==0
 allP=[set(),set()];residue_tests=0;pair_counts=Counter();bound_min=Counter();full_edges=0;raw_fingerprint_pairs=0;potential=actual=0;decoded=0;decoded_collision_free=0;support={}
 fullps=ps+[z[0] for z in x['buffer_certificates']]
 for h,g in it.product(range(len(groups)),repeat=2):
  H,G=groups[h],groups[g];typ=int(H['type']!=G['type']);q=x['witness'][G['type']]['q'];D=[b.sub(a,c) for a in A[h] for c in B[g]];labels=[b.norm(a) for a in D];allP[typ].update(labels);full_edges+=len(labels)
  mask=tuple(i for i,p in enumerate(fullps) if q%p==0 or H['h'][i]==G['h'][i]);support.setdefault(mask,set()).update(labels)
  if not typ:continue
  qh=x['witness'][H['type']]['q'];Aopp=[p for i,p in enumerate(ps) if qh%p==0 and H['h'][i]!=G['h'][i]];Bopp=[p for i,p in enumerate(ps) if q%p==0 and H['h'][i]!=G['h'][i]];mode=(bool(Aopp),bool(Bopp));pair_counts[mode]+=1
  C=[]
  for l,(p,e) in enumerate(zip(ps,mod)):
   delta=gamma[1]//e
   U,V=H['V'],G['V'];cI=-4*delta*t.det(U,D[0]);cJ=4*delta*t.det(V,D[0]); # dot(D,iU)=det(U,D)
   if H['h'][l]==G['h'][l]:assert cI%p==cJ%p==0
   else:
    r=b.root_small(p)*(-1 if H['h'][l] else 1);u=b.ev(U,-r,p);v=b.ev(V,r,p);assert u*v%p and b.ev(U,r,p)==b.ev(V,-r,p)==0
    alpha=b.ev(t.sub(es[h],(d,0)),-r,p);beta=b.ev(t.sub(es[g],(d+1,0)),r,p)
    # Formula uses the split-coordinate choice (r,-r).
    f=2*delta*r*u*v
    assert (cI+f*beta)%p==(cJ-f*alpha)%p==0
    if q%p==0:assert beta%p==0 and alpha%p!=0
    else:assert alpha%p==1 and beta%p!=0
   C.append((cI,cJ))
  F=[]
  for a,(i,j) in enumerate(it.product(range(N),repeat=2)):
   fp=[]
   for p,e,(u,v) in zip(ps,mod,C):
    diff=labels[a]-labels[0];assert diff%e==0
    val=(u*(MI[i]-MI[0])+v*(MJ[j]-MJ[0]))%p
    assert diff//e%p==val;fp.append(val);residue_tests+=1
   F.append(tuple(fp))
  nc=Counter(F);nd=Counter(labels);assert len(nc)<=len(nd)
  potential+=sum(s*(s-1)//2 for s in nc.values());actual+=sum(s*(s-1)//2 for s in nd.values());raw_fingerprint_pairs+=len(nc)
  bound_min[mode]=min(bound_min.get(mode,N*N),len(nc))
  # When both opposing prime products exceed each respective moment range,
  # first B moment and then A moment are uniquely decoded by norm fingerprints.
  if math.prod(Aopp)>max(MI)-min(MI) and math.prod(Bopp)>max(MJ)-min(MJ):
   decoded+=1;assert len(nc)==len(set(MI))*len(set(MJ))
   if len(set(MI))==len(set(MJ))==N:
    assert len(nd)==N*N;decoded_collision_free+=1
 assert not allP[0]&allP[1]
 checks=sum(len(D)*len(fullps) for D in support.values());assert all(tuple(i for i,p in enumerate(fullps) if v%p==0)==m for m,D in support.items() for v in D)
 labs=allP[0]|allP[1];gcd=math.gcd(*labs);rad=max(map(b.norm,sum(A+B,[])));assert math.gcd(gcd,Q)==1 and rad<Q**4 and full_edges==x['n']**2
 assert len(set(sum(A,[])))==len(set(sum(B,[])))==x['n'] and not set(sum(A,[]))&set(sum(B,[]))
 out=dict(R=R,S=S,k=k,b=bb,n=x['n'],N=N,MI=MI,MJ=MJ,p_valuations=vs,complete_palette=len(labs),same=len(allP[0]),cross=len(allP[1]),gcd=gcd,raw_radius2_bits=rad.bit_length(),Q4_bits=(Q**4).bit_length(),mixed_edges=full_edges,residue_tests=residue_tests,support_checks=checks,cross_group_pairs=sum(pair_counts.values()),moment_decoded_pairs=decoded,fully_injective_decoded_pairs=decoded_collision_free,potential_collision_pairs=potential,actual_collision_pairs=actual,group_modes=[dict(Aopp=a,Bopp=c,count=pair_counts[a,c],minimum_moment_palette=bound_min[a,c]) for a,c in sorted(pair_counts)])
 print(out,flush=True);return out
if __name__=='__main__':
 out=[]
 for spec in [([5],[13],3,3),([5,17],[1009,1013],3,2),([5,17],[1009,1013],5,2)]:
  out.append(run(*spec));Path(__file__).with_name('moment-results.json').write_text(json.dumps(out,indent=2)+'\n')
