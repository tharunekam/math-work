"""Finite arithmetic checks for the offset-pattern extension. No analytic tests."""
from collections import Counter, defaultdict
from math import isqrt, prod
import json

Y=48
PQS=[2161,2521,3571,4969,5779,6709,9901,10711,13451]
WPS=[3,5,7,11,13,17,19]
DEN=prod(p-2 for p in WPS)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def period(q):
    a,b=0,1
    for k in range(1,q*q+1):
        a,b=b,(a+b)%q
        if (a,b)==(0,1):return k
    raise AssertionError('no period')

def weight(d):
    assert d!=0
    n=DEN
    for q in WPS:
        if d%q==0:n=n//(q-2)*(q-1)
    return n

def addcrt(a,m,b,q):
    v=a+m*((b-a)*pow(m,-1,q)%q)
    assert 0<=v<m*q and v%m==a and v%q==b
    return v

f=[];a,b=1,2
for _ in range(Y):f.append(a);a,b=b,a+b
c=[1]
for t in range(1,4):c.append(c[-1]*(4*t+2)//(t+2))
qs=[]
for q in PQS:
    assert prime(q);p=period(q);assert (q-1)%p==0
    qs.append((q,p,(q-1)//p))
assert qs==sorted(qs)
result=Counter();rows=[]
for A in [(0,),(0,1,2),(0,3,7),(0,1,100003,100004),(0,1,2,3,4)]:
  for T in [1,2,4]:
    S=T*len(A);inventory=[(d,t,s+2,F+c[t-1]-d) for d in A for t in range(1,T+1) for s,F in enumerate(f)]
    classes=defaultdict(list)
    for i,x in enumerate(inventory):classes[x[3]].append(i)
    usable=[(q,p,J) for q,p,J in qs if J>2*S]
    assert usable
    residue={q:[x[3]%q for x in inventory] for q,p,J in usable}
    for q,p,J in usable:
      assert len(set(residue[q]))<=S*p
      for k in range(S):
        assert max(Counter(residue[q][k*Y:(k+1)*Y]).values())<=4*((Y-1)//p+1)
        result['period_row_checks']+=1
    # Empty-pattern greedy, with exact unit normalization and complete CRT re-filter.
    live=list(range(len(inventory)));m=1;a=0;phi=1
    for q,p,J in usable:
      counts=Counter(residue[q][i] for i in live);b=max(counts,key=counts.get) if counts else 0
      old=len(live);live=[i for i in live if residue[q][i]!=b]
      assert len(live)*q*2*S*q<=old*(q-1)*(2*S*q-J)
      a=addcrt(a,m,b,q);m*=q;phi*=q-1
      assert live==[i for i,x in enumerate(inventory) if all((a-x[3])%r for r,_,_ in usable if m%r==0)]
      result['empty_contractions']+=1;result['empty_refilter_checks']+=len(inventory)
    result['empty_final_survivors']+=len(live)
    # Exact protected pattern, with all duplicates removed. Truncated integer weights.
    R=2*S*Y+1
    while not prime(R) or any(R==q for q,_,_ in usable):R+=1
    used=set();rmax=0
    for h,klass in classes.items():
      w=[0 if x[3]==h else weight(h-x[3]) for x in inventory]
      assert [i for i,v in enumerate(w) if v==0]==klass
      result['classes']+=1;result['collision_classes']+=len(klass)>1;rmax=max(rmax,len(klass))
      result['cross_offset_classes']+=len({inventory[i][0] for i in klass})>1
      live=[i for i,v in enumerate(w) if v];m=1;a=0
      for q,p,J in usable:
        hh=h%q;mass=defaultdict(int)
        for i in live:mass[residue[q][i]]+=w[i]
        # Cauchy inequality for all competitor rows; full class is excluded.
        for k in range(S):
          inds=range(k*Y,(k+1)*Y);hit=[i for i in inds if w[i] and residue[q][i]==hh]
          assert sum(w[i] for i in hit)**2<=len(hit)*sum(w[i]**2 for i in inds)
          result['row_cs_checks']+=1
        old=sum(mass.values());protected=mass.get(hh,0)
        if old and 4*protected<=old:
          b=max((r for r in mass if r!=hh),key=mass.get)
          kept=old-mass[b]
          assert kept*q*4*S*q<=old*(q-1)*(4*S*q-J)
          result['protected_guard_pass']+=1
        else:
          b=(hh+1)%q;result['protected_guard_skip']+=1
        assert b!=hh
        live=[i for i in live if residue[q][i]!=b];a=addcrt(a,m,b,q);m*=q
        assert all((a-h)%r for r,_,_ in usable if m%r==0)
        assert live==[i for i,x in enumerate(inventory) if w[i] and all((a-x[3])%r for r,_,_ in usable if m%r==0)]
        result['protected_refilter_checks']+=len(inventory)
      d=next(r for r in range(R) if r!=h%R and r not in used);used.add(d)
      b=addcrt(a,m,d,R)
      assert (b-h)%R and all((b-h)%r for r,_,_ in usable)
      assert all((b-inventory[i][3])%R for i in klass)
      result['tail_allocations']+=1;result['protected_class_members']+=len(klass)
    rows.append({'A':A,'T':T,'S':S,'classes':len(classes),'max_class':rmax,'core_primes':len(usable),'tail':R})
print(json.dumps({'Y':Y,'periods':qs,'scenarios':rows,'totals':dict(result)},sort_keys=True,indent=2))
