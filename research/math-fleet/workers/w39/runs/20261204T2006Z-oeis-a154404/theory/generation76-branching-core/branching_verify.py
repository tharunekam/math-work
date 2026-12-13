"""Finite exact tests of branching CRT contraction, not of analytic estimates."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod, gcd
import json

Y=192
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
    assert d
    return DEN//prod(q-2 for q in WPS if d%q==0)*prod(q-1 for q in WPS if d%q==0)
def crt(a,m,b,q):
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
result=Counter();scenarios=[]
for offsets in [(0,),(0,1,2),(0,3,7),(0,1,100003,100004)]:
  for T in [1,2,4]:
    S=T*len(offsets)
    zs=[F+c[t]-u for u in offsets for t in range(T) for F in f]
    classes=defaultdict(list)
    for i,z in enumerate(zs):classes[z].append(i)
    usable=[(q,p,J) for q,p,J in qs if J>4*S]
    assert usable
    residues={q:[z%q for z in zs] for q,p,J in usable}
    # Empty case and a deterministic spread of protected classes, including collisions.
    keys=list(classes);sample=sorted(set(keys[i*(len(keys)-1)//7] for i in range(8))|set(h for h in keys[:32] if len(classes[h])>1))
    for h in [None]+sample:
      w=[DEN if h is None else (0 if z==h else weight(h-z)) for z in zs]
      init=[i for i,v in enumerate(w) if v];initial=sum(w)
      if h is not None:
        assert [i for i,v in enumerate(w) if v==0]==classes[h]
        result['protected_classes']+=1;result['collision_classes']+=len(classes[h])>1
      else:result['empty_cases']+=1
      # A deliberately reachable finite threshold; not the asymptotic eta.
      eta=Fraction(19*initial,20*Y*DEN)
      invariant=eta*Fraction(usable[0][0],usable[0][0]-1)
      states=[(0,1,1,init,False)]
      for q,p,J in usable:
        rs=residues[q];L=4*((Y-1)//p+1)
        assert len(set(rs))<=S*p
        for k in range(S):
          assert max(Counter(rs[k*Y:(k+1)*Y]).values())<=L
          result['period_row_checks']+=1
        moment={k:sum(v**k for v in w) for k in (4,8)}
        hh=None if h is None else h%q
        nxt=[]
        for a,m,phi,live,crossed in states:
          mass=Counter()
          hits=Counter()
          for i in live:mass[rs[i]]+=w[i];hits[rs[i]]+=1
          old=sum(mass.values());A=Fraction(m*old,phi*Y*DEN)
          assert not crossed or A<=invariant
          assert len(mass)<=S*p
          for b,v in mass.items():
            assert hits[b]<=S*L
            for k in (4,8):
              assert v**k<=(S*L)**(k-1)*moment[k]
              result['moment_bucket_checks']+=1
          if A>=eta:
            assert old
            if hh is not None and 8*mass[hh]>old:
              result['finite_guard_skips']+=1;continue
            heavy=sorted(b for b,v in mass.items() if b!=hh and 2*S*(q-1)*v>=J*old)
            assert heavy
            assert 8*sum(mass[b] for b in heavy)>=3*old
            assert 8*len(heavy)*max(mass.values())>=3*old
            for k in (4,8):
              assert (8*len(heavy))**k*(S*L)**(k-1)*moment[k]>=(3*old)**k
              result['branch_count_power_checks']+=1
            for b in heavy:
              # Exact q/(q-1) normalization and contraction, every heavy digit.
              assert (old-mass[b])*q*4*S*q<=old*(q-1)*(4*S*q-J)
              result['heavy_digit_contractions']+=1
            result['active_nodes']+=1
            digits=[heavy[0],heavy[len(heavy)//2],heavy[-1]]
          else:
            result['inactive_nodes']+=1
            digits=[b for b in (0,q//2,q-1) if b!=hh]
            assert q-(hh is not None)>=isqrt(q)
          for b in sorted(set(digits)):
            assert b!=hh
            newa=crt(a,m,b,q);newm=m*q;newphi=phi*(q-1)
            newlive=[i for i in live if rs[i]!=b]
            assert newlive==[i for i in init if gcd(newa-zs[i],newm)==1]
            if h is not None:assert gcd(newa-h,newm)==1
            newA=Fraction(newm*sum(w[i] for i in newlive),newphi*Y*DEN)
            newcrossed=crossed or A<eta or newA<eta
            assert not newcrossed or newA<=invariant
            nxt.append((newa,newm,newphi,newlive,newcrossed))
            result['crt_edges']+=1;result['refilter_checks']+=len(init)
            result['invariant_edges']+=newcrossed
        assert len({a for a,m,phi,live,crossed in nxt})==len(nxt)
        result['distinct_child_checks']+=len(nxt)
        # Bound regression runtime; proof uses the entire branching tree.
        states=sorted(nxt,key=lambda s:s[0])[:12]
      result['sample_final_nodes']+=len(states)
    scenarios.append({'offsets':offsets,'T':T,'S':S,'classes':len(classes),'protected_sample':len(sample),'primes':len(usable)})
print(json.dumps({'Y':Y,'periods':qs,'scenarios':scenarios,'totals':dict(result)},sort_keys=True,indent=2))
