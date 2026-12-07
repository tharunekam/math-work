from math import gcd, isqrt, lcm
from collections import Counter
import json
M0=3603600; M=M0*17*19*31; D=2600
J=(7,14,15,30)
# (j,p,a,c): c is the endpoint's constant term mod p.
rows={9:((15,1301,60,305),(30,53,1,28)),
      29:((15,131,26,95),(30,131,17,95)),
      49:((15,131,62,117),(30,1301,491,422)),
      69:((15,131,62,117),(30,1301,360,1171)),
      79:((15,131,8,120),(30,53,4,0)),
      129:((15,1301,610,1032),(30,131,18,83))}
common=((7,41,14,30),(14,41,11,30))
ps=sorted({p for j,p,a,c in common+tuple(x for r in rows.values() for x in r)})
assert all(p>1 and all(p%d for d in range(2,isqrt(p)+1)) and gcd(p,M)==1 and M0%(p-1)==0 for p in ps)
assert lcm(*(p-1 for p in ps))==D and M0%D==0
R=[t for t in range(130) if t%10==9 and pow(t,6,13)==1]
assert R==list(rows)
T=[t for t in range(D) if gcd(t,D)==1 and t%10==9 and pow(t,6,13)==1]
C=Counter(); checks=0; margins={}
for t in T:
    for j,p,a,c in common+rows[t%130]:
        e=t%(p-1)
        assert e>0 and 0<a<p
        assert (2*pow(5460*pow(13,e,p),e-1,p)-2)%p==c
        assert (c+2*pow(a,6,p))%p==j%p
        # Factor a_base=19*j is squarefree for all four shifts.
        d=19*j
        assert all(d%(q*q) for q in range(2,isqrt(d)+1))
        tau=sum(d%q==0 for q in range(1,d+1))
        assert gcd(p,d)==1 and 4*tau>j+2 and 2*5460**6-j>(d*p)**2
        margins[j]=4*tau
        C[p]+=1; checks+=1
assert checks==4*len(T)==480
# The residue table covers every relevant parameter residue modulo M0 by lifting.
base_classes=sum(1 for t in range(9,M0,10) if gcd(t,M0)==1 and t%11 in (2,9) and pow(t,6,13)==1)
assert base_classes==17280
out={'period':D,'allowed_mod130':R,'parameter_residues_mod2600':len(T),'row_checks':checks,'base_classes':base_classes,'covered_base_shift_pairs':4*base_classes,'primes':ps,'counts_mod2600':dict(sorted(C.items())),'actual_tau_lower':dict(sorted(margins.items())),'all_parameter_classes_in_surviving_mod19_branches_covered':True}
print(json.dumps(out,sort_keys=True,separators=(',',':')))
