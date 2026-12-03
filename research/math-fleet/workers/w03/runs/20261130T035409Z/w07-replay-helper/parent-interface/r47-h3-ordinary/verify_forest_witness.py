#!/usr/bin/env python3
"""Bind the exact H3 inputs and replay only the predetermined c1,a6 witness."""
from fractions import Fraction as Q
from hashlib import sha256,sha1
from math import prod
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
INPUTS={
    "../r47-parent/H3_INTERFACE.md":"21ac3ede10848cf8c5f89df43a019d82ea3b00f80f960366df537d1702b77aef",
    "../r47-parent/REGISTERED_PARENT.lean":"33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb",
    "../r47-parent/EXISTING_H2.lean":"20c584a40dd2604bc2684b31171139117c2253d61db64d6bf18570d3d974f647",
    "../r47-parent/SOURCE_BINDING.json":"1425132d0e70e43a9dddbabacccb9eebc6fceb7c15283ffe9464910f10c69eba",
}
for path,digest in INPUTS.items():
    assert sha256((HERE/path).read_bytes()).hexdigest()==digest
parent=(HERE/'../r47-parent/REGISTERED_PARENT.lean').read_bytes()
assert sha1(b'blob '+str(len(parent)).encode()+b'\0'+parent).hexdigest()=="39c3b79102e2499a996e5e54c6b69e6782e95088"


def factors(n):
    assert n>0
    f={}; p=2
    while p*p<=n:
        while n%p==0:
            f[p]=f.get(p,0)+1
            n//=p
        p+=1
    if n>1:
        f[n]=f.get(n,0)+1
    return f


def val(n,p):
    return factors(n).get(p,0)


c,a=1,6
C=prod(1+p**e for p,e in factors(c).items())
u=(2**a+1)*C; D=2**(a+1)*c
budget=max(0,val(D,2)-val(u,2))
x,L=u,u+1
states=[(x,L)]; pivots=[]
for _ in range(budget):
    pivot=max((p for p in factors(x) if D%p),default=0)
    if 2<pivot<L:
        assert x%pivot==0
        x,L=x+x//pivot,pivot
        pivots.append(pivot)
    states.append((x,L))
assert [x for x,_ in states]==[65,70,80,96,128,128,128,128]
assert pivots==[13,7,5,3]
assert states[3][0]<D and states[budget][0]==D
assert u*prod(p+1 for p in pivots)==D*prod(pivots)==174720

external=sorted(set(factors(u)).union(*(set(factors(p+1)) for p in pivots))
                -set(factors(D)))
accounting={}
for r in external:
    rhs=val(u,r)+sum(val(p+1,r) for p in pivots)
    assert rhs==int(r in pivots)==1
    accounting[str(r)]={"initial":val(u,r),
                        "introductions":[p for p in pivots if (p+1)%r==0]}
children={p:[r for r in factors(p+1) if D%r] for p in pivots}
roots=[p for p in pivots if u%p==0]
t=[val(p+1,2) for p in pivots]
d=[prod(q**val(p+1,q) for q in factors(c)) for p in pivots]
assert children=={13:[7],7:[],5:[3],3:[]}
assert roots==[13,5]
assert t==[1,3,1,2] and sum(t)==budget==7
assert d==[1,1,1,1]
for p,ti,di in zip(pivots,t,d):
    assert p+1==2**ti*di*prod(children[p])
    if p in roots and p>4*c:
        assert children[p]
G=prod(Q(p,p+1) for p in pivots)
assert G==Q(65,128)==Q(C,2*c)*(1+Q(1,2**a))
assert sum(p>4 for p in factors(2**a+1))==2
assert sum(p>5 for p in factors(2**a+1))==1

result={
    "status":"PASS_ONE_PREDETERMINED_REPLAY",
    "repository":"tharunekam/open-math-agents",
    "input_bindings":[{"path":p,"sha256":h} for p,h in INPUTS.items()],
    "parent_git_blob":"39c3b79102e2499a996e5e54c6b69e6782e95088",
    "c":c,"a":a,"C":C,"u":u,"D":D,"budget":budget,
    "states":[list(s) for s in states],"pivots":pivots,
    "external_valuation_accounting":accounting,
    "roots":roots,"children":{str(p):v for p,v in children.items()},
    "two_adic_labels":t,"odd_internal_labels":d,
    "normalized_product":str(G),"necessary_B_for_c1_from_this_witness":5,
    "universal_finiteness_and_congruence_results":"Ordinary proofs, not finite-test inferences.",
    "H3_proved":False,"target_claim_or_submission":False,
    "exponent_scan":False,"native_verification":False,"remote_access":False,
}
(HERE/'FOREST_WITNESS_RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({"status":result['status'],"pivots":pivots,
                  "orbit3":states[3][0],"orbit_budget":states[budget][0],"G":str(G)}))
