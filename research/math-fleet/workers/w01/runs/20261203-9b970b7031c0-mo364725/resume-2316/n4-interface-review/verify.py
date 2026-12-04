"""Independent integer arithmetic and local simplex verification of the N=24 bound."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import datetime, hashlib, json

root=Path(__file__).parent
source=root.parent/'signed-basis/n4-interface/TWENTY-FOUR-VERTEX-INTERFACES.md'
source_sha=hashlib.sha256(source.read_bytes()).hexdigest()
assert source_sha=='c86e1820c175a9f9448a8534093b71fe265fa3e465693b6326d1348646a3f193'
max_num=0;max_den=1;worst=None
for h in range(1,1772):
    degrees=[3*h//276 + int(e<3*h%276) for e in range(276)]
    collisions=sum(d*(d-1) for d in degrees)
    r=(2*h+6)//7
    # Algebraically cleared denominator of the author's ratio, with N=24.
    numerator=21**h * 35**(h-1) * 294912**256 * 4**r
    denominator=16**h * 36**(h-1) * 9**(r+1) * (294912+collisions)**256
    assert numerator<denominator,h
    if numerator*max_den>max_num*denominator:max_num,max_den,worst=numerator,denominator,h
assert worst==273
assert 1000*max_num<759*max_den

triangles=list(combinations(range(6),3));edges=list(combinations(range(6),2))
ei={e:i for i,e in enumerate(edges)};ti={t:i for i,t in enumerate(triangles)}
H=[[0]*len(triangles) for e in edges]
for t,j in ti.items():
    for i in range(3):H[ei[t[:i]+t[i+1:]]][j]=(-1)**i
P6=[[6*int(i==j)-sum(row[i]*row[j] for row in H) for j in range(20)] for i in range(20)]
assert all(sum(P6[i][k]*P6[k][j] for k in range(20))==6*P6[i][j] for i in range(20) for j in range(20))
assert all(sum(H[e][i]*P6[i][j] for i in range(20))==0 for e in range(15) for j in range(20))
assert sum(P6[i][i] for i in range(20))==6*comb(5,3)

sigmas=[(0,1,2,3,4),(0,1,2,3,5)]
facets=sorted({s[:i]+s[i+1:] for s in sigmas for i in range(5)})
def cycle(s,red):
    z=[0]*20
    for i in range(5):
        f=s[:i]+s[i+1:]
        if f in red:
            for j in range(4):z[ti[f[:j]+f[j+1:]]]+=(-1)**(i+j)
    return z
max_inner=0;shared_cases=0
for bits in product((0,1),repeat=len(facets)):
    red={f for f,b in zip(facets,bits) if b};a,b=[cycle(s,red) for s in sigmas]
    for z in (a,b):
        assert set(z)<=set([-1,0,1]) and sum(x*x for x in z)<=6
        assert all(sum(row[i]*z[i] for i in range(20))==0 for row in H)
    products={x*y for x,y in zip(a,b) if x and y}
    assert len(products)<=1
    inner=sum(x*y for x,y in zip(a,b));max_inner=max(max_inner,abs(inner))
    if products:assert inner!=0;shared_cases+=1
    assert all(abs(a[i]*b[j]-a[j]*b[i])<=1 for i,j in combinations(range(20),2))

receipt={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewed_source_sha256':source_sha,'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'original_problem_solved':False,'ordinary_proof_independent_review':'accepted',
 'scope':'Relative degree-three binary/ternary common basis for pairs on at most24 vertices; prescribed-apex dimension-four application for original complexes on at most25 vertices.',
 'comparison':{'arithmetic':'direct arbitrary-precision integer cross multiplication, independent denominator clearing','checked_block_orders':1771,'worst_order':worst,'strict_max_ratio_bound':'759/1000'},
 'ambient_simplex_projector':{'vertices':6,'rows':20,'idempotent_after_scaling':True,'image_in_cycle_kernel':True,'rank_from_trace':10},
 'two_cofaces':{'global_colorings':2**len(facets),'shared_nonzero_support_cases':shared_cases,'max_absolute_full_inner_product':max_inner,'sign_coherence_and_two_minors_verified':True},
 'lean_checked':False,'official_checker_run':False}
(root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
