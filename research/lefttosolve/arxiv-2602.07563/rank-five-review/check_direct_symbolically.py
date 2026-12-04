"""Independent exact expansion from the original 20 equations and the raw Lean literal."""
from pathlib import Path
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from math import prod
import ast,json,hashlib
here=Path(__file__).resolve().parent
project=next(d for d in (here.parent/'lean',here.parent/'wastlund-owner'/'lean')
             if (d/'RankFiveBoxData.lean').is_file())
R,x,y,t=ring('x,y,t',ZZ)
one=R.one
m,n=x+5,y+5;q=m*n;z=q*t
coords=[(0,0)]+[(i,j) for i in range(1,6) for j in range(i+1)]
D=[one];N=[one]
for index,(i,j) in enumerate(coords[1:],1):
    h=n-5+i
    if j==i: d=h; deps=[((i,j-1),z),((i-1,j-1),h)]
    else:
        d=(m-j)*h-(i-j)*z; deps=[((i-1,j),h)]
        if j: deps.extend([((i,j-1),(i-j+1)*(m-j)*z),((i-1,j-1),(m-j)*h)])
    out=R.zero
    for prev,c in deps:
        u=coords.index(prev);assert u<index
        # Multipliers between the predecessor denominator and the present denominator.
        out+=c*N[u]*prod(D[u+1:index],start=one)
    N.append(out);D.append(d)
p=project/'RankFiveBoxData.lean'
a=ast.literal_eval(p.read_text().split('def raw : Tensor :=',1)[1].split('def x0 : Block :=',1)[0].replace('#[','[').strip())
assert len(a)==11 and all(len(b)==11 and all(len(c)==11 for c in b) for b in a)
ten=R.from_dict({(i,j,k):a[i][j][k]*5**k for i in range(11) for j in range(11) for k in range(11) if a[i][j][k]})
lhs=5**10*N[-1]
rhs=prod((n-j for j in range(5)),start=one)*q**5*ten
assert lhs==rhs
def sha(raw):return hashlib.sha256(raw).hexdigest()
def seq(v):return sorted([*idx,int(c)] for idx,c in v.items())
res=dict(kind='independent_symbolic_coefficient_comparison',ring='Z[x,y,t]',original_equations=len(coords)-1,
         substitution='m=x+5, n=y+5, z=mn t, u=5t',raw_tensor_sha256=sha(p.read_bytes()),tensor_shape=[11,11,11],raw_nonzero_terms=len(ten),
         equal_polynomial_nonzero_terms=len(lhs),degrees=[int(lhs.degree(i)) for i in range(3)],
         coefficient_list_sha256=sha(json.dumps(seq(lhs),separators=(',',':')).encode()),difference_nonzero_terms=len(lhs-rhs),
         source_hashes={k:sha((project/k).read_bytes()) for k in ('RankFiveDirect.lean','RankFiveDirectProof.lean','RankFiveDirectBinding.lean')},
         method='Expand the row-major cleared recurrence by predecessor edges, separately parse the untouched raw tensor literal from Lean, and compare all integer coefficients; no interpolated point values.')
(here/'RANK_FIVE_SYMBOLIC_REVIEW.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=2))
