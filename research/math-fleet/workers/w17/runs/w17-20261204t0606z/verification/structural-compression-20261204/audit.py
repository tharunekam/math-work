from fractions import Fraction as F
import json, itertools, hashlib
import numpy as np
from scipy.optimize import linprog

N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
nv=len(N); U=(1<<nv)-1
bit=lambda m,i:(m>>i)&1
verts=lambda m:[i for i in range(nv) if bit(m,i)]
mass=lambda m:[F(bit(m,i)) for i in range(nv)]
independent=[m for m in range(1,1<<nv) if all(not(N[i]&m) for i in verts(m))]
maximal=[m for m in independent if all((N[i]&m) for i in range(nv) if not bit(m,i))]
assert len(independent)==442 and len(maximal)==30
assert all(not bit(N[i],i) for i in range(nv))
assert all(bit(N[i],j)==bit(N[j],i) for i in range(nv) for j in range(nv))

def sf(x):
    return str(x) if x.denominator!=1 else str(x.numerator)
def fvec(xs):
    return [F(float(x)).limit_denominator(10**7) for x in xs]
def solve_exact(c, A,b, E,f,names=None):
    r=linprog(np.array(c,dtype=float),A_ub=np.array(A,dtype=float) if A else None,b_ub=np.array(b,dtype=float) if b else None,A_eq=np.array(E,dtype=float) if E else None,b_eq=np.array(f,dtype=float) if f else None,bounds=[(0,None)]*len(c),method='highs')
    if not r.success: return {'solver_status':r.status,'message':r.message}
    x=fvec(r.x); lam=fvec(r.ineqlin.marginals); nu=fvec(r.eqlin.marginals)
    dot=lambda a,b:sum((i*j for i,j in zip(a,b)),F(0))
    reduced=[c[j]-sum((lam[i]*A[i][j] for i in range(len(A))),F(0))-sum((nu[i]*E[i][j] for i in range(len(E))),F(0)) for j in range(len(c))]
    assert all(xx>=0 for xx in x)
    assert all(dot(a,x)<=v for a,v in zip(A,b))
    assert all(dot(a,x)==v for a,v in zip(E,f))
    assert all(z<=0 for z in lam)
    assert all(z>=0 for z in reduced)
    primal=dot(c,x); dual=dot(lam,b)+dot(nu,f)
    assert primal==dual, (primal,dual)
    return {'value':sf(primal),'primal':[sf(z) for z in x],
      'dual_inequality':{names[i] if names else str(i):sf(z) for i,z in enumerate(lam) if z},
      'dual_equality':[sf(z) for z in nu],
      'dual_reduced_cost':[sf(z) for z in reduced],
      'exact_primal_feasible':True,'exact_dual_feasible':True,'exact_equal_objectives':True}

A=[mass(m)+[F(-1)] for m in maximal]
b=[F(0)]*len(A); names=['ind_'+str(m) for m in maximal]
A.extend([mass(255)+[F(0)],[x-y for x,y in zip(mass(38144),mass(27136))]+[F(0)]])
b.extend([F(1,2),F(0)]); names.extend(['core_255_le_half','outer_38144_le_27136'])
E=[[F(1)]*nv+[F(0)]]; f=[F(1)]; c=[F(0)]*nv+[F(1)]
ans=solve_exact(c,A,b,E,f,names)
result={'neighbor_masks':N,'independent_count':len(independent),'maximal_independent_masks':maximal,'core_mask':255,'outer_balance_masks':[38144,27136],
'minimum_maximal_independent_mass':ans}
print(json.dumps(result,indent=2))
