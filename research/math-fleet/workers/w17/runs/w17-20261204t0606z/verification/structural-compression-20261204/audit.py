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

# Exhaustive automorphism search, with degree refinement used only to prune.
colors=[m.bit_count() for m in N]
while True:
    sig=[(colors[v],tuple(sorted(colors[u] for u in verts(N[v])))) for v in range(nv)]
    palette={s:i for i,s in enumerate(sorted(set(sig)))}
    new=[palette[s] for s in sig]
    if all((colors[i]==colors[j])==(new[i]==new[j]) for i in range(nv) for j in range(nv)):
        colors=new; break
    colors=new
auts=[]
def search_auto(mapping,used):
    if len(mapping)==nv:
        p=tuple(mapping[i] for i in range(nv))
        assert len(set(p))==nv and all(bit(N[i],j)==bit(N[p[i]],p[j]) for i in range(nv) for j in range(nv))
        auts.append(p); return
    possible=[]
    for i in range(nv):
        if i in mapping: continue
        cs=[j for j in range(nv) if j not in used and colors[i]==colors[j]
            and all(bit(N[i],u)==bit(N[j],v) for u,v in mapping.items())]
        if not cs:return
        possible.append((len(cs),i,cs))
    _,i,cs=min(possible)
    for j in cs: search_auto(dict(mapping,**{})|{i:j},used|{j})
search_auto({},set())
def image_mask(p,m):
    return sum(1<<p[i] for i in verts(m))
def orbits(items,perms,action):
    left=set(items); out=[]
    while left:
        a=min(left); orbit={action(p,a) for p in perms}
        assert orbit<=set(items)
        out.append(sorted(orbit)); left-=orbit
    return out
stabilizer=[p for p in auts if image_mask(p,255)==255 and image_mask(p,38144)==38144 and image_mask(p,27136)==27136]
import sympy as sp
M=sp.Matrix([[bit(N[i],j) for j in range(nv)]+[-1] for i in range(nv)]+[[1]*nv+[0]])
q=[F(x) for x in ans['primal'][:nv]]
qints=[int(x*62) for x in q]
assert all(sum(qints[i]*bit(N[i],j) for i in range(nv))==21 for j in range(nv))
result['optimum_uniqueness']={'neighborhood_and_sum_matrix_rank':M.rank(),'dimension':17,'determinant':str(M.det()),'unique':M.rank()==17,
'positive_neighborhood_dual_numerators':qints,'dual_denominator':62,'uniform_cover_weight':21}
result['automorphisms']={'count':len(auts),'permutations':[list(p) for p in auts],
'vertex_orbits':orbits(range(nv),auts,lambda p,i:p[i]),
'maximal_independent_orbits':orbits(maximal,auts,image_mask),
'normalization_stabilizer_count':len(stabilizer),
'normalization_stabilizer_permutations':[list(p) for p in stabilizer],
'normalization_stabilizer_maximal_independent_orbits':orbits(maximal,stabilizer,image_mask)}

# Unconditional scalar part of the current A37895 query, with every strict
# inequality weakened to a closed one. No disjunct is silently selected.
import ast,base64,gzip,re,math
from pathlib import Path
driver_text=Path(__file__).with_name('structural_scalar_driver_input.py').read_text()
driver_ast=ast.parse(driver_text)
data_literal=next(ast.literal_eval(n.value) for n in driver_ast.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='CASE_DATA' for t in n.targets))
case=json.loads(gzip.decompress(base64.b64decode(data_literal)))
def parse_expr(s):
    toks=re.findall(r'\(|\)|[^\s()]+',s); pos=0
    def go():
        nonlocal pos
        t=toks[pos]; pos+=1
        if t!='(':return t
        xs=[]
        while toks[pos]!=')':xs.append(go())
        pos+=1;return xs
    ans=go();assert pos==len(toks);return ans
def linear(x):
    if isinstance(x,str):
        if re.fullmatch(r'w(?:[0-9]|1[0-5])',x):return mass(1<<int(x[1:])),F(0)
        return [F(0)]*nv,F(x)
    op=x[0]
    terms=[linear(t) for t in x[1:]]
    if op in ('+','-'):
        out=[F(0)]*nv;k=F(0)
        for j,(a,b) in enumerate(terms):
            sign=-1 if op=='-' and (j>0 or len(terms)==1) else 1
            out=[u+sign*v for u,v in zip(out,a)];k+=sign*b
        return out,k
    if op=='*':
        out=[F(0)]*nv;k=F(1)
        for a,b in terms:
            assert not(any(out) and any(a))
            out=[k*v+b*u for u,v in zip(out,a)];k*=b
        return out,k
    if op=='/':
        (a,b),(d,e)=terms;assert not any(d) and e
        return [v/e for v in a],b/e
    raise ValueError(x)
def as_row(e):
    op,l,r=e
    a,b=linear(l);d,f=linear(r)
    coeff=[x-y for x,y in zip(a,d)];rhs=f-b
    if op in ('>','>='):coeff=[-x for x in coeff];rhs=-rhs
    assert op in ('<','<=','>','>=','=')
    return coeff,rhs,op=='=',op in ('<','>')
def unit_atoms(e):
    if e[0]=='and':return sum((unit_atoms(t) for t in e[1:]),[])
    if e[0]=='or':return []
    return [e]
assert case['case_maximum_independent_set']==37895
UA=[];Ub=[];UE=[];Uf=[];unames=[];enames=[];strict_names=[]
exprs=[]
for rec in case['live_assertions']:
    name=rec['name'];e=parse_expr(rec['assertion']);assert e[0]=='assert';e=e[1]
    exprs.append((name,e))
    for j,atom in enumerate(unit_atoms(e)):
        a,b,eq,strict=as_row(atom);namej=name+':'+str(j)
        if eq:UE.append(a);Uf.append(b);enames.append(namej)
        else:UA.append(a);Ub.append(b);unames.append(namej)
        if strict:strict_names.append(namej)
# Since A=N[11] dominates every N[i], the high-degree disjunction is exactly
# equivalent within this case to mass(A)>13601/40000.
assert N[11]==37895
UA.append([-x for x in mass(37895)]);Ub.append(-F(13601,40000));unames.append('derived_maximum_neighborhood_high_degree');strict_names.append(unames[-1])
bounds={}
for i in range(nv):
    mi=solve_exact(mass(1<<i),UA,Ub,UE,Uf,unames)
    ma=solve_exact([-x for x in mass(1<<i)],UA,Ub,UE,Uf,unames)
    bounds[str(i)]={'minimum':mi,'maximum_negative_objective':ma}
alpha_min=solve_exact(mass(37895),UA,Ub,UE,Uf,unames)
alpha_max=solve_exact([-x for x in mass(37895)],UA,Ub,UE,Uf,unames)
result['case_scalar_relaxation']={'input_blob':'2ee07c9c2afa8e059200669b3526a16ce1eb621a',
'case_maximum_independent_set':37895,'input_assertions':len(exprs),'inequality_rows':len(UA),'equality_rows':len(UE),
'strict_rows_weakened_to_closed':strict_names,'omitted_disjunctive_assertions':[name for name,e in exprs if e[0]=='or'],
'added_high_degree_row_is_equivalent_in_case':True,
'inequality_definitions':{name:{'coeff':[sf(x) for x in a],'bound':sf(b)} for name,a,b in zip(unames,UA,Ub)},
'equality_definitions':{name:{'coeff':[sf(x) for x in a],'bound':sf(b)} for name,a,b in zip(enames,UE,Uf)},
'coordinate_bounds':bounds,'alpha_minimum':alpha_min,'alpha_maximum_negative_objective':alpha_max}
Path(__file__).with_name('structural_compression_report.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'alpha':result['minimum_maximal_independent_mass']['value'],
'case_rows':[len(UA),len(UE)],'coordinate_ranges':{i:[r['minimum'].get('value'),str(-F(r['maximum_negative_objective']['value'])) if 'value'in r['maximum_negative_objective'] else r['maximum_negative_objective']] for i,r in bounds.items()},
'case_alpha_range':[alpha_min.get('value'),str(-F(alpha_max['value'])) if 'value'in alpha_max else alpha_max]},indent=2))

# Normalize linear formulas and audit invariance under every graph automorphism.
def canonical_atom(e,p=None):
    a,b,eq,strict=as_row(e)
    if p is not None:
        aa=[F(0)]*nv
        for i,x in enumerate(a):aa[p[i]]=x
        a=aa
    den=math.lcm(*(x.denominator for x in [*a,b]))
    ints=[int(x*den) for x in [*a,b]]
    div=math.gcd(*[abs(x) for x in ints])
    if div:ints=[x//div for x in ints]
    if eq and next((x for x in ints if x),1)<0:ints=[-x for x in ints]
    return ('=' if eq else '<' if strict else '<=',tuple(ints))
def canonical_expr(e,p=None):
    if e[0] in ('and','or'):
        return (e[0],tuple(sorted(canonical_expr(t,p) for t in e[1:])))
    return canonical_atom(e,p)
families={}
for name,e in exprs:
    if name.startswith('cell_'):family='selected_cells'
    else:
        i=int(name.split('_')[1])
        family=next(f for limit,f in [(16,'coordinate_ranges'),(17,'sum'),(18,'core'),(19,'balance'),(23,'pair_positivity'),(53,'maximal_independent'),(54,'high_degree'),(212,'cycles'),(315,'c5_collars'),(727,'mantel'),(756,'case_maximum')] if i<limit)
    families.setdefault(family,[]).append((name,e))
inv=[]
for p in auts:
    d={'permutation':list(p),'families':{}}
    for family,rs in families.items():
        cs={canonical_expr(e) for name,e in rs}
        missing=[name for name,e in rs if canonical_expr(e,p) not in cs]
        d['families'][family]={'count':len(rs),'unmatched_count':len(missing),'unmatched_names':missing}
    inv.append(d)
result['guard_automorphism_audit']=inv

# Regional coordinate ranges for alpha at most 7/20 and 9/25.
regions={}
for cap in [F(7,20),F(9,25)]:
    Areg=UA+[mass(37895)];breg=Ub+[cap];nreg=unames+['regional_alpha_cap']
    rs={}
    for i in range(nv):
        mi=solve_exact(mass(1<<i),Areg,breg,UE,Uf,nreg)
        ma=solve_exact([-x for x in mass(1<<i)],Areg,breg,UE,Uf,nreg)
        rs[str(i)]={'minimum':mi,'maximum_negative_objective':ma}
    regions[sf(cap)]=rs
result['alpha_regional_coordinate_bounds']=regions
Path(__file__).with_name('structural_compression_report.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'symmetry_unmatched':[{f:d['unmatched_count'] for f,d in r['families'].items()} for r in inv],
'regional_coordinate_ranges':{cap:{i:[r['minimum'].get('value'),str(-F(r['maximum_negative_objective']['value'])) if 'value'in r['maximum_negative_objective'] else r['maximum_negative_objective']] for i,r in rs.items()} for cap,rs in regions.items()}},indent=2))

