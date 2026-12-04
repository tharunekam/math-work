from fractions import Fraction as F
from pathlib import Path
import json,math
root=Path(__file__).parent
report=json.loads((root/'structural_compression_report.json').read_text())
base=report['case_scalar_relaxation']
n=16;target=37895
mass=[F((target>>i)&1) for i in range(n)]
defs=base['inequality_definitions'];eqs=base['equality_definitions']
def sf(x):return str(x)
def normalize(a,b):
    den=math.lcm(*(x.denominator for x in [*a,b]))
    v=[int(x*den) for x in [*a,b]];g=math.gcd(*[abs(x) for x in v])
    return tuple(x//g for x in v) if g else tuple(v)
out={};used=set()
for cap,rs in report['alpha_regional_coordinate_bounds'].items():
    cap=F(cap)
    for i,r in rs.items():
        i=int(i)
        for op,entry in r.items():
            lam={k:F(v) for k,v in entry['dual_inequality'].items()}
            z=lam.pop('regional_alpha_cap',F(0))
            if not z:continue
            nu=list(map(F,entry['dual_equality']));mu=list(map(F,entry['dual_reduced_cost']))
            c=[F(0)]*n;c[i]=1 if op=='minimum' else -1
            lhs=[c[j]-z*mass[j] for j in range(n)]
            bound=F(entry['value'])-z*cap
            recovered=[sum((value*F(defs[name]['coeff'][j]) for name,value in lam.items()),F(0))+
                       sum((value*F(row['coeff'][j]) for value,row in zip(nu,eqs.values())),F(0))
                       for j in range(n)]
            rhs=sum((value*F(defs[name]['bound']) for name,value in lam.items()),F(0))+sum((value*F(row['bound']) for value,row in zip(nu,eqs.values())),F(0))
            assert all(value<=0 for value in lam.values()) and all(v>=0 for v in mu)
            assert all(a==b+c for a,b,c in zip(lhs,recovered,mu)) and rhs==bound
            key=normalize(lhs,bound)
            used.update(lam)
            out.setdefault(str(key),{'origin':{'vertex':i,'objective':op,'sample_alpha_cap':sf(cap)},
                'comparison':'>=','weak_lhs_coefficients':list(map(sf,lhs)),'rhs':sf(bound),
                'strong_lhs_coefficients':list(map(sf,recovered)),
                'dual_upper_inequalities':{k:sf(v) for k,v in lam.items()},
                'dual_equalities':list(map(sf,nu)),
                'nonnegative_reduced_cost':list(map(sf,mu)),
                'exact_coefficient_identity_checked':True,'exact_constant_identity_checked':True})
N=report['neighbor_masks']
col=lambda m:[(m>>i)&1 for i in range(n)]
six=[sum(col(N[v])[j] for v in range(8,14)) for j in range(n)]
assert six==[2+(j in (14,15)) for j in range(n)]
balanced=[sum(col(N[v])[j] for v in (8,10,12,14))-col(N[15])[j] for j in range(n)]
assert balanced==[1+(j==14) for j in range(n)]
record={'scope':'Exact rational affine consequences in the A37895 maximum-independent-set case; no new Lean theorem and no global target completion.',
'target_case':target,'original_driver_blob':'2ee07c9c2afa8e059200669b3526a16ce1eb621a',
'alpha_definition':'sum_{i in mask37895} w_i = degree(11)',
'proof_method':'The regional cap multiplier is moved into the left side. The remaining exact dual identity proves the affine consequence for every alpha in the original scalar case; no alpha cap premise remains.',
'count':len(out),'certificates':list(out.values()),
'inequality_definitions':{name:defs[name] for name in sorted(used)},
'equality_definitions':eqs,
'finite_graph_identities':[
{'identity':'sum_{v=8}^{13} degree(v) = 2*sum_i w_i + w14 + w15','lhs_coefficient_vector':six,'consequence':'w14+w15 <= 6*alpha-2'},
{'identity':'degree8+degree10+degree12+degree14-degree15 = sum_i w_i+w14','lhs_coefficient_vector':balanced,'consequence':'w14 <= 3*alpha-1 under degree14<=degree15'}],
'high_degree_collapse':{'case':target,'target_is_neighborhood_of':11,'all_neighbors_are_maximal_independent_masks':all(m in report['maximal_independent_masks'] for m in N),'equivalence':'(exists v, degree(v)>13601/40000) iff alpha>13601/40000 in this maximum-neighborhood case.'}}
(root/'alpha_parametric_certificates.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'count':len(out),'original_rows_used':sorted(used),'finite_identities':record['finite_graph_identities']},indent=2))
