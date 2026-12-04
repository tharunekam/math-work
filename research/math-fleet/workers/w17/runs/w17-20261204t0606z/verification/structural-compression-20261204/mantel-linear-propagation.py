from fractions import Fraction as F
from pathlib import Path
import json,ast
import numpy as np
from scipy.optimize import linprog
root=Path(__file__).parent
r=json.loads((root/'structural_compression_report.json').read_text())
definitions=ast.parse((root/'structural_compression_audit.py').read_text())
chosen=[node for node in definitions.body if isinstance(node,ast.FunctionDef) and node.name in {'solve_exact','fvec','sf'}]
exec(compile(ast.Module(body=chosen,type_ignores=[]),'<exact-LP-primitives>','exec'))
defs=r['case_scalar_relaxation']['inequality_definitions'];eq=r['case_scalar_relaxation']['equality_definitions']
N=r['neighbor_masks'];U=65535
mass=lambda m:[F((m>>i)&1) for i in range(16)]
verts=lambda m:[i for i in range(16) if (m>>i)&1]
def nbr(s):
    out=0
    for i in verts(s):out|=N[i]
    return out
inds=[s for s in range(1,65536) if not(s&nbr(s)) and (U^(s|nbr(s)))]
assert len(inds)==412
beta=F(5429,25000)
names=list(defs);A=[list(map(F,row['coeff'])) for row in defs.values()];b=[F(row['bound']) for row in defs.values()]
E=[list(map(F,row['coeff'])) for row in eq.values()];f=[F(row['bound']) for row in eq.values()]
report={'input_driver_blob':'2ee07c9c2afa8e059200669b3526a16ce1eb621a','maximum_case':37895,'mantel_threshold':str(beta),'regions':{}}
for cap in [None,F(7,20)]:
    AA=A+([mass(37895)] if cap else []);bb=b+([cap] if cap else []);nn=names+(['alpha_cap'] if cap else [])
    aa=np.array(AA,dtype=float);ba=np.array(bb,dtype=float);ee=np.array(E,dtype=float);fa=np.array(f,dtype=float)
    def maximum(mask):
        c=-np.array(mass(mask),dtype=float)
        z=linprog(c,A_ub=aa,b_ub=ba,A_eq=ee,b_eq=fa,bounds=[(0,None)]*16,method='highs')
        assert z.success
        return -z.fun
    proposed=[];new=[];confirmed_tautologies=[];failures=[]
    for s in inds:
        mx=maximum(s)
        if mx<float(beta)-1e-8:
            continue
        ne=nbr(s);mne=maximum(ne)
        if mne<=.5+1e-8:
            proposed.append(s)
            try:
                cert=solve_exact([-x for x in mass(ne)],AA,bb,E,f,nn)
                bound=-F(cert['value'])
                assert bound<=F(1,2)
                new.append({'independent_mask':s,'neighbor_union':ne,'anticomplete_remainder':U^(s|ne),
                    'closed_unit_sup_mass_S_proposal':mx,'exact_neighbor_mass_upper_bound':str(bound),
                    'exact_dual_certificate':cert,
                    'consequence':'mass(S)<5429/25000',
                    'justification':'Mantel exclusion is mass(S)<5429/25000 OR mass(N(S))>1/2; the latter is impossible by this exact LP upper bound.'})
            except Exception as e:failures.append({'mask':s,'exception':str(e)})
    report['regions'][str(cap) if cap else 'all_alpha']={'proposed_count':len(proposed),'proved_linearizations':new,'unverified_failures':failures}
(root/'mantel_linear_propagation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:{'count':len(v['proved_linearizations']),'masks':[z['independent_mask'] for z in v['proved_linearizations']],'failures':v['unverified_failures']} for k,v in report['regions'].items()},indent=2))
