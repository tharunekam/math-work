"""Exact certificates for ternary full-support reflection-symmetric value strata."""
from itertools import combinations, product
from pathlib import Path
import json
import random
import runpy
import sympy as sp

root=Path(__file__).resolve().parent
tools=runpy.run_path(str(root/'ternary-prolongation.py'))
cubics,quartics=tools['cubics'],tools['quartics']
a,b,c=sp.symbols('a b c')
def reflection_values(x,y,z):
    coefficients={(0,0,0):x,(0,1,1):y,(0,2,2):z}
    return tuple(coefficients.get(t,0) for t in cubics)

S=tools['symbol'](reflection_values(a,b,c))
parity=lambda v:(v.count(1)%2,v.count(2)%2)
certificate={'chart_A_eq_1':{},'chart_A_eq_0_B_eq_1':{},'prolonged':{}}
for signature in product(range(2),repeat=2):
    rows=[i*15+j for i in range(3) for j,t in enumerate(quartics) if parity((i,)+t)==signature]
    cols=[i*10+j for i in range(3) for j,t in enumerate(cubics) if parity((i,)+t)==signature]
    # Off-diagonal blocks vanish identically by reflection symmetry.
    assert all(S[i,j]==0 for i in rows for j in range(S.cols) if j not in cols)
    for chart,subs,variables in [
        ('chart_A_eq_1',{a:1},(c,b)), ('chart_A_eq_0_B_eq_1',{a:0,b:1},(c,))]:
        mat=S.extract(rows,cols).subs(subs).to_DM()
        choices=list(combinations(range(len(rows)),len(cols)))
        random.Random(7).shuffle(choices)
        gb=None
        generators=[]
        chosen=[]
        for r in choices:
            det=mat.extract(list(r),list(range(len(cols)))).det().as_expr()
            if det==0 or (gb is not None and gb.reduce(det)[1]==0):
                continue
            generators.append(det)
            chosen.append(r)
            gb=sp.groebner(generators,*variables,domain=sp.QQ)
            if list(gb)==[1]:
                break
        certificate[chart][str(signature)]={
            'rows':rows,'cols':cols,'selected_local_row_sets':chosen,
            'factored_Groebner_basis':[str(sp.factor(v)) for v in gb]}
for parameters in [(3,1,1),(0,1,1),(0,1,-1)]:
    basis,products,R,rank=tools['prolong'](reflection_values(*parameters))
    assert R==sp.eye(len(products))
    certificate['prolonged'][str(parameters)]={
        'symbol_kernel_dimension':len(basis),'symmetric_Hessian_rank':rank,
        'augmented_rank':rank+len(products),'all_quadratic_products_forced_zero':True}
(root/'ternary-reflection-certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')
