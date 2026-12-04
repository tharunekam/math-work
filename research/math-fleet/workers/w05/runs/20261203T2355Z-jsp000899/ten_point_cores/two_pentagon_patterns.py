"""Generate exact realizable ten-site patterns from two concentric pentagons."""
import sympy as s
import json
from pathlib import Path
from circular_patterns import invariant

base=Path(__file__).parent
r=s.symbols('r',real=True)
h=s.sqrt(5)
old=[(5-h)/2,(5+h)/2]
cs=[s.Integer(1),(h+1)/4,(h-1)/4,(1-h)/4,-(h+1)/4,s.Integer(-1),-(h+1)/4,(1-h)/4,(h-1)/4,(h+1)/4]
combined=json.loads((base/'combined.json').read_text())
known={x['invariant'] for x in combined}
new=[];seen=set();tested=0
for shift in [0,1]:
    cosines=list(dict.fromkeys(cs[(2*j+shift)%10] for j in range(5)))
    eqs=[a-r*r*b for a in old for b in old]
    eqs += [1+r*r-2*r*c-v for c in cosines for v in old+[r*r*a for a in old]]
    candidates=set()
    for eq in eqs:
        for root in s.solve(eq,r):
            if root.is_real is False: continue
            v=complex(root.evalf(35))
            if abs(v.imag)<1e-25 and 1e-20<v.real<1-1e-20:candidates.add(s.simplify(root))
    for root in sorted(candidates,key=lambda x:float(x.evalf())):
        K=s.QQ.algebraic_field(h,root)
        rr=K.from_sympy(root)
        values=[];matrix=[[0]*10 for _ in range(10)]
        for i in range(10):
            for j in range(i):
                if i//5==j//5:
                    q=min((i-j)%5,(j-i)%5)
                    val=K.from_sympy(old[q-1])*(rr*rr if i>=5 else K.one)
                else:
                    c=K.from_sympy(cs[(2*((i%5)-(j%5))+shift)%10])
                    val=K.one+rr*rr-2*rr*c
                if val not in values:values.append(val)
                matrix[i][j]=matrix[j][i]=values.index(val)+1
        tested+=1
        if len(values)>6:continue
        key=invariant(matrix)
        if key in known:continue
        known.add(key)
        row={'family':'two_concentric_pentagons','shift_pi_over_five':shift,'radius':str(root),'minimal_polynomial':str(s.minpoly(root)),'matrix':matrix,'palette':[str(K.to_sympy(v)) for v in values],'invariant':key}
        new.append(row)
(base/'two_pentagons.json').write_text(json.dumps(new,indent=2)+'\n')
(base/'combined_with_pentagons.json').write_text(json.dumps(combined+new,indent=2)+'\n')
print(json.dumps({'tested':tested,'new_patterns':len(new),'total':len(combined)+len(new),'radii':[(x['shift_pi_over_five'],x['radius'],len(x['palette'])) for x in new]},indent=2))
