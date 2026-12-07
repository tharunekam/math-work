"""Classify the near-extremal mark-degree multisets by exact four-point block compositions."""
import json
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

histograms=[[0,0,32,0],[10,0,22,5],[9,3,19,6],[12,0,20,6],[10,1,20,6],[8,6,16,7]]

def near_histograms():
    accepted=[]
    def visit(top,next_weight,remaining,n,score,h):
        if not remaining:
            if n>=9*top+1 and score>=288:
                accepted.append(list(reversed(h+[0]*next_weight)))
            return
        if not next_weight or score+next_weight*remaining<288 or n+remaining<9*top+1:return
        for count in range(remaining//next_weight+1):
            total=96-remaining+count*next_weight
            length=n+count
            if count and any(comb(length,2)<a*3*total-72*comb(a+1,2) for a in (1,2,3)):
                break
            if count or top!=next_weight:
                visit(top,next_weight-1,remaining-count*next_weight,length,score+count*next_weight**2,h+[count])
    for m in range(1,10):visit(m,m,96,0,0,[])
    return {tuple(r+[0]*(4-len(r))) for r in accepted}


def bounds(h):
    levels=[i for i,n in enumerate(h) if n]
    blocks=[]
    for tup in combinations_with_replacement(levels,4):
        pop=tuple(tup.count(i) for i in range(4))
        if all(c<=n for c,n in zip(pop,h)):blocks.append(pop)
    eq=[[1]*len(blocks)]
    erhs=[72]
    for i in levels:
        eq.append([v[i] for v in blocks]);erhs.append(3*(i+1)*h[i])
    le=[];lrhs=[];pairs=[]
    for i,j in combinations_with_replacement(levels,2):
        pairs.append((i+1,j+1))
        le.append([comb(v[i],2) if i==j else v[i]*v[j] for v in blocks])
        lrhs.append(comb(h[i],2) if i==j else h[i]*h[j])
    return blocks,eq,erhs,le,lrhs,pairs

def find_certs():
    from scipy.optimize import linprog
    import numpy as np
    cases=[]
    for h in histograms:
        blocks,eq,er,le,lr,pairs=bounds(h)
        M=np.array(eq+le);rhs=np.array(er+lr)
        # Farkas search. Equality rows have either orientation, pair caps nonnegative.
        res=linprog(rhs,A_ub=-M.T,b_ub=np.zeros(len(blocks)),bounds=[(-1,1)]*len(er)+[(0,1)]*len(lr),method='highs')
        assert res.success
        row={'histogram':h,'square_sum':sum((i+1)**2*n for i,n in enumerate(h))}
        if res.fun < -1e-8:
            vec=[Fraction(float(x)).limit_denominator(100000) for x in res.x]
            row['equality_multipliers']=[str(x) for x in vec[:len(er)]]
            row['pair_multipliers']=[str(x) for x in vec[len(er):]]
        else:
            primal=linprog(np.zeros(len(blocks)),A_ub=le,b_ub=lr,A_eq=eq,b_eq=er,method='highs')
            assert primal.success
            row['class_feasibility']=[[''.join(map(str,block)),str(Fraction(float(c)).limit_denominator(100000))] for block,c in zip(blocks,primal.x) if c>1e-8]
        cases.append(row)
    return cases

def audit(rows):
    if {tuple(r["histogram"]) for r in rows}!=near_histograms():
        raise ValueError("Incomplete classification of the endpoint histograms")
    for row in rows:
        h=row['histogram'];blocks,eq,er,le,lr,pairs=bounds(h)
        if 'equality_multipliers' in row:
            vec=list(map(Fraction,row['equality_multipliers']+row['pair_multipliers']))
            assert len(vec)==len(er)+len(lr) and min(vec[len(er):])>=0
            lhs=[sum(v*w for v,w in zip(vec,col)) for col in zip(*[ *eq,*le])]
            rhs=sum(v*w for v,w in zip(vec,er+lr))
            assert min(lhs)>=0 and rhs<0
            print(h,row['square_sum'],'excluded; exact Farkas RHS',rhs)
        else:
            coeff={tuple(map(int,s)):Fraction(x) for s,x in row['class_feasibility']}
            assert all(k in blocks and v>0 for k,v in coeff.items())
            vals=[coeff.get(b,0) for b in blocks]
            assert all(sum(v*w for v,w in zip(c,vals))==b for c,b in zip(eq,er))
            assert all(sum(v*w for v,w in zip(c,vals))<=b for c,b in zip(le,lr))
            print(h,row['square_sum'],'passes fractional block compositions')
if __name__=='__main__':
    import sys
    path=Path(__file__).with_name('marked-weight-class-duals.json')
    if '--solve' in sys.argv:path.write_text(json.dumps(find_certs(),indent=2)+'\n')
    audit(json.loads(path.read_bytes()))
