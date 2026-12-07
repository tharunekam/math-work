"""Exact rational rectangle certificate for two active local diagonals."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json

BUDGET = F(197,10000)

def cap(r):
    return r/(3*(1+2*r)), 1/(3*(1+2*r))

def certificate():
    todo=[(F(1,2),F(1),F(0),F(1))]
    output=[]
    counts=Counter()
    while todo:
        r0,r1,m0,m1=todo.pop()
        ub=1-4*r0*(1-m1)
        t0,xmax=cap(r0)
        t1,_=cap(r1)
        if m0>r1 or ub<0:
            method='outside'
        else:
            gap=BUDGET-t1*xmax*(m1+F(1,2))
            if gap>=0 and 4*gap**2>=xmax**4*ub:
                method='weighted_neighborhood'
            elif t1**2+F(1,144)+t1*max(F(0),F(1,6)-2*t0*m0)<=BUDGET:
                method='two_matching_diagonals'
            else:
                assert max(r1-r0,m1-m0)>F(1,2**24)
                if 2*(r1-r0)>=m1-m0:
                    mid=(r0+r1)/2
                    todo.extend([(r0,mid,m0,m1),(mid,r1,m0,m1)])
                else:
                    mid=(m0+m1)/2
                    todo.extend([(r0,r1,m0,mid),(r0,r1,mid,m1)])
                continue
        counts[method]+=1
        output.append([str(x) for x in (r0,r1,m0,m1)]+[method])
    data=json.dumps(output,separators=(',',':')).encode()
    return {'t_range':['1/12','1/9'],'r_range':['1/2','1'],'m_range':['0','r'],
            'bound':str(BUDGET),'closed_rectangle_count':len(output),'counts':dict(counts),
            'closed_rectangles_sha256':sha256(data).hexdigest()}

if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
