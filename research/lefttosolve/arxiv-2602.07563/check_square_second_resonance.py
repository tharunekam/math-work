"""Independently propagate the extremal Laurent orders in the finite square queue."""
from fractions import Fraction as F
from math import factorial
import hashlib
import json

def finite_square(k):
    pole=F(2*(k-2),k-3)
    state={(k,0):(0,F(1))}
    zeros=[]
    for s in range(k-1,0,-1):
        state[s,0]=(0,F(1))
        for d in range(1,k-s+1):
            coeff=F(k-s-d,k-s)
            A=F(d*s*(k-2),k-s)-coeff*pole
            b=F(k-s-d+1,k)
            terms=[state.get((s+1,d),(0,F(0))),(state[s,d-1][0],b*state[s,d-1][1])]
            e=max(t[0] for t in terms)
            num=-pole*sum(v for E,v in terms if E==e)
            if A:
                state[s,d]=(e,num/A)
            else:
                zeros.append([s,d])
                state[s,d]=(e+1,num/coeff)
    assert zeros==[[2,1],[1,2]]
    e=max(state[1,d][0] for d in range(k))
    sum2=sum(state[1,d][1] for d in range(k) if state[1,d][0]==e)
    exact=F(4*(k-2)**3*(k-1)**2,k*(k-3)**4)*F((k-3)*(k-2),k*(k-1))**(k-3)
    assert e==2 and exact==sum2
    assert state[2,1][1]==-2*F(k-2,k-3)**2*F(k-3,k-1)**(k-3)
    return str(sum2)

def original_matching(k):
    # Original (i,j) matching recurrence in z=k+t/(k-2), with h_i=i.
    pole=F(2*(k-2),k-3)
    z=k+pole/(k-2)
    state={(0,0):(0,F(1))}
    for i in range(1,k+1):
        for j in range(i+1):
            if j==i:
                diagonal, edge=F(i),[(z,(i,j-1)),(F(i),(i-1,j-1))]
            else:
                diagonal=F((k-j)*i)-(i-j)*z
                edge=[(F(i),(i-1,j))]
                if j:
                    edge.extend([((k-j)*(i-j+1)*z,(i,j-1)),(F((k-j)*i),(i-1,j-1))])
            E=max(state[v][0] for _,v in edge)
            value=sum(c*state[v][1] for c,v in edge if state[v][0]==E)
            if diagonal:
                state[i,j]=(E,value/diagonal)
            else:
                state[i,j]=(E+1,value/F(i-j,k-2))
    assert state[k,k][0]==2
    w=-F(k*(k-2))/pole
    return str(state[k,k][1]/(F(factorial(k-1),k**(k-1))*w**(2*k-1)))

if __name__=='__main__':
    observed={k:finite_square(k) for k in range(4,81)}
    assert {k:original_matching(k) for k in observed}==observed
    encoded=json.dumps(observed,sort_keys=True,separators=(',',':')).encode()
    print(json.dumps(dict(first_size=4,last_size=80,sizes=len(observed),independent_matching_recurrence_sizes=len(observed),
                    exact_leading_coefficient_first=observed[4],
                    coefficient_table_sha256=hashlib.sha256(encoded).hexdigest()),indent=2))
