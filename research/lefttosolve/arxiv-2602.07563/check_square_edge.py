"""Independent rational recurrence check of the square's second-pole residue."""
from fractions import Fraction as F
from math import factorial, prod
import json

def checked(k):
    v=F(1,k*(k-2))
    previous=[F(1)]
    res=[F(0)]
    for i in range(1,k):
        current=[F(1)]
        next_res=[F(0)]
        for d in range(1,i+1):
            x=1-F(d,i)-F(d*(k-i),i*k)/v
            c=F(i-d+1,k)
            if x==0:
                assert (i,d)==(k-1,1)
                numer=(previous[d] if d<len(previous) else 0)+c*current[d-1]
                assert numer==F(k-2,k-1)**(k-2)
                next_res.append(numer*v*F(k-1,k-2))
                current.append(0)
            else:
                current.append(((previous[d] if d<len(previous) else 0)+c*current[d-1])/x)
                next_res.append(((res[d] if d<len(res) else 0)+c*next_res[d-1])/x)
        previous,res=current,next_res
    exact=sum(res)
    expected=v*F(k-1,k-2)*F(k-2,k)**(k-2)
    assert exact==expected
    return exact

if __name__=='__main__':
    ks=range(3,51)
    values={k:str(checked(k)) for k in ks}
    print(json.dumps({'checked_square_sizes':[min(ks),max(ks)],'exact_residues':len(values),
                      'samples':{k:values[k] for k in (3,4,5,10,25,50)}},indent=2))
