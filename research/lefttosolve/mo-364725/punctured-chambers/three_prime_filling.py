"""An exact oriented filling of a single missing physical simplex, with no unit coefficient."""
from collections import Counter
import hashlib,json
from three_prime_interface import carrier
from acyclic_double_interface import interval_chart
from puncture_unit_rows import incidence,oriented_boundary

def solve(rows,target):
    data=[(dict(row),b) for row,b in zip(rows,target)]
    pivots=[]
    while data:
        choice=None
        for i,(row,b) in enumerate(data):
            if len(row)<=2:
                j=next((j for j,x in row.items() if abs(x)==1),None)
                if j is not None:choice=i,j;break
        if choice is None:
            for i,(row,b) in enumerate(data):
                j=next((j for j,x in row.items() if abs(x)==1),None)
                if j is not None:choice=i,j;break
        assert choice is not None
        i,j=choice
        pivot,b=data.pop(i);unit=pivot.pop(j)
        pivots.append((j,unit,pivot,b))
        for k,(r,c) in enumerate(data):
            f=r.pop(j,0)*unit
            if f:
                for u,n in pivot.items():
                    m=r.get(u,0)-f*n
                    if m:r[u]=m
                    else:r.pop(u,None)
                data[k]=(r,c-f*b)
    x=[0]*len(pivots)
    for j,unit,r,b in reversed(pivots):
        x[j]=unit*(b-sum(v*x[k] for k,v in r.items()))
    return x

def main():
    T,t,s,u,region_counts=carrier()
    R=incidence(T)
    chosen=interval_chart(T,0,0)
    target=dict(oriented_boundary(t))
    x=solve([R[r] for r in chosen],[target.get(r,0)for r in chosen])
    assert set(target)<=set(R)
    for r,row in R.items():
        assert sum(v*x[i] for i,v in row)==target.get(r,0)
    hist=Counter(abs(a)for a in x)
    assert min(i for i in hist if i)>1
    print("absent four-simplex mask",t,"old four-faces",len(T))
    print("absolute coefficients",sorted(hist.items()))
    print("every one of",len(R),"physical ridge equations verified integrally")
    raw=json.dumps(list(zip(T,x)),separators=(",",":"))+"\n"
    print("complete chain SHA256",hashlib.sha256(raw.encode()).hexdigest())
    print(raw,end="")
if __name__=="__main__":main()
