"""Exact split-component relation lattices for repeated context count masks."""
from context_counts import *

def root_of_minus_one(z,p):
    x,y=z;r=-x*pow(y,-1,p)%p;assert (r*r+1)%p==0;return r
def shortest(p,a,b):
    cap=isqrt(p-1)+1
    small={};nonzero_identity=cap+1
    for j in range(-cap,cap+1):
        v=pow(b,j,p)
        if v==1 and j:nonzero_identity=min(nonzero_identity,abs(j))
        if v not in small or abs(j)<abs(small[v]):small[v]=j
    best=(cap+1,0,0)
    if nonzero_identity<=cap:best=(nonzero_identity,0,nonzero_identity)
    for i in range(-cap,cap+1):
        if not i:continue
        j=small.get(pow(a,-i,p))
        if j is not None and max(abs(i),abs(j))<best[0]:best=(max(abs(i),abs(j)),i,j)
    k,i,j=best;assert k<=cap and (i or j) and pow(a,i,p)*pow(b,j,p)%p==1
    ap={i:pow(a,i,p) for i in range(-k,k+1)};bp={j:pow(b,j,p) for j in range(-k,k+1)}
    assert all(ap[i]*bp[j]%p!=1 for i in range(-k+1,k) for j in range(-k+1,k) if i or j)
    assert p<=4*13**(2*k)
    return best

if __name__=='__main__':
    data=[]
    for i,row in enumerate(SEED):
        for j,z in enumerate(row):
            p=norm(z)//(5 if j else 1);r=root_of_minus_one(z,p)
            for s in (r,(-r)%p):
                a=(7-4*s)*pow(13,-1,p)%p;b=(7-4*s)*pow(5,-1,p)%p
                lam,x,y=shortest(p,a,b)
                maxima={}
                for m in (1,3,5,7,15,31):
                    c=Counter(pow(a,k,p)*pow(b,l,p)%p for k,l in product(range(m+1),repeat=2));M=max(c.values());assert M<=((m+lam)//lam)**2;maxima[m]=M
                data.append(dict(row=i,slot=j,p=p,s=s,a=a,b=b,lam=lam,witness=[x,y],maxOccupancies=maxima))
    print(json.dumps(data,indent=2))
