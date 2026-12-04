"""Replace one coefficient while preserving its three individual squareclasses."""
import itertools,json,math
import sympy as S
from sympy.solvers.diophantine.diophantine import diop_DN
def sf(x):return int(math.prod(p for p,e in S.factorint(x).items() if e%2))
def run(xs,source,cap):
    ks=[sf(1+x*source) for x in xs]
    options=[]
    for i,j in itertools.combinations(range(3),2):
        x,y=xs[i],xs[j]; k,l=ks[i],ks[j]
        raw=x*y*k*l; D=sf(raw); c=math.isqrt(raw//D)
        N=y*k*(y-x)
        if D==1: continue
        e,f=map(int,diop_DN(D,1)[0])
        assert e*e-D*f*f==1 and e>1 and f>0
        ymax=math.isqrt(N*(e-1)//(2*D))
        options.append((ymax,i,j,D,N,c,e,f))
    ymax,i,j,D,N,c,e,f=min(options)
    x,y=xs[i],xs[j]; k,l=ks[i],ks[j]
    umax=math.isqrt((1+x*cap)//k)
    Amax=y*k*umax
    hits=set();seeds=[];steps=0
    for b0 in range(-ymax,ymax+1):
        raw=N+D*b0*b0; a0=math.isqrt(raw)
        if a0*a0!=raw:continue
        seeds.append((a0,b0));A,B=a0,b0
        while B<0 or A<=Amax:
            steps+=1
            if B>=0 and A%(y*k)==0 and B%c==0:
                U=A//(y*k); numerator=k*U*U-1
                if numerator%x==0:
                    new=numerator//x
                    if 1<=new<=cap and all((1+t*new)%K==0 and math.isqrt((1+t*new)//K)**2==(1+t*new)//K for t,K in zip(xs,ks)):
                        hits.add(new)
            A,B=e*A+D*f*B,f*A+e*B
    assert source in hits
    return {'marks':xs,'source':source,'squareclasses':ks,'cap':str(cap),'pair':(i,j),'D':D,'N':N,'unit':[e,f],'squarefactor':c,'orbit_seed_bound':ymax,'seeds':seeds,'states':steps,'hits':sorted(hits)}
if __name__=='__main__':
    rows=[run(xs,c,10**100) for abc,xs in [((3,38,245),(3,40,458)),((1,11,50),(7,34,48))] for c in abc]
    print(json.dumps(rows,indent=2))
