"""Separate exact Cartesian replay of prime-powers.mjs."""
import itertools
import json
import math
from collections import defaultdict
from replay import mul, norm, conj, split, product, divide


def run():
    out = []
    cases = [([5,13],[2,3],9,8), ([5,13],[3,3],18,12), ([5,101],[2,3],40,12),
             ([13,17,101],[1,2,3],50,10), ([5,13,101],[2,2,3],60,8), ([5,13,101],[2,3,4],100,8)]
    for ps, es, r, m in cases:
        P = math.prod(p**e for p,e in zip(ps,es))
        pi = [split(p) for p in ps]
        tags = list(itertools.product(*(range(e+1) for e in es)))
        def h(a,b):
            return product(z for x,y,z0 in zip(a,b,pi) for z in [z0 if x>=y else conj(z0)]*abs(x-y))
        def mismatch(a,b):
            return math.prod(p**abs(x-y) for p,x,y in zip(ps,a,b))
        base = {a:product(z for t,e,z0 in zip(a,es,pi) for z in [z0]*t+[conj(z0)]*(e-t)) for a in tags}
        pool = sorted(((x,y) for x in range(1,r+1) for y in range(1,r+1)
                       if r*r<=4*(x*x+y*y)<=4*r*r and math.gcd(x*x+y*y,P)==1), key=norm)
        U = [(1,0),(2,0)]
        q = m//2-1
        for i in range(q):
            u = pool[i*(len(pool)-1)//(q-1)]
            U.extend([u,conj(u)])
        for control in (False,True):
            A,B=[],[]
            for a in tags:
                for u0 in U:
                    u = mul((0,1),u0) if control and sum(a)%2 else u0
                    (B if sum(a)%2 else A).append((a,u,mul(base[a],u)))
            assert len(A)==len(B) and len({z for _,_,z in A+B})==2*len(A)
            spectrum=set();g=checks=0
            sameTag=crossTag=reflection=beyondReflection=crossRadial=maxCrossTag=pinsWithCrossTag=0
            witness=None
            maxes=[]
            for pins,targets in ((A,B),(B,A)):
                maxpin=0
                for a,u,x in pins:
                    f=defaultdict(list)
                    for b,v,y in targets:
                        L=(x[0]-y[0])**2+(x[1]-y[1])**2
                        D=mismatch(a,b)
                        assert math.gcd(L,P)==P//D and L>0
                        checks+=1;spectrum.add(L);g=math.gcd(g,L)
                        f[L].append((b,v,y))
                    maxpin=max(maxpin,max(map(len,f.values())))
                    cross=False
                    for L,fs in f.items():
                        maxCrossTag=max(maxCrossTag,len({t[0] for t in fs}))
                        for (b,v,y),(c,w,z) in itertools.combinations(fs,2):
                            D=mismatch(a,b)
                            assert D==mismatch(a,c)
                            if b==c:
                                sameTag+=1
                                delta=(v[0]-w[0],v[1]-w[1]);divide(delta,mul((1,1),h(a,b)))
                                assert norm(delta)%(2*D)==0
                            else:
                                cross=True;crossTag+=1
                                reflected=mul(z,conj(x))==mul(conj(y),x)
                                reflection+=reflected;beyondReflection+=not reflected
                                crossRadial+=norm(v)!=norm(w)
                                if not reflected and witness is None:
                                    witness=dict(pin=[a,u,x],target1=[b,v,y],target2=[c,w,z],label=L,D=D)
                    pinsWithCrossTag+=cross
                maxes.append(maxpin)
            assert checks==2*len(A)*len(B)
            out.append(dict(ps=ps,es=es,r=r,m=m,control=control,P=str(P),n=len(A),K=len(spectrum),
                            checks=checks//2,gcd=str(g),subperiod=max(norm(z) for _,_,z in A+B)<P*P,
                            sameTag=sameTag,crossTag=crossTag,reflection=reflection,beyondReflection=beyondReflection,
                            crossRadial=crossRadial,maxA=maxes[0],maxB=maxes[1],maxCrossTag=maxCrossTag,
                            pinsWithCrossTag=pinsWithCrossTag,witness=witness))
    return out


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
