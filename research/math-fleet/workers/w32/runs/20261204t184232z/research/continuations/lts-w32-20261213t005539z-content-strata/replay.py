import itertools, math, json

CASES = [
 ([5,101],[13,109],2,1),
 ([13,101,1009],[17,109,1013],3,1),
 ([13,101,1009],[17,109,1013],2,2),
 ([29,101,1009,10009],[37,109,1013,10037],3,1),
 ([29,101,1009,10009],[37,109,1013,10037],2,2),
 ([29,37,101,113,1009,1013],[41,53,109,137,1021,1033],3,1),
 ([29,37,101,113,1009,1013,10009,10037],[41,53,109,137,1021,1033,10061,10069],2,1),
 ([29,37,101,113,1009,1013,10009,10037],[41,53,109,137,1021,1033,10061,10069],4,1),
]

def gaussian_mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

def norm(z):
    return sum(x*x for x in z)

def build(primes, r, t, control):
    modulus = math.prod(p*p for p in primes)
    words = list(itertools.product((-1,0,1),repeat=len(primes)))
    weight = lambda w: sum(x!=0 for x in w)
    sparse = [w for w in words if weight(w)<=t]
    words = sorted(words,key=lambda w:(-weight(w),w))[:len(sparse)] if control else sparse
    points = {}
    for word in words:
        z=(1,0)
        for p,d in zip(primes,word):
            a,b=next((a,b) for a in range(1,math.isqrt(p)+1) for b in [math.isqrt(p-a*a)] if a*a+b*b==p)
            z=gaussian_mul(z,(p,0) if d==0 else (a*a-b*b,2*a*b*d))
        for x,y in itertools.product(range(-r,r+1),repeat=2):
            if 0<x*x+y*y<=r*r:
                point=gaussian_mul(z,(x,y))
                assert point not in points
                assert norm(point)==modulus*(x*x+y*y)
                points[point]=(x*x+y*y,modulus//math.gcd(modulus,math.gcd(*point)**2))
    return modulus,points

def run():
    out=[]
    for ps,qs,r,t in CASES:
        for control in (False,True):
            P,U=build(ps,r,t,control); Q,V=build(qs,r,t,control)
            A=[(x*Q,y*Q,s,m) for (x,y),(s,m) in U.items()]
            B=[(x*P,y*P,s,m) for (x,y),(s,m) in V.items()]
            assert len(A)==len(B) and not ({a[:2] for a in A}&{b[:2] for b in B})
            palette={}; gcd=0; radial_conflicts=0; n=len(A); M=max(a[3] for a in A+B)
            columns=[{} for _ in B]; max_fiber=0; max_residual_fiber=0; radial_pins=0
            for x,y,s,m in A:
                row={}
                for j,(u,v,t0,m0) in enumerate(B):
                    L,rem=divmod((x-u)**2+(y-v)**2,P*Q);assert rem==0 and L>0
                    if L in palette and palette[L]!=(s,t0): radial_conflicts+=1
                    palette.setdefault(L,(s,t0));gcd=math.gcd(gcd,L)
                    row.setdefault(L,[]).append(t0);columns[j].setdefault(L,[]).append(s)
                f=max(map(len,row.values()));max_fiber=max(max_fiber,f)
                if m==M:max_residual_fiber=max(max_residual_fiber,f)
                radial_pins+=any(len(set(vals))>1 for vals in row.values())
            for b,col in zip(B,columns):
                f=max(map(len,col.values()));max_fiber=max(max_fiber,f)
                if b[3]==M:max_residual_fiber=max(max_residual_fiber,f)
                radial_pins+=any(len(set(vals))>1 for vals in col.values())
            if not control:
                # Burnside count: all sparse masks are D4 invariant. With r^2<min(primes), only central tags can hit a reflection axis.
                axis=2*r; diagonal=2*math.isqrt(r*r//2)
                orbits=(n*n+2*axis*axis+2*diagonal*diagonal)//8
                assert len(palette)<=orbits
            else:orbits=None
            out.append(dict(n=n,control=control,K=len(palette),edges=n*n,gcd=gcd,max_fiber=max_fiber,max_residual_fiber=max_residual_fiber,radial_pins=radial_pins,radial_conflicts=radial_conflicts,dihedral_orbits=orbits,extra_saving=None if orbits is None else orbits-len(palette)))
    return out

if __name__=='__main__': print(json.dumps(run(),indent=2))
