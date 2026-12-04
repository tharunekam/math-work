"""Rigorous interval test for coexisting zero- and one-old-hit H8 extension sites at 12 distances."""
from collections import Counter
import json
from mpmath import iv
iv.dps=60
one=iv.mpf(1);zero=iv.mpf(0);root3=iv.sqrt(3);rho=2-root3;A=1+rho;a=(root3-1)/2
S=[(one,zero),(zero,one),(-one,zero),(zero,-one),(a,a),(-a,a),(-a,-a),(a,-a)]
D=[2*one,4*one,2*rho,4*rho]

def sqdist(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
def disjoint(x,y):return x.b<y.a or y.b<x.a

def possible_bijection(X,Y):
    if len(X)!=len(Y):return False
    choices=sorted(([j for j,z in enumerate(Y) if not disjoint(v,z)] for v in X),key=len)
    if any(not row for row in choices):return False
    def search(i,used):
        return i==len(choices) or any(not (used>>j)&1 and search(i+1,used|(1<<j)) for j in choices[i])
    return search(0,0)

def points(R,length):
    # Up to D4 the designated seed s is index 0 (outer) or 4 (inner).
    # Reflection fixing its axis swaps the signs, preserving the pinned spectrum.
    if R.b<0 or length.b<0:return
    for i in (0,4):
        s=S[i];g=s[0]*s[0]+s[1]*s[1];X=R+g-length;u=4*R*g-X**2
        if u.b<0:continue
        root=iv.sqrt(u) if u.a>=0 else iv.sqrt(iv.mpf([0,u.b]))
        yield i,((X*s[0]-root*s[1])/(2*g),(X*s[1]+root*s[0])/(2*g))

def run():
    counts=Counter();hits=[];pairs=[]
    for i,c in enumerate(D):
        b=-42*c-128*A;g=21*c*c-128*A*c+128*rho*rho+1024*rho+128
        disc=b*b-84*g
        if disc.b<0:continue
        assert disc.a>0
        for sign in (-1,1):
            e=(-b+sign*iv.sqrt(disc))/42
            assert disjoint(e,c)
            R0=(7*c+9*e)/16-A;R1=R0+(c-e)/8
            counts['finite_old_new_pairs']+=1
            rows0=list(points(R0,e));rows1=list(points(R1,c));counts['one_radius_position_orbits']+=len(rows1);counts['zero_radius_position_orbits']+=len(rows0)
            for u,q0 in rows0:
                P=[sqdist(q0,s) for s in S]
                for v,q1 in rows1:
                    E=[sqdist(q1,s) for j,s in enumerate(S) if j!=v]+[e]
                    counts['full_interval_multiset_tests']+=1
                    if possible_bijection(P,E):hits.append([i,sign,u,v])
            pairs.append({'old_index':i,'branch':sign,'zero_anchor_orbits':len(rows0),'one_anchor_orbits':len(rows1)})
    return {'iv_precision_decimal':iv.dps,'counts':dict(counts),'pairs':pairs,'unresolved':hits}
if __name__=='__main__':print(json.dumps(run(),indent=2))
