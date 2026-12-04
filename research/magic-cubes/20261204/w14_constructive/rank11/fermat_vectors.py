"""Enumerate positive points on the fully saturated ordinary Fermat curve."""
from functools import lru_cache
from itertools import combinations
from math import lcm,gcd
import json,sys
from fermat_basis import *
def gp_matrix(s):return Matrix([[int(a) for a in row.split(',')] for row in s.strip('[]').split(';')])
def main(bound,vectors,mode):
    U,M=[gp_matrix(s) for s in (here/'fermat_reduction.log').read_text().splitlines()]
    if mode=='prepare':
        (here/'fermat_vectors.gp').write_text('G='+gp(M)+';N=qfminim(G,'+str(bound)+'*3*10^6,100000,0);for(j=1,matsize(N[3])[2],print(Vec(N[3][,j])));quit;\n')
        return
    K,ts,GG=get();B=[linear(GG,list(U[:,i])) for i in range(11)]
    W=K.T*U;Tors=Matrix(ts).T*U
    old=lambda n:all(sum(int(z)*a for z,a in zip(row,n))%3==0 for row in W.tolist()+Tors.tolist())
    @lru_cache(None)
    def small(i,n):return mul(B[i],n)
    cache=[{},{}];npts=[]
    for l in Path(vectors).read_text().splitlines():
        n=tuple(json.loads(l));parts=[]
        for h,(i,j0) in enumerate(((0,5),(5,11))):
            v=n[i:j0]
            if v not in cache[h]:
                F0=None
                for j,z in enumerate(v):
                    if z:F0=add(F0,small(i+j,z))
                cache[h][v]=F0
            parts.append(cache[h][v])
        X,Y=add(*parts)
        if abs(Y)<=36*d:continue
        if Y<0:n=tuple(-u for u in n);Y=-Y
        u=(Y-36*d)/(6*X);v=(Y+36*d)/(6*X)
        assert u>0 and v**3-u**3==d
        npts.append((u,v,n,old(n)))
    assert len(set(t[0] for t in npts))==len(npts)
    npts.sort(key=lambda t:max(t[0].numerator,t[1].numerator,t[0].denominator,t[1].denominator))
    print('rounded Fermat height bound',bound,'positive rows',len(npts),'in old isogeny image',sum(t[3] for t in npts),'outside old image',sum(not t[3] for t in npts))
    raw=Path(vectors).with_suffix('.points')
    with raw.open('w') as out:
        print(len(npts),file=out)
        for u,v,n,orig in npts:print(u.numerator,u.denominator,v.numerator,v.denominator,*n,int(orig),file=out)
    outside=[t for t in npts if not t[3]]
    for u,v,n,o in outside[:6]:print('positive new Fermat row',u,v,'Fermat basis',*n)
    rows=outside[:3];den=lcm(*(a.denominator for t in rows for a in t[:2]))
    nums=[[int(u*den),int(v*den)] for u,v,*x in rows];g=gcd(*(n for row in nums for n in row));nums=[[n//g for n in row] for row in nums]
    assert len({v**3-u**3 for u,v in nums})==1 and len({n for row in nums for n in row})==6
    print('new primitive three-row two-column strip',nums)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2],sys.argv[3])
