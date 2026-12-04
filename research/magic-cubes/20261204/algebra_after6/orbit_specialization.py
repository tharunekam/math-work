"""Symbolic old-orbit intersections and all residue-degree <=2 points at good models."""
from pathlib import Path
from intersection_local import *

def factor(row,ea,ek):
    # Coordinates in Z[omega] P + Z[omega] Q + (Z/3)F.  The flex is fixed by CM.
    w=[(1,0),(0,1),(-1,-1)][(ea+ek)%3]
    return tuple(w if row==0 else (0,0))+tuple(w if row==1 else (0,0))+((ea-ek)%3,)

def symbol(z):
    row,a,b,k=z
    return factor(row,a,k),factor(row,b,k)

def abstract():
    orig={}
    for row in (0,1,2):
        for label in product(range(3),repeat=2 if row==2 else 3):
            z=(row,*label,0) if row==2 else (row,*label)
            key=symbol(z);assert key not in orig;orig[key]=z
    return orig

def formal_pairs(T,orig):
    t=[(T[2*j],0,T[2*j+1],0,0) for j in (0,1)]
    out={}
    for k,z in orig.items():
        adj=[]
        for u,v in zip(t,k):
            adj.append(tuple(x-y for x,y in zip(u[:4],v[:4]))+((-v[4])%3,))
        if tuple(adj) in orig:out[z]=orig[tuple(adj)]
    return out

def main():
    orig=abstract()
    rows=[tuple(map(int,x.split())) for x in Path(__file__).with_name('joint_survivors.tsv').read_text().splitlines()[1:]]
    for T in rows:
        if not any(T):
            print(T,'zero trace, impossible at any finite column since inversion swaps the two coordinates');continue
        p=43
        for u in (4,5,9):
            ax,old=finite(p,u)
            formal=formal_pairs(T,orig)
            count,olds=detect(p,u,{T})[T]
            if count!=len(olds) or formal!=dict(olds):continue
            omega=next(i for i in range(2,p) if i**3%p==1)
            gap=(ax[1][0]**3-ax[0][0]**3)%p
            assert gap
            def jet(z):
                row,*e=z
                h,j,k=[pow(omega,e[i],p)*(1 if row==2 else ax[i][row])%p for i in range(3)]
                assert h*j*k%p
                slope=h*h*pow(j,-2,p)%p
                if row==2:return slope,0
                curvature=2*gap*k*k*h*pow(j,-5,p)%p
                return slope,curvature
            tangent=0;bad=0
            for z,d in formal.items():
                s,c=jet(z);r,a=jet(d)
                if s!=r:continue
                tangent+=1
                assert z[0]==d[0] and (z[1]-z[2]-d[1]+d[2])%3==0  # Identical Gauss slopes as rational functions.
                if z[0]==2 or d[0]==2 or (c+a)%p==0:bad+=1
            if bad:continue
            print(T,'p,u',p,u,'Fp² count',count,'matches symbolic old orbits','transverse',len(formal)-tangent,'ordinary tangencies',tangent,'residual intersection degree',18-len(formal)-tangent,flush=True)
            break
        else:raise AssertionError(T)
if __name__=='__main__':main()
