"""Restore exact Fermat points and test for a complete positive grid from solved covers."""
from ast import literal_eval
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from third_gap_new_points import cube
from third_gap_specialize import data
from low_index_seeds import rows,points,root3_coordinates
from missing_corner import weierstrass,height_interval,add,signed_multiples
from third_gap_complex_data import mul

def restore(M,a,b,X,Y,Z,d):
    u=mul(mul((X,Y),(X,Y)),(X,Y))
    s,t=mul((a,b),u)
    yy=F(8*M*(2*s-t),2*Z**3)
    xx=F(4*M*(X*X-X*Y+Y*Y),Z**2)
    assert F(8*M*t,Z**3)==24*d
    assert yy**2==xx**3-432*d*d
    return xx,yy

def main():
    raw=Path(__file__).with_name('third_gap_complex_lattice.log').read_text().splitlines()
    for k,a,b,n,m in [(-8,23,22,1,2),(9,7,3,1,-3)]:
        grid=rows(a,b,k,n,m)
        rr,scale,div,d,fs,(lo,hi)=data(a,b,k,n,m)
        G=points(a,b,(k,n,m));norm=G[k][1]*scale/div;s0=G[lo][1]/G[k][1]
        aa,bb,cc,ee=(F(t,div) for t in rr)
        P=weierstrass(aa,-bb,d);Q=weierstrass(cc,-ee,d)
        A0,A1=height_interval(P,d);B0,B1=height_interval(Q,d);C0,C1=height_interval(add(P,Q),d)
        lam=min(A0,B0)-max(abs(F(C0-A1-B1,2)),abs(F(C1-A0-B0,2)))
        new=[];seen=set()
        for line in raw:
            if not line.startswith('SOLUTION '):continue
            kk,dd,idx,M,i,j,X,Y,Z=literal_eval(line[9:])
            if kk!=k:continue
            assert dd==d
            T=restore(M,i,j,X,Y,Z,d)
            if T[0] in seen:continue
            seen.add(T[0])
            ql,qh=height_interval(T,d);N=int(qh/lam)
            rad=isqrt(N);p=signed_multiples(P,rad);q=signed_multiples(Q,rad)
            co=next(((h,l) for h in range(-rad,rad+1) for l in range(-rad,rad+1) if h*h+l*l<=N and add(p[h],q[l])==T),None)
            if co is None:new.append(T)
            up,v=root3_coordinates(T,d);L=-v
            print('seed',k,'param',a,b,'U,L',up,L,'old coefficients',co,'canonical bounds',ql,qh,flush=True)
            for U,l in [(up,L),(-L,-up)]:
                z=l/norm
                if z<=0 or U/norm<=0:continue
                x=cube(z**3-s0**3+1)
                if x is None or x<=1:continue
                allv=[w for pair in grid for w in pair]+[x,z,U/norm]
                if len(set(allv))==9:print('FULL WITNESS',k,allv,flush=True)
        print('seed',k,'total distinct up to sign',len(seen),'outside L',len(new),flush=True)
        Path(__file__).with_name('third_gap_new_'+str(abs(k))+'.tsv').write_text(''.join(' '.join(str(x) for x in T)+'\n' for T in new))
if __name__=='__main__':main()
