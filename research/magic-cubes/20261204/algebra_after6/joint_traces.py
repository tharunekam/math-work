"""Simultaneous opposite-gap images of the same rational effective degree-two column divisor."""
from itertools import product
from pathlib import Path
import sys
from sympy import primerange
import numpy as np
from quad_trace import Quad,add,axis,seed
from axis_saturation import direct,direct_points
from function_field_verify import affine,mul

def column_reductions(F,A,B):
    hs=F.e
    a=F.plus(F.cube[hs],A);b=F.plus(F.cube[hs],B)
    ok=F.cube_set[a]&F.cube_set[b]
    hs=hs[ok];rs=F.roots[a[ok]];ss=F.roots[b[ok]]
    pieces=[]
    for j,k in product(range(3),repeat=2):
        J=rs[:,j];K=ss[:,k];ok=(J>=0)&(K>=0)
        pieces.append(np.vstack((hs[ok],J[ok],K[ok],np.ones(ok.sum(),dtype=np.int64))))
    a,b=map(np.array,zip(*product(F.rs[1],repeat=2)))
    pieces.append(np.vstack((np.ones(9,dtype=np.int64),a,b,np.zeros(9,dtype=np.int64))))
    return np.concatenate(pieces,axis=1)

def fermat(F,rows,i,j,gap):
    a=rows[i];b=rows[j];w=rows[3]
    den=F.plus(b,F.scale(a,-1));infd=den==0
    inv=F.inv[den]
    X=F.scale(F.times(w,inv),12*gap)
    Y=F.scale(F.times(F.plus(a,b),inv),36*gap)
    assert not np.any((~infd)&(F.sqr[Y]!=F.plus(F.cube[X],(-432*gap*gap)%F.p)))
    return X,Y,infd

def frobtrace(F,data):
    p=F.p;X,Y,O=data;xr,xi=X%p,X//p;yr,yi=Y%p,Y//p
    i=xi!=0;m=yi[i]*F.inv[xi[i]]%p
    tx=(m*m-2*xr[i])%p;ty=(m*(xr[i]-tx)-yr[i])%p
    code=np.zeros(len(X),dtype=np.int64);code[i]=1+tx+p*ty
    j=~i&~O&(yi==0)&(yr!=0);m=3*xr[j]**2*F.inv[(2*yr[j])%p]%p
    tx=(m*m-2*xr[j])%p;ty=(m*(xr[j]-tx)-yr[j])%p
    code[j]=1+tx+p*ty
    return code

def images(F,A,B):
    p=F.p;rows=column_reductions(F,A,B);ridx=np.all(rows<p,axis=0)
    ds=[fermat(F,rows,0,2,B),fermat(F,rows,1,2,(B-A)%p)]
    traces=[frobtrace(F,d) for d in ds]
    codesize=p*p+1
    out=set(map(int,traces[0]+codesize*traces[1]))
    cps=[]
    for X,Y,O in ds:
        cps.append([None if o else (int(x),int(y)) for x,y,o in zip(X[ridx],Y[ridx],O[ridx])])
    both=list(set(zip(*cps)))
    encode=lambda z:0 if z is None else 1+z[0]+p*z[1]
    for i,(a,b) in enumerate(both):
        for c,d in both[:i+1]:
            out.add(encode(add(a,c,p))+codesize*encode(add(b,d,p)))
    return np.array(sorted(out),dtype=np.int64)

def main(bound):
    normbound=11992
    A0=[z for z in product(range(-7,8),repeat=2) if 255*(z[0]**2+z[1]**2)<=normbound]
    A1=[z for z in product(range(-7,8),repeat=2) if 240*(z[0]**2+z[1]**2)<=normbound]
    I,J=np.indices((len(A0),len(A1))).reshape(2,-1)
    controls={(tuple(z),tuple(z)) for z in [(0,0),(0,1),(1,0),(1,1),(2,0),(0,2)]}
    print('axis trace candidates',len(A0),len(A1),'pairs',len(I),flush=True)
    for p0 in primerange(7,bound+1):
        p=int(p0)
        if p%3!=1:continue
        F=Quad(p);cuts=[]
        encode=lambda z:0 if z is None else 1+z[0]+p*z[1]
        for u in range(1,p):
            if not seed(p,u):continue
            A,B=axis(p,u)
            if not A*B*(A-B)%p:continue
            allowed=images(F,A,B)
            t=direct_points(p,u)
            cc=[]
            for ai,bi,AA in [(0,2,A0),(1,2,A1)]:
                basis=[direct(t[ai][r],t[bi][r],p) for r in (0,1)]
                W=[[affine(mul(P,k,p),p) for k in range(-7,8)] for P in basis]
                cc.append(np.array([encode(add(W[0][a+7],W[1][b+7],p)) for a,b in AA],dtype=np.int64))
            c0,c1=cc;im=c0[I]+(p*p+1)*c1[J];valid=np.isin(im,allowed)
            if valid.all():continue
            I=I[valid];J=J[valid];cuts.append((u,len(I),len(allowed)))
            assert controls<={(A0[i],A1[j]) for i,j in zip(I,J)}
            if len(I)==6:break
        print('p',p,'effective (u,remaining,allowed)',cuts,'survivors',len(I),flush=True)
        if len(I)==6:break
    print('survivor count',len(I),flush=True)
    path=Path(__file__).with_name('joint_survivors.tsv')
    with path.open('w') as f:
        print('a b c d',file=f)
        for i,j in zip(I,J):print(*A0[i],*A1[j],file=f)
    if len(I)<100:print('survivors',[(A0[i],A1[j]) for i,j in zip(I,J)],flush=True)

if __name__=='__main__':main(int(sys.argv[1]))
