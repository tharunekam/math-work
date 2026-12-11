"""Exact GF(5) generalized-kernel audit and GMP spectral certificate.
No full graph factor is claimed for prescribed leaves. Requires numpy, networkx, libgmp.
"""
import ctypes as C
import ctypes.util
import json
import random
import hashlib
import numpy as np
import networkx as nx

A_RES=(3,0,0,2)
B_RES=(4,4,1,1)


def params(z,c):
    k=400*z*z+2
    N=(k+c+1)**2
    N+=(180-N)%200
    m=N//4;t=N-1-k*(k-1);b=(t-1)//8
    assert N%200==180 and N%4==0 and m%2==1 and m%5==0 and m%25!=0
    assert t%200==177 and t==8*b+1 and k%5==2
    assert N-k >= (k+c)**2
    return k,N,m,t,b


def sign(chi,h):
    return (-1)**((chi & h).bit_count()%2)


def choose(m,b,seed):
    assert m%2==1 and m%5==0 and m%25!=0
    rng=random.Random(seed)
    pools=[[],[],[]]
    for a in range(1,(m+1)//2):
        r=a%5;pools[min(r,5-r)].append(a)
    K=sum(map(len,pools))
    out=[];counts=[]
    for h in range(4):
        # Pick closest feasible counts with prescribed mod-five residues.
        best=None
        for n1 in range(A_RES[h],min(len(pools[1]),b)+1,5):
            ideal2=(b*len(pools[2]))//K
            # Only nearest residue candidates and boundaries are needed.
            lo=max(0,b-n1-len(pools[0]));hi=min(b-n1,len(pools[2]))
            qlo=lo+(B_RES[h]-lo)%5;qhi=hi-(hi-B_RES[h])%5
            q=(ideal2-B_RES[h])//5*5+B_RES[h]
            for n2 in set((qlo,qhi,max(qlo,min(qhi,q)),max(qlo,min(qhi,q+5)))):
                n0=b-n1-n2
                if not (qlo<=n2<=qhi and 0<=n0<=len(pools[0])):continue
                ns=(n0,n1,n2)
                score=sum((ns[i]*K-b*len(pools[i]))**2 for i in range(3))
                cand=(score,ns)
                if best is None or cand<best:best=cand
        assert best is not None
        ns=best[1];counts.append(ns)
        assert ns[1]%5==A_RES[h] and ns[2]%5==B_RES[h]
        out.append(sorted(a for i in range(3) for a in rng.sample(pools[i],ns[i])))
    S={(3,0)}
    for h,aa in enumerate(out):
        for a in aa:S.update(((h,a),(h,m-a)))
    assert len(S)==8*b+1 and (0,0) not in S and all((h,-a%m) in S for h,a in S)
    return S,counts


def local_poly(S):
    # x=1+y in F5[y]/y^5, using binomial expansion with residue mod 5.
    import math
    out=[]
    for chi in range(4):
        f=[sum(sign(chi,h)*math.comb(a%5,j) for h,a in S)%5 for j in range(5)]
        out.append(f)
    assert out[1]==[4,0,1,4,1]  # x+x^-1-2 = y²-y³+y⁴
    assert out[2]==[4,0,0,0,1]  # its square is y⁴
    assert out[0][0]==2 and out[3][0]==1
    return out


def mod_rank(M,p=5):
    A=np.array(M,dtype=np.int64,copy=True)%p
    r=0
    for j in range(A.shape[1]):
        v=np.flatnonzero(A[r:,j])
        if len(v)==0:continue
        i=r+int(v[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        if r+1<A.shape[0]:A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
        r+=1
        if r==A.shape[0]:break
    return r


def kernel_profile(L,lam,steps=3):
    n=len(L);M=(L-lam*np.eye(n,dtype=np.int64))%5
    X=np.eye(n,dtype=np.int64);out=[]
    for _ in range(steps):
        X=(X@M)%5
        out.append(n-mod_rank(np.vstack((X,np.ones((1,n),dtype=np.int64)))))
    return out


def cayley_matrix(m,S):
    n=4*m;L=np.zeros((n,n),dtype=np.int64)
    for h in range(4):
        for a in range(m):
            i=h*m+a
            for g,b in S:L[i,(h^g)*m+(a+b)%m]=1
    assert np.array_equal(L,L.T) and np.all(np.diag(L)==0)
    assert np.all(L.sum(0)==len(S))
    return L


# Signed-digit Kronecker packing over the integer group polynomial. Adapted
# from G23's circulant_rank_gap_audit.py GMP moment certificate, with new
# signed Fourier block convolution and exact balanced-digit decoding.
class MPZ(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]
lib=C.CDLL(ctypes.util.find_library('gmp'))
init=lib.__gmpz_init;init.argtypes=[C.POINTER(MPZ)]
clear=lib.__gmpz_clear;clear.argtypes=[C.POINTER(MPZ)]
imp=lib.__gmpz_import;imp.argtypes=[C.POINTER(MPZ),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
exp=lib.__gmpz_export;exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(MPZ)];exp.restype=C.c_void_p
powui=lib.__gmpz_pow_ui;powui.argtypes=[C.POINTER(MPZ),C.POINTER(MPZ),C.c_ulong]
sub=lib.__gmpz_sub;sub.argtypes=[C.POINTER(MPZ),C.POINTER(MPZ),C.POINTER(MPZ)]


def signed_closed_moment(m,S,chi,power):
    """Sum of the power-th eigenvalue powers of one cyclic Fourier block.
    Base chosen so every coefficient is strictly smaller than B/2 in absolute
    value; exact balanced digit decoding, no numerical Fourier arithmetic.
    """
    assert power%2==0
    width=(pow(len(S),power).bit_length()+8)//8+1;B=1<<(8*width)
    coeff=[0]*m
    for h,a in S:coeff[a]+=sign(chi,h)
    pos=bytearray(m*width);neg=bytearray(m*width)
    for i,c in enumerate(coeff):
        (pos if c>=0 else neg)[i*width:(i+1)*width]=abs(c).to_bytes(width,'little')
    a,b,p=MPZ(),MPZ(),MPZ()
    for x in (a,b,p):init(C.byref(x))
    try:
        imp(C.byref(a),len(pos),-1,1,0,0,(C.c_ubyte*len(pos)).from_buffer(pos));del pos
        imp(C.byref(b),len(neg),-1,1,0,0,(C.c_ubyte*len(neg)).from_buffer(neg));del neg
        sub(C.byref(a),C.byref(a),C.byref(b))
        powui(C.byref(p),C.byref(a),power)
        assert p.size>=0
        n=power*(m-1)+2;raw=bytearray(n*width);cnt=C.c_size_t()
        exp((C.c_ubyte*len(raw)).from_buffer(raw),C.byref(cnt),-1,1,0,0,C.byref(p))
        carry=0;closed=0;total=0
        for j in range(n):
            digit=int.from_bytes(raw[j*width:(j+1)*width],'little')+carry
            if digit>=B//2:digit-=B;carry=1
            else:carry=0
            assert abs(digit)<=len(S)**power
            if j%m==0:closed+=digit
            total+=digit
        assert carry==0 and total==sum(coeff)**power
        return m*closed
    finally:
        for x in (a,b,p):clear(C.byref(x))


def signed_energy_checks(k,N,m,S):
    rng=random.Random(713);tests=0;tight=0
    for size in (0,1,2,5,20,k//2,k,2*k):
        for trial in range(8):
            supp=rng.sample(range(N),size);w=[rng.choice((-2,-1,1,2)) for _ in supp]
            total=sum(w);sq=sum(x*x for x in w)
            pairs=0
            for i in range(size):
                hi,ai=divmod(supp[i],m)
                for j in range(i):
                    hj,aj=divmod(supp[j],m)
                    if (hi^hj,(ai-aj)%m) in S:pairs+=w[i]*w[j]
            energy=(k-1)*sq+total*total-2*pairs
            q,r=divmod(k*total,N);target=N*q*q+r*(2*q+1)
            assert energy>=target
            tests+=1;tight+=energy==target
    return {'checks':tests,'tight':tight}


def multiply(x,y,q,poly):
    s=0
    while y:
        if y&1:s^=x
        y>>=1;x<<=1
        if x&q:x^=poly
    return s


def affine(q,h,poly):
    k=q-h;X=range(1,k+1);G=nx.Graph();G.add_nodes_from(range(k*q))
    for x in X:
        for y in range(q):
            for s in X:
                t=y^multiply(x,s,q,poly)
                G.add_edge((x-1)*q+y,(s-1)*q+t)
    assert not list(nx.selfloop_edges(G)) and all(d==k for _,d in G.degree())
    return G


def graph_check(G):
    n=len(G);k=next(iter(dict(G.degree()).values()));A=nx.to_numpy_array(G,nodelist=list(G),dtype=np.int64)
    P=A@A
    assert np.all(np.diag(P)==k) and np.all(P-np.diag(np.diag(P))<=1)
    L=np.ones((n,n),dtype=np.int64)-P+(k-1)*np.eye(n,dtype=np.int64)
    assert np.all(L>=0) and np.all(L.sum(0)==n-1-k*(k-1))
    checks=0;nonzero=0
    for lam in range(5):
        if (k-1-lam)%5 in (2,3):
            prof=kernel_profile(L,lam,4)
            assert all(d%2==0 for d in prof)
            checks+=len(prof);nonzero+=sum(d>0 for d in prof)
    return checks,nonzero


def main():
    controls=checks=nonzero=0
    for G in nx.graph_atlas_g():
        if not G or len(set(dict(G.degree()).values()))!=1:continue
        if any(len(set(G[i])&set(G[j]))>1 for i in G for j in G if i<j):continue
        c,n=graph_check(G);controls+=1;checks+=c;nonzero+=n
    h2=[]
    for q,poly in ((8,11),(16,19)):
        for h in (4,6):
            G=affine(q,h,poly);k=q-h;N=len(G);c=(h-4)//2
            assert (k+c+1)**2<=N<(k+c+3)**2
            a,b=graph_check(G);h2.append({'k':k,'N':N,'c':c,'checks':a,'nonzero':b})
    small=[]
    for m,b in ((45,7),(65,12),(85,12)):
        S,counts=choose(m,b,192+m);polys=local_poly(S);L=cayley_matrix(m,S)
        prof=kernel_profile(L,4,4);other=kernel_profile(L,3,4)
        assert [x%2 for x in prof]==[0,1,0,0] and all(x%2==0 for x in other)
        # Exact signed moment code cross-checked against direct integer trace.
        power=4;direct=int(np.trace(np.linalg.matrix_power(L,power)))
        moment=sum(signed_closed_moment(m,S,chi,power) for chi in range(4))
        assert moment==direct
        small.append({'m':m,'N':4*m,'degree':len(S),'counts':counts,'lambda4_kernel':prof,'lambda3_kernel':other,'local_poly':polys,'moment4':moment})
    k,N,m,t,b=params(1,0);S,counts=choose(m,b,20261211);polys=local_poly(S)
    assert N>=k*k and 3*N*(k+3)<=4*k**3 and (k-2)==20**2
    power=12;moments=[signed_closed_moment(m,S,chi,power) for chi in range(4)]
    moment=sum(moments)-t**power;bound=2*k//3-1
    assert 0<=moment<bound**power,(moment,bound**power)
    cert={'k':k,'N':N,'m':m,'c':0,'degree':t,'pairs_per_h':b,'counts':counts,'local_poly':polys,'kernel_parities':[0,1,0,0],
          'generator_sha256':hashlib.sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest(),
          'moment_power':power,'nonprincipal_moment':str(moment),'bound':bound,'bound_power':str(bound**power),'signed_tests':signed_energy_checks(k,N,m,S)}
    arithmetic=0
    for c in range(101):
        for z in range(1,102):
            k,N,m,t,b=params(z,c)
            assert k-2==(20*z)**2
            if z>=2:assert N<(k+c+3)**2
            arithmetic+=1
    print(json.dumps({'regular_C4_free_atlas_controls':controls,'actual_kernel_checks':checks,'actual_nonzero_kernel_checks':nonzero,
                      'actual_H2_controls':h2,'direct_small_Cayley_controls':small,'exact_H2_certificate':cert,
                      'arithmetic_checks':arithmetic,'passed':True},indent=2,sort_keys=True))

if __name__=='__main__':main()
