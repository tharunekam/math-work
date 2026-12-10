"""Exact rank, signed norm, and spectral moment audit. Requires networkx and libgmp."""
import ctypes as C
import ctypes.util
import json
import random
import networkx as nx


def parameters(z,c):
    k=4*z*z+2
    N=(k+c+1)**2
    N+=(6-N)%12
    m=N//2
    r=N-1-k*(k-1)
    assert (k+c+1)**2<=N<(k+c+3)**2 and m%6==3 and r%4==3
    return k,N,m,r


def generators(z,c,seed=17):
    k,N,m,r=parameters(z,c)
    pool=[a for a in range(1,(m+1)//2) if a!=2]
    b=(r-3)//4
    chosen=set(random.Random(seed).sample(pool,b))
    if sum(a%3!=0 for a in chosen)%2:
        a=next(a for a in sorted(chosen) if a%3!=0)
        d=next(d for d in pool if d%3==0 and d not in chosen)
        chosen.remove(a);chosen.add(d)
    S={m,2,N-2}
    for a in chosen:S.update((a,N-a,m-a,m+a))
    assert len(S)==r and 0 not in S and all(N-a in S for a in S)
    assert sum(a%3!=0 for a in chosen)%2==0
    return k,N,m,r,S


def gf2_gcd(a,b):
    while b:
        while a and a.bit_length()>=b.bit_length():
            a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a


def modular_certificate(N,m,S):
    residue=0
    derivative=0
    # GF(4) powers of a primitive cubic root: 1, x, x+1.
    powers=(1,2,3)
    for a in S:
        residue^=1<<(a%m)
        if a%2:derivative^=powers[(a-1)%3]
    assert residue==(1|(1<<2)|(1<<(m-2)))
    assert gf2_gcd(residue,(1<<m)|1)==7
    assert derivative==3  # lambda^(-1)
    # J and J' vanish at lambda, and the modulus has precisely double roots.
    return [N,N-2,N-4,N-4]


def rank(rows):
    basis={}
    for a in rows:
        while a:
            j=a.bit_length()-1
            if j not in basis:basis[j]=a;break
            a^=basis[j]
    return len(basis)


def product(A,B):
    out=[]
    for a in A:
        s=0
        while a:
            bit=a&-a;a^=bit;s^=B[bit.bit_length()-1]
        out.append(s)
    return out


def direct_profile(M):
    Q=product(M,M)
    return [len(M),rank(M),rank(Q),rank(product(Q,M))]


class MPZ(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]
lib=C.CDLL(ctypes.util.find_library('gmp'))
init=lib.__gmpz_init;init.argtypes=[C.POINTER(MPZ)]
clear=lib.__gmpz_clear;clear.argtypes=[C.POINTER(MPZ)]
imp=lib.__gmpz_import;imp.argtypes=[C.POINTER(MPZ),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
exp=lib.__gmpz_export;exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(MPZ)];exp.restype=C.c_void_p
powui=lib.__gmpz_pow_ui;powui.argtypes=[C.POINTER(MPZ),C.POINTER(MPZ),C.c_ulong]


def trace_moment(N,S,h):
    # Pack the generator polynomial in base 256**width, with no carries.
    # Exact integer power yields the count of closed 2h-walks at each vertex.
    r=len(S);power=2*h;width=(pow(r,power).bit_length()+7)//8
    data=bytearray(N*width)
    for x in S:data[x*width]=1
    a=MPZ();b=MPZ();init(C.byref(a));init(C.byref(b))
    try:
        imp(C.byref(a),len(data),-1,1,0,0,(C.c_ubyte*len(data)).from_buffer(data));del data
        powui(C.byref(b),C.byref(a),power)
        out=bytearray((power*(N-1)+1)*width);cnt=C.c_size_t()
        exp((C.c_ubyte*len(out)).from_buffer(out),C.byref(cnt),-1,1,0,0,C.byref(b))
        total=sum(int.from_bytes(out[i*width:(i+1)*width],'little') for i in range(0,power*(N-1)+1,N))
        return N*total-r**power
    finally:clear(C.byref(a));clear(C.byref(b))


def signed_checks(k,N,S):
    rng=random.Random(199);counts={'small':0,'large':0,'tight':0}
    for sz in [0,1,2,5,k//10,k//2,k,2*k]:
        for trial in range(12):
            support=rng.sample(range(N),sz)
            w=[rng.choice((-2,-1,1,2)) if trial%2 else rng.choice((-1,1)) for _ in support]
            t=sum(w);sq=sum(x*x for x in w)
            energy=(k-1)*sq+t*t
            energy-=2*sum(w[i]*w[j] for i in range(sz) for j in range(i) if (support[i]-support[j])%N in S)
            q,a=divmod(k*t,N);target=N*q*q+a*(2*q+1)
            assert energy>=target
            counts['tight']+=energy==target
            counts['small' if 4*k*(N*sq-t*t)<3*N*N else 'large']+=1
    return counts


def positive_control(G):
    n=len(G);A=[sum(1<<j for j in G[i]) for i in range(n)]
    assert all((A[i]&A[j]).bit_count()<=1 for i in range(n) for j in range(i))
    assert all(a.bit_count()%2==0 for a in A)
    M=product(A,A);M=[a^(1<<i) for i,a in enumerate(M)]
    prof=direct_profile(M);a,b=prof[0]-prof[1],prof[1]-prof[2]
    assert not(a==b and a%4==2)
    return prof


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


def main():
    controls=0;h2_controls=[]
    for G in nx.graph_atlas_g():
        if len(G)==0 or any(d%2 for _,d in G.degree()):continue
        if any(len(set(G[i])&set(G[j]))>1 for i in G for j in G if i<j):continue
        positive_control(G);controls+=1
    for q,poly in [(8,11),(16,19),(32,37)]:
        for h in [4,6]:
            G=affine(q,h,poly);k=q-h;c=(h-4)//2;N=len(G)
            assert (k+c+1)**2<=N<(k+c+3)**2
            h2_controls.append({'k':k,'N':N,'c':c,'ranks':positive_control(G)})
    direct=[]
    for z,c in [(1,0),(1,1),(2,0),(2,1),(2,3)]:
        k,N,m,r,S=generators(z,c)
        expected=modular_certificate(N,m,S)
        allbits=(1<<N)-1
        M=[allbits^sum(1<<((a+i)%N) for a in S) for i in range(N)]
        assert direct_profile(M)==expected
        direct.append({'k':k,'N':N,'c':c,'ranks':expected})
    exact=[]
    for z,c,h in [(10,0,8),(12,1,10)]:
        k,N,m,r,S=generators(z,c)
        ranks=modular_certificate(N,m,S)
        assert 3*N*(k+3)<=4*k**3 and N>=k*k
        moment=trace_moment(N,S,h);bound=2*k//3-1
        assert 0<=moment<bound**(2*h)
        assert k-2==(2*z)**2
        exact.append({'k':k,'N':N,'c':c,'leave_degree':r,'ranks':ranks,'moment_power':2*h,'nonprincipal_moment':str(moment),'spectral_bound':bound,'bound_power':str(bound**(2*h)),'signed_checks':signed_checks(k,N,S)})
    arithmetic=0
    for c in range(101):
        for z in range(10,111):
            k,N,m,r=parameters(z,c);assert k-2==(2*z)**2;arithmetic+=1
    print(json.dumps({'even_degree_atlas_controls':controls,'actual_H2_controls':h2_controls,'direct_modular_controls':direct,'exact_spectral_certificates':exact,'arithmetic_checks':arithmetic,'passed':True},indent=2,sort_keys=True))

if __name__=='__main__':main()
