"""Verify integer resultants independently by finite-field Euclid and the Sylvester bound."""
import gzip,hashlib,json,math,resource,sys
from pathlib import Path
from sympy import nextprime
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
def reduce_head(a):
    i=0
    while i<len(a) and not a[i]:i+=1
    return a[i:]
def residue(f,g,p):
    A=[v%p for v in f];B=[v%p for v in g];res=1
    assert A[0] and B[0]
    while True:
        m,n=len(A)-1,len(B)-1
        if n==0:return res*pow(B[0],m,p)%p
        if m<n:
            if m*n%2:res=-res
            A,B=B,A;continue
        a=B[0];inv=pow(a,-1,p)
        for i in range(m-n+1):
            k=A[i]*inv%p
            if k:
                for j in range(1,n+1):A[i+j]=(A[i+j]-k*B[j])%p
        T=reduce_head(A[m-n+1:])
        if not T:return 0
        if m*n%2:res=-res
        res=res*pow(a,m-len(T)+1,p)%p
        A,B=B,T
def verify(f,g,R,primes):
    f=reduce_head(f);g=reduce_head(g)
    # Sylvester rows contain n copies of f and m copies of g.
    m,n=len(f)-1,len(g)-1
    H=math.isqrt(sum(a*a for a in f)**n * sum(b*b for b in g)**m)
    assert R and abs(R)<=H
    M=1;sign=None;checked=0
    for p in primes:
        if f[0]%p==0 or g[0]%p==0:continue
        s=residue(f,g,p);r=R%p
        if sign is None and r:sign=1 if s==r else -1
        if sign is None: assert s==0
        else: assert s==sign*r%p
        M*=p;checked+=1
        if M>H+abs(R):break
    assert M>H+abs(R) and sign in (-1,1)
    return checked,M.bit_length(),sign
def main():
    resource.setrlimit(resource.RLIMIT_CPU,(169,176))
    primes=[];p=1073000000
    for _ in range(1200):
        p=int(nextprime(p));primes.append(p)
    charts={}
    for path in sorted(here.glob('section_*.json.gz')):
        r=json.loads(gzip.decompress(path.read_bytes()));f=r['numerator'];g=r['denominator'];d=r['common_degree']
        u=verify(f,g,int(r['resultant_zero_chart']),primes)
        fr=([0]*(d+1-len(f))+f)[::-1];gr=([0]*(d+1-len(g))+g)[::-1]
        w=verify(fr,gr,int(r['resultant_infinity_chart']),primes)
        charts[r['section']]=[u,w]
    assert len(charts)==100
    out=here/'audit-modular-resultants.json';out.write_text(json.dumps({'method':'Independent modular Euclidean resultants. Product of distinct primes exceeds the Sylvester-Hadamard upper bound plus the supplied absolute resultant. Each chart records [prime_count, modulus_bits, sign] for the two polynomial pairs. The sign may differ with resultant ordering and the height bound uses absolute values.','records':charts},sort_keys=True,separators=(',',':'))+'\n')
    print('verified_resultants',2*len(charts),'residue_checks',sum(e[0]for z in charts.values() for e in z),hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':main()
