"""Single ordinary-integer congruence for differential uniformity at most four."""
from collections import Counter

def arithmetic_defect(n,d):
    q=1<<n;N=q-1;M=q**3;mask=M-1
    index=[0]+[1+(i-1)%N for i in range(1,2*q)]
    stride=2*q-1
    width=n+1  # 8(n+1) bits exceed the 8n-bit maximum unreduced convolution coefficient.
    def packed(f):
        digits=bytearray(width*(stride*(q-1)+q))
        for (i,j),c in f.items():
            k=width*(i+stride*j)
            digits[k:k+width]=(c&mask).to_bytes(width,'little')
        return int.from_bytes(digits,'little')
    def times(f,g):
        if not f or not g: return {}
        a=packed(f);b=a if f is g else packed(g)
        raw=(a*b).to_bytes(width*stride*stride,'little')
        out={}
        for j in range(stride):
            for i in range(stride):
                k=width*(i+stride*j)
                v=int.from_bytes(raw[k:k+width],'little')&mask
                if v:
                    key=(index[i],index[j]);out[key]=(out.get(key,0)+v)&mask
        return {k:v for k,v in out.items() if v}
    def power(f,e):
        u={(0,0):1}
        while e:
            if e&1:u=times(u,f)
            e>>=1
            if e:f=times(f,f)
        return u
    def fold(i):return 0 if i==0 else 1+(i-1)%N
    # This binary lift differs from the ordinary integer formula by 2 times a polynomial.
    D=Counter()
    for s in range(d):
        if s&d==s:D[fold(s)]+=1
    P={}
    for s,v in D.items():
        P[s,0]=(P.get((s,0),0)+v)&mask
        P[0,s]=(P.get((0,s),0)-v)&mask
    H=power({k:v for k,v in P.items() if v},N*M)
    w=[q]+[0]*(N-1)+[N]
    V=Counter({(0,0):q})
    for (s,t),v in H.items():V[s,0]=(V[s,0]-w[t]*v)&mask
    U=V.copy();W=V.copy();U[0,0]=(U[0,0]-2)&mask;W[0,0]=(W[0,0]-4)&mask
    return sum(w[s]*v for (s,t),v in times(U,W).items())&mask

def direct(n,d):
    p={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011}[n]
    q=1<<n
    def product(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a>=q:a^=p
        return z
    def power(a,e):
        z=1
        while e:
            if e&1:z=product(z,a)
            a=product(a,a);e>>=1
        return z
    f=[power(x,d) for x in range(q)]
    counts=Counter(f[x]^f[x^1] for x in range(q))
    return sum(m*(m-2)*(m-4) for m in counts.values()),max(counts.values())

if __name__=='__main__':
    for n,ds in [(2,range(1,12)),(3,range(1,15)),(4,range(1,17)),(5,[1,3,5,7,11,13,17,19,23,29]),(6,[3,5,7,11,13,19,23]),(7,[3,5,7,13])]:
        distinct={}
        for d in ds:
            val=arithmetic_defect(n,d);expected,delta=direct(n,d)
            assert val==expected and ((val==0)==(delta<=4)),(n,d,val,expected,delta)
            distinct.setdefault(val,(d,delta))
        print(n,len(ds),'distinct exact defects',sorted((v,*w) for v,w in distinct.items()),flush=True)
