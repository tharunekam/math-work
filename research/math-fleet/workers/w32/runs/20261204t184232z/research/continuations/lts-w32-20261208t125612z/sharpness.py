import math,json,collections

def mul(z,t): return (z[0]*t[0]-z[1]*t[1],z[0]*t[1]+z[1]*t[0])
def N(z): return z[0]**2+z[1]**2
def sub(z,t): return (z[0]-t[0],z[1]-t[1])
def conj(z): return (z[0],-z[1])
def smul(j,z): return (j*z[0],j*z[1])
def sfactors(n,primes):
    out=[]
    for p in primes:
        if p*p>n: break
        if n%p==0:
            n//=p
            if n%p==0: return None
            out.append(p)
    if n>1: out.append(n)
    return out

def sieve(L):
    b=bytearray([1])*(L+1);b[0]=b[1]=0
    for p in range(2,math.isqrt(L)+1):
        if b[p]: b[p*p::p]=bytes((L-p*p)//p+1)
    return [p for p in range(2,L+1) if b[p]]

def run(limit):
    ps=sieve(10*limit+2);count=0;palhist=collections.Counter();minratio=None;last=None;first=None
    for k in range(1,limit+1):
        w=(10*k,1);delta=(5*k,5*k+1); W=N(w);D=N(delta);T=2*D
        wf=sfactors(W,ps);df=sfactors(D,ps)
        if wf is None or df is None:continue
        assert math.gcd(W,D)==1 and all(p%4==1 for p in wf+df)
        a=mul(conj(w),delta);v=mul(delta,(1,1));y=(1-10*k,1)
        b=mul(mul(w,conj(delta)),v);c=mul(mul(w,delta),y);e=mul(w,conj(delta))
        A=[a,smul(2,a),smul(3,a),mul((0,1),a),mul((0,-1),a)]
        B=[b,c,smul(-1,a),smul(-2,a),e]
        assert len(set(A+B))==10
        assert N(v)==T and 0<N(y)<=T
        q=W*D
        assert all(N(z)%q==0 and 0<N(z)//q<=T for z in A+B)
        K={N(sub(z,t)) for z in A for t in B}
        assert N(sub(a,b))==N(sub(a,c))==D*(W*W+4)
        assert math.gcd(N(sub(a,e)),q)==1 and math.gcd(*K)==1
        assert 4*W*D<=4*T*T # weak threshold check, not a tight constant
        assert 4*W*D>T*T # ratio d/T^2 > 1/4
        count+=1;palhist[len(K)]+=1
        rec=dict(k=k,W=W,D=D,T=T,d=W*D,ratio_num=W,ratio_den=4*D,palette=len(K),gcd=math.gcd(*K),W_factors=wf,D_factors=df,collision=N(sub(a,b)))
        if first is None:first=rec
        last=rec
    return dict(limit=limit,squarefree_cases=count,mixed_pairs=25*count,palette_histogram=dict(sorted(palhist.items())),first=first,last=last)

if __name__=='__main__': print(json.dumps(run(5000),indent=2))
