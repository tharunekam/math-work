"""Check every potentially maximal signed parity quotient by exact ghosts."""
import math
N=79
par=[1]+[0]*N
for w in range(1,10):
    for i in range(w,N+1):par[i]^=par[i-w]
def check(k,c):
    f=[0]*(N+1);f[0]=f[1]=1;f[2*k]=c;f[2*k+1]=-c
    g=[0]*(N+1)
    for n in range(1,N+1):g[n]=n*f[n]-sum(f[j]*g[n-j] for j in (1,2*k,2*k+1) if j<n)
    a=[1]+[0]*N;v=[0]*(N+1);highest=0
    def walk(n):
        nonlocal highest
        pre=-sum(a[i]*v[n-i] for i in range(1,n))
        for val in ((1,-1) if par[n] else (0,)):
            a[n]=val;v[n]=pre+n*val
            if math.gcd(n,210)==1 and g[n]!=v[n]:continue
            highest=max(highest,n)
            if n<N:walk(n+1)
    walk(1)
    return highest
for k in range(1,22):
    print(k,check(k,-1),check(k,1),flush=True)
