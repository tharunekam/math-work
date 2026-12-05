from bisect import bisect_left,bisect_right
import json,hashlib
f=[0,1]
for _ in range(240): f.append(f[-1]+f[-2])
def a(s,t):return bool(f[s]%2 or f[t]%2)
def u(s,t):return f[s]+f[t]**2
def D(H,K):
    S=sorted({u(s,t) for s in range(2,2*K+1) for t in range(2,K+1) if a(s,t)})
    return S,{S[j]-x for i,x in enumerate(S) for j in range(i+1,bisect_right(S,x+H))}
T=100
rows={t:[u(s,t) for s in range(2,2*T+5)] for t in range(2,T+1)}
checked=near=equal=nonzero=0
for t in range(7,T+1):
    B=f[t-4]
    for k in range(2,t):
        low=rows[k]
        for s,x in enumerate(rows[t],2):
            checked+=1
            for j in range(bisect_right(low,x-B),bisect_left(low,x+B)):
                b=j+2;d=x-low[j];near+=1
                if d==0:
                    equal+=1;assert (s,b,k) in [(2*t-1,2*t,t-2),(2*t-3,2*t-1,t-2)]
                else:
                    nonzero+=1;assert k==t-2 and b==2*t-2 and d==f[s]
print('near',checked,near,equal,nonzero)
for H in (98,1000,10000,100000,1000000,10000000):
    K=next(t for t in range(7,len(f)) if f[t-4]>H)-1
    S,V=D(H,K)
    assert V==D(H,K+20)[1]
    print('cutoff',H,K,len(S),len(V),hashlib.sha256((','.join(map(str,sorted(V)))+'\n').encode()).hexdigest())
assert all(d in V for d in range(1,98)) and 98 not in V
for m in (2,3,4,5,10,20,50,100,200,500,1000):
    print('block',m,*[next((d for d in range(1,H//(m-1)+1) if (e is None or d%2==e) and all(k*d not in V for k in range(1,m))),None) for e in (None,0)])
