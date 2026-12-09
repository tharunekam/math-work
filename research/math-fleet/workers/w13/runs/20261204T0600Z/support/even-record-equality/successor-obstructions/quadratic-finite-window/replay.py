import json, math, sys
from pathlib import Path
C,k,J,N,M=76388,52,256,360360,12252240
P=json.loads(Path(sys.argv[1]).read_text())
if isinstance(P,dict): P=P['primes']
ps=[p for p in range(2,514) if all(p%d for d in range(2,math.isqrt(p)+1))]
assert [p for p,m,a in P]==ps
for p,m,a in P:
    assert m>4*J and math.gcd(a,m)==1 and 0<a<m
    v=m
    while v%p==0:v//=p
    assert v==1 and (C*a*a+k-N)%math.gcd(M,m)==0
rows=[]
for j in range(1,J+1):
    if j==k:continue
    D=T=1
    for p,m,a in P:
        d=math.gcd(C*a*a+k-j,m)
        assert d<m
        v=0
        while d%p==0:d//=p;D*=p;v+=1
        T*=v+1
    f=2 if j>k and (j-k)%113==0 and math.isqrt((j-k)//113)**2==(j-k)//113 else 1
    b=j+2-int(j>k)
    assert 2**f*T<=b
    rows.append([j,D,f,T,2**f*T,b])
extra=[[521,12],[523,222],[557,157],[569,2]]
for p,a in extra:
    assert p>513 and all(p%d for d in range(2,math.isqrt(p)+1)) and 0<a<p and (C*a*a+1)%p==0
assert rows[49][0]==50 # 51 is row index 50
assert rows[50][:4]==[51,57,1,4]
print(json.dumps({'rows':rows,'extra':extra,'prime_count':len(P),'ties':[r[0] for r in rows if r[4]==r[0]+2],'strict_min':min(r[5]-r[4] for r in rows if r[0]>k)},separators=(',',':')))
