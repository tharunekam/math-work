"""Direct finite cross-check of mixed-face compatibility and defect transport."""
from itertools import combinations, product
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import time
from datetime import datetime, timezone

ROOT=Path(__file__).resolve().parent


def cube_edges(n):
    return [(v,i) for v in range(1<<n) for i in range(n) if not(v>>i)&1]


def signs(n,mask):
    out=[[0]*n for _ in range(1<<n)]
    for k,(v,i) in enumerate(cube_edges(n)):
        s=1 if(mask>>k)&1 else -1
        out[v][i]=out[v^(1<<i)][i]=s
    return out


def face_table(s):
    n=len(s[0]);F=[]
    for i,j in combinations(range(n),2):
        for x in range(1<<n):
            if x&((1<<i)|(1<<j)):continue
            F.append((i,j,(s[x][i],s[x^(1<<j)][i]),(s[x][j],s[x^(1<<i)][j])))
    return F


def count(s):
    D=0;full=0
    for _,_,a,b in face_table(s):
        if a==b==(1,1):full+=1
        if a==b==(-1,-1):D+=1
        if (a,b)in [((1,1),(-1,-1)),((-1,-1),(1,1))]:D-=1
    return full,D


def core(n,mode):
    if n==1:return [[1],[1]]
    if n==2:
        # A single positive edge, or its complement.
        return signs(2,1 if mode==0 else 14)
    if n==3:
        # Standard odd-face signing with a nonconstant vertex gauge.
        g=[1,-1,1,1,-1,1,1,1]
        s=[[0]*3 for _ in range(8)]
        for v,i in cube_edges(3):
            a=(-1)**((v&((1<<i)-1)).bit_count())*g[v]*g[v^(1<<i)]
            s[v][i]=s[v^(1<<i)][i]=a if mode==0 else -a
        return s
    # Explicit regular Q4 core, with either global sign.
    s=[[0]*4 for _ in range(16)]
    for v in range(16):
        p=((v>>0)^(v>>1))&1;q=((v>>2)^(v>>3))&1
        h=(v&1)^((v>>2)&1)^(p&q)
        kept={q,2+p,(1^q)if h==0 else 2+(1^p)}
        s[v]=[(1 if i in kept else -1)*(1 if mode==0 else -1)for i in range(4)]
    return s


def check(base,blocks):
    n=len(base[0]);ds=[len(s[0])for s in blocks];nn=sum(ds);F=face_table(base)
    for s in blocks:
        for _,_,a,b in face_table(s):assert a[0]*a[1]*b[0]*b[1]==-1
    attained=[set(a for row in s for a in row)for s in blocks]
    predicted=all(not(a[0]==a[1]and b[0]==b[1]and a[0]in attained[i]and b[0]in attained[j])for i,j,a,b in F)
    out=[]
    for v in range(1<<nn):
        coord=[];off=0
        for d in ds:coord.append((v>>off)&((1<<d)-1));off+=d
        x=sum((z.bit_count()%2)<<i for i,z in enumerate(coord))
        row=[]
        for i,z in enumerate(coord):row.extend(base[x][i]*a for a in blocks[i][z])
        out.append(row)
    full,Dp=count(out);assert predicted==(full==0)
    if full:return False
    f,D=count(base);assert f==0
    lam=[Fraction(sum(sum(row)for row in s),len(s))for s in blocks]
    h=[sum(row)for row in base]
    diff=Fraction(0)
    for i in range(n):
        corr=Fraction(sum(h[x]*base[x][i]for x in range(1<<n)),1<<n)
        diff+=(lam[i]-1)*(corr-1)/4
    assert Fraction(Dp,1<<nn)-Fraction(D,1<<n)==diff
    for i,j in combinations(range(n),2):
        if ds[i]>1 and ds[j]>1:assert sum(r[i]*r[j]for r in base)==0
    if D<=0:
        assert Fraction(Dp,1<<nn)<=nn
        if all(l>=1 for l in lam):assert Fraction(Dp,1<<nn)<=Fraction(nn,8)
    return True


if __name__=='__main__':
    start=time.monotonic();tested=0;legal=0
    for mask in range(15):
        H=signs(2,mask)
        for d,e in [(1,2),(2,2),(2,3),(3,4),(4,4)]:
            for a,b in product(range(2),repeat=2):
                legal+=check(H,[core(d,a),core(e,b)]);tested+=1
    selected=0
    for mask in range(0,4096,47):
        H=signs(3,mask)
        if count(H)[0]:continue
        selected+=1
        for ds in [(2,3,1),(1,2,3),(2,2,2)]:
            legal+=check(H,[core(d,(mask>>i)&1)for i,d in enumerate(ds)]);tested+=1
    result={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
            'scope':'Direct finite checks of face compatibility, orthogonality, exact defect transport, and stated bounds in small block products.',
            'product_instances':tested,'compatible_instances':legal,'incompatible_instances':tested-legal,
            'sampled_square_free_Q3_bases':selected,'seconds':time.monotonic()-start,
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/'odd-block-amplification-checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
