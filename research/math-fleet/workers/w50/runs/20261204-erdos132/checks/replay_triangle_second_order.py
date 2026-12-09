# Independent dense elimination on the 96 retained leaves. Input: primary stdout.
import sys
from collections import Counter
from itertools import product

def digits(n,p):
    return [(n//p**i)%p for i in range(4)]
def enc(a,p):
    return sum((v%p)*p**i for i,v in enumerate(a))
def prod(a,b,p):
    # polynomial basis 1,i,j,ij; i^2=-1, j^2=1+i
    out=[0]*4
    for k,l in product(range(4),repeat=2):
        i=(k%2)+(l%2);j=(k//2)+(l//2);v=a[k]*b[l]
        for ii in ([i,i+1] if j==2 else [i]):
            out[ii%2+2*(j%2)]+=v*(-1)**(ii//2)
    return [x%p for x in out]
D=[digits(i,3) for i in range(81)]
A=[[enc([x+y for x,y in zip(a,b)],3) for b in D] for a in D]
M=[[enc(prod(a,b,3),3) for b in D] for a in D]
neg=[row.index(0) for row in A]; inv=[0]+[M[i].index(1) for i in range(1,81)]
def sub(a,b):return A[a][neg[b]]
def powf(a,k):
    r=1
    for _ in range(k):r=M[r][a]
    return r
co=[powf(a,9) for a in range(81)]

def rref(rows,n):
    rows=[r[:] for r in rows];piv=[];k=0
    for j in range(n-1,-1,-1):
        v=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if v is None:continue
        rows[k],rows[v]=rows[v],rows[k];rows[k]=[M[inv[rows[k][j]]][x] for x in rows[k]]
        for i in range(len(rows)):
            if i!=k and rows[i][j]:
                c=rows[i][j];rows[i]=[sub(x,M[c][y]) for x,y in zip(rows[i],rows[k])]
        piv.append(j);k+=1
    return piv,rows,any(r[-1] and not any(r[:-1]) for r in rows)
def fixed(j,v,n):
    r=[0]*(n+1);r[j]=1;r[-1]=v;return r

def verify(pts):
    pairs=[];colors=set()
    for i in range(12):
        for j in range(i):
            x=sub(pts[i],pts[j]);y=sub(co[pts[i]],co[pts[j]]);c=M[x][y];colors.add(c)
            dx=[a-b for a,b in zip(D[pts[i]],D[pts[j]])];dy=[a-b for a,b in zip(D[co[pts[i]]],D[co[pts[j]]])]
            q=prod(dx,dy,9);delta=[(a-b)%9 for a,b in zip(D[c],q)];assert all(x%3==0 for x in delta)
            pairs.append((i,j,x,y,c,enc([x//3 for x in delta],3)))
    palette=sorted(colors);L=len(palette);n=L+24
    def ix(i,t):return L+2*i+t
    fixeds=[palette.index(1),ix(0,0),ix(0,1),ix(1,0),ix(1,1)]
    base=[fixed(j,0,n) for j in fixeds]
    for i,j,x,y,c,rhs in pairs:
        r=[0]*(n+1);r[palette.index(c)]=2;r[ix(i,0)]=y;r[ix(i,1)]=x;r[ix(j,0)]=neg[y];r[ix(j,1)]=neg[x];base.append(r)
    piv,rows,bad=rref(base,n);assert not bad and len(piv)==n-1
    free=next(j for j in range(n) if j not in piv);h=[0]*n;h[free]=1
    for j,r in zip(piv,rows):h[j]=neg[r[free]]
    early=h[ix(2,0)]==0
    if early:assert h[ix(2,1)]==0
    else:
        c=M[2][inv[h[ix(2,0)]]];h=[M[c][v] for v in h];assert h[ix(2,1)]==1
    check=[r[:] for r in base]
    for k,(i,j,x,y,c,rhs) in enumerate(pairs,start=5):
        q=M[sub(h[ix(i,0)],h[ix(j,0)])][sub(h[ix(i,1)],h[ix(j,1)])]
        check[k][-1]=q if early else A[q][rhs]
    if not early:check.extend([fixed(ix(2,0),1,n),fixed(ix(2,1),1,n)])
    _,_,bad=rref(check,n);assert bad
    return ('early' if early else 'second',L)

counts=Counter(); seen=set()
for line in open(sys.argv[1]):
    if not line.startswith(('EARLY_QUADRATIC_','SECOND_ORDER_')):continue
    tag,*vals=line.split();pts=list(map(int,vals));assert len(pts)==12 and len(set(pts))==12 and pts[:3]==[0,1,2];assert tuple(pts) not in seen;seen.add(tuple(pts))
    result=verify(pts);assert tag==('EARLY_QUADRATIC_IMPOSSIBLE' if result[0]=='early' else 'SECOND_ORDER_IMPOSSIBLE');counts[result]+=1
assert len(seen)==96
print('Independent dense RREF replay:',sorted(counts.items()))
