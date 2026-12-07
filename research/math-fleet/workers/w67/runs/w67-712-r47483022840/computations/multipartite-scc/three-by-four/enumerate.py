from itertools import combinations,permutations
import sys,json
n=int(sys.argv[1]);tri=list(combinations(range(3+n),3))
def permute(mask,p):return sum(((mask>>p[i])&1)<<i for i in range(3))
def enc(S):return sum(1<<i for i in S)
out=[];perms=list(permutations(range(3)))
for cols in combinations(range(1,7),n):
    encs={enc(permute(x,p)for x in cols)for p in perms}
    if min(encs)!=enc(cols):continue
    left=[sum(1<<j for j,col in enumerate(cols)if col>>i&1)for i in range(3)]
    right=[7^col for col in cols];rows=[s<<3 for s in left]+right
    reach=[r|1<<i for i,r in enumerate(rows)]
    for k in range(n+3):
        for i in range(n+3):
            if reach[i]>>k&1:reach[i]|=reach[k]
    if reach!=[(1<<(3+n))-1]*(3+n):continue
    squares=[]
    for a,b in combinations(range(3),2):
        for j,k in combinations(range(n),2):
            if bool(left[a]>>j&1)==bool(left[b]>>k&1)!=bool(left[a]>>k&1)==bool(left[b]>>j&1):
                quad=(a,b,j+3,k+3);squares.append([tri.index(x)for x in combinations(quad,3)])
    hits={0}
    for clause in squares:
        new={s|1<<f for s in hits for f in clause}
        minimal=[]
        for x in sorted(new,key=int.bit_count):
            if not any(y&x==y for y in minimal):minimal.append(x)
        hits=set(minimal)
    covers=[[j for j in range(len(tri))if h>>j&1]for h in sorted(hits)]
    out.append(dict(code=enc(cols),orbit=len(encs),columns=cols,left=left,right=right,squares=squares,covers=covers))
print(json.dumps(out))
