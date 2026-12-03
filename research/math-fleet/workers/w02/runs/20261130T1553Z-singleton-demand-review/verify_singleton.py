"""W22 singleton-demand review. Standard-library only, no solver dependency."""
from functools import lru_cache
from itertools import combinations
E=[(0,1),(0,4),(0,6),(0,9),(0,12),(0,13),(0,18),(0,19),(1,2),(1,5),(1,7),(1,16),(1,17),(2,3),(2,6),(2,8),(2,12),(2,14),(2,18),(2,20),(3,4),(3,7),(3,9),(3,13),(3,16),(3,19),(4,5),(4,8),(4,14),(4,17),(4,20),(5,10),(5,11),(5,12),(5,13),(5,15),(6,10),(6,15),(6,16),(6,17),(7,10),(7,11),(7,12),(7,14),(7,15),(8,10),(8,13),(8,15),(8,16),(9,10),(9,14),(9,15),(9,17),(10,18),(10,19),(10,20),(11,16),(11,17),(11,18),(11,19),(11,20),(12,21),(13,21),(14,21),(15,21),(16,21),(17,21),(18,21),(19,21),(20,21)]
N=22; F=(1<<N)-1; A=[0]*N
for u,v in E:
    assert 0<=u<v<N and not A[u]>>v&1
    A[u]|=1<<v;A[v]|=1<<u
assert len(E)==70 and all(not A[u]&A[v] for u,v in E)
# Enumerate independent sets by one-bit deletion, independent of prior recursive enumerator.
I=bytearray(1<<N);I[0]=1; M=[]; ni=1
for s in range(1,1<<N):
    b=s&-s;v=b.bit_length()-1;t=s^b
    if I[t] and not A[v]&t:
        I[s]=1;ni+=1
        if all((s>>w&1) or (s&A[w]) for w in range(N)):M.append(s)
assert ni==2995 and len(M)==81
cover=[14930,22858,35845,44052,52233,259072,598676,761860,864784,897040,1196329,1294337,1462536,1495048,1839938,1896450,2100234,2100242]
assert len(set(cover))==18 and set(cover)<=set(M)
mask=sum(1<<M.index(s) for s in cover)
@lru_cache(None)
def hits(s):return sum(1<<i for i,m in enumerate(M) if m&s)
# Restricted growth enumerator in increasing vertex order; exactly one partition per color permutation.
def four(omit):
    order=[v for v in range(N) if v!=omit]; C=[0]*4
    def rec(i,k):
        if i==len(order):yield tuple(C);return
        v=order[i];b=1<<v
        for j in range(min(k+1,4)):
            if not A[v]&C[j]:
                C[j]|=b;yield from rec(i+1,max(k,j+1));C[j]^=b
    yield from rec(0,0)
assert next(four(-1),None) is None
R=[]; counts=[]; distinct=[]
for v in range(N):
    S=set(); count=0
    for p in four(v):
        assert all(p)
        s=hits(p[0])&hits(p[1])&hits(p[2])&hits(p[3]);assert s&mask
        S.add(s);count+=1
    counts.append(count);distinct.append(len(S));small=[]
    for s in sorted(S,key=lambda s:(s.bit_count(),s)):
        if not any(t&s==t for t in small):small.append(s)
    R.extend(small)
assert sum(counts)==90336 and sum(distinct)==13002 and len(R)==303 and min(counts)>0
print('singleton demands:',sum(counts),'distinct per vertex:',sum(distinct),'minimal:',len(R),'18-cover passes')
# A literal full demand from the prior certificate which this family misses.
old=[[4,2100244,1048841,787168,237568,20482],[3,2099732,417,54282,1843264,196608],[4,2100242,237572,265,525024,1331200],[4,2098144,106516,131081,7170,1851392],[1,2100229,1836000,18,131080,126976],[2,2097317,152584,2882,16,1941504],[3,2098181,6226,1311648,180232,598016],[1,2098181,14930,262560,32776,1785856],[0,2100229,74384,296,4162,2015232],[4,2100233,753668,480,8722,1331200],[4,2100244,1179689,860800,322,53248],[4,2098196,1245313,51210,864,798720],[4,2100229,787424,98320,4106,1204224],[4,2098181,38930,262880,1196296,598016],[4,2099732,131489,99328,20554,1843200],[4,2097569,237572,23562,592,1835008],[2,2099205,46098,1836000,16392,196608],[0,2097317,164872,2882,73744,1855488],[0,2100229,196768,533074,1331464,32768],[0,2100229,928,106512,4170,1982464],[0,2100229,928,4178,180232,1908736],[0,2100229,8912,296,229376,1855490]]
miss=[]
for a,*p in old:
    assert all(s and I[s] for s in p) and sum(p)==F and all(not x&y for x,y in combinations(p,2))
    if not any(all(m&s for j,s in enumerate(p) if j!=a) for m in cover):
        assert p[a].bit_count()>1;miss.append([a,*p])
assert miss
print('missed full demands',len(miss), 'first',miss[0])
# Exact integer branch and bound for <=17 sets; every selected set has capacity <=63.
W={0:11,12:38,15:14,19:36,20:13,21:24,33:25,39:24,40:39,57:11,58:52,75:14,79:38,92:63,96:14,103:25,119:38,121:12,127:25,129:30,139:11,140:14,141:38,165:38,166:25,169:25,176:13,178:38,185:8,187:25,188:1,189:12,197:16,198:9,202:12,203:39,206:12,217:9,218:24,221:2,247:38,251:21,253:25,285:25,294:17}
assert sum(W.values())==1043
C=[sum(1<<i for i,s in enumerate(R) if s>>j&1) for j in range(len(M))]
WM=sum(1<<i for i in W)
@lru_cache(None)
def weight(r):return sum(w for i,w in W.items() if r>>i&1)
assert max(weight(c&WM) for c in C)==63
order=sorted(range(len(R)),key=lambda i:(R[i].bit_count(),-W.get(i,0),i))
nodes=0
@lru_cache(None)
def possible(r,b):
    global nodes
    nodes+=1
    if not r:return True
    if b==0:return False
    v=[c&r for c in C]
    if sum(sorted((weight(x&WM) for x in v),reverse=True)[:b])<weight(r&WM):return False
    used=0; k=0; best=None
    for i in order:
        if r>>i&1:
            if best is None:best=i
            if not R[i]&used:
                used|=R[i];k+=1
                if k>b:return False
    # Deliberately no dominance pruning: branch on every set meeting best.
    return any(possible(r&~v[j],b-1) for j in range(len(M)) if R[best]>>j&1)
assert not possible((1<<len(R))-1,17)
print('17-cover excluded by exact search:',nodes,'states; singleton minimum =18')
# Negative control on the search: 18 exists (we already checked it explicitly), and a one-row
# instance is feasible with budget1 but infeasible with budget0.
assert possible(1,1) and not possible(1,0)
