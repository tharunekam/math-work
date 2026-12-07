"""Independent exact checks of the four-cycle polynomial certificate and its catalogue geometry."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import gzip,json,sys
cert,strong,geometry,ordinary,directions=map(Path,sys.argv[1:6])
assert sha256(ordinary.read_bytes()).hexdigest()=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'
assert sha256(directions.read_bytes()).hexdigest()=='6cacfac29bba7fade504426a66af7f4a95d1d28c7e8b2915d194fe313e62d634'
def vertices(order):
    # Fractional cumulative coordinates are nondecreasing in this order.
    rank={v:i for i,v in enumerate(order)}
    shift=[0]+[int(rank[j]<rank[j-1])for j in range(1,4)]
    v=[]
    for k in range(5):
        tails=[int(rank[j]>=k)for j in range(4)]
        vals=[tails[0]]+[tails[j]-tails[j-1]+shift[j] for j in range(1,4)]
        assert all(x in (0,1)for x in vals)
        v.append((1,*vals))
    return v

def det(M):
    if not M:return 1
    return sum((-1)**k*M[0][k]*det([r[:k]+r[k+1:]for r in M[1:]])for k in range(len(M)))

def direct_polars(t,variance,missing):
    # Coordinates are linear forms in the five barycentric variables.
    time,A,B,C,D=map(tuple,zip(*t))
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    active=tuple(v[0]-sum(v[1:])for v in t)
    assert max(active)<=0 or min(active)>=0
    terms=[(-1,time,time,time),(missing,A,B,D)]
    for tail,head in [(A,B),(B,C),(C,D),(D,A)]:
        residual=sub(time,head)
        assert min(residual)>=0
        terms.append((variance,tail,residual,residual))
    if min(active)>=0:terms.append((1,active,active,active))
    co=[]
    for q in combinations_with_replacement(range(5),3):
        co.append(sum(c*u[i]*v[j]*w[k]for i,j,k in permutations(q) for c,u,v,w in terms))
    return co
def bisect(t):
    pairs=list(combinations(range(5),2))
    i,j=max(pairs,key=lambda q:sum((x-y)**2 for x,y in zip(t[q[0]],t[q[1]])))
    scaled=[tuple(2*x for x in p) for p in t]
    mid=tuple(x+y for x,y in zip(t[i],t[j]))
    left=scaled[:];right=scaled[:];left[i]=mid;right[j]=mid
    return left,right
def replay(data,variance,missing):
    assert [tuple(a['order'])for a in data['certificates']]==list(permutations(range(4)))
    hist=Counter();positives=Counter();totalvolume=Q(0);tested=0
    for line in data['certificates']:
        simplex=vertices(line['order'])
        volume=abs(det([[s[j]-simplex[0][j] for j in range(1,5)]for s in simplex[1:]]))
        assert volume==1
        totalvolume+=Q(volume,24)
        leaves={w:(d,m)for w,d,m in line['leaves']}
        assert len(leaves)==len(line['leaves']) and sum(Q(1,2**len(w))for w in leaves)==1
        for word,(depth,smallest) in leaves.items():
            assert len(word)==depth and all(word[:k] not in leaves for k in range(len(word)))
            v=simplex
            for b in word:v=bisect(v)[int(b)]
            vals=direct_polars(v,variance,missing);tested+=len(vals)
            assert min(vals)==smallest and smallest>=0
            hist[depth]+=1;positives[smallest]+=1
    assert totalvolume==1 and tested==35*data['leaves'] and sum(hist.values())==data['leaves']
    return dict(variance_coefficient=variance,missing_face_coefficient=missing,simplexes=24,normalized_volume=str(totalvolume),leaf_depths=dict(hist),leaf_minima=dict(positives),exact_leaf_polars=tested)
strongdata=json.loads(strong.read_text());assert [s['coefficient'] for s in strongdata]==[6,2]
families=[replay(json.loads(cert.read_text()),4,8)]+[replay(sc,3,sc['coefficient'])for sc in strongdata]
assert [sc['exact_leaf_polars']for sc in families]==[1260,1260,3500]

def bits(mask):
    while mask:
        bit=mask&-mask;yield bit.bit_length()-1;mask-=bit
def scc(row,mask):
    allowed=list(bits(mask));reach=[0]*18
    for x in allowed:reach[x]=(row[x]&mask)|(1<<x)
    for k in allowed:
        for i in allowed:
            if reach[i]>>k&1:reach[i]|=reach[k]
    parts=[]
    while mask:
        x=next(bits(mask))
        part=sum(1<<i for i in bits(reach[x])if reach[i]>>x&1)
        assert part and (part&mask)==part
        parts.append(part);mask^=part
    # Independently check existence of reverse topological order.
    pending=parts[:];done=0
    while pending:
        nxt=next(p for p in pending if all((row[i] & sum(pending) & ~p)==0 for i in bits(p)))
        done+=nxt;pending.remove(nxt)
    return parts
full=(1<<18)-1;words=ordinary.read_text().splitlines();triples=list(combinations(range(18),3))
expected={int(x[0]):tuple(x[1:])for x in json.loads(geometry.read_text())['cycles']};observed={}
stats=Counter();block_hist=Counter()
with gzip.open(directions,'rt') as f:
    for label,line in enumerate(f):
        model,*row=map(int,line.split());assert len(row)==18
        stats['orientations']+=1
        incoming=[0]*18
        for i,r in enumerate(row):
            for j in bits(r):incoming[j]|=1<<i
        blanks=[full&~(row[i]|incoming[i])for i in range(18)]
        pieces=sorted(set(blanks))
        if sum(p.bit_count()for p in pieces)!=18:continue
        if any(not (p>>v&1) or blanks[v]!=p for p in pieces for v in bits(p)):continue
        assert len(pieces)==3 and all(p.bit_count()==6 for p in pieces)
        stats['tripartite']+=1
        unions=[scc(row,a|b)for a,b in combinations(pieces,2)]
        nontrivial=[p for parts in unions for p in parts if p.bit_count()>1]
        if not nontrivial:continue
        assert len(nontrivial)==1 and nontrivial[0].bit_count()==4
        q=nontrivial[0]
        assert all((row[i]&q).bit_count()==1 and (incoming[i]&q).bit_count()==1 for i in bits(q))
        missing=[]
        for tri,old in zip(triples,words[model],strict=True):
            mask=sum(1<<v for v in tri)
            accepted=any(not (blanks[tri[0]]>>v&1) for v in tri) and all((row[v]&mask).bit_count()<2 for v in tri)
            assert accepted or old=='0'
            if accepted and old=='0':missing.append(mask)
        assert len(missing)==1 and missing[0]&q==missing[0]
        c,=bits(q^missing[0]);a,=bits(q&blanks[c]&~(1<<c))
        b,=bits(q&row[a]);d,=bits(q&incoming[a])
        assert row[b]>>c&1 and row[c]>>d&1
        observed[label]=(model,a,b,c,d)
        block_hist.update(tuple(sorted(p.bit_count()for p in parts))for parts in unions)
assert observed==expected and len(observed)==254 and stats=={'orientations':32891,'tripartite':14718}
print(json.dumps(dict(coefficient_method='direct triple products of linear barycentric forms',
    certificate_families=families,orientation_counts=dict(stats),single_square_orientations=len(observed),
    heavy_pair_union_block_sizes={' '.join(map(str,k)):n for k,n in block_hist.items()},
    inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in [cert,strong,geometry,ordinary,directions]}),indent=2))
