"""Independent terminal-certificate audit. Does not establish predecessor coverage."""
import collections, functools, hashlib, json, pathlib, sys, zlib

packet = pathlib.Path(sys.argv[1])
wire = (packet / "audit/lower-row-mdd/m6-endpoints.evp").read_bytes()
catalogue = (packet / "audit/row-mdd/output/weighted-six-masks.json.zlib").read_bytes()
assert hashlib.sha256(wire).hexdigest() == "23ea036489dffe3250a6a5bf09c871500eb6c72c8e8e88a0450680859fc9487e"
assert hashlib.sha1(b"blob "+str(len(catalogue)).encode()+b"\0"+catalogue).hexdigest() == "540ee3e623efc37503fc6ac08aa28662b31ac6ff"
assert wire[:4] == b"EVP1"
p = 4
def byte():
    global p
    v = wire[p]
    p += 1
    return v

def nat():
    v = shift = 0
    while True:
        x = byte()
        v += (x & 127) << shift
        if x < 128:
            return v
        shift += 7
        assert shift <= 35

nodes = [(0,)*4, (0,)*4]
levels = [[0,1]]
assert nat() == 17
for level in range(1,18):
    previous = levels[-1]
    current = [0]
    for mask in range(1,16):
        n = nat()
        if not n:
            continue
        rows = [[0]*4 for _ in range(n)]
        for d in range(4):
            if not (mask >> d & 1):
                continue
            idx = 0
            for row in rows:
                x = nat()
                idx += (x//2 if x%2 == 0 else -(x//2)-1)
                assert 0 < idx < len(previous)
                row[d] = 32*previous[idx]
            flag = byte()
            assert flag in (0,1)
            if flag == 0:
                for k in range(0,n,2):
                    x = byte()
                    rows[k][d] += x & 15
                    if k+1<n:
                        rows[k+1][d] += x>>4
                    else:
                        assert x>>4 == 0
            else:
                k=-1
                while (x:=nat()):
                    k += 1+(x>>4)
                    assert k<n and x&15
                    rows[k][d] += x&15
        for row in rows:
            assert min(x%32 for x in row if x) == 0
            current.append(len(nodes))
            nodes.append(tuple(row))
    levels.append(current)
roots=[]
for _ in range(nat()):
    level,idx,offset=nat(),nat(),byte()
    assert offset<32 and (idx==0 or level==17)
    assert idx!=0 or offset==0
    roots.append(32*levels[level][idx]+offset)
assert p==len(wire) and len(nodes)==26937 and len(roots)==2763
families=json.loads(zlib.decompress(catalogue))
masks={int(x,16) for key in ("23","24","33") for x in families[key]["physical"]}
masks.update(int(x,16) for family in families["two_spine"] for x in family["masks"])
assert len(masks)==68770
suffix_by_prefix=collections.defaultdict(set)
for m in masks:
    cols=tuple(((m>>j)&1)+2*((m>>(33+j))&1) for j in range(33))
    suffix_by_prefix[cols[:18]].add(cols[18:])
groups=collections.defaultdict(set)
for prefix,suffix in suffix_by_prefix.items():
    groups[(prefix[-2:],tuple(sorted(suffix)))].add(prefix[:-2])
keys=sorted(groups)
assert len(keys)==1180
assert sum(len(groups[k])*len(k[1]) for k in keys)==len(masks)

def floor(w,c):
    return min(w%32,c+1) if w//32 else c+1

classes=[[roots[2*i],roots[2*i+1],0,0] for i in range(1180)]
counts=collections.Counter()
idx=2360
active=[]
for i,(a,b,_,_) in enumerate(classes):
    if floor(a,4)+floor(b,4)>8:
        counts["first_floor"]+=1
    else:
        classes[i][2]=roots[idx]
        idx+=1
        active.append(i)
joined=[]
for i in active:
    a,b,c,_=classes[i]
    lb=8-floor(b,4)
    if floor(c,lb)+floor(b,4)>8:
        counts["west_floor"]+=1
    else:
        classes[i][3]=roots[idx]
        idx+=1
        joined.append(i)
assert idx==len(roots)

def swap(x):
    return ((x&1)<<1)|(x>>1)

# Independent DAG product: minimum spent charge per pair of node IDs.
# Nonnegative costs permit discarding any path already over budget.
def product(a,b,base):
    initial=a%32+b%32
    frontier={(a//32,b//32):initial} if initial<=8 and a//32 and b//32 else {}
    peak=len(frontier)
    total=peak
    for f in base:
        nexts={}
        for (i,j),cost in frontier.items():
            for l,u in enumerate(nodes[i]):
                if not u: continue
                for r,v in enumerate(nodes[j]):
                    if not v or l&swap(r)!=f: continue
                    c=cost+u%32+v%32+2-(l|swap(r)).bit_count()
                    if c>8: continue
                    key=(u//32,v//32)
                    if c<nexts.get(key,9):
                        nexts[key]=c
        frontier=nexts
        peak=max(peak,len(frontier))
        total+=len(frontier)
    assert (1,1) not in frontier
    return peak,total

# Check cost-normalization and inherited occupancy for all endpoint languages.
@functools.lru_cache(None)
def minimum(node):
    if node==1: return 0
    return min(x%32+minimum(x//32) for x in nodes[node] if x)

@functools.lru_cache(None)
def inherits(node, base, right):
    if not base: return node==1
    f=swap(base[0]) if right else base[0]
    return all((d&f)==f and inherits(x//32,base[1:],right)
               for d,x in enumerate(nodes[node]) if x)
peak=total=0
for i,q in enumerate(classes):
    a,b,c,d=q
    f,g=keys[i][0]
    base=tuple(((f>>j)&1)+2*((g>>j)&1) for j in range(17))
    for w,right in [(a,False),(b,True),(c,False),(d,True)]:
        if w:
            assert minimum(w//32)==0
            assert inherits(w//32,base,right)
    if i not in joined: continue
    lb=8-floor(b,4)
    rb=8-floor(c,lb)
    if floor(c,lb)+floor(d,rb)>8:
        counts["east_floor"]+=1
        continue
    counts["product"]+=1
    p,t=product(c,d,base)
    peak=max(peak,p)
    total+=t
assert dict(counts)=={"first_floor":968,"west_floor":21,"east_floor":13,"product":178}
receipt={"scope":"terminal endpoint languages only; predecessor coverage remains unproved",
         "python":sys.version,"wire_sha256":hashlib.sha256(wire).hexdigest(),
         "catalogue_sha256":hashlib.sha256(catalogue).hexdigest(),
         "script_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
         "physical_masks":len(masks),"classes":len(classes),"roots":len(roots),
         "nodes":len(nodes)-2,"outcomes":dict(counts),"peak_product_states":peak,
         "total_product_states":total,"exit":0}
print(json.dumps(receipt,sort_keys=True))
