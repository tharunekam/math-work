"""Cross-check the unique geometry implication roster directly against original native choices."""
import base64,collections,hashlib,json,struct,sys,zlib
from pathlib import Path
base=Path(sys.argv[1]);known=Path(sys.argv[2]);N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def plus(x,y):return sum(((x//p+y//p)%3)*p for p in (1,3,9,27,81,243,729))
neg=[plus(x,x) for x in range(N)];rep=[min(x,neg[x]) for x in range(N)]
def key(d,t):return min(d,rep[plus(d,t)],rep[plus(d,neg[t])])*N+t
signed={key(d,t) for d,t in (map(int,l.split()) for l in known.read_text().splitlines())}
claims={}
for line in (base/'unique-roots.tsv').read_text().splitlines():
    a=list(map(int,line.split()));k,n=a[:2];S=a[2:15];q=a[15];common=a[16:16+q];samples=a[16+q];tail=a[17+q:]
    assert len(tail)==7*samples and samples==(n if n<=4 else 0)
    claims[k]=(n,tuple(sorted(S)),set(common),set(tuple(tail[i:i+7]) for i in range(0,len(tail),7)))
active=collections.defaultdict(list)
for l in (base/'rows.tsv').open():
    m,i,*v=map(int,l.split());axes=tuple(v[::2]);keys=tuple(sorted({key(d,t) for d,t in zip(axes,v[1::2])}));assert len(keys)==7
    for k in keys:
        if k in claims:active[k].append((m,i,axes,keys))
edges=[];hist=collections.Counter()
for k,(n,axes,common,samples) in sorted(claims.items()):
    actual=active[k];assert actual and {a for _,_,a,_ in actual}=={axes}
    models={ls for _,_,_,ls in actual};assert len(models)==n and set.intersection(*(set(t) for t in models))==common
    if n<=4:assert models==samples
    for q in sorted(common-{k}-signed):edges.append((k,q))
    hist[n]+=1
data=b''.join(struct.pack('<II',k,q) for k,q in edges);raw=(base/'unique-roots.tsv').read_bytes()
res=dict(condition='Native 7#1352, no second mark selected',histogram=dict(sorted(hist.items())),single_space_roots=len(claims),positive_implications=len(edges),implication_pairs_LE32_sha256=sha(data),implication_pairs_LE32_zlib_base64=base64.b64encode(zlib.compress(data,9)).decode(),signed_rooted_tables_sha256=sha(raw),signed_rooted_tables_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),canonical_fixed=sorted(signed),exact_native_rows_sha256=sha((base/'rows.tsv').read_bytes()),carrier_array_sha256=sha((base/'carriers.u16').read_bytes()),identical_carrier_rerun=(base/'carriers.u16').read_bytes()==(base/'unique-control-carriers.u16').read_bytes())
assert res['identical_carrier_rerun'];(base/'single-space-implications.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print(len(claims),len(edges),res['implication_pairs_LE32_sha256'])
