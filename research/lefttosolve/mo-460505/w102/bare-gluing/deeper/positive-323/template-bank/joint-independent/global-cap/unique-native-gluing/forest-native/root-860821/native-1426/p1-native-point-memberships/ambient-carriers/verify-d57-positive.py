"""Validate each positive implication against actual 13-direction native tables under both donors."""
from pathlib import Path
from collections import defaultdict
import base64,hashlib,struct,json,zlib
from functools import lru_cache
N=2187
L=Path('/tmp/w102-jointaudit-1426-exact')
R=Path('/tmp/w102-shortdomain-dec07/disjunction/host-supply')
def doc(p):return json.loads(Path(p).read_bytes())
def unpack(j,k):
    x=zlib.decompress(base64.b64decode(j[k+'_zlib_base64']))
    assert hashlib.sha256(x).hexdigest()==j[k+'_sha256']
    return x
def bit(raw,k):return bool(raw[k>>3]&(1<<(k%8)))
@lru_cache(None)
def add(x,y,s):
    z=0
    for w in [1,3,9,27,81,243,729]:
        dx=x//w%3;dy=y//w%3;z+=(dx+s*dy)%3*w
    return z
def rep(x):return min(x,add(x,x,1))
def arms(d,t):return {d,rep(add(d,t,1)),rep(add(d,t,-1))}
def key(d,t):return min(arms(d,t))*N+t
J=doc('native-d57-positive-implications.json')
LS=doc('two-native-34-physical.json');RS=doc(R/'native-physical/all-34.json')
bits=unpack(LS,'native');lmask=unpack(LS,'bitmask');rmask=unpack(RS,'bitmask')
marks={m:set(ds) for m,*ds in (tuple(map(int,s.split()))for s in(L/'marks.tsv').read_bytes().splitlines())}
tab={};left=defaultdict(set);right=defaultdict(set)
for line in (L/'rows.tsv').read_bytes().splitlines():
    m,i,*v=map(int,line.split())
    if bit(bits,m*8192+i):tab[m,i]=dict(zip(v[::2],v[1::2]))
offered=defaultdict(set)
for (m,i),table in tab.items():
    for d,t in table.items():
        if t:offered[m,key(d,t)].add(i)
for m,k,ids,cons in json.loads(unpack(J,'left_carrier_records_json')):
    d,t=divmod(k,N);assert t and (arms(d,t)|{rep(t)})&marks[m]
    assert set(ids)==offered[m,k] and ids
    for q in cons:
        a,b=divmod(q,N)
        assert all(tab[m,i].get(a)==b for i in ids)
        left[k].add(q)
rj=doc(R/'exact/single-space-implications.json')
for a,b in struct.iter_unpack('<II',unpack(rj,'implication_pairs_LE32')):right[a].add(b)
base=set(J['fixed_common']);lp=base|set(J['fixed_left_only']);rp=base|set(J['fixed_right_only'])
assert {key(d,t)for d,t in (map(int,l.split())for l in (L/'known-119.tsv').read_bytes().splitlines())}==lp
assert set(rj['canonical_fixed'])==rp
cert=set(struct.iter_unpack('<II',unpack(J,'full_shared_pairs')))
both=set()
for x,y in cert:
    assert not (bit(lmask,x) and bit(rmask,x))
    assert bit(lmask,x) or y in lp or y in left[x]
    assert bit(rmask,x) or y in rp or y in right[x]
    if not (bit(lmask,x) or bit(rmask,x)):both.add((x,y))
assert both==set(struct.iter_unpack('<II',unpack(J,'distinct_open_both_pairs')))
print('accepted both alternatives independently for',len(cert),'signed consequences from',len({a for a,b in cert}),'antecedents;',len(both),'have an antecedent open on both donors')
receipt={'source_pairs_sha256':J['full_shared_pairs_sha256'],'verified':len(cert),'distinct_antecedents':len({x for x,y in cert}),'open_both':len(both),'conditional_fixed_1426_full_native_rows_scanned':len(tab),'positive_witness_records_checked':len(json.loads(unpack(J,'left_carrier_records_json')))}
Path('d57-positive-verification.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
