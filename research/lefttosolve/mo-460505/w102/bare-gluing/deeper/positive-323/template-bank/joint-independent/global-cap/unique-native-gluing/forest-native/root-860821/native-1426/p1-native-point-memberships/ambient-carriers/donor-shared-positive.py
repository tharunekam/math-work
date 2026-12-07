"""Intersect the positive implications from the two exhaustive native donors of D1297=57."""
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
import base64, struct, zlib, hashlib,json
N=2187
def load(p):return json.loads(Path(p).read_bytes())
def digest(v):return hashlib.sha256(v).hexdigest()
def write(f,j):Path(f).write_bytes((json.dumps(j,separators=(',',':'))+'\n').encode())
def inflate(j,k):
    raw=zlib.decompress(base64.b64decode(j[k+'_zlib_base64']))
    assert digest(raw)==j[k+'_sha256'];return raw
def archive(raw):return digest(raw),base64.b64encode(zlib.compress(raw,9)).decode()
@lru_cache(None)
def plus(a,b,s=1):return sum((a//p+s*(b//p))%3*p for p in [1,3,9,27,81,243,729])
neg=[plus(z,z) for z in range(N)];rep=[min(z,neg[z])for z in range(N)]
@lru_cache(None)
def arms(k):
    d,t=divmod(k,N);return {d,rep[plus(d,t)],rep[plus(d,t,-1)]}
def key(d,t):return min(arms(d*N+t))*N+t
def bit(buf,k):return bool(buf[k//8]&(1<<(k%8)))
p=Path('/tmp/w102-jointaudit-1426-exact')
q=Path('/tmp/w102-shortdomain-dec07/disjunction/host-supply')
native_doc=load('two-native-34-physical.json');bits=inflate(native_doc,'native');leftneg=inflate(native_doc,'bitmask')
rightneg=inflate(load(q/'native-physical/all-34.json'),'bitmask')
rootneg=inflate(load('d57-both-physical-native-masks.json'),'bitmask')
signed={key(d,t)for d,t in (map(int,l.split())for l in(p/'known-119.tsv').read_bytes().splitlines())}
commonfixed={key(d,t)for d,t in (map(int,l.split())for l in(q/'exact/known.tsv').read_bytes().splitlines())} if (q/'exact/known.tsv').exists() else set(load(q/'exact/single-space-implications.json')['canonical_fixed'])
fixed_left=signed
fixed_right=commonfixed
marks={m:set(ds)for m,*ds in(list(map(int,l.split()))for l in (p/'marks.tsv').read_bytes().splitlines())}
by=defaultdict(list);rows={};short_source=set();roster=0
for line in (p/'rows.tsv').read_bytes().splitlines():
    m,i,*v=map(int,line.split())
    if not bit(bits,m*8192+i):continue
    roster+=1;axes=tuple(v[::2]);values=frozenset(key(d,t)for d,t in zip(axes,v[1::2]));rows[m,i]=values;assert len(values)==7
    for k in values:
        if k%N and (arms(k)|{rep[k%N]})&marks[m]:
            by[m,k].append(((m,i),values))
assert roster==18186
left=defaultdict(set);witnesses=[]
for (m,k),carriers in sorted(by.items()):
    if bit(leftneg,k)or k in signed:continue
    common=set.intersection(*(set(v)for _,v in carriers))-{k}-signed
    if common:
        for t in common:left[k].add(t)
        witnesses.append([m,k,[i for (_,i),_ in carriers],sorted(common)])
right=defaultdict(set)
right_base=load(q/'exact/single-space-implications.json')
pairs=inflate(right_base,'implication_pairs_LE32')
for a,b in struct.iter_unpack('<II',pairs):right[a].add(b)
shared=set();cross=set();only_left=0;only_right=0;anys=0
for k in sorted(left.keys()|right.keys()):
    if bit(rootneg,k):continue
    la,ra=left.get(k,set()),right.get(k,set())
    if bit(rightneg,k):
        assert not bit(leftneg,k);common=la|fixed_left;only_left+=1
    elif bit(leftneg,k):
        common=ra|fixed_right;only_right+=1
    else:
        common=(la|fixed_left)&(ra|fixed_right);anys+=1
    for t in common:
        if t!=k and t not in (fixed_left&fixed_right):
            shared.add((k,t))
            if not bit(leftneg,k) and not bit(rightneg,k):cross.add((k,t))
strict=set();dups=Counter()
for k,t in shared:
    if bit(rootneg,t):strict.add(k)
    if bit(leftneg,k):dups['only 1352']+=1
    elif bit(rightneg,k):dups['only 1426']+=1
    else:dups['both live']+=1
allpairs=b''.join(struct.pack('<II',a,b)for a,b in sorted(shared));cr=b''.join(struct.pack('<II',a,b)for a,b in sorted(cross))
proof=(json.dumps(witnesses,separators=(',',':'))+'\n').encode()
ls=sorted((a,b)for a,S in left.items()for b in S)
b=b''.join(struct.pack('<II',a,c)for a,c in ls)
facts=dict(condition='Specimen 323 and D1297=57; native mark7 must realize one of rows 1352 and 1426.',antecedent_counts=dict(supported_both=anys,supported_only_1426=only_left,supported_only_1352=only_right),edge_counts_by_antecedent=dups,shared_edges=len(shared),antecedents=len({a for a,b in shared}),both_live_edges=len(cross),fixed_common=sorted(fixed_left&fixed_right),fixed_left_only=sorted(fixed_left-fixed_right),fixed_right_only=sorted(fixed_right-fixed_left),conditional_singleton_refinements=sorted(strict),left_native_1426_rows=roster,left_positive_edges=len(ls),right_positive_edges=len(pairs)//8,right_input_commit='de52d4d1569b6d172341b836783edbfc21e6834c',left_input_commit='18c58577be8c3b51ca03a2b41bdf47bec96174f7',previous_joint_commit='ea836dc40de83b4d03b1eb7f77e2f3fa7e0ec5b1',left_native_sha256=digest(bits),left_mask_sha256=digest(leftneg),right_mask_sha256=digest(rightneg),right_positive_pairs_sha256=digest(pairs),examples=[list(pair)for pair in sorted(cross)[:12]])
for k,raw in [('full_shared_pairs',allpairs),('distinct_open_both_pairs',cr),('left_positive_pairs',b),('left_carrier_records_json',proof)]:
    facts[k+'_sha256'],facts[k+'_zlib_base64']=archive(raw)
write('native-d57-positive-implications.json',facts)
print(roster,len(ls),len(right),len(shared),len(cross),len(strict),dict(dups))
