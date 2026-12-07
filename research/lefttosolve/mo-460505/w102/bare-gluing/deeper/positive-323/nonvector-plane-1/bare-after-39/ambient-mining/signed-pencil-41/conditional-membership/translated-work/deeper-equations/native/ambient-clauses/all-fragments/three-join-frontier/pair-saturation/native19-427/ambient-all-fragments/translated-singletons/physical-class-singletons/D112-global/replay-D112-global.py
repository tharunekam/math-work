"""Independent scalar replay of every D112 class deduction (run with Python 3.11+).
Usage: python replay-D112-global.py SC_DIR SPECIMEN_323_DIR K.bin flags.bin OUT_DIR
The producer and prerequisite digest checks are in D112-global-class-census.mjs.
OUT_DIR receives the final LSB-first mask and a JSON numerical report.
"""
import array
import base64
import collections
import hashlib
import json
from pathlib import Path
import sys
import zlib

sc, specimen, kpath, fpath, output = map(Path, sys.argv[1:])
output.mkdir(exist_ok=True)
N = 2187
sha = lambda b: hashlib.sha256(b).hexdigest()
def read(p):
    return json.loads(p.read_text())
labels = array.array('I')
blob = kpath.read_bytes()
assert sha(blob) == 'eb5cc3890efe1f5468cdb3ae0f23ac4c229ab86d4582d93ddaad284166c3a926'
labels.frombytes(blob)
if sys.byteorder != 'little':
    labels.byteswap()
flags = fpath.read_bytes()
assert sha(flags) == 'fabd8214c6cd90406748c4ee9d3a54e80eda1af30717d6cd918a623d93471cfe'
assert len(flags) == len(labels) == 3481*N

trits = [tuple(i//3**j%3 for j in range(7)) for i in range(N)]
def plus(x,y):
    return sum((a+b)%3 * 3**i for i,(a,b) in enumerate(zip(trits[x],trits[y])))
negative = [plus(x,x) for x in range(N)]
def axis(x,y):
    z = plus(x,negative[y])
    return min(z,negative[z])
def arms(k):
    d,s = divmod(k,N)
    assert d == axis(d,0) == min(d,axis(d,s),axis(d,negative[s]))
    assert s not in (d,negative[d])
    return [(a,s) for a in {d,axis(d,s),axis(d,negative[s])}]

original = {1:0}
sample = read(specimen/'short-domain/direct-census.json')['sample_record']
for row in sample['specification']:
    pts = [3*int(''.join(map(str,sample['rows'][i])),3)+(sample['phases'][i]+(j==2))%3
           for j,i in enumerate(row)]
    s = plus(pts[0],plus(pts[1],pts[2]))
    for x in pts:
        for y in pts:
            if x != y:
                a = axis(x,y)
                assert original.setdefault(a,s) == s
assert len(original) == 109
roots = read(sc/'D112-four-shorts-polarities.json')['conditional_root']
assert roots == [246581,1651185,1701486,1987983,2114829]
for k in roots:
    for a,s in arms(k):
        assert original.setdefault(a,s) == s

def maskread(doc):
    m = bytearray(zlib.decompress(base64.b64decode(doc['bitmask_zlib_base64'])))
    assert len(m) == doc['uncompressed_bytes'] and sha(m) == doc['bitmask_sha256']
    return m
def block(mask,key):
    for a,s in arms(key):
        j = a*N+s
        mask[j//8] |= 1 << (j%8)
def count(m):
    return sum(b.bit_count() for b in m)
forest = specimen/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634'
mask = maskread(read(sc/'D112-871246.json'))
for k,_rest in [(r[0],r[1:]) for r in read(sc/'D112-translated-518.json')['signed_projection']['rows']]:
    block(mask,k)
assert count(mask)==872798 and sha(mask)=='945acd7b8835969b3e22536032333838ff3472661e981d08e5b43ee5f6c51a48'
bare = maskread(read(forest/'absolute-665319.json'))
mask = bytearray(a|b for a,b in zip(mask,bare))
assert count(mask)==876530
native = read(forest/'conditional-112-after-full-class-census.json')
native_union=mask.copy()
lists=[{r[0] for r in o['denials_of_the_646']} for o in native['orientations']]
assert len(lists)==2 and lists[0]==lists[1] and len(lists[0])==646
for k in lists[0]:block(native_union,k)
assert count(native_union)==878468 and sha(native_union)==native['qualified_sha256']
anchors = read(sc/'D112-anchor33/manifest.json')['canonical_keys']
for k in anchors:block(mask,k)
input_hash = sha(mask)
assert input_hash=='c513d1a368e078253f09833602a29d9e58531753d3d7a901f42a0a2a6b56de4b'

def replay(p):
    D=original.copy()
    for a,s in arms(p['initial_case']):
        assert D.setdefault(a,s)==s
    seen=set()
    counters=collections.Counter()
    for v,t,*args in p['trace']:
        assert 0<=v<len(flags) and v not in seen
        if t=='original':
            assert not args and flags[v]==1
        elif t=='equivalent':
            parent,rep=args
            assert parent in seen and labels[parent]==labels[v]==rep
        elif t=='join':
            a,b=args
            assert a in seen and b in seen and a!=b
            assert a//N==b//N==v//N
            x,y,z=a%N,b%N,v%N
            assert len({x,y,z})==3
            tot=plus(x,plus(y,z))
            assert D.get(axis(x,y))==D.get(axis(y,z))==D.get(axis(x,z))==tot
        else:
            raise ValueError(t)
        counters[t]+=1
        seen.add(v)
    terminal=p['terminal']
    if terminal['type']=='original-exterior':
        v=terminal['vertex']
        assert v in seen and flags[v]==2
    else:
        assert terminal['type']=='28-inside'
        vs=terminal['vertices']
        assert len(vs)==len(set(vs))==28
        assert all(v in seen and v//N==terminal['mark'] for v in vs)
    assert p['audit']==dict(original_members=counters['original'],signed_joins=counters['join'],
                            equivalence_transfers=counters['equivalent'],terminal=terminal['type'])
    counters[terminal['type']]+=1
    return counters

rawfiles={p.name:p.read_bytes() for p in (sc/'D112-global').glob('axis*.json')}
archive=read(sc/'D112-global/D112-late-certificates.json')
late=zlib.decompress(base64.b64decode(archive['zlib_base64']))
assert len(late)==archive['uncompressed_bytes'] and sha(late)==archive['sha256']
lines=late.splitlines(keepends=True)
assert len(lines)==len(archive['files'])==len(set(archive['files']))
for name,raw in zip(archive['files'],lines):
    assert rawfiles.setdefault(name,raw)==raw
files=sorted(rawfiles)
keys=set()
covered=set()
sumrows=collections.Counter()
steps=collections.Counter()
summary=[]
for name in files:
    raw=rawfiles[name]
    j=json.loads(raw)
    if 'proofs' not in j:
        raise ValueError('unexpected shard '+name)
    lo,hi=j['canonical_axis_range']
    assert all(x not in covered for x in range(lo,hi+1))
    covered.update(range(lo,hi+1))
    assert j['input_sha256']==input_hash and j['condition']=='D112=1637'
    assert j['new_families']==len(j['proofs'])
    assert j['tested_singletons']==j['new_families']+len(j['bounded_cases'])+j['unclassified_at_fixed_point']
    total=collections.Counter()
    for p in j['proofs']:
        h=p['initial_case']
        assert h not in keys and lo<=h//N<=hi
        total.update(replay(p))
        keys.add(h)
    for k in ('tested_singletons','no_original_trigger','examined_at_mark33','held_named_root','unclassified_at_fixed_point','new_families'):
        sumrows[k]+=j[k]
    sumrows['budget_limited']+=len(j['bounded_cases'])
    summary.append(dict(file=name,sha256=sha(raw),counts=dict(total)))
    steps.update(total)
for h in keys:
    block(mask,h)
before_native=count(mask)
final=bytearray(a|b for a,b in zip(mask,native_union))
result=dict(condition='D112=1637 in original rooted specimen 323',precursor_sha256=input_hash,
            covered_ranges=len(files),unchecked_numerical_axes=[x for x in range(1,1458) if x not in covered and x==axis(x,0)],
            census=dict(sumrows),trace_validation=dict(steps),anchor_families=len(anchors),
            other_native_families=len(lists[0]),new_census_family_keys=len(keys),
            native_and_new_census_common_keys=len(lists[0]&keys),
            conditional_with_census=count(mask),conditional_with_census_and_native=count(final),
            sha256=sha(final),bytes=len(final),files=summary)
with (output/'D112-conditional-complete-census.json').open('w') as f:
    json.dump({**{k:v for k,v in result.items() if k!='files'},'bitmask_zlib_base64':base64.b64encode(zlib.compress(final,9)).decode()},f,separators=(',',':'))
    f.write('\n')
(output/'D112-independent-replay.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='files'},indent=2))
