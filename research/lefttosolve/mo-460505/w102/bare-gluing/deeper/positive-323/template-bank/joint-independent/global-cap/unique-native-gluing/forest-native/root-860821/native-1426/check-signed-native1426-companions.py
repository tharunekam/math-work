"""Replay the stored conditional signed contradictions in the original ternary coordinates."""
import argparse
import base64
import hashlib
import itertools
import json
import struct
import zlib
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

N = 2187

def digest(buffer):
    return hashlib.sha256(buffer).hexdigest()

@lru_cache(None)
def neg(x):
    return sum((-n % 3) * 3**i for i, n in enumerate(digits(x)))

def digits(n):
    for _ in range(7):
        n, x = divmod(n, 3)
        yield x

@lru_cache(maxsize=65000)
def plus(x, y):
    return sum(((a+b) % 3) * 3**i for i, (a,b) in enumerate(zip(digits(x),digits(y))))

def representative(x):
    return min(x, neg(x))

@lru_cache(maxsize=65000)
def arms(d,t):
    return (representative(d), representative(plus(d,t)), representative(plus(d,neg(t))))

def key(d,t):
    return N*min(arms(d,t))+t

def decode_code(c):
    return key(*divmod(c,N))

def scalar_catalogue(data):
    labels = [sum(v * 3**(5-i) for i,v in enumerate(row)) for row in data['rows']]
    values = {1:0}
    for tri in data['specification']:
        pp = [labels[v]*3+(data['phases'][v]+int(i==2))%3 for i,v in enumerate(tri)]
        total = plus(pp[0],plus(pp[1], pp[2]))
        for x,y in itertools.combinations(pp,2):
            d=representative(plus(x,neg(y)))
            assert d not in values or values[d]==total
            values[d]=total
    assert len(values)==109
    return set(key(d,t) for d,t in values.items())

def read_bank(data, wanted):
    packed=zlib.decompress(base64.b64decode(data['grouped_zlib_base64']))
    assert digest(packed)==data['grouped_sha256']
    pos=0
    selected={}
    for support in range(36):
        observed, geometries=struct.unpack_from('<BH',packed,pos);pos+=3
        assert observed==support
        for _ in range(geometries):
            *axes,rows=struct.unpack_from('<14H',packed,pos);pos+=28
            for _ in range(rows):
                idx,h1,h2,h3,colors=struct.unpack_from('<HBBBI',packed,pos);pos+=9
                if (support,idx) not in wanted: continue
                sums=[0]
                for arm in (h1,h2,h3):
                    v=axes[arm&15]; sums.append(neg(v) if arm&16 else v)
                selected[support,idx]=set(key(d,sums[(colors>>(2*i))&3]) for i,d in enumerate(axes))
    assert pos==len(packed) and set(selected)==wanted
    return selected

def naturals(data):
    value=shift=0
    for b in data:
        value|=(b&127)<<shift
        if b<128:
            yield value
            value=shift=0
        else:
            shift+=7
            assert shift<=28
    assert shift==0

def decode_rows(src, obj):
    if src=='p3':
        for a in obj['records']: yield a[:2]
        return
    r=iter(naturals(base64.b64decode(obj.get('packed_base64') or obj['leb128_base64'])))
    if src=='old':
        dictionary=list(itertools.accumulate(next(r) for _ in range(next(r))))
        prev=[]
        for _ in range(obj['clauses']):
            n,m=next(r),next(r)
            v=prev[:n]
            for _ in range(m): v.append((v[-1] if v else 0)+next(r))
            yield [dictionary[i] for i in v]
            prev=v
    elif src=='triangles':
        def seq(): return [next(r) for _ in range(next(r))]
        for _ in range(next(r)):
            yield seq()
            next(r)
            for _ in range(2*next(r)): next(r)
            next(r);next(r);seq();seq()
            for _ in range(5*next(r)): next(r)
    elif src=='p0':
        a=0
        for dx in r:
            a+=dx;b=0
            for _ in range(next(r)):
                b+=next(r)
                yield [a,b]
    else:
        a=b=0
        for dx in r:
            a+=dx
            b=(0 if dx else b)+next(r)
            yield [a,b]
    assert next(r,None) is None

def main():
    import subprocess
    import sys
    source, output = map(Path, sys.argv[1:3])
    cache = Path(sys.argv[3]) if len(sys.argv)>3 else None
    case = json.loads(source.read_bytes())
    pins = {"bank":["29404cd6ed5e1e34980068ddb9c6af26f12ac82e","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"],"rootmask":["dc1a031e07af9e86910d335c42684c9e24fca916","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/native1426-full-signed-mask.json"],"bare":["17351369f123a1fc65d355cdb2798e9b396d1c50","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665409.json"],"lost":["b6bae770e2f3a073c56a769e141d13af4f28c081","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/native19-first-90-last-carriers.json"],"right":["a522992e54b880cbaffc7fbf10cd10da59ab8d46","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/full-signed-d393-1553757.json"],"dual":["2b605e79a99d9b89da8eb35afcc0b8a8d85c92f6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/d1297-57-two-donor-10310.json"]}
    def pinned(name, pin, path):
        if cache is not None and (cache/(name+'.json')).is_file():
            return (cache/(name+'.json')).read_bytes()
        return subprocess.check_output(['git','show',pin+':'+path])
    files = {name: json.loads(pinned(name, *where)) for name, where in pins.items()}
    def mask(doc):
        return bytearray(zlib.decompress(base64.b64decode(doc['bitmask_zlib_base64'])))
    def test(buf, k):
        return bool(buf[k >> 3] & (1 << (k % 8)))
    def insert(buf, k):
        d,t = divmod(k,N)
        for a in set(arms(d,t)):
            u=N*a+t;buf[u >> 3] |= 1 << (u%8)
    left=mask(files['rootmask']);bare=mask(files['bare']);right=mask(files['right']);dual=mask(files['dual'])
    assert digest(left)=='3b7125da3ad745a284c9ef6623a6ef2059fb74518646eb15755eda2c2d837aaf'
    assert digest(bare)=='371210462841d602cd2e04b4fbfa860d66f19fe9116ff0331eb199a24faa12c6'
    assert digest(right)=='672be4e446299f63f45be6e4bc2f1686f33d6f8792f363f2a245ce947d3a342f'
    assert digest(dual)==files['dual']['final_raw_sha256']
    insert(right,324*N+58)
    left=bytearray(x|y for x,y in zip(left,bare))
    for row in files['lost']['absences']: insert(left,row['key'])
    for k in files['lost']['strict_new_d57_keys']: insert(dual,k)
    assert digest(left)==case['input_qualified_sha256'] and digest(dual)==files['lost']['new_d57_sha256']
    rows=['010000','000010','211222','001000','100000','011111','000000','000100','000001']
    spec='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split()
    data={'rows':[list(map(int,r)) for r in rows],'phases':[2,2,0,2,0,1,0,0,1],'specification':[list(map(int,r)) for r in spec]}
    primary=read_bank(files['bank'],{(7,1426)})[7,1426]|scalar_catalogue(data)
    docs={}
    for name, r in case['premises'].items():
        raw=pinned(name,r['commit'],r['path'])
        assert digest(raw)==r['sha256'], name
        docs[name]=json.loads(raw)
    wants=defaultdict(set)
    for row in case['physical_proofs']:
        why=row['rule']['reason']
        if why[0]=='clause': wants[why[1]].add(why[2])
    clauses={};counts={}
    for tag in case['checked_signed_clause_counts']:
        stream=docs['old']['separate_later_clauses']['literal_sets'] if tag=='later' else decode_rows(tag,docs[tag])
        n=0
        for i, lits in enumerate(stream):
            n+=1
            if i in wants[tag]: clauses[tag,i]=set(lits)
        counts[tag]=n
    assert counts==case['checked_signed_clause_counts']
    wing=base64.b64decode(docs['wing']['raw_records_base64']); sig=base64.b64decode(docs['signed']['records_base64']); e=docs['edges']['edges']
    all_keys=[];general=[];steps=Counter();kinds=Counter()
    for row in case['physical_proofs']:
        k=row['k'];all_keys.append(k);d,t=divmod(k,N)
        assert k==key(d,t) and set(row['arms'])==set(arms(d,t)) and not test(left,k)
        assert all(not test(left,N*a+t) for a in set(arms(d,t)))
        known=primary|{k}
        for a,b,src,i in row['rule']['edges']:
            assert a in known and b not in known
            if src=='physical_edges':
                old, targets=e[i]
                assert a==decode_code(old) and b in {decode_code(z) for z in targets}
            elif src=='four_shorts':
                assert a==struct.unpack_from('<I',wing,23*i)[0] and b in {N*d for d in struct.unpack_from('<4H',wing,23*i+13)}
            else:
                assert src=='signed_successors' and (a,b)==struct.unpack_from('<II',sig,18*i)
            known.add(b);steps[src]+=1
        why=row['rule']['reason'];kinds[why[0]]+=1
        if why[0]=='fixed 1426 signed negative': assert why[1] in known and test(left,why[1])
        elif why[0]=='short cap':
            a,b,c=why[1:];assert len({a,b,c})==3 and {N*a,N*b,N*c}<=known
            assert c in {representative(plus(a,b)),representative(plus(a,neg(b)))}
        elif why[0]=='clause': assert set(why[3])==clauses[why[1],why[2]] and set(why[3])<=known
        else: raise ValueError(why)
        other=[test(right,N*a+t) for a in set(arms(d,t))]
        assert len(set(other))==1 and other[0] is row['matching_1352']
        if other[0] and not test(dual,k): general.append(k);insert(dual,k)
    assert all_keys==sorted(set(all_keys));assert general==case['new_general_d57_keys']
    assert digest(dual)==case['new_d57_sha256'] and sum(b.bit_count() for b in dual)==case['new_d57_count']
    rec={'verified_donor_families':len(all_keys),'verified_two_donor_roots':len(general),'positive_edges':dict(steps),'negative_termini':dict(kinds),'qualified_dual_mask_sha256':digest(dual),'final_count':case['new_d57_count']}
    output.write_text(json.dumps(rec,sort_keys=True)+'\n');print(json.dumps(rec,sort_keys=True))
if __name__=='__main__': main()
