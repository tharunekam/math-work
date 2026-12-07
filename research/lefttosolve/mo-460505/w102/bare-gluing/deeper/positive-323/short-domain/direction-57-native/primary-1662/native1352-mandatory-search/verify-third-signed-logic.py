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
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo',type=Path)
    ap.add_argument('premises',type=Path)
    ap.add_argument('proof',type=Path)
    ap.add_argument('receipt',type=Path)
    args=ap.parse_args()
    data=json.loads(args.proof.read_bytes())
    manifest=json.loads(Path(__file__).with_name('clause-inputs.json').read_bytes())
    def source(name):
        f=(args.premises/(name+'.json')).read_bytes()
        assert digest(f)==manifest[name]['sha256']
        return json.loads(f)
    wanted={(7,1352)}
    references=defaultdict(set)
    partitionfile=Path(__file__).parent/'next-mark/partition-143.json'
    plan=json.loads(partitionfile.read_bytes())
    planmap={s['secondary']:(s['chosen']['support'],s['chosen']['ids']) for s in plan['cases']}
    assert len(planmap)==len(data['cases'])==143
    assert not data['complete_at_native19']
    count=sum(len(x[1]) for x in planmap.values())
    assert count==25080
    for c in data['cases']:
        secondary=c['secondary'];s=c['required'];ids=[i for i,p in c['rejected']]
        assert planmap[secondary][0]==s and len(set(ids))==len(ids) and set(ids)<=set(planmap[secondary][1])
        wanted.add((19,secondary))
        for i,p in c['rejected']:
            wanted.add((s,i))
            if 'clause' in p:
                family,ordinal,_=p['clause'];references[family].add(ordinal)
    base=args.repo/'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'
    inc=base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json'
    bank=read_bank(json.loads(inc.read_bytes()),wanted)
    bare=scalar_catalogue(json.loads((base/'short-domain/direction-33-native/fixed-host-quotient.json').read_bytes())['catalogue'])
    clauses={}
    for src,indices in references.items():
        if src=='later':
            rows=source('old')['separate_later_clauses']['literal_sets']
        else:
            rows=decode_rows(src,source(src))
        for n,row in enumerate(rows):
            if n in indices: clauses[src,n]=row
    edges=source('edges')['edges']
    wing=base64.b64decode(source('wing')['raw_records_base64'])
    signed=base64.b64decode(source('signed')['records_base64'])
    kinds=Counter()
    positive_steps=0
    for c in data['cases']:
        fixed=bare|bank[7,1352]|bank[19,c['secondary']]
        for i,p in c['rejected']:
            values=fixed|bank[c['required'],i]
            for a,b,solver,idx in p['edges']:
                assert a in values
                if solver=='physical_edges':
                    d,targets=edges[idx]
                    assert a==decode_code(d) and b in {decode_code(z) for z in targets}
                elif solver=='four_shorts':
                    assert a==struct.unpack_from('<I',wing,23*idx)[0]
                    assert b in {N*d for d in struct.unpack_from('<4H',wing,23*idx+13)}
                elif solver=='signed_successors':
                    assert (a,b)==struct.unpack_from('<II',signed,18*idx)
                else: raise ValueError(solver)
                values.add(b)
                positive_steps+=1
            if 'clause' in p:
                tag,n,cells=p['clause']
                assert list(cells)==list(clauses[tag,n]) and all(k in values for k in cells)
            elif 'conflict' in p:
                tag='conflict';d,t,u=p['conflict']
                assert t!=u and key(d,t) in values and key(d,u) in values
            elif 'cap' in p:
                tag='cap';a,b,d=p['cap']
                assert len({a,b,d})==3 and all(N*z in values for z in [a,b,d])
                assert d in [representative(plus(a,b)),representative(plus(a,neg(b)))]
            else: raise ValueError('unexpected terminal')
            kinds[tag]+=1
    assert dict(kinds)==data['barred'] and sum(kinds.values())==data['proved_third']==5789
    report={'root':'7:1352','physically_seeded_rows':len(bank),'verified_third_exclusions':sum(kinds.values()),'tested_in_scope':count,'positive_steps':positive_steps,'terminal_counts':dict(kinds),'proof_sha256':digest(args.proof.read_bytes()),'verifier_sha256':digest(Path(__file__).read_bytes())}
    args.receipt.write_text(json.dumps(report,sort_keys=True)+'\n')
    print(json.dumps(report,sort_keys=True))
if __name__=='__main__':
    main()
