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
    import array
    import subprocess
    import sys
    inp,out=map(Path,sys.argv[1:3])
    cache=Path(sys.argv[3]) if len(sys.argv)>3 else None
    def fetch(name,pin,p):
        if cache is not None and (cache/(name+'.json')).exists():
            return json.loads((cache/(name+'.json')).read_bytes())
        return json.loads(subprocess.check_output(['git','show',pin+':'+p]))
    pins={"classes":["d6251ffecd94f019b9adf77e07b5fc4aeaef88a6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/manifest.json"],"f0":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json"],"f1":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-1150.json"],"f2":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-2300.json"],"f3":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-3450.json"],"absolute":["17351369f123a1fc65d355cdb2798e9b396d1c50","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665409.json"]}
    files={k:fetch(k,*p) for k,p in pins.items()}
    manifest=files['classes'];size=3481*N
    flags=b''.join(zlib.decompress(base64.b64decode(files['f'+str(j)]['flags_zlib_base64'])) for j in range(4))
    assert len(flags)==size and digest(flags)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
    K=array.array('I',range(size))
    for j,entry in enumerate(manifest['shards']):
        shard=fetch('sh'+str(j),entry['commit'],'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/'+entry['file'])
        raw=zlib.decompress(base64.b64decode(shard['zlib_base64']))
        assert digest(raw)==entry['uncompressed_sha256'] and len(raw)==entry['uncompressed_bytes']
        numbers=iter(naturals(raw));representative_id=0
        for advance in numbers:
            representative_id+=advance
            prev=representative_id
            for _ in range(next(numbers)):
                prev+=next(numbers);assert K[prev]==prev and prev>representative_id;K[prev]=representative_id
    assert sys.byteorder=='little' and digest(K.tobytes())=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
    original_mask=zlib.decompress(base64.b64decode(files['absolute']['bitmask_zlib_base64']))
    assert digest(original_mask)=='371210462841d602cd2e04b4fbfa860d66f19fe9116ff0331eb199a24faa12c6'
    def global_forbidden(k):return bool(original_mask[k>>3] & (1<<(k%8)))
    rows='010000 000010 211222 001000 100000 011111 000000 000100 000001'.split()
    triangles='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split()
    base=scalar_catalogue({'rows':[list(map(int,r)) for r in rows],'phases':[2,2,0,2,0,1,0,0,1],'specification':[list(map(int,r)) for r in triangles]})
    checked=[];source=json.loads(inp.read_bytes())
    for rec in source['obstructions']:
        known=dict(rec['original_physical_classes']);assert len(known)==len(rec['original_physical_classes'])
        for c,v in known.items():assert K[c]==c and v in (1,2) and flags[c]==v
        extra=set(rec['assumptions']);used=set();given=extra|base
        def status(i):return known.get(K[i],0)
        def line(i,y,z,d,t):
            f,x=divmod(i,N);assert len({x,y,z})==3 and status(i)==1
            assert d==representative(plus(x,neg(y))) and t==plus(x,plus(y,z))
            h=key(d,t);assert h in given
            if h not in base:used.add(h)
            return K[f*N+y],K[f*N+z]
        for i,y,z,d,t,a,b,v in rec['required_joins']:
            p,q=line(i,y,z,d,t);assert {p,q}=={a,b} and known.get(a)==v and b not in known
            known[b]=v
        term=rec['terminal']
        if term[0]=='opposite endpoints of a signed line':
            p,q=line(*term[1:]);assert {known[p],known[q]}=={1,2}
        else:
            label,f,g,s,pts,opp,argument=term
            assert label=='separated translated planes'
            assert len(set(pts))==len(pts)>=3
            for x in pts:
                assert status(f*N+x)==status(g*N+plus(x,neg(s)))==1
            h,x,j,y=opp
            assert ((h,j)==(f,g) and plus(y,s)==x) or ((h,j)==(g,f) and plus(x,s)==y)
            assert status(h*N+x)==1 and status(j*N+y)==2
            if len(pts)<4:
                a,b,c=pts;t=plus(a,plus(b,c))
                d=representative(plus(a,neg(b)));k=key(d,t);ds={representative(plus(x,neg(y))) for x,y in itertools.combinations(pts,2)}
                if argument[0]=='absolute negative signed cell':assert argument[1]==k and global_forbidden(k)
                elif argument[0]=='original signed difference':
                    ad,at=argument[1:];assert ad in ds and at!=t and key(ad,at) in base
                else:
                    assert argument[0]=='additional signed difference'
                    donor=argument[1];dd,other=divmod(donor,N);assert donor in extra and other!=t and ds & set(arms(dd,other));used.add(donor)
            else:assert argument==['four distinct common']
        assert used==extra
        checked.append([sorted(extra),len(rec['required_joins'])+int(term[0]=='opposite endpoints of a signed line')])
    union=bytearray(original_mask)
    for e,steps in checked:
        if len(e)!=1:continue
        d,t=divmod(e[0],N)
        for a in set(arms(d,t)):
            k=N*a+t;union[k>>3]|=1<<(k%8)
    report={'obstructions':len(checked),'actual_checked_joins':sum(n for _,n in checked),'literals':checked,'absolute_mask_sha256':digest(union),'absolute_count':sum(q.bit_count() for q in union),'input_sha256':digest(inp.read_bytes())}
    out.write_text(json.dumps(report,sort_keys=True)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='literals'},sort_keys=True))
if __name__=='__main__':main()
