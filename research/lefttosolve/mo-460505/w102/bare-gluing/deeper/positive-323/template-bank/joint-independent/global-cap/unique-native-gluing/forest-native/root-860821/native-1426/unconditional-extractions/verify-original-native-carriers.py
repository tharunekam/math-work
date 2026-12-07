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


def main():
    import subprocess,sys
    cert, expected, output=map(Path,sys.argv[1:4]);cache=Path(sys.argv[4]) if len(sys.argv)>4 else None
    def fetch(k,pin,path):
        if cache is not None and (cache/(k+'.json')).exists(): return json.loads((cache/(k+'.json')).read_bytes())
        return json.loads(subprocess.check_output(['git','show',pin+':'+path]))
    group=fetch('bank','29404cd6ed5e1e34980068ddb9c6af26f12ac82e','research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json')
    old=fetch('global-native','ff2acd412fb2a9cf8d8875e058092949c61a5503','research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/original-native-59509.json')
    ab=fetch('bare','17351369f123a1fc65d355cdb2798e9b396d1c50','research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665409.json')
    bitmap=bytearray(zlib.decompress(base64.b64decode(ab['bitmask_zlib_base64']))); prior=zlib.decompress(base64.b64decode(old['native_zlib_base64']))
    assert digest(bitmap)=='371210462841d602cd2e04b4fbfa860d66f19fe9116ff0331eb199a24faa12c6' and digest(prior)=='1e9e7c6d83666f0c4d2a37da1cf346de668e670493911dced41338b24dc966c4'
    alive={(s,i) for s in range(36) for i in range(1,8192) if prior[(8192*s+i)>>3] & 1<<(i%8)}
    assert len(alive)==59509
    data=read_bank(group,alive);original={}
    for s in range(36):
        common=set.intersection(*(v for (m,_),v in data.items() if m==s));signed=[q for q in common if q%N]
        assert len(signed)==1; a,t=divmod(signed[0],N);original[s]=set(arms(a,t))
    all_cl=[set(r['assumptions']) for r in json.loads(cert.read_bytes())['obstructions']]
    initial=[]
    for s,i in sorted(alive):
        for cl in all_cl:
            if cl<=data[s,i]:
                initial.append([s,i,sorted(cl)]);break
    check=json.loads(expected.read_bytes())
    assert initial==check['initial_row_exclusions']
    live=alive-{(s,i) for s,i,_ in initial}
    def add(k):
        d,t=divmod(k,N)
        for a in set(arms(d,t)):
            j=N*a+t;bitmap[j>>3] |=1<<(j%8)
    for cl in all_cl:
        if len(cl)==1:add(next(iter(cl)))
    for wave in check['last_carrier_cascade']:
        for w in wave['lost']:
            k=w['key'];s=w['origin_compulsory_mark']; d,t=divmod(k,N)
            assert t and w['sum']==t and set(w['axes'])==set(arms(d,t))
            span=set(arms(d,t))|{representative(t)};h=w['shared_original_nonshort']
            assert len(span)==4 and span==set(w['vector_support']) and h in span and h in original[s]
            indices=[i for m,i in alive if m==s and k in data[m,i]]
            assert sorted(indices)==w['initial_carriers'] and all((s,i) not in live for i in indices)
            add(k)
        fresh=[]
        for s,i in sorted(live):
            ks=[k for k in data[s,i] if bitmap[k>>3] & 1<<(k%8)]
            if ks:fresh.append([s,i,ks])
        expected_deaths={(s,i):k for s,i,k in wave['deaths']}
        assert {(s,i) for s,i,_ in fresh}==set(expected_deaths)
        assert all(expected_deaths[s,i] in ks for s,i,ks in fresh)
        live-={(s,i) for s,i,_ in fresh}
    assert len(live)==check['retained_native_count'] and digest(bitmap)==check['absolute_sha256']
    assert sum(v.bit_count() for v in bitmap)==check['absolute_count']
    result={'signed_clause_count':len(all_cl),'input_original_native_count':len(alive),'excluded_original_rows':len(alive)-len(live),'retained_original_rows':len(live),'final_absolute_count':check['absolute_count'],'final_absolute_sha256':digest(bitmap)}
    output.write_text(json.dumps(result,sort_keys=True)+'\n');print(json.dumps(result,sort_keys=True))
if __name__=='__main__': main()
