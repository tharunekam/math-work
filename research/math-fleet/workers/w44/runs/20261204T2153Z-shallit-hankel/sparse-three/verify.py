"""Check the overlap-free invariant and recover each letter from its local residues."""
from itertools import product
from pathlib import Path
import gzip
import hashlib
import json

HERE=Path(__file__).resolve().parent
images={'1':'12','2':'23','3':'14','4':'32'}

def morph(w): return ''.join(images[c] for c in w)
def bits(seq): return sum(1 << x for x in seq)

def legal_pairs():
    # The union of internal pairs and substituted old boundaries is a monotone operator.
    prefix='1'
    while True:
        a={prefix[i:i+2] for i in range(len(prefix)-1)}
        q=morph(prefix)
        b={q[i:i+2] for i in range(len(q)-1)}
        if a==b and len(set(prefix))==4: return sorted(a)
        prefix=q

def local_dictionary(pairs, q, r):
    s=1
    windows=pairs.copy()
    while s<2*r+1:
        windows=[morph(w) for w in windows];s*=2
    d={}
    for w in windows:
        red=''.join(str(int(c)%q) for c in w)
        for i in range(s):
            arg=red[i:i+2*r+1]
            assert len(arg)==2*r+1
            assert d.get(arg,w[i+r])==w[i+r]
            d[arg]=w[i+r]
    return dict(sorted(d.items()))

def verify():
    cert=json.loads(gzip.decompress((HERE/'raw-pair-closure.json.gz').read_bytes()))
    pairs=legal_pairs()
    assert cert['pairs']==pairs and cert['digit_order']=='MSB'
    ids=cert['groups']
    assert len(ids)==4*9*9+1 and min(ids)==0
    groups=1+max(ids)
    dead=ids[-1]
    tr={}
    is_final={}
    next_pair=lambda pair,a,b: pairs.index(morph(pair)[a+b:a+b+2])
    for idx,group in enumerate(ids):
        trans=[]
        if idx==len(ids)-1:
            accept=False
            trans=[dead]*8
        else:
            d=idx%4-2
            p=pairs[(idx//4)%9]
            z=pairs[idx//36]
            accept=d<=0 and p[0]!=z[0]
            for digit in range(8):
                u,v,j=(digit>>0)&1,(digit>>1)&1,(digit>>2)&1
                raw=2*d+u+j-v
                t=dead if raw>0 else ids[4*(9*next_pair(z,v,j)+next_pair(p,u,j))+max(-2,raw)+2]
                trans.append(t)
        assert group not in tr or (tr[group]==trans and is_final[group]==accept)
        tr[group]=trans; is_final[group]=accept
    assert all(v==dead for v in tr[dead]) and not is_final[dead]
    family=[[bits(row) for row in candidates] for candidates in cert['basis']]
    assert len(family)==2
    final=bits(x for x,v in is_final.items() if v)
    assert all(x&final for x in family[1])
    assert any(b & ~(1 << ids[2]) == 0 for b in family[0])
    callbacks=0
    for order, candidates in enumerate(cert['basis']):
        for subset in candidates:
            assert len(subset)==len(set(subset)) and all(0<=x<groups for x in subset)
            for k_digit,z_digit in product(range(2),repeat=2):
                if order==0 and k_digit>z_digit: continue
                new_order=order or k_digit<z_digit
                outer=k_digit+2*z_digit
                out={tr[state][outer+4*j] for state in subset for j in (0,1)}
                out.discard(dead)
                outmask=bits(out)
                assert any(b&~outmask==0 for b in family[new_order])
                callbacks+=1
    dd={str(q):local_dictionary(pairs,q,r) for q,r in [(2,6),(3,2)]}
    assert len(dd['2'])==72 and len(dd['3'])==27
    with (HERE/'decoder.json').open('w') as f:json.dump(dd,f,sort_keys=True,indent=2);f.write('\n')
    core=['1','2','3','4']
    for _ in range(3):core=[morph(w) for w in core]
    assert all(set(w)==set('1234') for w in core)
    print(json.dumps({'all_raw_transitions_checked':len(ids)*8,'quotient_states':groups,
        'basis_sizes':[len(t) for t in family],'verified_closure_edges':callbacks,
        'decoder_radius_by_modulus':{'2':6,'3':2},'decoder_sizes':{q:len(d) for q,d in dd.items()},
        'all_aligned_length8_blocks_contain_all_four_letters':True,
        'closure_gzip_sha256':hashlib.sha256((HERE/'raw-pair-closure.json.gz').read_bytes()).hexdigest()}))
if __name__=='__main__':verify()
