"""Trace a physical contradiction backwards and recheck every required coordinate in the bare ledger."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import lru_cache
import array, base64, hashlib,json,sys,zlib
from importlib.machinery import SourceFileLoader
g=SourceFileLoader('g','strip-native-holes.py').load_module()
N=2187
def decode(doc,key,sha):
    raw=zlib.decompress(base64.b64decode(doc[key]));assert g.P.sha(raw)==doc[sha];return raw
def cls(path):
    raw=path.read_bytes();a=array.array('I');a.frombytes(raw)
    if sys.byteorder!='little':a.byteswap()
    return a
bare=Path('/tmp/w102-joint-bare-p1'); donor=Path('/tmp/w102-jointaudit-scalar1426')
bareF=(bare/'flags.bin').read_bytes();bareC=cls(bare/'classes.bin');orig=dict(g.read(bare/'signs.dat'));assert len(orig)==109
donorF=Path('/tmp/w102-jointaudit-1426-pairphysical/flags-plus-p1.bin').read_bytes();donorC=cls(donor/'classes.bin');fixed=dict(g.read(donor/'signs.dat'));assert len(fixed)==119
wide=g.read('two-native-34-physical.json');proofs=json.loads(decode(wide,'raw_proof_zlib_base64','raw_proof_sha256'))
basemask=decode(g.read('verified-bare-disjoint.json'),'bitmask_zlib_base64','bitmask_sha256')
dm=decode(wide,'bitmask_zlib_base64','bitmask_sha256')
bins=({},{});stats=[Counter(),Counter()]
for native,uid,f,seed,raw,end,oldkeys in proofs:
    marker,last=end;need=set(last)if marker=='overfull' else {last};small=[]
    for st in reversed(raw):
        x,y=st[1:3];dst=st[3]if st[0]else y
        if dst in need:
            need.remove(dst);need.add(x)
            if st[0]:need.add(y)
            small.append(st)
    assert need<=set(seed);small.reverse()
    for n,(flags,labs,known) in enumerate(((bareF,bareC,orig),(donorF,donorC,fixed))):
        off=N*f
        if not all(flags[off+x]==1 for x in need) or marker=='exterior' and flags[off+last]!=2:continue
        if any(labs[off+st[1]]!=labs[off+st[2]] for st in small if not st[0]):continue
        palette=set()
        for st in small:
            if not st[0]:continue
            _,x,y,z,d,t=st
            sides={g.rep(g.add(x,y,-1)),g.rep(g.add(y,z,-1)),g.rep(g.add(z,x,-1))}
            assert d in sides and len({x,y,z})==3 and g.add(g.add(x,y),z)==t
            if any(known.get(d)!=t for d in sides):palette.add(min(sides)*N+t)
        k=tuple(sorted(palette));assert k
        stats[n]['all_proved']+=1
        if k not in bins[n]or len(small)<len(bins[n][k][2]):bins[n][k]=(f,sorted(need),small,end)
for label,r,stat,mask in zip(['bare','fixed1426'],bins,stats,[basemask,dm]):
    keys=sorted(r,key=lambda k:(len(k),k))
    fresh={}
    for k in keys:
        if any(mask[a//8]&(1<<(a%8)) for a in k):stat['subsumed_by_existing_signed_mask']+=1;continue
        if any(tuple(q)in fresh for i in range(1,len(k)) for q in combinations(k,i)):stat['local_strict_superset']+=1;continue
        fresh[k]=r[k]
    raw=(json.dumps([[' '.join(map(str,k)),v]for k,v in sorted(fresh.items())],separators=(',',':'))+'\n').encode()
    print(label,stat,'all',Counter(map(len,keys)),'unmasked antichain',Counter(map(len,fresh)),'unaries',[k for k in fresh if len(k)==1])
    g.P.save('stripped-34-native-'+label+'.json',dict(scope=label,stage_input_signed_sha256=g.P.sha(mask),flag_sha256=g.P.sha(bareF if label=='bare' else donorF),class_sha256=g.P.sha((bare if label=='bare' else donor).joinpath('classes.bin').read_bytes()),statistic=stat,all_distinct_by_arity=Counter(map(len,keys)),retained_by_arity=Counter(map(len,fresh)),clauses=[list(k)for k in sorted(fresh)],records_sha256=g.P.sha(raw),records_zlib_base64=g.P.pack(raw)))
