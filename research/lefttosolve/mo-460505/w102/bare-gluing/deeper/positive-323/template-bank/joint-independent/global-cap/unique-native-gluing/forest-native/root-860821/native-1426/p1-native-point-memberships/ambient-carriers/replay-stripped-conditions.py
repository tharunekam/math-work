"""Independently decode and check original-coordinate witnesses without the native donor."""
import array,base64,hashlib,json,struct,sys,zlib
from pathlib import Path
from itertools import combinations
from collections import Counter
from functools import lru_cache
from importlib.machinery import SourceFileLoader
g=SourceFileLoader('gp','strip-native-holes.py').load_module(); u=g.P;N=2187
f=Path('/tmp/w102-joint-bare-p1');known=dict(json.loads((f/'signs.dat').read_bytes()))
F=(f/'flags.bin').read_bytes();C=array.array('I');C.frombytes((f/'classes.bin').read_bytes())
if sys.byteorder!='little':C.byteswap()
def sha(b):return hashlib.sha256(b).hexdigest()
def decode(j):return json.loads(u.raw(j,'records_zlib_base64','records_sha256'))
d=u.read('stripped-34-native-bare.json');assert sha(F)==d['flag_sha256'] and sha(C.tobytes())==d['class_sha256']
minor=Counter()
clauses=[]
for sig,(mark,seed,steps,end) in decode(d):
    palette=dict(known);k=tuple(map(int,sig.split()));clauses.append(k)
    for cell in k:
        for ax in u.arms(cell):
            t=cell%N;assert palette.get(ax,t)==t;palette[ax]=t
    pos=set(seed);offset=mark*N;assert all(F[offset+x]==1 for x in pos)
    for st in steps:
        if st[0]==1:
            _,x,y,z,a,t=st
            assert x in pos and y in pos and len({x,y,z})==3 and g.add(g.add(x,y),z)==t and g.rep(g.add(x,y,-1))==a
            assert all(palette.get(g.rep(g.add(h,j,-1)))==t for h,j in combinations((x,y,z),2));pos.add(z);minor['joins']+=1
        else:
            _,x,y=st;assert x in pos and C[offset+x]==C[offset+y];pos.add(y);minor['transfers']+=1
    if end[0]=='overfull':assert len(set(end[1]))==28 and set(end[1])<=pos;minor['overfull']+=1
    else:assert end[0]=='exterior' and end[1] in pos and F[offset+end[1]]==2;minor['exterior']+=1
possible={tuple(t) for cl in clauses for n in range(1,len(cl)+1) for t in combinations(cl,n)}
hit=set()
for v in g.get_rule_files():
    if tuple(v)in possible:hit.add(tuple(v))
peer=Path('/tmp/w102-shortdomain-dec07/disjunction/host-supply/native-physical/stripped-bare.json')
if peer.exists():
    d2=u.read(peer)
    for r in decode(d2):
        v=tuple(sorted(r['literals']))
        if v in possible:hit.add(v)
fresh=[cl for cl in clauses if not any(tuple(t)in hit for n in range(1,len(cl)+1) for t in combinations(cl,n))]
u.save('independent-bare-native-conditions.json',dict(verified=len(clauses),original_physical_operations=minor,source_sha256=d['records_sha256'],strictly_beyond_compared_rules=len(fresh),retained_by_arity=Counter(map(len,fresh)),compared_catalogues=['six native1426 archived canonical clause inputs','2424+5035+8621+1252 additional primitive pairs','peer 1352 native-physical bare traces'],compared_peer_1352_sha256=d2['records_sha256']if peer.exists() else None,retained=sorted(fresh),subsuming_known_clauses=sorted(hit)))
print('bare conditions',len(clauses),minor,'survive comparisons',len(fresh),Counter(map(len,fresh)))
