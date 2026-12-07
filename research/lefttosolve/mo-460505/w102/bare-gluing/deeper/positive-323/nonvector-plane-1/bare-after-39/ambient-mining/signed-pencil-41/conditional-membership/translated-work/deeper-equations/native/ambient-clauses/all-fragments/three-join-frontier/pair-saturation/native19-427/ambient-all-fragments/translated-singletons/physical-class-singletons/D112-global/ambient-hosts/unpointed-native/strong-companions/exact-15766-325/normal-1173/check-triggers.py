"""Direct crosswalk of all 59,325 bare native placements with the physical assumptions of the 83-way case split."""
import hashlib,json,struct,sys,zlib,base64
from pathlib import Path
from collections import Counter
raw,master,geo,table=map(Path,sys.argv[1:5])
def sha(b):return hashlib.sha256(b).hexdigest()
data=raw.read_bytes();assert sha(data)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
m=json.loads(master.read_bytes());bits=zlib.decompress(base64.b64decode(m['native_zlib_base64']))
assert len(data)==59984*55 and sha(bits)==m['native_sha256']=='7556246604b84d5998bfe9dd59f747320dc6cb2ba86bc75408a5697d4f634dec'
def add(x,y):return sum(((x//3**i+y//3**i)%3)*3**i for i in range(7))
def neg(x):return add(x,x)
def rep(x):return min(x,neg(x))
def family(d,t):return 2187*min(d,rep(add(d,t)),rep(add(d,neg(t))))+t
by_support=Counter();found={0:[],19:[]}
for s,i,*cells in struct.iter_unpack('<BH26H',data):
    k=8192*s+i
    if not bits[k//8]>>(k%8)&1:continue
    by_support[s]+=1
    if s not in found:continue
    D=dict(zip(cells[::2],cells[1::2]));assert len(D)==13
    if s==0:
        assert D[15]==255 and {15,249,255,261}.issubset(D)
        assert (D.get(889)==261)==(D.get(255) in (1357,1895))
        if D.get(889)==261:found[s].append((i,D))
    if s==19:
        assert D[35]==112 and {35,89,112,135}.issubset(D)
        if D[112]==1637:found[s].append((i,D))
assert sum(by_support.values())==59325 and len(by_support)==36
assert [i for i,_ in found[0]]==[4577,4579] and [i for i,_ in found[19]]==[427,428]
g=geo.read_bytes();t=table.read_bytes()
assert sha(g)=='fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7'
assert sha(t)=='42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36'
g=g.decode().splitlines();axes=list(map(int,g[0].split()));t=t.decode().splitlines();nf=int(t[0]);keys=[int(s.split()[0]) for s in t[1:nf+1]]
rows={int(s.split()[0]):list(map(int,s.split()[1:])) for s in t[nf+3:]}
assert len(rows)==int(t[nf+2])
desc={};bindings={0:(1572,15766,325),19:(9068,105163,2566)}
for s,expected in bindings.items():
    row,h,quad=expected
    gh,gq,group,*ax=map(int,g[row+3].split());assert h==gh and quad==gq
    axis=[axes[j] for j in ax];short={axis[j] for j in range(13) if quad>>j&1}
    rh,rq,n,*oriented=rows[row];assert (rh,rq)==(h,quad) and len(oriented)==3*n
    allowed={tuple(sorted(keys[k] for k in oriented[i:i+3])) for i in range(0,len(oriented),3)}
    physical=set()
    for i,D in found[s]:
        assert set(axis)==set(D) and short=={d for d,x in D.items() if x==0}
        actual={family(d,v) for d,v in D.items() if v}
        assert len(actual)==3;physical.add(tuple(sorted(actual)))
    assert physical==allowed
    desc[s]={'physical_mark_index':row,'physical_host':h,'quadrangle':quad,'original_native_support':s,
             'eligible_original_ids':[i for i,_ in found[s]],'short_axes':sorted(short),'orientations':[list(v) for v in sorted(physical)]}
print(json.dumps({'bare_native_count':sum(by_support.values()),'total_support0':by_support[0],'total_support19':by_support[19],
                  'fixed_native_markings':desc,'original_D889_equivalence':'D889=261 iff D255=1357 or D255=1895','raw_physical55_sha256':sha(data),
                  'native_bitmap_sha256':sha(bits),'native0_argument':'The line of the original D15=255 contains the nonshort 261, also the hole of D889=261, so both share its unique host.',
                  'native19_argument':'The line of the original D35=112 contains its nonshort hole 112, so the direction 112 lies in its one compulsory host.'},indent=2,sort_keys=True))
