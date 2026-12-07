"""Independently check the 31 plane translations and every newly forbidden line.

Use sparse connected components on the prior incidence classes, then independently
test each signed line in the original seven-coordinate plane. No native descendant
tables are needed.
"""
import base64,collections,hashlib,itertools,json,sys,zlib
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
base=Path(__file__).resolve().parent;N=2187
def sh(x):return hashlib.sha256(x).hexdigest()
def load(f):return json.loads((base/f).read_bytes())
def unmask(f,k):return zlib.decompress(base64.b64decode(load(f)[k]))
flags=(base.parent/'classes'/'physical.u8').read_bytes();assert sh(flags)=='c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d'
fb=np.frombuffer(flags,dtype=np.uint8); labs=np.fromfile(base.parent/'classes'/'classes.u32',dtype='<u4');assert sh(labs.tobytes())=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
digits=np.array([[(x//3**j)%3 for j in range(7)] for x in range(N)],np.int16);powers=3**np.arange(7)
table=np.empty((N,N),dtype=np.uint16)
for x in range(N):table[x]=((digits+digits[x])%3)@powers
opp=table[np.arange(N),np.arange(N)];rep=np.minimum(np.arange(N,dtype=np.uint16),opp)
def plus(x,y):return int(table[x,y])
def diff(x,y):return int(table[x,opp[y]])
def bits(x,k):return x[k//8]>>(k%8)&1
before=base64.b64decode((base/'1553937.b64').read_bytes());assert sh(before)=='6418048cb254e94fe14b58559f503a1b0d76f78b4e093121ff32b22599a44e51'
known=dict(tuple(map(int,l.split()))for l in (base.parent/'classes/bare.txt').read_bytes().splitlines()); known.update(load('15-native-boundary.json')['condition']['cells'])
src=[];dst=[]
def edge(x,y):
 a=labs[x]; b=labs[y];keep=a!=b;src.append(a[keep]);dst.append(b[keep])
edges=load('translated-identity-scan.json')['edges']
for e in edges:
 i,j,r=e['source'],e['target'],e['shift']; tri=e['source_triple']
 assert len(set(tri))==3 and all(flags[i*N+x]==flags[j*N+plus(x,r)]==1 for x in tri)
 d,t=e['signed_noncollinearity'];assert t==plus(plus(tri[0],tri[1]),tri[2])
 assert d in {int(rep[diff(x,y)]) for x,y in itertools.combinations(tri,2)} and (bits(before,d*N+t) or (d in known and known[d]!=t))
 edge(i*N+np.arange(N,dtype=np.int32),j*N+table[r].astype(np.int32))
pos=np.flatnonzero(fb==1); p=pos%N; off=pos-p
for d,t in known.items():
 for a in (d,opp[d]):
  y=table[p,a];z=table[t,opp[table[p,y]]];assert not np.any((p==z)|(y==z))
  edge(off+y,off+z)
u=np.concatenate(src);v=np.concatenate(dst)
incident=np.unique(np.concatenate((u,v)))
r=np.searchsorted(incident,u);c=np.searchsorted(incident,v);graph=coo_matrix((np.ones(len(r),np.uint8),(r,c)),shape=(len(incident),len(incident))).tocsr()
n,grp=connected_components(graph,directed=False);trans=np.arange(len(labs),dtype='<u4')
mins=np.full(n,len(labs),np.uint32);np.minimum.at(mins,grp,incident);trans[incident]=mins[grp]
lab=trans[labs]; values=np.zeros(len(lab),np.uint8);np.bitwise_or.at(values,lab,fb); assert not np.any(values==3)
result=values[lab];assert not np.any((fb!=0)&(result!=fb));delta=np.flatnonzero(result!=fb).astype('<u4')
assert len(delta)==6577 and np.all(result[delta]==2) and sh(result.tobytes())=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9'
d=load('new-exterior-signed.json'); rec=zlib.decompress(base64.b64decode(d['records_zlib_base64']));assert sh(rec)==d['records_sha256']
old=unmask('wings-qualified.json','mask_zlib_base64');bm=bytearray(old);assert sh(old)==d['before'];cnt=0
for k,m,x,y,z,arms in json.loads(rec):
 t=plus(plus(x,y),z);assert m<3481 and x!=y and x!=z and y!=z
 assert fb[m*N+x]==fb[m*N+y]==1 and fb[m*N+z]==0 and result[m*N+z]==2
 ok=sorted({int(rep[diff(a,b)]) for a,b in itertools.combinations([x,y,z],2)})
 assert arms==ok and k==arms[0]*N+t and all(not bits(old,a*N+t) for a in arms)
 for a in arms:q=a*N+t;bm[q//8]|=1<<(q%8)
 cnt+=1
assert cnt==922 and sh(bm)==d['after']
arch={'physical_delta':len(delta),'indices_le_u32_sha256':sh(delta.tobytes()),'indices_le_u32_zlib_base64':base64.b64encode(zlib.compress(delta.tobytes(),9)).decode(),'old_flags':sh(flags),'new_flags':sh(result.tobytes())}
(base/'exterior-delta-6577.json').write_text(json.dumps(arch,separators=(',',':'))+'\n')
print(json.dumps({'validated_plane_translations':len(edges),'positive_points':len(pos),'known_signed_axes':len(known),'actual_equality_components':int(n),'new_outside':len(delta),'independently_checked_signed_families':cnt,'raw_ext_sha':sh(delta.tobytes()),'qualified_signed_count':sum(x.bit_count()for x in bm),'qualified_mask':sh(bm)},sort_keys=True))
