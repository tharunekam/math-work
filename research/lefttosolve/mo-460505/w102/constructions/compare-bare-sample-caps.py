"""Compare selected bare defect tables by explicitly enumerating marked cap isomorphisms."""
from pathlib import Path
from itertools import permutations, product, islice, combinations
from functools import lru_cache
from hashlib import sha1, sha256
import json, numpy as np

root = Path(__file__).resolve().parent
def pinned(name, expected):
    b=(root/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==expected
    return b
catalogue=json.loads(pinned('rigid-bose-screen.json','5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'))['survivors']
factors=pinned('k10-factorizations.txt','f9b1dadfe373c8fd647d8b585bf8b5641dfd642f').decode().splitlines()
all_ids=[6,10,22,26,41,65,90,98,111,112,129,135,149,150,154,160,184,185,211,219,227,229,241,248,249,250,257,265,266,271,291,293,294,295,296,297,302,323]
residual=[211,219,248,249,257,291,293,294,296,302,323]
vec=np.array(list(product(range(3),repeat=6)),dtype=np.int16)
powers=np.array([243,81,27,9,3,1],dtype=np.int16)
encode=lambda x: np.asarray(x)@powers
def ternary(a,b):
    return int(encode((vec[a//3]+vec[b//3])%3))*3+(a+b)%3
def negative(a):
    return ternary(a,a)
def subtract(a,b):
    return ternary(a,negative(b))

class Sample:
    def __init__(self, i):
        cat=catalogue[i]
        self.cap=tuple(sorted(int(encode(x)) for x in cat['rows']))
        inf=cat['infinity']
        labels=[j for j in range(10) if j!=inf]
        def point(j,phase):
            p=labels.index(j)
            return 3*int(encode(cat['rows'][p]))+(cat['phases'][p]+phase)%3
        self.table=np.full(2187,-1,dtype=np.int16)
        self.table[1:3]=0
        basis=[]
        for f in factors[cat['factorization']].split():
            edges=[tuple(map(int,f[j:j+2])) for j in range(0,len(f),2)]
            k,=[b if a==inf else a for a,b in edges if inf in (a,b)]
            for a,b in edges:
                if inf in (a,b):continue
                basis.append([labels.index(a),labels.index(b),labels.index(k)])
                tri=[point(a,0),point(b,0),point(k,1)]
                total=ternary(tri[0],ternary(tri[1],tri[2]))
                for x,y in permutations(tri,2):
                    d=subtract(x,y)
                    assert self.table[d] in (-1,total)
                    self.table[d]=total
        assert basis==cat['specification']
        self.d=np.where(self.table>=0)[0]
        assert len(self.d)==218 and list(np.where(self.table==0)[0])==[1,2]
        self.v=self.table[self.d]
        split=self.table.reshape(729,3)
        self.h=np.where((np.min(split,axis=1)>=0))[0]
        assert len(self.h)==72
        self.sig=np.sort(split//3,axis=1)

@lru_cache(maxsize=None)
def maps(c1,c2):
    # Source caps contain the origin and all standard coordinate vectors.
    zero=c1.index(0)
    unit=[c1.index(int(x)) for x in powers]
    extra=[j for j in range(9) if j!=zero and j not in unit]
    targets=vec[list(c2)]
    matrix=[]
    iterator=permutations(range(9))
    while (chunk:=list(islice(iterator,4096))):
        p=np.asarray(chunk)
        t=targets[p[:,zero]]
        A=(targets[p[:,unit]]-t[:,None,:])%3
        output=(t[:,None,:]+np.einsum('ji,bik->bjk',vec[[c1[j] for j in extra]],A))%3
        ok=np.all(output==targets[p[:,extra]],axis=(1,2))
        matrix.extend(A[ok])
    if not matrix:return np.empty((0,729),dtype=np.int16),[]
    # A cap may also map to the negative of the target cap modulo translation.
    both={}
    for A in matrix:
        for m in (A,(-A)%3):both[m.tobytes()]=m
    matrices=list(both.values())
    images=(np.einsum('vi,bik->bvk',vec,np.asarray(matrices))%3)@powers
    return images,matrices

def compare(s,t):
    imgs,matrices=maps(s.cap,t.cap)
    image_count=len(imgs)
    chosen=[]
    if image_count:
        compatible=np.all(np.sort(imgs[:,s.sig[s.h]],axis=-1)==t.sig[imgs[:,s.h]],axis=(1,2))
        chosen=list(np.where(compatible)[0])
    for j in chosen:
        dt, vt=3*imgs[j,s.d//3],3*imgs[j,s.v//3]
        vertical_d=vec@vec[s.d//3].T
        vertical_v=vec@vec[s.v//3].T
        for k in (1,2):
            out_d=dt[None,:]+(vertical_d+k*(s.d%3))%3
            out_v=vt[None,:]+(vertical_v+k*(s.v%3))%3
            good=np.where(np.all(t.table[out_d]==out_v,axis=1))[0]
            if len(good):
                return image_count,len(chosen),{'A_rows':matrices[j].tolist(),'linear_fibre_form':vec[good[0]].tolist(),'fibre_multiplier':k}
    return image_count,len(chosen),None

def horizontal_cliques(cap):
    coords=vec[list(cap)]
    delta=encode((coords[:,None,:]-coords[None,:,:])%3)
    R=sorted(set(map(int,delta.flatten()))-{0})
    assert len(R)==72
    diff=encode((vec[R][:,None,:]-vec[R][None,:,:])%3)
    adjacency=np.isin(diff,R)
    graph=[sum(1<<int(j) for j in np.where(row)[0]) for row in adjacency]
    cliques=set()
    def visit(chosen,allowed):
        if len(chosen)==8:
            cliques.add(tuple(sorted([0,*chosen])))
            return
        while len(chosen)+allowed.bit_count()>=8:
            bit=allowed&-allowed
            allowed-=bit
            j=bit.bit_length()-1
            visit([*chosen,R[j]],allowed&graph[j])
    visit([],(1<<72)-1)
    marked={tuple(sorted(map(int,row))) for row in delta}|{tuple(sorted(map(int,row))) for row in delta.T}
    assert cliques==marked and len(cliques)==18
    return len(cliques)

samples={i:Sample(i) for i in all_ids}
clique_counts={str(cap):horizontal_cliques(cap) for cap in sorted({s.cap for s in samples.values()})}
# Verify that every root is found isomorphic to itself by a demonstrable map.
assert all(compare(s,s)[2] is not None for s in samples.values())
tests=[];hits=[]
for i in residual:
    for j in all_ids:
        if j in residual and j >= i:continue
        n,k,hit=compare(samples[i],samples[j])
        tests.append((i,j,n,k,hit is not None))
        if hit:hits.append({'source':i,'comparison_target':j,'target_previously_excluded':j not in residual,'map':hit})
output={'residual':residual,'previously_excluded':[i for i in all_ids if i not in residual],
        'previously_excluded_comparisons':sum(t[1] not in residual for t in tests),'within_residual_comparisons':sum(t[1] in residual for t in tests),'compared_pairs':len(tests),'horizontal_maps_tested':sum(t[2] for t in tests),
        'horizontally_compatible_maps':sum(t[3] for t in tests),'explicit_matches':hits,
        'nine_cliques_through_zero_per_horizontal_cap':clique_counts,
        'horizontal_map_class':'All affine equivalences of the given partial signed defect tables: the unique zero-defect direction is vertical, and the horizontal difference graph recovers plus or minus the nine-point cap up to translation. All remaining fibre-linear lifts are tested after exact projected-defect multiset comparison.',
        'per_pair_sha256':sha256(json.dumps(tests,separators=(',',':')).encode()).hexdigest()}
print(json.dumps(output,indent=2))
