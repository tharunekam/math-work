"""Verify one-point P1 contradictions and the resulting class-wide signed exclusions."""
import array,base64,hashlib,json,struct,zlib
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path

N=2187; M=3481
def add(x,y,s=1):
    out=0
    for i in range(7):
        x,a=divmod(x,3);y,b=divmod(y,3);out+=((a+s*b)%3)*3**i
    return out
def rep(x):return min(x,add(0,x,-1))
def axis(x,y):return rep(add(x,y,-1))
def sides(d,t):return sorted({d,axis(d,t),rep(add(d,t))})
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(Path(p).read_bytes())
def packed(b):return base64.b64encode(zlib.compress(b,9)).decode()
def main():
    folder=Path('/tmp/w102-jointaudit-scalar1426')
    F=(folder/'flags.bin').read_bytes();buf=(folder/'classes.bin').read_bytes();K=array.array('I');K.frombytes(buf)
    R=dict(read(folder/'signs.dat')); doc=read('p1-1426-new-points.json')
    assert sha(F)==doc['status_sha256'] and sha(buf)==doc['classes_sha256']
    signed=read('native1426-cumulative.json');mask=zlib.decompress(base64.b64decode(signed['bitmask_zlib_base64']))
    assert sha(mask)==doc['signed_sha256']
    hole={rep(t) for t in R.values() if t}
    proven=set();hist=Counter();joins=transfers=0;signs={}
    for row in doc['results']:
        if 'terminal' not in row:continue
        v=row['source'];assert F[v]==0 and v//N==2 and K[v]==row['class_id']
        members=set(row['established']);assert all(F[i]==1 for i in members);members.add(v)
        for target,kind,*q in row['steps']:
            if kind=='transfer':
                origin,=q;assert origin in members and K[origin]==K[target];transfers+=1
            else:
                assert kind=='join';i,j,d,t=q;assert i in members and j in members and i//N==j//N==target//N
                x,y,z=i%N,j%N,target%N;assert x!=y and R[axis(x,y)]==R[axis(x,z)]==R[axis(y,z)]==t and d==axis(x,y) and t==add(x,add(y,z));joins+=1
            members.add(target)
        typ,*e=row['terminal'];hist[typ]+=1
        if typ=='capacity':
            points=e[0];assert len(set(points))==28 and set(points)<=members and len({x//N for x in points})==1
        elif typ=='exterior':
            z,=e;assert z in members and F[z]==2
        elif typ=='aperiodic':
            shift,meet,why,coords=e;assert 0<shift<N and len(meet)==len(set(meet))>=3
            assert {2*N+x for x in meet}|{2*N+add(x,shift,-1) for x in meet}<=members
            if why[0]=='four':assert len(meet)>=4
            else:
                a,b,c=meet;d=axis(a,b);t=add(a,add(b,c));assert why[1:3]==[d,t]
                if why[0]=='known':assert R[d]!=t and R[d]==why[3]
                else:assert why[0]=='forbidden' and mask[(d*N+t)//8]&(1<<((d*N+t)%8))
        else:raise ValueError(typ)
        proven.add(row['class_id'])
    addidx=[i for i,key in enumerate(K) if key in proven and F[i]==0]
    assert not any(k in proven and F[i]==1 for i,k in enumerate(K))
    assert sorted(x%N for x in addidx if x//N==2)==doc['new_exteriors']
    new=defaultdict(list)
    for j in addidx:new[j//N].append(j%N)
    side=bytearray(mask)
    for m,ys in new.items():
        pos=[i for i in range(N) if F[m*N+i]==1]
        for x,y in combinations(pos,2):
            d=axis(x,y)
            for z in ys:
                t=add(x,add(y,z));ar=sides(d,t);key=N*min(ar)+t
                if d in R or any(a in R for a in ar) or t and (rep(t) in hole or R.get(rep(t))==0):continue
                if len(ar)!=(3 if t else 1) or key in signs or mask[key//8]&(1<<(key%8)):continue
                signs[key]=[m,x,y,z,K[m*N+z]]
                for a in ar:
                    k=N*a+t;assert not mask[k//8]&(1<<(k%8));side[k//8]|=1<<(k%8)
    indices=b''.join(struct.pack('<I',i)for i in addidx)
    final=dict(scope='conditional on original native 7#1426',certificate_sha256=sha(Path('p1-1426-new-points.json').read_bytes()),verified_joins=joins,verified_transfers=transfers,positive_terminals=dict(hist),membership_classes=sorted(proven),added_exteriors=len(addidx),added_marks=len(new),added_p1=len(doc['new_exteriors']),exterior_indices_u32le_zlib=packed(indices),indices_sha256=sha(indices),additional_signs=sorted(signs.items()),additional_shorts=[k//N for k in signs if k%N==0],before=sha(mask),bitmask_sha256=sha(side),bitmask_zlib_base64=packed(side),uncompressed_bytes=len(side),signed_cells=sum(t.bit_count()for t in side))
    Path('p1-native1426-class-exteriors.json').write_text(json.dumps(final,separators=(',',':'))+'\n')
    print({k:v for k,v in final.items() if k not in ('additional_signs','bitmask_zlib_base64','exterior_indices_u32le_zlib')},'new families',len(signs))
if __name__=='__main__':main()
