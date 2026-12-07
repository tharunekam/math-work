"""Replay the 17 absolute long exclusions from a fetched W102 Git tree, using stock Python.

Usage: python verify-rooted-665610.py --repo /path/to/math-work --ref origin/research/math-fleet/w102
"""
import argparse,subprocess
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import array,base64,hashlib,json,struct,sys,zlib
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('--repo',type=Path,default=Path('.'))
arg.add_argument('--ref',default='origin/research/math-fleet/w102')
args=arg.parse_args()
prefix='research/lefttosolve/mo-460505/w102/'
S=prefix+'bare-gluing/deeper/positive-323/'
D=S+'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/'
P=D+'root-860821/native-1426/p1-native-point-memberships/ambient-carriers/'
Q=S+'short-domain/direction-57-native/primary-1662/native1352-mandatory-search/class-propagation/recovered-eight/qualified-single-hulls/host-supply/'
def document(path):
    text=subprocess.check_output(['git','-C',str(args.repo),'show',args.ref+':'+path])
    return json.loads(text)
def sha(data):return hashlib.sha256(data).hexdigest()
def decompress(doc,key):return zlib.decompress(base64.b64decode(doc[key]))
def words(data):
    value=shift=0
    for b in data:
        value|=(b&127)<<shift
        if b&128:shift+=7
        else:yield value;value=shift=0
    assert shift==value==0
rawflags=b''.join(decompress(document(S+'short-domain/bare-physical-flags-'+str(start)+'.json'),'flags_zlib_base64')for start in (0,1150,2300,3450))
assert sha(rawflags)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
F=bytearray(rawflags)
update=document(S+'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
for x in update['new_exterior_indices']:assert F[x]==0;F[x]=2
assert sha(F)==update['physical_sha256']
C=array.array('I',range(3481*2187))
catalog=document(D+'bare-incidence-classes/manifest.json')
for row in catalog['shards']:
    raw=decompress(document(D+'bare-incidence-classes/'+row['file']),'zlib_base64');assert sha(raw)==row['uncompressed_sha256']
    it=iter(words(raw));head=0
    for inc in it:
        head+=inc;v=head
        for _ in range(next(it)):
            v+=next(it);assert v>head and C[v]==v;C[v]=head
raw=C.tobytes()
if sys.byteorder!='little':
    verifycopy=array.array('I',C);verifycopy.byteswap();raw=verifycopy.tobytes()
assert sha(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
N=2187
def unpack(j,b,h):
    raw=zlib.decompress(base64.b64decode(j[b]));assert sha(raw)==j[h];return raw
def packed(b):return base64.b64encode(zlib.compress(b,9)).decode()
def bit(b,k):return bool(b[k//8]&(1<<(k%8)))
@lru_cache(maxsize=150000)
def add(x,y,s=1):
    t=0
    for i in range(7):x,a=divmod(x,3); y,b=divmod(y,3);t+=3**i*((a+s*b)%3)
    return t
op=[add(x,x)for x in range(N)];rep=[min(x,op[x])for x in range(N)]
@lru_cache(None)
def family(k):
    d,t=divmod(k,N);return {d,rep[add(d,t)],rep[add(d,t,-1)]}
src=document(prefix+'constructions/rigid-bose-screen.json')['survivors'][323]
pts=[3*sum(x*3**(5-i) for i,x in enumerate(r))+p for r,p in zip(src['rows'],src['phases'])]
known={1:0}; marks=[]
for a,b,c in src['specification']:
    p=[pts[a],pts[b],add(pts[c],1)];t=add(add(*p[:2]),p[2]);axes={rep[add(x,y,-1)]for x,y in combinations(p,2)}
    known.update((d,t)for d in axes);marks.append(axes|{rep[t]})
assert len(known)==109 and all(len(m)==4 for m in marks)
a=document(P+'stripped-34-native-bare.json')
b=document(Q+'native-physical/bare-86.json');assert sha(F)==a['flag_sha256']
first_proof=a['records_sha256'];second_proof=b['records_sha256']
w=[]
for k,(f,seed,ss,term)in json.loads(unpack(a,'records_zlib_base64','records_sha256')):
    w.append((tuple(map(int,k.split())),f,seed,ss,term))
for rec in json.loads(unpack(b,'records_zlib_base64','records_sha256')):
    d=rec['witness'];ss=[[int(op=='join'),*xs]for op,*xs in d['steps']]
    w.append((tuple(rec['literals']),d['mark'],d['seeds'],ss,d['terminal']))
assert len(w)==194
counts=Counter();clauses=set()
for k,f,seed,ss,term in w:
    p=set(seed);off=f*N;assert all(F[off+x]==1 for x in seed);dct=dict(known)
    for cell in k:
        for ax in family(cell):
            s=cell%N;assert dct.get(ax,s)==s;dct[ax]=s
    for st in ss:
        if st[0]==0:
            _,x,y=st;assert x in p and C[off+x]==C[off+y];p.add(y);counts['original class transfers']+=1
        else:
            _,x,y,z,d,s=st;assert x in p and y in p and len({x,y,z})==3
            assert add(add(x,y),z)==s and rep[add(x,y,-1)]==d
            assert all(dct[rep[add(h,j,-1)]]==s for h,j in combinations((x,y,z),2));p.add(z);counts['original signed joins']+=1
    if term[0]=='exterior':assert term[1] in p and F[off+term[1]]==2;counts['exterior contradictions']+=1
    else:assert term[0]in('capacity','overfull')and len(set(term[1]))==28 and set(term[1])<=p;counts['overfull contradictions']+=1
    clauses.add(tuple(sorted(k)))
old=document(D+'native-hole-coverage/native-59415.json');start=unpack(old,'native_zlib_base64','native_sha256');assert sum(b.bit_count() for b in start)==59415
nextbits=bytearray(start)
oldabs=document(D+'native-hole-coverage/absolute-665559.json');cube=unpack(oldabs,'bitmask_zlib_base64','bitmask_sha256');assert sum(b.bit_count()for b in cube)==665559
prior=document(D+'native-59984-physical.json');bank=unpack(prior,'grouped_zlib_base64','grouped_sha256')
# Every key here is checked against all 59,415 input native rows.
targets={(1,1666581),(2,1013806),(4,337096),(4,338242),(4,338633),(4,812309),(4,812995),(8,673317),(9,580304),(10,566613),(11,241518),(11,923644),(15,247410),(27,1623196),(28,756202),(28,1887726),(31,683762)}
carriers=defaultdict(set);lost=[];nrows=0;offset=0
canonical_fixed={min(family(d*N+t))*N+t for d,t in known.items()}
residual={q:tuple(v for v in q if v not in canonical_fixed) for q in clauses}; assert all(residual.values())
for m in range(36):
    idx,n=struct.unpack_from('<BH',bank,offset);offset+=3;assert idx==m
    for _ in range(n):
        g=struct.unpack_from('<14H',bank,offset);offset+=28
        for _ in range(g[-1]):
            i,a,b,c,codes=struct.unpack_from('<HBBBI',bank,offset);offset+=9
            pos=m*8192+i
            if not bit(start,pos):continue
            nrows+=1;palette=[0]
            for tag in [a,b,c]:
                assert tag%16<13;v=g[tag%16];palette.append(op[v]if tag>=16 else v)
            table={g[j]:palette[(codes>>(2*j))&3] for j in range(13)}
            match=[q for q,terms in residual.items()if all(table.get(k//N)==k%N for k in terms)]
            if match:
                nextbits[pos//8]&=~(1<<(pos%8));lost.append([m,i,sorted(match)])
            for h,k in targets:
                if m==h and table.get(k//N)==k%N:
                    assert all(table.get(v)==k%N for v in family(k)); carriers[m,k].add(i)
assert nrows==59415 and offset==len(bank)
assert len(lost)==90 and len(clauses)==159
newmask=bytearray(cube);final=[]
for m,k in sorted(targets):
    ids=carriers[m,k]
    assert ids and all(not bit(nextbits,m*8192+i)for i in ids)
    d,t=divmod(k,N);arms=family(k);points=arms|{rep[t]};inter=marks[m]&points
    assert len(arms)==3 and min(arms)==d and len(points)==4 and inter
    for q in arms:
        v=q*N+t;assert not bit(newmask,v);newmask[v//8]|=1<<(v%8)
    final.append(dict(required_mark=m,key=k,signed_total=t,three_arms=sorted(arms),long_hole=rep[t],compulsory_nonshort_intersection=sorted(inter),all_previous_native_carrier_ids=sorted(ids)))
res=dict(scope='All regular translation extensions of rooted specimen 323, with no chosen native signed host.',distinct_bare_clauses=len(clauses),original_coordinate_proofs=len(w),verified_operations=counts,prior_native_count=nrows,native_count=sum(b.bit_count()for b in nextbits),prior_native_sha256=sha(start),native_sha256=sha(nextbits),native_zlib_base64=packed(nextbits),original_checked_rows_sha256=sha(bank),removed_rows=sorted(lost),prior_absolute_sha256=sha(cube),new_absent_orbits=final,absolute_signed_cells=sum(b.bit_count()for b in newmask),bitmask_sha256=sha(newmask),bitmask_zlib_base64=packed(newmask),bare_flags_sha256=sha(F),bare_classes_sha256=sha(raw),first_proof_source=first_proof,second_proof_source=second_proof,first_proof_file='stripped-34-native-bare.json',second_proof_commit='e300714c84a2cebcf7d6596b049576a915a75ed5')
assert res['bitmask_sha256']=='5dec0e7a860d7a17de6c2d76d9df0175a7206e044bf4c71f2f08815108abbce7'
assert res['native_sha256']=='7556246604b84d5998bfe9dd59f747320dc6cb2ba86bc75408a5697d4f634dec'
print(json.dumps({k:res[k]for k in ['original_coordinate_proofs','verified_operations','native_count','absolute_signed_cells','bitmask_sha256','native_sha256','new_absent_orbits']},separators=(',',':')))
