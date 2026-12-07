"""From the bare physical facts, verify the two proof streams, every native row and each lost carrier."""
import struct,array,base64,hashlib,json,zlib,sys
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from functools import lru_cache
N=2187
read=lambda p:json.loads(Path(p).read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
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
src=read('specimen-323-original.json')
pts=[3*sum(x*3**(5-i) for i,x in enumerate(r))+p for r,p in zip(src['rows'],src['phases'])]
known={1:0}; marks=[]
for a,b,c in src['specification']:
    p=[pts[a],pts[b],add(pts[c],1)];t=add(add(*p[:2]),p[2]);axes={rep[add(x,y,-1)]for x,y in combinations(p,2)}
    known.update((d,t)for d in axes);marks.append(axes|{rep[t]})
assert len(known)==109 and all(len(m)==4 for m in marks)
bare=Path('/tmp/w102-joint-bare-p1');F=(bare/'flags.bin').read_bytes(); C=array.array('I');raw=(bare/'classes.bin').read_bytes();C.frombytes(raw)
assert sha(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
if sys.byteorder!='little':C.byteswap()
a=read('stripped-34-native-bare.json');b=read('/tmp/w102-shortdomain-dec07/disjunction/host-supply/native-physical/bare-86.json');assert sha(F)==a['flag_sha256']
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
old=read('bare-59415-665484-physical.json');start=unpack(old,'native_zlib_base64','native_sha256');assert sum(b.bit_count() for b in start)==59415
nextbits=bytearray(start)
oldabs=read('verified-bare-disjoint.json');cube=unpack(oldabs,'bitmask_zlib_base64','bitmask_sha256');assert sum(b.bit_count()for b in cube)==665559
prior=read('../native1426-current/inputs/bank.json');bank=unpack(prior,'grouped_zlib_base64','grouped_sha256')
first=read('crosswalk-108-and-86-bare.json')
targets={(m,k):set(ids)for m,k,ids in first['additional_native_last_carrier_long_families']}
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
assert {(m,i)for m,i,_ in lost}=={(m,i)for m,i,_ in first['individual_row_exclusions']}
newmask=bytearray(cube);final=[]
for (m,k),ids in targets.items():
    assert carriers[m,k]==ids and all(not bit(nextbits,m*8192+i)for i in ids)
    d,t=divmod(k,N);arms=family(k);points=arms|{rep[t]};inter=marks[m]&points
    assert len(arms)==3 and min(arms)==d and len(points)==4 and inter
    for q in arms:
        v=q*N+t;assert not bit(newmask,v);newmask[v//8]|=1<<(v%8)
    final.append(dict(required_mark=m,key=k,signed_total=t,three_arms=sorted(arms),long_hole=rep[t],compulsory_nonshort_intersection=sorted(inter),all_previous_native_carrier_ids=sorted(ids)))
res=dict(scope='All regular translation extensions of rooted specimen 323, with no chosen native signed host.',distinct_bare_clauses=len(clauses),original_coordinate_proofs=len(w),verified_operations=counts,prior_native_count=nrows,native_count=sum(b.bit_count()for b in nextbits),prior_native_sha256=sha(start),native_sha256=sha(nextbits),native_zlib_base64=packed(nextbits),original_checked_rows_sha256=sha(bank),removed_rows=sorted(lost),prior_absolute_sha256=sha(cube),new_absent_orbits=final,absolute_signed_cells=sum(b.bit_count()for b in newmask),bitmask_sha256=sha(newmask),bitmask_zlib_base64=packed(newmask),bare_flags_sha256=sha(F),bare_classes_sha256=sha(raw),first_proof_source=first['first_proof'],second_proof_source=first['second_proof'],first_proof_file='stripped-34-native-bare.json',second_proof_commit='e300714c84a2cebcf7d6596b049576a915a75ed5')
Path('absolute-665610-and-native-59325.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print('cold bare',res['absolute_signed_cells'],res['bitmask_sha256'],res['native_count'],res['native_sha256'],len(lost),len(final),counts,[(r['three_arms'][0],r['signed_total'])for r in final])
