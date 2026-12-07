"""Replay full 7#1352 + one physical native plane positive hulls; skip the reserved mark 19."""
import array,base64,collections,hashlib,json,sys,zlib
from pathlib import Path
p=Path(sys.argv[1]);N=2187
def digest(b):return hashlib.sha256(b).hexdigest()
def decode(path,field):
    v=json.loads(path.read_bytes());r=zlib.decompress(base64.b64decode(v[field+'_zlib_base64']));assert digest(r)==v[field+'_sha256'];return r
def add(x,y):
    return sum(((x//w+y//w)%3)*w for w in (1,3,9,27,81,243,729))
neg=[add(i,i) for i in range(N)]
def rep(z):return min(z,neg[z])
def axis(x,y):return rep(add(x,neg[y]))
def key(d,t):return min(rep(d),rep(add(d,t)),rep(add(d,neg[t])))*N+t
def arms(d,t):return {rep(d),rep(add(d,t)),rep(add(d,neg[t]))}
flags=(p/'physical-1352-saturated.u8').read_bytes(); c=(p/'classes-1352.u32').read_bytes()
assert digest(flags)=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9' and digest(c)=='76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4'
cls=array.array('I');cls.frombytes(c)
if sys.byteorder!='little':cls.byteswap()
fixed=dict(tuple(map(int,l.split())) for l in (p/'known.tsv').read_bytes().splitlines());assert len(fixed)==119
hs=p/'host-supply';base=hs/'exact'; out=hs/'native-physical'
models={};tabs={};support_before=collections.defaultdict(set);cat=json.loads((p/'all-native-meeting-lines.json').read_bytes())['native_marks']
for l in (base/'rows.tsv').open():
    m,i,*v=map(int,l.split()); cells=dict(zip(v[::2],v[1::2]));models[m,i]=cells
    tabs[m,i]={key(d,t) for d,t in cells.items()};assert len(tabs[m,i])==7
    for k in tabs[m,i]:support_before[m,k].add(i)
bits=bytearray(decode(p/'native-after-single-hulls.json','native'));before=sum(a.bit_count() for a in bits)
counters=collections.Counter(); seen=set(); dead={};full_proofs=[]
for m in range(36):
    if m in [7,19]:continue
    f=out/f'mark-{m}.tsv'
    for line in f.open():
        words=iter(map(int,line.split()));i=next(words);mark=next(words);assert (m,i) not in seen;seen.add((m,i));cells=models[m,i]
        pos=8192*m+i;assert bits[pos//8]&(1<<(pos%8))
        if mark==-1:
            assert next(words,None) is None;continue
        assert 0<=mark<3481
        orig={**fixed,**cells};off=mark*N
        q=next(words);seed=[next(words) for j in range(q)];pp=set(seed);assert len(seed)==len(pp) and all(0<=v<N and flags[off+v]==1 for v in seed)
        steps=[];uses=set()
        for _ in range(next(words)):
            typ,x,y=next(words),next(words),next(words);assert x in pp
            if typ:
                assert typ==1 and y in pp
                z,d,s=next(words),next(words),next(words)
                assert len({x,y,z})==3 and axis(x,y)==d and add(add(x,y),z)==s
                assert all(orig.get(v)==s for v in [d,axis(x,z),axis(y,z)])
                if not all(fixed.get(v)==s for v in [d,axis(x,z),axis(y,z)]):uses.add(key(d,s))
                pp.add(z);steps.append([typ,x,y,z,d,s]);counters['join']+=1
            else:
                assert cls[off+x]==cls[off+y];pp.add(y);steps.append([typ,x,y]);counters['transfer']+=1
        terminal=next(words)
        if terminal<0:
            assert terminal==-1
            dest=[next(words) for i in range(next(words))];assert len(dest)==28 and len(set(dest))==28 and set(dest)<=pp
            last=['capacity',dest];counters['capacity']+=1
        else:
            assert terminal in pp and flags[off+terminal]==2;last=['exterior',terminal];counters['exterior']+=1
        assert next(words,None) is None and uses
        i=pos%8192;dead[m,i]=sorted(uses);bits[pos//8]&=~(1<<(pos%8));full_proofs.append([m,i,mark,seed,steps,last,sorted(uses)])
assert seen=={s for s in models if s[0] not in [7,19]}
mask=bytearray(decode(base/'carrier-deficits.json','bitmask'));excluded={}
for (m,k),rows in sorted(support_before.items()):
    d,t=divmod(k,N);ax=arms(d,t)
    if not t or mask[k//8]>>(k%8)&1 or not all((m,i) in dead for i in rows):continue
    if not (ax|{rep(t)}) & set(cat[str(m)]['support']):continue
    for q in ax:
        v=q*N+t;assert not (mask[v//8]>>(v%8)&1);mask[v//8]|=1<<(v%8)
    excluded[k]=[m,sorted(rows)]
raw=(json.dumps(full_proofs,separators=(',',':'))+'\n').encode()
j=dict(condition='7#1352 fixed; each physical proof assumes only one other native host plus stated fixed root. All mark19 branches omitted.',prior_native_count=before,native_tested=len(seen),explicit_contradictions=len(dead),counts=dict(counters),newly_lost_long_families=excluded,trace_sha256=digest(raw),trace_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),native_survivors=sum(b.bit_count() for b in bits),native_sha256=digest(bits),native_zlib_base64=base64.b64encode(zlib.compress(bits,9)).decode(),updated_cells=sum(s.bit_count() for s in mask),bitmask_sha256=digest(mask),bitmask_zlib_base64=base64.b64encode(zlib.compress(mask,9)).decode())
(out/'all-34.json').write_text(json.dumps(j,separators=(',',':'))+'\n')
print({k:v for k,v in j.items() if k in ['native_tested','explicit_contradictions','native_survivors','updated_cells','bitmask_sha256','counts']},'new',len(excluded))
