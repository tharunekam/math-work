"""Replay the fixed-1426 single additional native scans and project loss of every marked carrier."""
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
import argparse,array,hashlib,json,struct,zlib,base64,sys
N=2187
E=Path('/tmp/w102-jointaudit-1426-exact')
out=Path('/tmp/w102-jointaudit-1426-pairphysical')
def sha(raw):return hashlib.sha256(raw).hexdigest()
def pack(raw):return base64.b64encode(zlib.compress(raw,9)).decode()
def load(path):return json.loads(Path(path).read_bytes())
def plus(a,b,sign=1):
    v=0
    for w in (1,3,9,27,81,243,729):v+=(a//w+sign*(b//w))%3*w
    return v
neg=[plus(a,a)for a in range(N)]
def rep(x):return min(x,neg[x])
@lru_cache(None)
def key(d,t):return min(d,rep(plus(d,t)),rep(plus(d,t,-1)))*N+t
def axis(x,y):return rep(plus(x,y,-1))
flags=(out/'flags-plus-p1.bin').read_bytes();classes=Path('/tmp/w102-jointaudit-scalar1426/classes.bin').read_bytes()
assert sha(flags)=='5840ae3c539a21d5b50d68dd0bb08a039b1bd3bce2780a63cb5ed1fe6c417003' and sha(classes)=='7c228a945a1cae565300a49f2d88ada045ec575f67d2f7db7718b8cf01273b8b'
ids=array.array('I');ids.frombytes(classes)
if sys.byteorder!='little':ids.byteswap()
facts=dict(tuple(map(int,l.split()))for l in (E/'known-119.tsv').read_bytes().splitlines());assert len(facts)==119
marks={m:set(ds)for m,*ds in(list(map(int,l.split()))for l in (E/'marks.tsv').read_bytes().splitlines())}
allrows={};roster=bytearray(36*1024);carriers=defaultdict(set)
for line in (E/'rows.tsv').read_bytes().splitlines():
    m,i,*v=map(int,line.split());a=dict(zip(v[::2],v[1::2]));assert len(a)==13 and (m,i)not in allrows
    allrows[m,i]=a
    for d,t in a.items():carriers[m,key(d,t)].add(i)
    b=m*8192+i;roster[b//8]|=1<<(b%8)
docs=[];dead=set();seen=set();counts=Counter()
for m in range(36):
    if m in [7,19]:continue
    for line in (out/f'mark-{m}.tsv').read_bytes().splitlines():
        r=iter(map(int,line.split()));i=next(r);f=next(r);assert(m,i)in allrows and(m,i)not in seen;seen.add((m,i))
        if f<0:assert f==-1 and next(r,None) is None;continue
        native=allrows[m,i];assert all(q not in facts or facts[q]==v for q,v in native.items());signed=facts|native
        base=N*f;seed=[next(r)for _ in range(next(r))];p=set(seed);assert 0<=f<3481 and all(0<=v<N and flags[base+v]==1 for v in p)
        path=[];novel=set()
        for _ in range(next(r)):
            kind=next(r);x,y=next(r),next(r);assert 0<=x<N and 0<=y<N and x in p
            if kind==1:
                z,d,t=next(r),next(r),next(r);assert y in p and z not in p and 0<=z<N and len({x,y,z})==3
                sides={axis(x,y),axis(y,z),axis(x,z)};assert axis(x,y)==d and plus(plus(x,y),z)==t and all(signed.get(q)==t for q in sides)
                if any(facts.get(q)!=t for q in sides):novel.add(key(d,t))
                path.append([1,x,y,z,d,t]);p.add(z);counts['signed joins']+=1
            else:
                assert kind==0 and y not in p and ids[base+x]==ids[base+y]
                path.append([0,x,y]);p.add(y);counts['class transfers']+=1
        t=next(r)
        if t==-1:
            pts=[next(r)for _ in range(next(r))];assert len(pts)==len(set(pts))==28 and set(pts)<=p
            terminal=['overfull',pts];counts['overfull']+=1
        else:
            assert 0<=t<N and t in p and flags[base+t]==2;terminal=['exterior',t];counts['exterior']+=1
        assert next(r,None) is None and novel
        dead.add((m,i));b=8192*m+i;roster[b//8]&=~(1<<(b%8))
        docs.append([m,i,f,seed,path,terminal,sorted(novel)])
assert seen=={p for p in allrows if p[0]not in [7,19]}
before=load('326-independent-replay.json');buf=bytearray(zlib.decompress(base64.b64decode(before['bitmask_zlib_base64'])));assert sha(buf)==before['bitmask_sha256']
exclude={}
for (m,k),available in sorted(carriers.items()):
    d,t=divmod(k,N);arms={d,rep(plus(d,t)),rep(plus(d,t,-1))}
    if t and not buf[k//8]&(1<<(k%8)) and all((m,i)in dead for i in available) and (arms|{rep(t)})&marks[m]:
        exclude[k]=[m,sorted(available)]
        for q in arms:
            v=q*N+t;assert not buf[v//8]&(1<<(v%8));buf[v//8]|=1<<(v%8)
raw=(json.dumps(docs,separators=(',',':'))+'\n').encode()
doc=dict(scope='Fixed native mark 7 donor 1426. One additional compulsory table at a time, over 34 marks other than 7 and 19.',proof_count=len(docs),primitive_steps=counts,tested=len(seen),initial_native_count=len(allrows),final_native_count=len(allrows)-len(dead),exclusions_by_mark=dict(Counter(m for m,i in dead)),native_sha256=sha(roster),native_zlib_base64=pack(roster),newly_absent_families=exclude,previous_signed_sha256=before['bitmask_sha256'],signed_cells=sum(x.bit_count()for x in buf),bitmask_sha256=sha(buf),bitmask_zlib_base64=pack(buf),raw_proof_sha256=sha(raw),raw_proof_zlib_base64=pack(raw))
Path('two-native-34-physical.json').write_text(json.dumps(doc,separators=(',',':'))+'\n');print(len(seen),len(docs),len(exclude),doc['signed_cells'],doc['bitmask_sha256'],counts)
