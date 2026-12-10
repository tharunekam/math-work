"""Independent replay of the bound 373 packet, without solving the instance again."""
from pathlib import Path
import sys,json,hashlib,re
raw=json.loads(Path('base373.json').read_bytes())
item=json.loads(Path('pruned373.json').read_bytes())
packet=Path("packet373.txt").read_bytes()
core=Path("numeric/copy-batch/CopyCore.lean").read_text()
assert item['index']==373 and len(raw)==9538 and len(packet)==126814
words=list(map(int,re.search(r'validWords : Array Nat := #\[([0-9,]+)\]',core)[1].split(',')))
assert len(words)==990 and words[373]==item['word']==5461
pairs=re.findall(r'if w\.testBit (\d+) then (\d+) else (\d+)',core)
units=[int(p if item['word']>>int(k)&1 else q) for k,p,q in pairs]
assert len(units)==14 and item['units']==units
bits=buf=offset=0
def digit(b):
    assert 35<=b<=126 and b!=92
    return b - (36 if b>92 else 35)
def take(w):
    global bits,buf,offset
    for _ in range(2):
        if bits<w:
            assert offset+1<len(packet)
            group=digit(packet[offset])+91*digit(packet[offset+1])
            assert group<8192
            buf |= group << bits
            bits+=13
            offset+=2
    assert bits>=w
    a=buf & ((1<<w)-1)
    bits-=w
    buf >>= w
    return a
decoded=[]
lit_tokens=copy_tokens=0
count=take(11)
assert count==1499
for j in range(count):
    parents=[]
    for _ in range(take(9)):
        x=take(14)
        if x<11264:
            parents.append(x)
            lit_tokens+=1
        else:
            copy_tokens+=1
            k=x-11264
            src=j-1-k//512
            start=k%512
            stop=start+take(3)+2
            assert 0<=src<j and stop<=len(decoded[src])
            parents.extend(decoded[src][start:stop])
    assert parents and all(0<=x<9552+j for x in parents)
    decoded.append(parents)
assert decoded==item['parents'] and offset==len(packet) and buf==0
assert json.loads(Path('case373.json').read_bytes())==dict(item,packet=packet.decode())
assert ''.join(json.loads(Path('chunks373.json').read_bytes()))==packet.decode()
def clause(row):
    pair=[0,0]
    for x in row:
        pair[x%2] |= 1 << (x//2)
    return tuple(pair)
def pivot(mask):
    index=0
    for fuel in reversed(range(11)):
        shift=1<<fuel
        high=mask >> shift
        if high!=0:
            mask=high
            index+=shift
    return index
def resolve(a,b):
    pos=a[0]&b[1]
    neg=b[0]&a[1]
    assert pos.bit_count()+neg.bit_count()==1
    if pos==0: a,b=b,a
    mask=a[0]&b[1]
    k=pivot(mask)
    assert 1<<k == mask
    return (a[0]^(1<<k)) | b[0], a[1] | (b[1]^(1<<k))
base=list(map(clause,raw+[[u] for u in units]))
assert len(base)==9552
db=base.copy()
peak=0
for j,ps in enumerate(decoded):
    a=db[ps[0]]
    for i in ps[1:]:
        a=resolve(a,db[i])
        peak=max(peak,a[0].bit_count()+a[1].bit_count())
    assert a[0]&a[1]==0
    assert (a==(0,0))==(j+1==len(decoded))
    db.append(a)
assert len(db)==11051 and db[-1]==(0,0)
needed={11050}
for i in reversed(range(9552,11051)):
    assert i in needed
    needed.update(decoded[i-9552])
def literals(pair):
    o=[]
    for sign,m in enumerate(pair):
        while m:
            x=m&(-m)
            o.append(2*(x.bit_length()-1)+sign)
            m-=x
    return sorted(o)
learned=[literals(z) for z in db[9552:]]
assert list(map(clause,learned))==db[9552:]
Path('learned373.json').write_text(json.dumps(learned,separators=(',',':')))
chunks={}
for slots in [8,16,32,64,128]:
    group=[]
    for start in range(0,count,slots):
        stop=min(start+slots,count)
        external=sorted({k for row in decoded[start:stop] for k in row if 9552<=k<9552+start})
        live={k:clause(learned[k-9552]) for k in external}
        def get(id):
            return base[id] if id<9552 else live[id]
        for j in range(start,stop):
            ps=decoded[j]
            a=get(ps[0])
            for id in ps[1:]: a=resolve(a,get(id))
            assert a==db[j+9552]
            live[j+9552]=a
        group.append([start,stop,len(external),sum(len(row) for row in decoded[start:stop])])
    chunks[slots]=dict(blocks=len(group),max_external=max(t[2] for t in group),max_references=max(t[3] for t in group))
def bind(path):
    b=Path(path).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest())
stats=json.loads(Path('stats373.json').read_text())
stats.update(steps=count,references=sum(map(len,decoded)),cuts=sum(len(row)-1 for row in decoded),literal_tokens=lit_tokens,copy_tokens=copy_tokens,zero_padding_bits=bits,terminal_id=len(db)-1,terminal_masks=list(db[-1]),used_selected=sum(k<9538 for k in needed),used_units=sum(9538<=k<9552 for k in needed),used_learned=len(learned),maximum_learned_width=max(map(len,learned)),peak_intermediate_width=peak,independent_recomposition=chunks,files={p:bind(p) for p in ['hosted/proof.lean','hosted/pinned.lean','baseline/archive_base64/formula.mjs','numeric/fixed-trace-feasibility/analyze.mjs','numeric/copy-batch/CopyCore.lean','numeric/copy-batch/lz.mjs','pruned373.json','case373.json','base373.json','learned373.json','chunks373.json','packet373.txt']},lean_verdict=False,official_checker_run=False)
Path('check373.json').write_text(json.dumps(stats,indent=2)+'\n')
print(json.dumps({k:v for k,v in stats.items() if k!='files'}))
