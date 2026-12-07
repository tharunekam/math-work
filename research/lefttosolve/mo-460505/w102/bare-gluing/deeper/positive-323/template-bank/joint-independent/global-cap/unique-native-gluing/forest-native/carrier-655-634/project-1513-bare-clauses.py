import base64, hashlib, json, struct, sys, zlib
from pathlib import Path

N = 2187
OLD_MISSING = [(11,209),(11,211),(11,229),(11,231),(11,2577),(11,2578),(11,2579),(11,2580),(11,3693),(11,3694),(11,3695),(11,3696),(19,1349),(19,1350),(19,4517),(31,1121),(31,1122),(31,1265),(31,1266),(31,1267),(31,1268),(33,4109),(33,4110),(19,2815),(19,4225)]
LOST5 = [1767,1768,3459,3460,3527,3825,3826]
ALPHA = '004de36ed56fe5865e040ab22c7943e057953f5eade71551fb2a43e8cf26af83'

def hash_(x):
    return hashlib.sha256(x).hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def plus(x,y):
    s=0
    for k in range(7):
        s+=3**k*((x%3+y%3)%3)
        x//=3; y//=3
    return s

def neg(x):
    return plus(x,x)

def rep(x):
    return min(x,neg(x))

def arms(k):
    d,t=divmod(k,N)
    return sorted({rep(d),rep(plus(d,t)),rep(plus(d,neg(t)))})

def decode_rows(archive):
    stream=zlib.decompress(base64.b64decode(archive['grouped_zlib_base64']))
    assert hash_(stream)==archive['grouped_sha256']
    i=0; rows=[]
    def take(fmt):
        nonlocal i
        val=struct.unpack_from(fmt,stream,i); i+=struct.calcsize(fmt)
        return val
    for mark in range(36):
        s,groups=take('<BH')
        assert s==mark
        for _ in range(groups):
            *axes,n=take('<14H')
            for _ in range(n):
                id,a,b,c,packed=take('<H3BI')
                totals=[0]+[(neg(axes[v&15]) if v&16 else axes[v&15]) for v in (a,b,c)]
                tab=[(d,totals[(packed>>(2*j))&3]) for j,d in enumerate(axes)]
                cells={N*min(d for d,t in tab if t==g)+g for g in totals[1:]} | {N*d for d,t in tab if t==0}
                assert len(cells)==7
                rows.append((s,id,cells))
    assert i==len(stream) and len(rows)==59984
    return rows

def run(data,absolute,filenames):
    rows=decode_rows(read(data));base=set(OLD_MISSING)|{(5,id) for id in LOST5}
    bits=bytearray(zlib.decompress(base64.b64decode(read(absolute)['bitmask_zlib_base64'])))
    assert hash_(bits)==ALPHA
    def denied(k):
        return bool(bits[k>>3]>>(k%8)&1)
    active=[x for x in rows if x[:2] not in base and not any(map(denied,x[2]))]
    assert len(active)==59558
    fixed={2187};old_by={}; old_marks={}
    for s in range(36):
        common=set.intersection(*(cells for m,_,cells in rows if m==s))
        assert len(common)==1
        old_marks[s]=next(iter(common)); fixed.update(common)
    for m,id,cs in active:
        for k in cs:
            if k%N:old_by.setdefault(k,[]).append([m,id])
    clauses={}; inputs={}
    for path in filenames:
        raw=Path(path).read_bytes(); inputs[Path(path).name]=hash_(raw)
        doc=json.loads(raw)
        for record in doc['proofs']:
            keys=tuple(sorted(set(record['signed'])-fixed)); assert keys
            clauses[keys]=Path(path).name
    index={}
    for c in clauses:
        index.setdefault(c[0],[]).append(c)
    dead=[]; retained=[]; singles={c[0] for c in clauses if len(c)==1}
    for m,id,cs in active:
        hits=[c for k in cs for c in index.get(k,()) if all(v in cs for v in c)]
        if hits:
            cause=min(hits,key=lambda c:(len(c),c)); dead.append([m,id,cause,clauses[cause]])
        else:retained.append((m,id,cs))
    after={c for row in retained for c in row[2]}
    lost=[]
    for k in sorted(set(old_by)-after):
        if k in singles:continue
        d,t=divmod(k,N); geometry=arms(k)+[rep(t)]
        witness=[[m,id,old_marks[m],sorted(set(geometry)&set(arms(old_marks[m])))] for m,id in old_by[k] if set(geometry)&set(arms(old_marks[m]))]
        if witness:lost.append({'key':k,'before':old_by[k],'common_nonshort':witness})
    for k in singles|{r['key'] for r in lost}:
        d,t=divmod(k,N)
        for a in arms(k):
            key=N*a+t; bits[key>>3]|=1<<(key%8)
    return dict(previous_absolute_sha256=ALPHA,source_files=inputs,previous_native_count=len(active),remaining_native_count=len(retained),deaths=dead,lost=lost,unaries=sorted(singles),final_absolute_cells=sum(b.bit_count() for b in bits),final_absolute_sha256=hash_(bits))

if __name__=='__main__':
    print(json.dumps(run(sys.argv[1],sys.argv[2],sys.argv[3:]),separators=(',',':')))
