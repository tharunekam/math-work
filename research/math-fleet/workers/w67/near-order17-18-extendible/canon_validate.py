"""Validation and timing of native canonical forms on complete independent catalogues."""
import ctypes,gzip,hashlib,itertools,json,math,random,time,sys
from pathlib import Path
C=ctypes.CDLL(str(Path('canon3.so').resolve()));C.canonical_triples.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_void_p,ctypes.c_void_p]
def label(n,raw):
    out=ctypes.create_string_buffer(len(raw));pi=ctypes.create_string_buffer(n)
    assert C.canonical_triples(n,raw,out,pi)==0
    return out.raw,pi.raw
def action(n,raw,perm):
    rows=list(itertools.combinations(range(n),3));pos={t:i for i,t in enumerate(rows)};x=int.from_bytes(raw,'little')
    y=sum(1<<pos[tuple(sorted(perm[v] for v in row))] for i,row in enumerate(rows) if x>>i&1)
    return y.to_bytes(len(raw),'little')
if __name__=='__main__':
 rng=random.Random(57419);records=[]
 for n,path in [(9,'n9.bin.gz'),(17,'size404-from335.gz'),(18,'roster823.gz'),(18,'size484-from405.roster.gz')]:
    raw=gzip.decompress(Path(path).read_bytes());width=(math.comb(n,3)+7)//8
    seen=set();start=time.monotonic();probes=0
    for k in range(0,len(raw),width):
      b=raw[k:k+width];key,pi=label(n,b)
      assert sorted(pi)==list(range(n)) and key not in seen;seen.add(key)
      if (k//width)%103==0:
        assert action(n,b,pi)==key
        s=rng.sample(range(n),n);ren=action(n,b,s)
        assert label(n,ren)[0]==key;probes+=1
    rec={'n':n,'path':path,'distinct_nonisomorphic_inputs':len(seen),'randomized_invariance_probes':probes,'seconds':round(time.monotonic()-start,3),'input_sha256':hashlib.sha256(raw).hexdigest()}
    records.append(rec);print(json.dumps(rec),flush=True)
 Path('canon-validation.json').write_text(json.dumps(records,indent=2)+'\n')
