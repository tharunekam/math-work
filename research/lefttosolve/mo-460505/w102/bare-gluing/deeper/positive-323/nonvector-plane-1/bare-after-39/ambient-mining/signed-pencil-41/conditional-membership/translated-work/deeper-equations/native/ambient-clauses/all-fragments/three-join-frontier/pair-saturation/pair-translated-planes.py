"""Check all translated marked-plane identifications newly involving a forced point."""
from pathlib import Path
import hashlib,importlib.util,json,struct,sys
N=2187
def main():
    matcher=Path(sys.argv[1]).resolve();prefix=Path(sys.argv[2]);left,right=map(int,sys.argv[3:5])
    spec=importlib.util.spec_from_file_location('w102_canonical_translates',matcher)
    lib=importlib.util.module_from_spec(spec);spec.loader.exec_module(lib)
    raw=Path(str(prefix)+'.ledger').read_bytes()
    assert len(raw)==N*3481 and 3 not in raw
    frozen=Path('physical-6118.bin').read_bytes()
    assert len(frozen)==len(raw)
    bare=[i for i,v in enumerate(frozen) if v==1]
    fresh=[i for i,(v,b) in enumerate(zip(raw,frozen)) if v==1 and b!=1]
    labels=dict(tuple(map(int,l.split())) for l in Path('native-initial.txt').read_text().splitlines())
    for m,r,*v in struct.iter_unpack('<BH'+'HH'*13,Path('native.bin').read_bytes()):
        if (m,r) in [(19,left),(33,right)]:
            for d,t in zip(v[::2],v[1::2]):assert labels.setdefault(d,t)==t
    block=[[sum(((a//p+b//p)%3)*p for p in (1,3,9,27)) for b in range(81)] for a in range(81)]
    def add(a,b):return block[a%81][b%81]+81*block[a//81][b//81]
    negative=[add(a,a) for a in range(N)]
    def sub(a,b):return add(a,negative[b])
    def axis(x,y):
        d=sub(x,y);return min(d,negative[d])
    result=lib.check_translates(bare,fresh,raw.__getitem__,labels,add,sub,axis)
    record={'native_rows':[[19,left],[33,right]],'newly_visible_positive_cells':len(fresh),'saturated_signed_ledger_sha256':hashlib.sha256(raw).hexdigest()}
    claims=[]
    if result:
        record['witness'],claims=result
        assert len(set(claims))==len(claims) and all(raw[k]&pole for k,pole in claims)
        record['required_memberships']=claims
    Path(str(prefix)+'.geometry.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
    Path(str(prefix)+'.claims').write_text(''.join(f'{c} {v}\n' for c,v in claims))
if __name__=='__main__':main()
