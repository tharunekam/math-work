"""Replace small balanced lookup branches by bounded arrays with identical out-of-range behavior."""
from pathlib import Path
from hashlib import sha256
import re,json,sys
from render import HERE
pattern=re.compile(r'^(private def (\w+)Block(\d+) \((?:_?q) : Nat\) : Nat × Nat := )(.+)$',re.M)
pair=re.compile(r'\((0x[0-9a-f]+),(0x[0-9a-f]+)\)')
def convert(s):
    def f(m):
        entries=pair.findall(m[4])
        if len(entries)<=1:return m[0]
        assert 1<len(entries)<=16
        b=int(m[3]);lo=16*b
        bounds=[int(k) for k in re.findall(r'if q < (\d+) then',m[4])]
        assert sorted(bounds)==list(range(lo+1,lo+len(entries)))
        var='q' if not lo else f'(q-{lo})'
        lit=','.join('('+a+','+b+')' for a,b in entries)
        return f'private def {m[2]}Block{b} (q : Nat) : Nat × Nat := (#['+lit+f'] : Array (Nat × Nat)).getD (min {var} {len(entries)-1}) (0,0)'
    return pattern.sub(f,s)

if __name__=='__main__':
 w=HERE/'H3-c48-flat8'
 res={}
 for name in ('FlatLearned','FlatHints'):
    f=w/(name+'.lean');old=f.read_text();s=convert(old)
    res[name]=dict(old=len(old.encode()),new=len(s.encode()),sha256=sha256(s.encode()).hexdigest())
    out=w/'array';out.mkdir(exist_ok=True);(out/(name+'.lean')).write_text(s)
 print(res,flush=True)
 (w/'array'/'size.json').write_text(json.dumps(res,indent=2)+'\n')
