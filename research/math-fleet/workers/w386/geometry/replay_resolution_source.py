"""Independently read the emitted numeric Lean literals and reconstruct each exact mask."""
import json, sys, re, hashlib, time
from pathlib import Path
from backward import bits, resolve
from encode_resolution import Q, prep

def fields(s, name, group):
    rows = []
    for line in s.splitlines():
        if line.startswith('private def '+name+'Block'):
            for a, b in re.findall(r'\(0x([0-9a-f]+),0x([0-9a-f]+)\)', line):
                tag, word = int(a,16), int(b,16)
                for k in range(group):
                    if tag < 65536:
                        start, size = tag*k, tag
                    else:
                        code = tag-65536; stride = code%32
                        offsets = code>>(5+stride*k); mask = (1<<stride)-1
                        start=offsets&mask; size=((offsets>>stride)&mask)-start
                    rows.append((word>>start)&((1<<max(0,size))-1))
    return rows

def digits(x,w,lim):
    digs=[]
    while x>1 and len(digs)<lim:
        digs.append(x & ((1<<w)-1)); x >>= w
    assert x==1
    return digs

def main(mode):
    job = Q/('kernel-'+mode); path=job/'ResolutionData.lean';code=path.read_text();nb,ids,lits,raw=prep(mode)
    base=int(re.search(r'if t < (\d+) then',code)[1])
    w,limit=map(int,re.search(r'\(unpack (\d+) (\d+) \(reasonRead',code).groups())
    ini,rs,pair=fields(code,'initial',32),fields(code,'reason',32),fields(code,'pair',64)
    def expand(t):
        if t<base:return [t]
        x=pair[t-base]
        return expand(x&((1<<w)-1))+expand(x>>w)
    db=[];missing=mult=updates=0;start=time.monotonic()
    for idx,l in enumerate(lits):
        expected=bits([(d//2+1)*(1 if d%2 else -1) for d in l])
        if idx<nb:
            row=digits(ini[idx],12,5);assert row==l
            db.append(expected);continue
        comp=digits(rs[idx-nb],w,limit)
        hints=[k for token in comp for k in expand(token)]
        assert sorted(hints)==sorted(raw[idx-nb]) and all(0<=k<idx for k in hints)
        v=db[hints[0]]
        for k in hints[1:]:
            v,c=resolve(v, db[k]);missing+=c==0;mult+=c>1;updates+=1
        assert v==expected, (idx-nb,idx,'resolution mismatch',len(hints))
        db.append(v)
    assert db[-1]==(0,0)
    out={'case':mode,'sha256':hashlib.sha256(code.encode()).hexdigest(),'input_rows_equal':nb,'learned_rows_equal':len(raw),'updates':updates,'missing':missing,'multiple_complements':mult,'empty':True,'sec':round(time.monotonic()-start,3)}
    print(out);(job/'independent-replay.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
