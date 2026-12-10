"""Replay the immutable H3 tape and compare exact ordered packed-neighbor enumeration.
Simulates the current Lean sweepPruned and twoHopMask definitions, not Lean runtime.
"""
from pathlib import Path
import sys,json,time,collections,hashlib
src=Path(sys.argv[1]); replay=Path(__file__).with_name('replay.py')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8'
assert hashlib.sha256(replay.read_bytes()).hexdigest()=='587c14102f968b25cb9cf51847c277c5894676b064d20ff425083370f946ebb4'
s=replay.read_text().replace('944677081cafb6f018a721350077fc05dde9f57ac9c85505421d32467629820a',hashlib.sha256(src.read_bytes()).hexdigest()).split('t0=time.perf_counter();root=')[0]
args=sys.argv;sys.argv=[str(replay),str(src)];E={};exec(compile(s,str(replay),'exec'),E);sys.argv=args
orig=E['endpoint_sweep'];counts=collections.Counter();by_depth=collections.Counter();seen=set(); N=21

def sparse(bits):
    out=[]
    for _ in range(N):
        if not bits:break
        i=bits.bit_length()-1;out.append(i);bits%=1<<i
    assert not bits
    return out[::-1]

def neighbors(rows,v):
    bits=rows[v];expected=[i for i in range(N) if bits>>i&1];actual=sparse(bits)
    assert actual==expected,(bits,expected,actual)
    counts['neighbor_queries']+=1;counts['baseline_range_bit_tests']+=N;counts['sparse_log2_and_mod_pairs']+=len(actual)
    counts['sparse_zero_tests']+=len(actual)+(len(actual)<N);seen.add(bits)
    return actual

def remove(row,used,active):return (active^(active&row))|(active&used)

def checked(rows,start,active):
    expected=orig(rows,start,active)
    def search(d,v,used,a):
        counts['sweep_calls']+=1
        if d==0:return a&~(1<<v)
        if d==1:return remove(rows[v],used,a)
        if a&used==a:return a
        if d==2:
            mask=0
            for w in neighbors(rows,v):
                if not used>>w&1:mask|=rows[w]&~(1<<w)
            return remove(mask,used,a)
        for w in neighbors(rows,v):
            if used>>w&1 or a==0:continue
            marked=used|(1<<w)
            if rows[w]&marked==rows[w]:continue
            a=search(d-1,w,marked,a)
        return a
    for d in (3,7,15):
        before=counts['neighbor_queries'];active=search(d,start,1<<start,active);by_depth[d]+=counts['neighbor_queries']-before
    counts['sweep_queries']+=1;assert active==expected,(rows,start,active,expected)
    return expected
E['endpoint_sweep']=checked
start=time.perf_counter();root=tuple(((1<<(i-1)) if i>0 else 0)|((1<<(i+1)) if i+1<N else 0) for i in range(N));end=E['visit'](root,0,0,1)
r={'scope':'Independent numerical replay only, not Lean acceptance or timing','source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'states':E['stats']['nodes'],'final_offset':end,'counts':dict(counts),'neighbor_queries_by_depth':dict(by_depth),'distinct_row_masks':len(seen),'elapsed_seconds':round(time.perf_counter()-start,3),'exit_status':0}
print(json.dumps(r,indent=2))
