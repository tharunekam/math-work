"""Collect translations/reflections only from independently verified AP-only witnesses."""
from hashlib import sha256
from pathlib import Path
import argparse,gzip,json
from intervals import replay

shape = (0,4,25,38,39,64,83,96)
host = 278
def family(seed,n):
    y = tuple(sorted(seed))
    assert tuple(v-y[0] for v in y) == shape
    out = set()
    for k in range(host-n+1):
        for xs in (y,tuple(n-1-v for v in y)):
            out.add(tuple(sorted(v+1+k for v in xs)))
    return out
def cnf(rows):
    return f"p cnf 278 {len(rows)}\n"+''.join(" ".join(str(-x) for x in r)+" 0\n" for r in sorted(rows))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('verified',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--replay',action='store_true')
    a=p.parse_args();a.output.mkdir(exist_ok=True)
    old=family([145+x for x in shape],256)
    possible=family(shape,97)
    assert len(old)==46 and len(possible)==364
    known=set(old);info=[];sat=[];unknown=[]
    for f in sorted(a.verified.glob('*.json')):
        d=json.loads(f.read_bytes());n=d['n'];xs=d['seed_0based'];name=f.stem
        if d['exit']==10:
            red=set(d['satisfying_red_one_based'])
            assert all(x+1 in red for x in xs) and all(not all(a+k*d in red for k in range(3)) for d in range(1,(n-1)//2+1) for a in range(1,n-2*d+1))
            assert all(any(a+k*d in red for k in range(17)) for d in range(1,(n-1)//16+1) for a in range(1,n-16*d+1))
            sat.append(dict(case=name,n=n,offset=min(xs),reds=len(red)));continue
        if d['exit']!=20:
            unknown.append(name);continue
        raw=gzip.decompress(f.with_suffix('.u16.gz').read_bytes())
        assert sha256(raw).hexdigest()==d['raw_sha256']
        assert len(raw)==2*d['verified']['nodes']
        if a.replay:assert replay(raw,xs,n)==d['verified']
        rows=family(xs,n)
        known.update(rows)
        info.append(dict(case=name,n=n,offset=min(xs),images=len(rows),visits=d['verified']['nodes'],conflicts=d['verified']['conflicts'],raw_sha256=d['raw_sha256']))
    assert set(old)<=known<=possible
    for name,rows in [('supported',known),('all-possible',possible),('additional',known-old)]:
        (a.output/(name+'.cnf')).write_text(cnf(rows))
    out=dict(shape=list(shape),cell_indexing='positive DIMACS, coordinates 1 to 278',all_possible=len(possible),published_interior=46,distinct_supported=len(known),new_interior=len(known-old),uncovered=len(possible-known),witnesses=info,smaller_window_countermodels=sat,unresolved_boundaries=unknown,all_possible_sha256=sha256(cnf(possible).encode()).hexdigest(),supported_sha256=sha256(cnf(known).encode()).hexdigest())
    (a.output/'coverage.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if not isinstance(v,list)}))
if __name__=='__main__': main()
