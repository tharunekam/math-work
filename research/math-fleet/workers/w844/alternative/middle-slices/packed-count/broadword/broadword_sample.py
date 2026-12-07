"""Compare packed broadword counts with the original limited-width H1P2E class sums."""
from pathlib import Path
from functools import lru_cache
from time import perf_counter_ns
import ast, hashlib, json, re
here = Path(__file__).resolve().parent

@lru_cache(maxsize=None)
def stripe(width, step, low):
    blocks = (width + step - 1) // step
    return ((1 << (step*blocks)) - 1) // ((1 << step) - 1) * ((1 << low) - 1)

def packed16(value, width):
    value &= (1 << width)-1
    for gap in (1,2,4,8):
        mask = stripe(width, 2*gap, gap)
        value = (value & mask) + ((value >> gap) & mask)
    return value % 65535

def class_sum(value, width):
    if not width:
        return 0
    value &= (1 << width)-1
    g=next(g for cap,g in [(14,4),(62,6),(254,8),(1022,10),(4094,12),(16382,14),(32768,16)] if width<=cap)
    mask=stripe(width, g, 1)
    return sum((value & (mask<<r)) >> r for r in range(g)) % ((1<<g)-1)

def original_inputs():
    for p in (521,523,541):
        text=(here/f'PhysicalPlane{p}.lean').read_text()
        m=int(re.search(r'def mask\d+ : Nat := (0x[0-9a-fA-F]+)',text)[1],16)
        lists=[ast.literal_eval(re.search(r'def '+sgn+r'\d+ : List Nat := ([^\n]+)',text)[1]) for sgn in ('pos','neg')]
        yield p,m,32768
        stops=sorted({q for xs in lists for q in xs}|{0,32768})
        for a,b in zip(stops,stops[1:]):yield p,m>>a,b-a
        for xs in lists:
            for q in xs:yield p,m,q

def run():
    rows=list(original_inputs())
    checksum=0
    for p,m,w in rows:
        expected=(m & ((1<<w)-1)).bit_count();checksum+=expected
        assert packed16(m,w)==class_sum(m,w)==expected,(p,w)
    timings={}
    for name,fn in [('class_sum',class_sum),('packed16',packed16)]:
        repeats=[]
        for i in range(4):
            a=perf_counter_ns()
            assert sum(fn(m,w) for p,m,w in rows)==checksum
            repeats.append(perf_counter_ns()-a)
        timings[name]=repeats
    scope={'inputs':len(rows),'source_primes':[521,523,541],'checksum':checksum,'physical_input_hashes':{str(p):hashlib.sha256((here/f'PhysicalPlane{p}.lean').read_bytes()).hexdigest() for p in (521,523,541)},'python_ns':timings,'compared':'Full-width counts, every distinct consecutive stop interval and each original single-prefix count from the three real E4 rows.'}
    (here/'broadword-popcount-sample.json').write_text(json.dumps(scope,indent=2)+'\n')
    print(scope)
if __name__=='__main__':run()
