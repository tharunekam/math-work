"""Compute the exact edge cost for obstructing an arbitrary independent extension of a seven-vertex core."""
import argparse
import gzip
from itertools import combinations
import json
from pathlib import Path
from seven_catalogue import check, colours, edge


def calculate(core):
    pairs=list(combinations(range(7),2))
    proper=[f for f in colours if all(not edge(core,i,j) or f[i]!=f[j] for i,j in pairs)]
    offers={}
    for subset in range(128):
        vertices=[i for i in range(7) if subset>>i & 1]
        if any(all(edge(core,i,j) for i,j in combinations(t,2)) for t in combinations(vertices,3)):
            continue
        blocked=sum(1<<i for i,f in enumerate(proper) if len({f[v] for v in vertices})==4)
        if blocked and (blocked not in offers or subset.bit_count()<offers[blocked].bit_count()):
            offers[blocked]=subset
    opt={0:(0,())}
    for blocked,subset in offers.items():
        for prev,(cost,chosen) in list(opt.items()):
            nxt=prev|blocked
            newcost=cost + subset.bit_count()
            if nxt not in opt or newcost<opt[nxt][0]:
                opt[nxt]=(newcost,chosen+(subset,))
    best=opt.get((1<<len(proper))-1)
    return {'core':core,'core_edges':core.bit_count(),'proper_colour_partitions':len(proper),
            'distinct_offers':len(offers),'reachable_unions':len(opt),
            'minimum_total_edges':None if best is None else core.bit_count()+best[0],
            'attaining_neighbourhoods':None if best is None else list(best[1])}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    with gzip.open(args.certificate,'rt') as f:
        cert=json.load(f)
    check(cert)
    result=[calculate(E) for E,w in zip(cert['levels'][7],cert['witnesses']) if 'family' in w]
    assert len(result)==18
    costs=[v['minimum_total_edges'] for v in result if v['minimum_total_edges'] is not None]
    assert min(costs)==29
    text=json.dumps({'minimum_edges_for_vertex_cover_at_most_seven':min(costs),'cores':result},indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end='')


if __name__=='__main__':
    main()
