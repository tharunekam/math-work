"""Replay all labeled terminal masks directly against the independent pair-cover search."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse, json
from independent_frohmader_cover import obstruction

def replay(item):
    index,row=item
    vertices=range(13)
    triples=list(combinations(vertices,3))
    if len(row)!=len(triples) or set(row)!={'0','1'} or row.count('1')!=174:
        raise ValueError(f'invalid base {index}')
    edges={t for bit,t in zip(row,triples) if bit=='1'}
    if any(all(t in edges for t in combinations(q,3)) for q in combinations(vertices,4)):
        raise ValueError(f'tetrahedron in base {index}')
    possible,nodes=obstruction(edges,10000000)
    if possible: raise ValueError(f'extension found for base {index}')
    return {'index':index,'mask_sha256':sha256(row.encode('ascii')).hexdigest(),'possible':possible,'nodes':nodes}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('roster',type=Path)
    parser.add_argument('--workers',type=int,default=4)
    args=parser.parse_args()
    rows=args.roster.read_text().splitlines()
    if len(rows)!=138 or len(set(rows))!=138: raise ValueError('expected 138 distinct masks')
    with ProcessPoolExecutor(args.workers) as pool:
        for result in pool.map(replay,enumerate(rows),chunksize=1): print(json.dumps(result),flush=True)
