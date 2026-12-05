"""Generate complete labeled-link classifications for a slice of the staged census."""
import argparse
import gzip
import hashlib
import json
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations
from pathlib import Path
from degree_pair_lp import generate
from emit_degree import emit

def bitmask(row):
    return int(row[::-1], 2)

def base_rows():
    triples=list(combinations(range(5),3))
    quads=[sum(1<<triples.index(t) for t in combinations(q,3)) for q in combinations(range(5),4)]
    return [format(m,'010b')[::-1] for m in range(1024) if m.bit_count()==7 and all(m&q!=q for q in quads)]

def jobs(n, parent_archive, map_archive):
    if n==6:
        parents=base_rows()
    else:
        with gzip.open(parent_archive,'rt') as f: data=json.load(f)
        prefix=f's{n-1}e'
        parents=[x for key in sorted((k for k in data if k.startswith(prefix)),key=lambda k:int(k[len(prefix):])) for x in data[key]]
    if not parents: raise ValueError('no parent rows')
    with gzip.open(map_archive,'rt') as f:
        if map_archive.name.startswith('map_s') and map_archive.name.endswith('.txt.gz'):
            mapped={map_archive.name[:-7]:f.read().splitlines()}
        else:
            mapped=json.load(f)
    for key in sorted(mapped):
        p=f'map_s{n}e'
        if not key.startswith(p):continue
        goal=int(key[len(p):])
        links=defaultdict(list)
        for row in mapped[key]:
            sid,link,_,_=row.split()
            links[int(sid)].append(bitmask(link))
        for index,row in enumerate(parents):
            edges=row.count('1')
            if n*edges < (n-3)*goal:
                if index in links: raise ValueError('invalid deletion-size trace')
                continue
            listed=sorted(links[index])
            if len(listed)!=len(set(listed)): raise ValueError('repeated labeled link')
            yield n,goal,index,bitmask(row),listed

def solve(args):
    dest,n,goal,index,old,listed=args
    name=f'CensusN{n}E{goal}P{index}'
    cap={9:23,10:36,11:54,12:75}[n]
    cert=generate(n-1,old,goal,listed,pair_cap=cap)
    source=emit(cert,name)
    payload=json.dumps({'certificate':cert,'module':source},separators=(',',':')).encode()
    archive=gzip.compress(payload,mtime=0)
    (dest/(name+'.json.gz')).write_bytes(archive)
    return {'name':name,'parent':index,'old_mask':str(old),'listed':len(listed),'nodes':len(cert['nodes']),'archive_bytes':len(archive),'sha256':hashlib.sha256(archive).hexdigest()}

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('n',type=int)
    arg.add_argument('parents',type=Path)
    arg.add_argument('maps',type=Path)
    arg.add_argument('output',type=Path)
    arg.add_argument('--workers',type=int,default=2)
    arg.add_argument('--first-parent',type=int,default=0)
    arg.add_argument('--last-parent',type=int,default=100000)
    a=arg.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    items=[(a.output,*j) for j in jobs(a.n,a.parents,a.maps) if a.first_parent<=j[2]<a.last_parent]
    items=[j for j in items if not (a.output/(f'CensusN{j[1]}E{j[2]}P{j[3]}.json.gz')).is_file()]
    with ProcessPoolExecutor(a.workers) as pool:
        fs=[pool.submit(solve,j) for j in items]
        for fut in as_completed(fs):print(json.dumps(fut.result()),flush=True)
