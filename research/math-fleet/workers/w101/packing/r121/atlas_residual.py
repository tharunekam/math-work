"""Search complete prefixes by adjoining one geometrically solved square to exact atlas anchors."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from math import isqrt
from functools import lru_cache
from pathlib import Path
import subprocess

from balance import build_pool, check_box
from complements import load_catalog


def mask_of(labels):
    return sum(1 << (k-1) for k in labels)


def load_atlas(directory, limit, solver, replacements):
    atlas = {}
    for source in sorted(Path(directory).rglob('net*.jsonl.gz')):
        with gzip.open(source, 'rt', encoding='utf8') as records:
            for line in records:
                raw, side, _, _, tiles = json.loads(line)
                mask = int(raw)
                if mask.bit_length() > limit or mask in atlas:
                    continue
                assert mask_of(t[0] for t in tiles) == mask and mask.bit_count() == len(tiles)
                check_box(side, side, tiles)
                atlas[mask] = (side, tiles)
    if not atlas:
        raise ValueError('No usable rows in the pinned atlas attachment')
    network_rows = len(atlas)
    pool = build_pool(solver, limit, load_catalog())
    substitutions = defaultdict(dict)
    for (parent, side, labels), tiles in pool.items():
        if len(set(labels)) != len(labels):
            continue
        if parent:
            substitutions[parent][mask_of(labels)] = tiles
        else:
            atlas.setdefault(mask_of(labels), (side, tiles))
    del pool
    baseline = len(atlas)
    for _ in range(replacements):
        new = {}
        for m, (side, tiles) in atlas.items():
            for i, (k,x,y,w,h) in enumerate(tiles):
                without = m ^ (1 << (k-1))
                for inner, pattern in substitutions[k].items():
                    target = without | inner
                    if without & inner or target in atlas or target in new:
                        continue
                    transformed = [(j,x+u,y+v,ww,hh) if w==k else (j,x+v,y+u,hh,ww)
                                   for j,u,v,ww,hh in pattern]
                    result = list(tiles[:i])+transformed+list(tiles[i+1:])
                    check_box(side, side, result)
                    new[target] = (side, result)
        atlas.update(new)
        if not new:
            break
    return atlas, dict(network_rows=network_rows, earlier_union=baseline, expanded_rows=len(atlas))

def enumerate_residuals(atlas,lo,hi,maxres=24,depth=5,exclude=()):
    rows=sorted(((m,s) for m,(s,g) in atlas.items() if m.bit_length()<=hi),
                key=lambda v:(-v[0].bit_count(),-v[1],v[0]))
    nrows=len(rows)
    by_label=[0]*hi
    for i,(m,s) in enumerate(rows):
        bits=m
        while bits:
            b=bits&-bits;by_label[b.bit_length()-1]|=1<<i;bits^=b
    allrows=(1<<nrows)-1
    @lru_cache(maxsize=2048)
    def compatible(i):
        conflict=0;bits=rows[i][0]
        while bits:
            b=bits&-bits;conflict|=by_label[b.bit_length()-1];bits^=b
        return ~conflict
    area=defaultdict(list)
    for n in range(lo,hi+1):
        if n%4==1:continue
        total=n*(n+1)*(n+2)//3
        for s in range(2,min(257,isqrt(total)+1),2):
            area[total-s*s].append((n,s))
    cases={};path=[];counts=Counter();excluded=set(exclude)
    def walk(candidates,mass,used):
        counts[len(path)]+=1
        for n,s in area.get(mass,()):
            bits=used.bit_length()
            if bits>n:continue
            left=n-used.bit_count()
            if not 1<=left<=maxres:continue
            missing=((1<<n)-1)^used
            if missing.bit_length()>=s or (n,missing) in excluded:continue
            cases.setdefault((n,missing),(s,tuple(rows[i][0] for i in path)))
        if len(path)==depth:return
        while candidates:
            bit=candidates&-candidates;i=bit.bit_length()-1;candidates^=bit
            m,s=rows[i]
            path.append(i);walk(candidates&compatible(i),mass+s*s,used|m);path.pop()
    walk(allrows,0,0)
    return cases,counts


def solve_inventory(solver, atlas, candidate, budget):
    (n, missing), (side, anchors) = candidate
    labels = [k for k in range(1,n+1) if missing & (1 << (k-1))]
    rows = subprocess.check_output([solver,str(side),str(budget),*map(str,labels)], text=True).splitlines()
    status, count = rows[0].split()
    event = dict(n=n, residual_side=side, residual=labels, anchors=list(map(str, anchors)),
                 status=status, nodes=int(count))
    if status == 'WITNESS':
        cells = [tuple(map(int,r.split())) for r in rows[1:]]
        boards = [(side,cells),*[atlas[m] for m in anchors]]
        assert len(boards)>=2 and sorted(k for _,g in boards for k,*_ in g)==list(range(1,n+1))
        for s, tiles in boards:
            check_box(s,s,tiles)
        event['squares'] = boards
    return event


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas',required=True);p.add_argument('--solver',required=True)
    p.add_argument('--lo',type=int,required=True);p.add_argument('--hi',type=int,required=True)
    p.add_argument('--replacements',type=int,default=1)
    p.add_argument('--max-tiles',type=int,default=24);p.add_argument('--depth',type=int,default=5)
    p.add_argument('--budget',type=int,default=800000);p.add_argument('--cases',type=int,default=250)
    p.add_argument('--workers',type=int,default=2);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args()
    atlas,summary=load_atlas(args.atlas,args.hi,args.solver,args.replacements)
    old=json.loads(Path(__file__).with_name('residual-and-network-results.json').read_text())
    skip={(q['n'],mask_of(q['residual'])) for r in old['residual_geometry']['results'] for q in r['cases']}
    cases,levels=enumerate_residuals(atlas,args.lo,args.hi,args.max_tiles,args.depth,skip)
    ordered=sorted(cases.items(),key=lambda row:(row[0][1].bit_count(),row[0]))[:args.cases]
    summary.update(lo=args.lo,hi=args.hi,depth=args.depth,max_residual=args.max_tiles,
                   visited_by_depth=dict(levels),unique_candidates=len(cases),scheduled=len(ordered),
                   nodes_per_case=args.budget,previously_reserved=len(skip))
    print(json.dumps(summary),flush=True)
    args.out.mkdir(exist_ok=True,parents=True)
    (args.out/'scope.json').write_text(json.dumps(summary,indent=2)+'\n')
    all_rows=[dict(n=n,mask=str(m),side=s,anchors=list(map(str,a))) for (n,m),(s,a) in cases.items()]
    with gzip.open(args.out/'inventories.json.gz','wt') as out:
        json.dump(all_rows,out,separators=(',',':'))
    counts=Counter();total=0
    with (args.out/'geometry.jsonl').open('w') as out,ThreadPoolExecutor(max_workers=args.workers) as pool:
        for event in pool.map(lambda c:solve_inventory(args.solver,atlas,c,args.budget),ordered):
            print(json.dumps(event),file=out,flush=True)
            total+=event['nodes'];counts[event['status']]+=1
            if 'squares' in event:
                (args.out/'witness.json').write_text(json.dumps(event,indent=2)+'\n')
                print(json.dumps(event),flush=True);break
    print(json.dumps({'geometry':dict(counts),'nodes':total}),flush=True)

if __name__=='__main__':
    main()
