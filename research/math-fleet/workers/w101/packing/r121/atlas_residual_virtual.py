"""Repair repeated or virtual ancestor labels before searching prefix square complements."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path

from atlas_residual import enumerate_residuals, mask_of, solve_inventory
from balance import build_pool, check_box
from complements import load_catalog
from half_squares import load_oblongs
from lift import exact_cover


def substituted(tiles, index, pattern):
    k,x,y,w,h = tiles[index]
    inside = [(j,x+u,y+v,ww,hh) if w==k else (j,x+v,y+u,hh,ww)
              for j,u,v,ww,hh in pattern]
    return list(tiles[:index])+inside+list(tiles[index+1:])


def virtual_atlas(directory, cap, parent_cap, solver, repairs):
    recipes=defaultdict(dict)
    roots=[]
    pool=build_pool(solver,parent_cap,load_catalog())
    for (parent,side,labels),tiles in pool.items():
        if parent and len(set(labels))==len(labels) and max(labels)<=cap:
            recipes[parent][mask_of(labels)]=tiles
        if not parent:
            roots.append((side,tiles))
    del pool
    for k,patterns in load_oblongs(parent_cap).items():
        for tiles in patterns:
            if max(t[0] for t in tiles)<=cap:
                recipes[k][mask_of(t[0] for t in tiles)]=tiles
    seen_input=set()
    for path in sorted(Path(directory).rglob('net*.jsonl.gz')):
        with gzip.open(path,'rt') as src:
            for line in src:
                sm,side,_,_,tiles=json.loads(line)
                m=int(sm)
                if m in seen_input or m.bit_length()>parent_cap or (m>>cap).bit_count()>repairs:
                    continue
                seen_input.add(m)
                assert mask_of(t[0] for t in tiles)==m and m.bit_count()==len(tiles)
                roots.append((side,tiles))
    if not seen_input: raise ValueError('Pinned source attachments are missing')
    atlas={}
    def admit(side,tiles):
        m=mask_of(t[0] for t in tiles)
        if m not in atlas:
            check_box(side,side,tiles)
            atlas[m]=(side,tiles)
    def repair(side,tiles,budget):
        counts=Counter(t[0] for t in tiles)
        defects=sum(count if k>cap else count-1 for k,count in counts.items())
        if not defects:
            admit(side,tiles)
            return
        if defects>budget: return
        i=next(i for i,t in enumerate(tiles) if t[0]>cap or counts[t[0]]>1)
        k=tiles[i][0]
        # Equal-label tiles each have the same k-by-(k+1) footprint up to
        # rotation. Choosing one fixed occurrence suffices for inventories.
        for pattern in recipes[k].values():
            repair(side,substituted(tiles,i,pattern),budget-1)
    for s,g in roots: repair(s,g,repairs)
    del roots
    repaired=len(atlas)
    # One additional non-mandatory replacement of a valid distinct atlas row.
    for m,(s,g) in list(atlas.items()):
        for i,t in enumerate(g):
            without=m^(1<<(t[0]-1))
            for sub,pattern in recipes[t[0]].items():
                if without&sub==0 and (without|sub) not in atlas:
                    admit(s,substituted(g,i,pattern))
    return atlas,dict(max_parent=parent_cap,repairs=repairs,source_networks=len(seen_input),
                      replacement_patterns=sum(map(len,recipes.values())),
                      repaired_rows=repaired,expanded_rows=len(atlas))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('atlas','solver','geometry'): p.add_argument('--'+name,required=True)
    for name in ('lo','hi'): p.add_argument('--'+name,type=int,required=True)
    p.add_argument('--prior',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--parent-cap',type=int,default=125);p.add_argument('--repairs',type=int,default=2)
    p.add_argument('--budget',type=int,default=3000000);p.add_argument('--cases',type=int,default=100)
    args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    atlas,summary=virtual_atlas(args.atlas,args.hi,args.parent_cap,args.solver,args.repairs)
    complete_results=[]
    for n in range(args.lo,args.hi+1):
        if n%4==1: continue
        selected,nodes,capped=exact_cover(atlas,n,100000)
        complete_results.append(dict(n=n,nodes=nodes,capped=capped))
        if selected:
            boards=[atlas[m] for m in selected]
            assert len(boards)>=2 and sorted(k for _,g in boards for k,*_ in g)==list(range(1,n+1))
            for s,g in boards: check_box(s,s,g)
            event=dict(n=n,squares=boards,method='virtual anchor cover')
            (args.out/'witness.json').write_text(json.dumps(event,indent=2)+'\n')
            print(json.dumps(event),flush=True);return
    old=json.loads(Path(__file__).with_name('residual-and-network-results.json').read_text())
    skip={(q['n'],mask_of(q['residual'])) for r in old['residual_geometry']['results'] for q in r['cases']}
    tried=set()
    for f in args.prior.rglob('geometry.jsonl'):
        for l in f.read_text().splitlines():
            row=json.loads(l)
            key=row['n'],mask_of(row['residual'])
            if row['status']=='EXHAUSTED':skip.add(key)
            else:tried.add(key)
    cases,visits=enumerate_residuals(atlas,args.lo,args.hi,24,5,skip)
    ordered=sorted(cases.items(),key=lambda z:(z[0] in tried,z[0][1].bit_count(),z[0]))
    summary.update(unique_remaining=len(cases),fresh=sum(key not in tried for key in cases),
                   range=[args.lo,args.hi],cliques=dict(visits),full_prefix_check=complete_results,
                   scheduled=min(len(ordered),args.cases),budget=args.budget)
    print(json.dumps(summary),flush=True)
    (args.out/'scope.json').write_text(json.dumps(summary,indent=2)+'\n')
    with gzip.open(args.out/'inventories.json.gz','wt') as out:
        json.dump([dict(n=n,mask=str(m),side=s,anchors=list(map(str,a)),fresh=(n,m) not in tried)
                   for (n,m),(s,a) in ordered],out,separators=(',',':'))
    counts=Counter();total=0
    with (args.out/'geometry.jsonl').open('w') as out,ThreadPoolExecutor(max_workers=2) as pool:
        for event in pool.map(lambda c:solve_inventory(args.geometry,atlas,c,args.budget),ordered[:args.cases]):
            print(json.dumps(event),file=out,flush=True)
            total+=event['nodes'];counts[event['status']]+=1
            if 'squares' in event:
                (args.out/'witness.json').write_text(json.dumps(event,indent=2)+'\n')
                print(json.dumps(event),flush=True);break
    print(json.dumps(dict(status=dict(counts),nodes=total)),flush=True)


if __name__=='__main__':
    main()
