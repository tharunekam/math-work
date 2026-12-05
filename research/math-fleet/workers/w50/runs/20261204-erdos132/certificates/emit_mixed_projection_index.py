"""Combine kernel-checked direct or decreasing-root results in a single formal index."""
import argparse
import json
from pathlib import Path
import re

from emit_descent_index import combine, module
from emit_projection_cells import conjunction


def emit(folder, tag, records, out, complete):
    if not re.fullmatch(r'[A-Z][A-Za-z0-9]*', tag):
        raise ValueError('index tag must be a Lean identifier starting with a capital letter')
    direct = set(records.get('direct', []))
    lower = set(records.get('descent', [])) - direct
    roots = sorted(direct | lower)
    removed = {int(x['id']) for x in json.loads((folder/'reduced-obstructions-256.json').read_text())}
    allowed = {int(r) for r,_,n,_ in (line.split() for line in (folder/'models.tsv').read_text().splitlines())
               if int(n)==6 and int(r) not in removed}
    if not roots or not set(roots)<=allowed or (complete and set(roots)!=allowed):
        raise ValueError('selected roots differ from the requested six-site support')
    out.mkdir(exist_ok=True, parents=True)
    order, level = [], []
    for page, start in enumerate(range(0,len(roots),24)):
        ids=roots[start:start+24]
        entries, imports = [], ['ProjectionMixedIndex']
        for r in ids:
            if r in direct:
                imports.append(f'ProjectionComplete{r}')
                proof = f'(ProjectionMixedIndex.of_direct ({r} : Id) ProjectionComplete.R{r}.classify_root)'
            else:
                imports.append(f'DescentComplete{r}')
                proof = f'DescentComplete.R{r}.step'
            entries.append(f'(singleton ({r} : Id) {proof})')
        mask = sum(1<<r for r in ids)
        name = f'{tag}Page{page}'
        ns = f'Erdos132.Coverage.{tag}.P{page}'
        module(out,name,imports,ns,[f'theorem covered : InMask {mask} := '+combine(entries)],['covered'])
        order.append(name)
        level.append((name,ns,mask))
    depth = 0
    while len(level)>16:
        next_level = []
        for bucket, start in enumerate(range(0,len(level),16)):
            batch=level[start:start+16]
            mask=sum(bits for _,_,bits in batch)
            name=f'{tag}Level{depth}Group{bucket}'
            ns=f'Erdos132.Coverage.{tag}.L{depth}G{bucket}'
            module(out,name,[m for m,_,_ in batch],ns,[f'theorem covered : InMask {mask} := '+
                   combine([n+'.covered' for _,n,_ in batch])],['covered'])
            order.append(name)
            next_level.append((name,ns,mask))
        level = next_level
        depth += 1
    mask = sum(bits for _,_,bits in level)
    lines=[f'@[expose] def bits : Nat := {mask}', 'theorem covered : InMask bits := '+
           combine([n+'.covered' for _,n,_ in level])]
    audited = ['covered']
    if complete:
        for i in range(87):
            lines.append(f'theorem block{i} : rootBlock bits {i} = true := by decide')
        lines.extend(['theorem blocks : (List.range 87).all (rootBlock bits) = true := '+
                      conjunction([f'block{i}' for i in range(87)]),
                      'theorem exhaustive (i : Id) (six : sites i = 6) (live : ReducedExcluded.excluded i = false)',
                      '    (t : TriangleJoin.Triple) : ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) :=',
                      '  of_mask bits covered blocks i six live t'])
        audited.append('exhaustive')
    name = tag+'Index'
    module(out,name,[m for m,_,_ in level],f'Erdos132.Coverage.{tag}',lines,audited)
    order.append(name)
    (out/(tag+'.order')).write_text('\n'.join(order)+'\n')
    print(len(direct),'direct and',len(lower),'strict-descent roots;',len(order),'proof modules')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('manifest',type=Path,help='JSON with direct and descent root lists')
    p.add_argument('tag')
    p.add_argument('output',type=Path)
    p.add_argument('--complete',action='store_true')
    a=p.parse_args()
    emit(Path(__file__).resolve().parent,a.tag,json.loads(a.manifest.read_text()),a.output,a.complete)
