"""Bind already-checked numerical roots directly from their exact archived slot interfaces."""

import argparse
import hashlib
import json
from pathlib import Path
import re

from emit_projection_aggregate import layout, write


def bind(root, source, join_page, destination):
    numbers = f'ProjectionNumeric{root}'
    light = f'ProjectionLight{root}'
    light_ns = f'Erdos132.Coverage.ProjectionLight.R{root}'
    aliases = {}
    for g, page, target in re.findall(
            r'^abbrev g(\d+) := Erdos132\.Coverage\.ProjectionData\.P(\d+)\.g(\d+)$', source, re.M):
        if g != target or int(g) in aliases:
            raise ValueError('ambiguous canonical group alias at root '+str(root))
        aliases[int(g)] = int(page)
    obligations = [int(g) for g in re.findall(r'^  good(\d+) : good g\1=true$', source, re.M)]
    if not obligations or sorted(aliases) != obligations:
        raise ValueError('the actual geometric obligations differ from their canonical group aliases')
    cls = f'ProjectionLightDischarge{root}'
    lines = ['module','public import '+numbers]
    lines.extend(f'public import ProjectionPage{p}' for p in sorted(set(aliases.values())))
    lines.extend(['public section','namespace '+light_ns,'theorem verified : Cert :=',
        '  ⟨'+', '.join(f'Erdos132.Coverage.ProjectionPages.P{aliases[g]}.good{g}' for g in obligations)+'⟩',
        'end '+light_ns, '#print axioms '+light_ns+'.verified'])
    (destination/(cls+'.lean')).write_text('\n'.join(lines)+'\n')
    j = f'JoinReplay.R{root}'
    n = f'ProjectionNumeric.R{root}'
    p = f'JoinPages.P{join_page}'
    data = p+f'.d{root}'
    final = f'ProjectionComplete{root}'
    lines = [f'theorem complete{root} : Complete {data} := by',
             f'  letI : ProjectionLight.R{root}.Cert := ProjectionLight.R{root}.verified', '  constructor',
             '  · intro y',f'    change y∈{j}.profiles ∨ Forbidden (graph (extensions false (codes ({root} : Id)) 0 y.val 0))',
             f'    rw [{j}.parent_code]', f'    exact {n}.singles y',
             '  · intro x y c hx hy',
             f'    change ⟨y,c⟩∈{j}.adjacency x ∨ Forbidden (graph (extensions true (codes ({root} : Id)) x.val y.val c))',
             f'    rw [{j}.parent_code]', f'    exact {n}.pairs x y c hx hy',
             f'theorem classify_root (t : Triple) : Classified (ambient (codes ({root} : Id)) t) :=',
             f'  ProjectionFinish.classify (codes {data}.root) {data}.profiles {data}.adjacency {data}.words',
             f'    complete{root}.singles complete{root}.pairs {p}.ok{root} t']
    write(destination,final,f'Erdos132.Coverage.ProjectionComplete.R{root}',
          ['ProjectionUniversal', f'JoinPage{join_page}'], lines, 'classify_root', [cls])
    return [cls, final]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('receipt', type=Path)
    p.add_argument('source_dir', type=Path, help='directory containing restored ordinary .lean sources')
    p.add_argument('output', type=Path)
    p.add_argument('--roots', type=int, nargs='+')
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    receipt = json.loads(a.receipt.read_text())
    hashes = receipt.get('source_sha256', receipt)
    available = {int(match[1]) for f in hashes if (match := re.fullmatch(r'ProjectionLight(\d+)\.lean',f))}
    roots = set(a.roots) if a.roots else available
    if not roots or not roots <= available:
        raise ValueError('the range receipt is missing one or more requested numerical interfaces')
    folder = Path(__file__).resolve().parent
    pages = {r: p for p, (group, _) in enumerate(layout(folder,12)[0]) for r in group}
    order = []
    for r in sorted(roots):
        name = f'ProjectionLight{r}.lean'
        contents = (a.source_dir/name).read_bytes()
        if hashlib.sha256(contents).hexdigest() != hashes[name]:
            raise ValueError('archived geometric interface digest mismatch: '+name)
        order.extend(bind(r,contents.decode(),pages[r],a.output))
    (a.output/'archived-binding.order').write_text('\n'.join(order)+'\n')
    print(len(roots),'sealed numerical roots and',len(order),'reconstructed geometric binding modules')


if __name__ == '__main__':
    main()
