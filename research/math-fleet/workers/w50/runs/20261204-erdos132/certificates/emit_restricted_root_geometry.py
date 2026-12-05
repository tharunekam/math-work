"""Verify only the exact geometry groups a root uses, reusing already checked complete pages."""
import argparse
from pathlib import Path
import re

from emit_projection_cells import emit_group, read_groups
from split_projection_page import split


def prepare(root, source, checked, output, groups, chunk_size, prefix='Descent'):
    binding = (source / f'{prefix}LightDischarge{root}.lean').read_text()
    pairs = sorted(set((int(p), int(g)) for p, g in re.findall(
        r'Erdos132\.Coverage\.ProjectionPages\.P(\d+)\.good(\d+)', binding)))
    imports = [f'public import {prefix}Light{root}']
    modules = []
    for page, group in pairs:
        complete = f'ProjectionPage{page}'
        if any((folder / (complete+'.olean')).is_file() for folder in checked):
            imports.append('public import '+complete)
            continue
        name = f'DescentGroup{group}'
        namespace = f'Erdos132.Coverage.ProjectionPages.P{page}'
        lines = ['module', 'public import ProjectionGroup', 'public section', 'namespace '+namespace,
                 'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup',
                 'set_option maxRecDepth 16384', 'set_option exponentiation.threshold 4096',
                 'set_option maxHeartbeats 0']
        lines += emit_group(*groups[group], group)
        lines += [f'end {namespace}', f'#print axioms {namespace}.good{group}']
        original = output / 'raw' / (name+'.lean')
        original.parent.mkdir(exist_ok=True)
        original.write_text('\n'.join(lines)+'\n')
        modules.extend(split(original, output, chunk_size))
        imports.append('public import '+name)
    binding = binding[binding.index('public section'):]
    binding = '\n'.join(['module', *dict.fromkeys(imports), binding])
    target = f'{prefix}LightDischarge{root}'
    (output / (target+'.lean')).write_text(binding)
    order = list(dict.fromkeys([*modules, target]))
    (output / (target+'.order')).write_text('\n'.join(order)+'\n')
    print(root, len(pairs), 'exact geometric premises;', len(order), 'modules including the binder')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('roots',type=int,nargs='+')
    p.add_argument('--geometry',type=Path,action='append',default=[])
    p.add_argument('--chunk-size',type=int,default=16)
    p.add_argument('--prefix',choices=('Descent','Projection','Ranked'),default='Descent')
    a=p.parse_args();a.output.mkdir(parents=True, exist_ok=True)
    groups=read_groups(Path(__file__).with_name('canonical-projection-cells.tsv.xz'))
    for r in a.roots:prepare(r,a.source,a.geometry,a.output,groups,a.chunk_size,a.prefix)
