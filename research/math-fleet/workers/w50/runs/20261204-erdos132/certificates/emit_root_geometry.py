"""Discharge one root's actual geometric obligations, reusing checked pages when available."""
import argparse
from pathlib import Path
import re
from emit_projection_cells import conjunction, emit_group, read_groups


def generate(root, source, output, trusted_page_modules, size):
    output.mkdir(parents=True, exist_ok=True)
    groups = read_groups(Path(__file__).with_name('canonical-projection-cells.tsv.xz'))
    certificate = (source / f'ProjectionLightDischarge{root}.lean').read_text()
    obligations = [(int(p), int(g)) for p, g in re.findall(r'ProjectionPages\.P(\d+)\.good(\d+)', certificate)]
    if not obligations or len({g for _, g in obligations}) != len(obligations):
        raise ValueError('expected distinct named normalized groups')
    order, imports, proofs = [], set(), []
    namespace = f'Erdos132.Coverage.RootGeometry.R{root}'
    light = f'Erdos132.Coverage.ProjectionLight.R{root}'
    common = ['public section', f'namespace {namespace}', f'open {light}',
              'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup',
              'set_option maxRecDepth 16384', 'set_option maxHeartbeats 0',
              'set_option exponentiation.threshold 4096']

    def write(name, deps, lines, audit):
        body = ['module'] + [f'public import {m}' for m in sorted(deps)] + common + lines
        body += [f'end {namespace}', f'#print axioms {namespace}.{audit}']
        (output / (name + '.lean')).write_text('\n'.join(body) + '\n')
        order.append(name)

    for page, group in obligations:
        if page in trusted_page_modules:
            imports.add(f'ProjectionPage{page}')
            proofs.append(f'Erdos132.Coverage.ProjectionPages.P{page}.good{group}')
            continue
        records = emit_group(*groups[group], group)
        cells = [line for line in records if line.startswith('theorem ok')]
        group_proof = records[records.index(next(line for line in records if line.startswith('theorem good'))):]
        base = f'RootGeometry{root}G{group}'
        parts = []
        for start in range(0, len(cells), size):
            part = f'{base}Cells{start // size}'
            chunk = cells[start:start+size]
            write(part, [f'ProjectionLight{root}'], chunk, chunk[-1].split()[1])
            parts.append(part)
        write(base, parts, group_proof, f'good{group}')
        imports.add(base)
        proofs.append(f'{namespace}.good{group}')
    full = f'ProjectionLightDischarge{root}'
    lines = ['module', f'public import ProjectionR{root}'] + [f'public import {m}' for m in sorted(imports)]
    lines += ['public section', f'namespace {light}', 'theorem verified : Cert :=',
              '  ⟨' + ', '.join(proofs) + '⟩', f'end {light}', f'#print axioms {light}.verified']
    (output / (full + '.lean')).write_text('\n'.join(lines) + '\n')
    order.append(full)
    (output / (full + '.order')).write_text('\n'.join(order) + '\n')
    print(f'{len(obligations)} groups, {sum(len(groups[g][1]) for _, g in obligations)} cells, '
          f'{len(order)} bounded Lean modules, reused {sum(p in trusted_page_modules for p,_ in obligations)} groups')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=int)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--size', type=int, default=18)
    parser.add_argument('--pages', nargs='*', type=int, default=[])
    args = parser.parse_args()
    if args.size <= 0:
        parser.error('cell batch size must be positive')
    generate(args.root, args.source, args.output, set(args.pages), args.size)
