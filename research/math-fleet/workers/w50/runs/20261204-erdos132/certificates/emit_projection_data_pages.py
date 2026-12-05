"""Materialize the canonical cell and group values once for arithmetic workers."""
import argparse
from collections import defaultdict
from pathlib import Path

from emit_bulk_projected import group_pages
from emit_projection_cells import emit_group, read_groups


def emit(cells, out, only=None):
    groups = read_groups(cells)
    homes = group_pages(groups)
    by_page = defaultdict(list)
    for group, p in homes.items():
        by_page[p].append(group)
    out.mkdir(parents=True, exist_ok=True)
    for p, entries in by_page.items():
        if only is not None and p not in only:
            continue
        namespace = f'Erdos132.Coverage.ProjectionData.P{p}'
        lines = ['module', 'public import ProjectionGroup', 'public section', f'namespace {namespace}',
                 'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup',
                 'set_option maxRecDepth 16384', 'set_option exponentiation.threshold 4096']
        for g in entries:
            lines.extend(x for x in emit_group(*groups[g],g) if x.startswith('@[expose] def'))
        lines.append(f'end {namespace}')
        (out/f'ProjectionDataPage{p}.lean').write_text('\n'.join(lines)+'\n')
    return by_page


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--pages',type=int,nargs='+')
    a=p.parse_args()
    pages=emit(a.input,a.output,None if a.pages is None else set(a.pages))
    print(f'{len(pages)} canonical data pages, {sum(map(len,pages.values()))} groups')


if __name__=='__main__':
    main()
