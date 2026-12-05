"""Share orientation-specific geometric bitmaps across multiple six-site roots.

The index is a generator aid. Every imported bitmap equation uses ordinary
kernel reduction. Each consumer must prove the exact original equation.
"""
import argparse
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path
import re

from emit_bulk_projected import group_pages
from projected_domains import Domains
from replay_short_projection import open_table


def row_refs(domains, root, rows):
    refs = set()
    for tag, r, *fields in rows:
        if int(r) != root:
            raise ValueError('compact source root mismatch')
        if tag == 'P':
            first, shade, *fields = fields
            x, c = int(first), int(shade)
        elif tag == 'S':
            x, c = None, 0
        else:
            raise ValueError('unknown compact row ' + tag)
        refs.update(domains.signature(root, s, x, c) for s in map(int, fields))
    return refs


def count_roots(domains, cover, selected):
    counts = Counter()
    previous = -1
    with open_table(cover) as source:
        rows = (line.split() for line in source)
        for r, grouped in groupby(rows, key=lambda row: int(row[1])):
            if r <= previous:
                raise ValueError('root groups must be strictly increasing')
            previous = r
            if selected is None or r in selected:
                counts.update(row_refs(domains, r, grouped))
    return counts


def emit(folder, cover, dest, minimum, page_size, selected=None):
    if minimum < 1 or page_size < 1:
        raise ValueError('positive cutoff and page size required')
    dest.mkdir(parents=True, exist_ok=True)
    domains = Domains(folder)
    counts = count_roots(domains, cover, selected)
    homes = group_pages(domains.groups)
    groups = defaultdict(list)
    for ref, uses in sorted(counts.items()):
        if uses >= minimum:
            groups[ref[0]].append(ref)
    order, index = [], []
    for group, refs in groups.items():
        page = homes[group]
        k = domains.groups[group][0][0]
        for start in range(0, len(refs), page_size):
            number = start//page_size
            name = f'RegionCacheG{group}P{number}'
            ns = 'Erdos132.Coverage.RegionCache.' + name
            body = ['module', 'public import ProjectionRegions', 'public import AllProfileColumns',
                    f'public import ProjectionDataPage{page}', 'public section', 'namespace ' + ns,
                    'open Erdos132.Coverage.ProjectionRegions Erdos132.Coverage.AllProfileColumns',
                    f'open Erdos132.Coverage.ProjectionData.P{page}',
                    'set_option maxRecDepth 16384', 'set_option maxHeartbeats 0',
                    'set_option exponentiation.threshold 4096']
            for j, ref in enumerate(refs[start:start+page_size]):
                g, placement, palette = ref
                value = domains.bits(*ref)
                lemma = f'mask{j}'
                body += [f'theorem {lemma} : region g{g} (decoded {k} {placement} {palette}) 4096 cols = {value} := by rfl']
                index.append(f'{g} {placement} {palette} {name} {ns}.{lemma}')
            body += ['end ' + ns, '#print axioms ' + ns + '.' + lemma]
            (dest / (name+'.lean')).write_text('\n'.join(body) + '\n')
            order.append(name)
    (dest / 'region-cache.order').write_text('\n'.join(order) + ('\n' if order else ''))
    (dest / 'region-cache.tsv').write_text('\n'.join(index) + ('\n' if index else ''))
    print(len(counts), 'distinct oriented masks;',len(index), 'shared masks in',len(order),'source modules')
    return counts


REGION = re.compile(
    r'^(  change region g(\d+) \(decoded \d+ (\d+) (\d+)\) 4096 cols = _)\n  rfl$',
    re.MULTILINE)


def reuse(index, sources, output):
    rows = {}
    for line in index.read_text().splitlines():
        g, order, palette, module, theorem = line.split()
        key = (int(g), int(order), int(palette))
        if key in rows:
            raise ValueError('duplicate cached geometric orientation')
        rows[key] = module, theorem
    output.mkdir(parents=True, exist_ok=True)
    hits = 0
    for file in sources:
        imports = set()
        def shared(match):
            nonlocal hits
            key = tuple(map(int, match.group(2,3,4)))
            if key not in rows:
                return match.group(0)
            module, theorem = rows[key]
            imports.add(module)
            hits += 1
            return match.group(1) + '\n  exact ' + theorem
        text = REGION.sub(shared, file.read_text())
        if imports:
            if not text.startswith('module\n'):
                raise ValueError('unexpected root source header')
            text = 'module\n' + ''.join('import ' + m + '\n' for m in sorted(imports)) + text[len('module\n'):]
        (output/file.name).write_text(text)
    print(hits, 'root-specific reductions replaced by exact independent mask theorems')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_subparsers(dest='mode', required=True)
    bank = modes.add_parser('emit')
    bank.add_argument('cover', type=Path)
    bank.add_argument('output', type=Path)
    bank.add_argument('--minimum-uses', type=int, default=2)
    bank.add_argument('--page-size', type=int, default=16)
    bank.add_argument('--roots', type=int, nargs='+')
    consume = modes.add_parser('reuse')
    consume.add_argument('index', type=Path)
    consume.add_argument('output', type=Path)
    consume.add_argument('sources', nargs='+', type=Path)
    a = p.parse_args()
    if a.mode == 'emit':
        emit(Path(__file__).resolve().parent, a.cover, a.output, a.minimum_uses, a.page_size,
             set(a.roots) if a.roots else None)
    else:
        reuse(a.index, a.sources, a.output)


if __name__ == '__main__':
    main()
