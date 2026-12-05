"""Check compact six-site extension covers and optionally emit Lean for the natural root order.

    python replay_short_projection.py archives/compact-natural-rows.tsv archives/rerooted.tsv.xz
    python replay_short_projection.py archives/compact-natural-rows.tsv archives/rerooted.tsv.xz \
        --first 5375 --last 5375 --emit-lean build/root5375 --shared-pages

For a weighted rank, supply its generated reroot witness table and use verification mode.
The arithmetic covers and witnesses are proposals. The generated theorem proofs are
checked by the existing Lean pipeline, which checks each retained/forbidden alternative.
"""
import argparse
from collections import defaultdict
from itertools import groupby
import json
import lzma
from pathlib import Path

from emit_reduced_projection import prepare
from projected_domains import Domains


def open_table(path):
    return lzma.open(path, 'rt') if path.suffix == '.xz' else path.open()


def partitions(path, eligible):
    retained = {root: set() for root in eligible}
    strict = {root: [] for root in eligible}
    seen = {root: set() for root in eligible}
    with open_table(path) as source:
        for line in source:
            root_text, profile_text, tag, *tail = line.split()
            root, profile = int(root_text), int(profile_text)
            if root not in eligible:
                continue
            if not 0 <= profile < 4096 or profile in seen[root]:
                raise ValueError(('invalid or repeated reroot profile', root, profile))
            seen[root].add(profile)
            if tag == 'K' and not tail:
                retained[root].add(profile)
            elif tag == 'D' and len(tail) == 2:
                strict[root].append((profile, int(tail[0]), int(tail[1])))
            else:
                raise ValueError(('invalid reroot record', root, tag, tail))
    return retained, strict


def certified_rows(domains, root, source, retained):
    singles, edges = domains.table[root]
    eligible = sum(1 << x for x in retained)
    expected = {(x, c) for x in retained for c in range(4)}
    expected.add((None, 0))
    for tag, root_text, *fields in source:
        if int(root_text) != root:
            raise ValueError(('unexpected inner root', root_text))
        if tag == 'S':
            x, c = None, 0
            domain, positive = (1 << 4096) - 1, singles
        elif tag == 'P' and len(fields) >= 2:
            first, shade, *fields = fields
            x, c = int(first), int(shade)
            domain, positive = eligible, eligible & edges.get((x, c), 0)
        else:
            raise ValueError(('invalid record', tag, fields))
        if (x, c) not in expected:
            raise ValueError(('unexpected or duplicate compact row', root, x, c))
        expected.remove((x, c))
        subsets = list(map(int, fields))
        if any(s < 0 or s >= 64 for s in subsets) or len(set(subsets)) != len(subsets):
            raise ValueError(('invalid or duplicate site mask', root, x, c))
        references = [domains.signature(root, subset, x, c) for subset in subsets]
        region = 0
        for ref in references:
            region |= domains.bits(*ref)
        if (region & domain) != (domain & ~positive):
            raise ValueError(('obstruction union differs from the exact complement', root, x, c))
        yield x, c, domain, positive, references
    if expected:
        raise ValueError(('missing compact rows', root, sorted(str(key) for key in expected)))


def terminal_words(folder, retained):
    words = defaultdict(dict)
    with lzma.open(folder/'triangle-witnesses.xz', 'rt') as source:
        for line in source:
            r, x, y, z, xy, xz, yz, word = map(int, line.split())
            if r in retained and all(i in retained[r] for i in (x, y, z)):
                key = (x, y, z, xy, xz, yz)
                if key in words[r]:
                    raise ValueError(('duplicate joined terminal', r, key))
                words[r][key] = word
    return words


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cover', type=Path)
    parser.add_argument('rerooted', type=Path)
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--last', type=int, default=5524)
    parser.add_argument('--emit-lean', type=Path)
    parser.add_argument('--shared-pages', action='store_true')
    parser.add_argument('--rank-order', type=Path, help='use this explicit ordering when emitting weighted Lean')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    models = [line.split() for line in (folder/'models.tsv').read_text().splitlines()]
    exclusions = {int(item['id']) for item in json.loads((folder/'reduced-obstructions-256.json').read_text())}
    eligible = {int(r) for r, _, n, _ in models if int(n) == 6 and int(r) not in exclusions
                and args.first <= int(r) <= args.last}
    if not eligible:
        raise ValueError('the requested range has no eligible six-site root')
    retained, strict = partitions(args.rerooted, eligible)
    rank = {int(r): int(r) for r, _, _, _ in models}
    if args.rank_order:
        entries = [int(s) for s in args.rank_order.read_text().splitlines()]
        expected = {int(r) for r, _, n, _ in models if int(n) == 6 and int(r) not in exclusions}
        if len(entries) != len(expected) or set(entries) != expected:
            raise ValueError('six-site priority order differs from the exact eligible root set')
        rank = {r: i for i, r in enumerate(entries)}
    if args.emit_lean and any(child not in rank or rank[child] >= rank[r]
                              for r in eligible for _, child, _ in strict[r]):
        raise ValueError('each certificate must strictly decrease the selected six-site rank')
    words = terminal_words(folder, retained) if args.emit_lean else {}
    domains = Domains(folder)
    tables = iter(domains.tables())
    record = next(tables, None)
    seen_roots = set()
    counts = dict(roots=0, singles=0, pairs=0, rows=0, references=0)
    with open_table(args.cover) as source:
        previous = -1
        for root, lines in groupby((line.split() for line in source), key=lambda row: int(row[1])):
            if root <= previous:
                raise ValueError(('unsorted root groups', root))
            previous = root
            if not args.first <= root <= args.last:
                continue
            if root not in eligible:
                raise ValueError(('unexpected six-site root', root))
            seen_roots.add(root)
            while record is not None and record[0] < root:
                record = next(tables, None)
            singles, edges = record[1] if record is not None and record[0] == root else (0, {})
            actual = {i for i in range(4096) if singles >> i & 1}
            if actual != retained[root] | {x for x, _, _ in strict[root]}:
                raise ValueError(('reroot partition does not match single positive records', root))
            domains.table = {root: (singles, edges)}
            rows = list(certified_rows(domains, root, lines, retained[root]))
            for x, _, domain, _, refs in rows:
                counts['singles' if x is None else 'pairs'] += domain.bit_count()
                counts['rows'] += 1
                counts['references'] += len(refs)
            counts['roots'] += 1
            if args.emit_lean:
                args.emit_lean.mkdir(parents=True, exist_ok=True)
                prepare(root, domains, rows, retained[root], strict[root], words[root], models[root],
                        args.emit_lean, args.shared_pages)
                if args.rank_order:
                    from specialize_ranked_root import specialize
                    specialize(root, args.emit_lean, args.rank_order, folder/'models.tsv')
    if seen_roots != eligible:
        raise ValueError(('missing root groups', sorted(eligible - seen_roots)))
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
