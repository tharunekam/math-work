"""Build a positive-edge refutation for the exact Lean row checker."""
import argparse
from collections import Counter
import json
from pathlib import Path


def known_edges(rows):
    return [(i, j) for i in range(len(rows)) for j in range(i) if rows[i] & (1 << j)]


def additional(rows, i, j):
    child = list(rows)
    if j == len(child):
        child.append(0)
    child[i] |= 1 << j
    child[j] |= 1 << i
    return tuple(child)


def blocking_path(rows, start, end):
    n = len(rows)
    def walk(path, used):
        at = path[-1]
        if at == end:
            return tuple(path) if len(path) in (4, 8, 16) else None
        if len(path) >= min(16, n):
            return None
        options = rows[at] & ~used
        while options:
            v = (options & -options).bit_length() - 1
            options &= options - 1
            result = walk(path + [v], used | (1 << v))
            if result:
                return result
        return None
    return walk([start], 1 << start)


class Builder:
    def __init__(self, bound):
        self.bound = bound
        self.seen = {}
        self.rows = []
        self.stats = Counter()

    def visit(self, graph):
        if graph in self.seen:
            return self.seen[graph]
        n = len(graph)
        proposals = []
        for i, mask in enumerate(graph):
            need = 2 if i < 2 else 3
            degree = mask.bit_count()
            if degree >= need:
                continue
            options = {}
            for j in range(n + int(n < self.bound)):
                if j == i or mask & (1 << j):
                    continue
                path = None if j == n else blocking_path(graph, i, j)
                options[j] = path
            viable = sum(x is None for x in options.values())
            proposals.append(((viable, len(options), degree - need, i), i, options))
        if not proposals:
            raise ValueError(('found a model', graph))
        _, i, options = min(proposals)
        seen = [j for j in range(n) if graph[i] & (1 << j)]
        outcomes = [None] * (n + int(n < self.bound))
        for j, p in options.items():
            if p:
                outcomes[j] = list(p)
                self.stats['cycles'] += 1
            else:
                outcomes[j] = self.visit(additional(graph, i, j))
                self.stats['references'] += 1
        idx = len(self.rows)
        self.seen[graph] = idx
        self.rows.append((n, known_edges(graph), i, seen, outcomes))
        return idx


def lean_list(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def render(bound, rows):
    def outcome(x):
        if x is None:
            return '.previous 0'
        if isinstance(x, dict):
            return f'.copy {x["row"]} ' + lean_list(x['labels'])
        if isinstance(x, int):
            return '.previous ' + str(x)
        return f'.ring {x[0]} {x[-1]} ' + lean_list(x)
    def row(r):
        n, E, i, seen, outcomes = r
        return f'⟨{n},' + lean_list('('+str(a)+','+str(b)+')' for a,b in E) + f',{i},' + lean_list(seen) + ',' + lean_list(outcome(x) for x in outcomes) + '⟩'
    lines=['import RowCertificate','',f'namespace W402.Bound{bound}','','open SimpleGraph','', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0','', 'private def db : ℕ → SearchRow']
    lines += [f'  | {k} => {row(r)}' for k,r in enumerate(rows)]
    lines += ['  | _ => default','',f'private theorem verified : ∀ i : Fin {len(rows)}, rowValid db {bound} i = true := by','  decide +kernel','',f'theorem complete {{V : Type*}} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]','    (M : Finset V) (many : 3 ≤ Fintype.card V)',f'    (cap : Fintype.card V ≤ {bound}) (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x)','    (ordinary : ∀ x ∉ M, 3 ≤ G.degree x) : Dyadic G :=','  conclude G M many cap few floor ordinary db '+f'{len(rows)} {len(rows)-1} (by decide) rfl rfl verified','',f'end W402.Bound{bound}','']
    return '\n'.join(lines)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int);parser.add_argument('--source',type=Path)
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    builder=Builder(args.bound)
    root=builder.visit((0,0))
    report=dict(bound=args.bound,rows=len(builder.rows),root=root,**builder.stats)
    if args.source:
        src=render(args.bound,builder.rows)
        args.source.write_text(src)
        report['source_bytes']=len(src.encode())
    if args.json:
        args.json.write_text(json.dumps(builder.rows,separators=(',',':'))+'\n')
    print(json.dumps(report))

if __name__=='__main__':
    main()
