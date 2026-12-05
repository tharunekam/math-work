"""Quotient local obstruction masks by old-site permutations and palette relabelling."""
import argparse
import json
import lzma
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

from check_witnesses import read_models


def pack(values):
    return sum(v << (2*i) for i,v in enumerate(values))


def digit(code, i):
    return (code >> (2*i)) & 3


def extend(palette, colours):
    p = list(palette)
    next_colour = 4-p.count(-1)
    data = []
    for c in colours:
        if p[c] == -1:
            p[c] = next_colour
            next_colour += 1
        data.append(p[c])
    return tuple(data),tuple(p)


def completions(p):
    missing = [i for i in range(4) if p[i] == -1]
    for rest in permutations(i for i in range(4) if i not in p):
        q = list(p)
        for i,c in zip(missing,rest,strict=True):
            q[i] = c
        yield tuple(q)


@lru_cache(maxsize=None)
def canonical_base(k, code):
    graph = [[0]*k for _ in range(k)]
    pairs = list(combinations(range(k),2))
    for e,(i,j) in enumerate(pairs):
        graph[i][j] = graph[j][i] = digit(code,e)
    best = None
    matches = []
    for perm in permutations(range(k)):
        first,pal = extend((-1,)*4, (graph[perm[i]][perm[j]] for i,j in pairs))
        if best is None or first < best:
            best = first
            matches = []
        if first == best:
            matches.append((perm,pal))
    return pack(best),tuple(matches)


def canonical_prefix(k, code, x=None, shade=None):
    minimum, base_matches = canonical_base(k,code)
    if x is None:
        return (k,minimum),base_matches
    best = None
    matches = []
    for perm,pal in base_matches:
        tail,p = extend(pal, [digit(x,i) for i in perm]+[shade])
        if best is None or tail < best:
            best = tail
            matches = []
        if tail == best:
            matches.append((perm,p))
    return (k,minimum,pack(best[:-1]),best[-1]),matches


def remap_row(y, order, palette):
    return pack(palette[digit(y,i)] for i in order)


def make_orbits(models, ids):
    tables = defaultdict(dict)
    for ident in sorted(ids):
        n,kind,_,g = models[ident]
        if kind != 'F':
            raise ValueError('retained model in obstruction list')
        for t in (1,2):
            k = n-t
            for new in permutations(range(n),t):
                old = [i for i in range(n) if i not in new]
                base = pack(g[old[i]][old[j]] for i,j in combinations(range(k),2))
                y = pack(g[i][new[-1]] for i in old)
                if t == 1:
                    key,maps = canonical_prefix(k,base)
                else:
                    x = pack(g[i][new[0]] for i in old)
                    key,maps = canonical_prefix(k,base,x,g[new[0]][new[1]])
                for order,partial in maps:
                    placed = [old[i] for i in order]+list(new)
                    for pal in completions(partial):
                        value = remap_row(y,order,pal)
                        if value in tables[key]:
                            continue
                        word = ident+sum(i << (16+4*v) for i,v in enumerate(placed))
                        word += sum(c << (52+2*i) for i,c in enumerate(pal))
                        tables[key][value] = word
    return tables


def audit_cell(models, ids, key, y, w):
    k,base,*extension = key
    n = k+1+bool(extension)
    ident = w & 65535
    if ident not in ids or models[ident][0] != n:
        raise ValueError('wrong model')
    sites = [(w>>(16+4*i))&15 for i in range(n)]
    pal = [(w>>(52+2*i))&3 for i in range(4)]
    if sorted(sites) != list(range(n)) or sorted(pal) != list(range(4)):
        raise ValueError('invalid relabelling')
    actual = [[0]*n for _ in range(n)]
    for e,(i,j) in enumerate(combinations(range(k),2)):
        actual[i][j] = actual[j][i] = digit(base,e)
    for i in range(k):
        actual[i][n-1] = actual[n-1][i] = digit(y,i)
    if extension:
        x,c = extension
        for i in range(k):
            actual[i][k] = actual[k][i] = digit(x,i)
        actual[k][k+1] = actual[k+1][k] = c
    for (i,j),c in models[ident][2]:
        if actual[sites[i]][sites[j]] != pal[c]:
            raise ValueError('edge relabelling mismatch')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('selected',type=Path)
    p.add_argument('cells',type=Path)
    p.add_argument('adapters',type=Path)
    p.add_argument('summary',type=Path)
    args = p.parse_args()
    folder = Path(__file__).resolve().parent
    models = read_models(folder/'models.tsv')
    ids = {r['id'] for r in json.loads((folder/'reduced-obstructions-256.json').read_text())}
    tables = make_orbits(models,ids)
    used = defaultdict(set)
    counts = Counter()
    with lzma.open(args.selected,'rt') as lines, lzma.open(args.adapters,'wt',preset=3) as out:
        for line in lines:
            tag,*values=line.split()
            k,code,*tail=map(int,values)
            if tag == 'S':
                raw=(k,code)
            elif tag == 'P':
                x,shade,*tail=tail
                raw=(k,code,x,shade)
            else:
                raise ValueError('unknown projection stage')
            key,maps = canonical_prefix(*raw)
            order,partial = maps[0]
            pal = next(completions(partial))
            for y in tail:
                z = remap_row(y,order,pal)
                if z not in tables[key]:
                    raise ValueError(('missing quotient cell',raw,key,y,z))
                used[key].add(z)
            counts[tag+'_raw_cells'] += len(tail)
            counts[tag+'_adapters'] += 1
            print(tag,*raw,*key[1:],sum(i<<(3*j) for j,i in enumerate(order)),pack(pal),file=out)
    with lzma.open(args.cells,'wt',preset=3) as out:
        for key,ys in sorted(used.items()):
            tag = 'S' if len(key) == 2 else 'P'
            counts[tag+'_used_masks'] += 1
            for y in sorted(ys):
                word = tables[key][y]
                audit_cell(models,ids,key,y,word)
                counts[tag+'_used_cells'] += 1
                print(tag,*key,y,word,file=out)
    for key,row in tables.items():
        tag = 'S' if len(key) == 2 else 'P'
        counts[tag+'_full_masks'] += 1
        counts[tag+'_full_cells'] += len(row)
    args.summary.write_text(json.dumps(dict(counts),indent=2)+'\n')
    print(dict(counts))


if __name__ == '__main__': main()
