"""Exact 683-edge completion with whole directions free on the eight-cube."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse

from q7_axis_closure import indices, maximum_independent
from q8_two_axis_neutral import edge, FACES


class Geometry:
    def __init__(self, axes):
        self.axes = axes
        outside = [i for i in range(8) if i not in axes]
        self.size = 1 << len(outside)
        self.physical = []
        moves = {}
        for i in axes:
            others = [j for j in axes if j != i]
            for b in range(1 << len(others)):
                fixed = sum(((b >> k) & 1) << j for k,j in enumerate(others))
                ids = []
                group = len(self.physical)
                for s in range(self.size):
                    x = fixed | sum(((s >> k) & 1) << j for k,j in enumerate(outside))
                    e = edge(x,i);ids.append(e);moves[e] = group,s
                self.physical.append(ids)
        self.mask = sum(1 << e for e in moves)
        self.horizontal = []
        self.central = []
        for face in FACES:
            free = face & self.mask
            if free.bit_count() == 2:
                (a,u),(b,v) = (moves[e] for e in indices(free))
                assert a == b and (u^v).bit_count() == 1
                if u.bit_count() % 2:
                    u,v = v,u
                self.horizontal.append((a,u,v,face ^ free))
            elif free:
                assert free == face
                self.central.append(tuple((a,1 << u) for a,u in (moves[e] for e in indices(face))))


class Completion:
    def __init__(self, g, geom):
        self.g = g
        self.geom = geom
        self.blocks = len(geom.physical)
        self.original = [sum(((g >> e)&1) << u for u,e in enumerate(ids)) for ids in geom.physical]
        self.target = (g & geom.mask).bit_count()+1
        self.edge_lists = [[[] for _ in range(geom.size)] for _ in geom.physical]
        for a,u,v,frozen in geom.horizontal:
            if g & frozen == frozen:
                self.edge_lists[a][u].append(v)
        self.cache = [{} for _ in geom.physical]
        self.failed = set()
        self.stats = Counter()
        self.slack = None

    def optimum(self, a, ban):
        cached = self.cache[a].get(ban)
        if cached is not None:
            return cached
        n = self.geom.size
        left = [v for v in range(n) if not (ban >> v & 1) and not v.bit_count()%2]
        right = [v for v in range(n) if not (ban >> v & 1) and v.bit_count()%2]
        right_slot = {v:i for i,v in enumerate(right)}
        adj = [[right_slot[v] for v in self.edge_lists[a][u] if v in right_slot] for u in left]
        size, solutions = maximum_independent(adj,left,right)
        original = self.original[a] & ~ban
        chosen = original if original.bit_count() == size else next(solutions)
        result = size, chosen
        self.cache[a][ban] = result
        return result

    def search(self, bans):
        self.stats['nodes'] += 1
        if bans in self.failed:
            self.stats['memo'] += 1
            return None
        bound,chosen = zip(*(self.optimum(a,b) for a,b in enumerate(bans)))
        surplus = sum(bound)-self.target
        if self.slack is None:
            self.slack = surplus+1
        if surplus < 0:
            self.stats['bound'] += 1
            return None
        violations = [f for f in self.geom.central if all(chosen[a]&b for a,b in f)]
        repaired = list(chosen)
        uncovered = violations
        removals = 0
        while uncovered and removals <= surplus:
            (a,b),_ = Counter(v for f in uncovered for v in f).most_common(1)[0]
            repaired[a] ^= b
            uncovered = [f for f in uncovered if (a,b) not in f]
            removals += 1
        if removals <= surplus:
            remain = surplus-removals
            for a,s in enumerate(repaired):
                while s and remain:
                    s &= s-1;remain -= 1
                repaired[a] = s
            assert not remain
            return repaired
        # Every feasible assignment omits at least one site in each of these
        # four-site faces. Choose the face with the most one-unit bound drops.
        def score(face):
            return sum(bound[a] - self.optimum(a,bans[a]|b)[0] for a,b in face)
        f = max(violations,key=score)
        self.stats['branch'] += 1
        for a,b in sorted(f,key=lambda site:self.optimum(site[0],bans[site[0]]|site[1])[0]-bound[site[0]],reverse=True):
            child = list(bans);child[a] |= b
            yes = self.search(tuple(child))
            if yes is not None:
                return yes
        self.failed.add(bans)
        return None

    def graph(self, chosen):
        g = self.g & ~self.geom.mask
        for ids,s in zip(self.geom.physical,chosen):
            for u in indices(s):
                g |= 1 << ids[u]
        assert g.bit_count() == 683 and all(g & f != f for f in FACES)
        return g


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('axes',type=int,choices=range(2,9))
    p.add_argument('--begin',type=int,default=0)
    p.add_argument('--end',type=int)
    args = p.parse_args()
    gs = [int(w,16) for w in args.input.read_text().split()]
    end = len(gs) if args.end is None else args.end
    assert 0 <= args.begin < end <= len(gs) and len(set(gs)) == len(gs)
    for g in gs:
        assert g.bit_count() == 682 and all(g & f != f for f in FACES)
    stats = Counter();slacks = Counter();tested = 0
    for axes in combinations(range(8),args.axes):
        geom = Geometry(axes)
        for i in range(args.begin,end):
            c = Completion(gs[i],geom)
            chosen = c.search((0,)*c.blocks)
            stats.update(c.stats);slacks[c.slack] += 1;tested += 1
            if chosen is not None:
                h = c.graph(chosen)
                print(f'683-edge witness seed={i} free-axes={axes} changed={(h^gs[i]).bit_count()} mask={h:0256x}')
                return
    print(f'No 683-edge completion, seeds [{args.begin},{end}), free directions={args.axes}, cases={tested}.')
    print('Unconstrained maximum minus original occupied sites:',sorted(slacks.items()))
    print('Search nodes and rejection counts:',sorted(stats.items()))


if __name__ == '__main__':
    main()
