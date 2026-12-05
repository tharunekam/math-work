"""Verify balanced-degree square-free witnesses by counting every edge and square."""
from itertools import combinations


class Cube:
    def __init__(self, n):
        self.n = n
        self.width = 1 << (n - 1)
        self.vertices = range(1 << n)
        self.edges = [(v, v | 1 << i) for i in range(n) for v in self.vertices
                      if not v & 1 << i]
        self.bit = {e: 1 << k for k, e in enumerate(self.edges)}
        self.stars = [0] * len(self.vertices)
        for (x, y), bit in self.bit.items():
            self.stars[x] |= bit
            self.stars[y] |= bit
        self.faces = []
        for i, j in combinations(range(n), 2):
            a, b = 1 << i, 1 << j
            for v in self.vertices:
                if not v & (a | b):
                    x = self.bit[v, v+a] | self.bit[v+b, v+a+b]
                    y = self.bit[v, v+b] | self.bit[v+a, v+a+b]
                    self.faces.append((x, y))

    def check(self, graph, m):
        assert 0 <= graph < 1 << len(self.edges) and graph.bit_count() == m
        d, k = divmod(m, self.width)
        degrees = [(graph & star).bit_count() for star in self.stars]
        assert sorted(degrees) == [d] * (2*self.width-2*k) + [d+1] * (2*k)
        signed = 0
        for a, b in self.faces:
            e = graph & (a | b)
            assert e != (a | b)
            signed += (e == 0) - (e == a or e == b)
        moment = sum((2*r-self.n)**2 for r in degrees)
        assert 8*signed == moment - self.n * len(self.vertices)

    def matching(self, graph, vertices):
        """Return a maximum matching and verify an equally large vertex cover."""
        left = sorted(v for v in vertices if v.bit_count() % 2 == 0)
        adj = {v: [] for v in left}
        for (u, v), bit in self.bit.items():
            if graph & bit and u in vertices and v in vertices:
                if u in adj:
                    adj[u].append(v)
                else:
                    adj[v].append(u)
        mate = {}

        def extend(u, visited):
            for v in adj[u]:
                if v not in visited:
                    visited.add(v)
                    if v not in mate or extend(mate[v], visited):
                        mate[v] = u
                        return True
            return False

        for u in left:
            extend(u, set())
        next_match = {u: v for v, u in mate.items()}
        seen_left = set(left) - set(mate.values())
        seen_right = set()
        stack = list(seen_left)
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v != next_match.get(u) and v not in seen_right:
                    seen_right.add(v)
                    assert v in mate
                    if mate[v] not in seen_left:
                        seen_left.add(mate[v])
                        stack.append(mate[v])
        cover = (set(left) - seen_left) | seen_right
        assert len(cover) == len(mate)
        assert all(u in cover or v in cover for u in left for v in adj[u])
        bits = sorted(self.bit[min(u, v), max(u, v)] for v, u in mate.items())
        return bits, sum(map(len, adj.values()))

    def regular_prefixes(self, graph):
        factors = []
        while graph:
            matching, _ = self.matching(graph, set(self.vertices))
            assert len(matching) == self.width
            factors.append(matching)
            graph ^= sum(matching)
        states = [0]
        for matching in factors:
            for bit in matching:
                states.append(states[-1] | bit)
        return states

    def balanced_tail(self, graph):
        d, k = divmod(graph.bit_count(), self.width)
        self.check(graph, graph.bit_count())
        high = {v for v in self.vertices if (graph & self.stars[v]).bit_count() == d+1}
        assert len(high) == 2*k
        matching, induced = self.matching(graph, high)
        tail = [graph ^ sum(matching)]
        for bit in matching:
            tail.append(tail[-1] | bit)
        return tail, induced


def lift(small, large, layers):
    """Place four independent graphs on the old cube and a new perfect matching."""
    assert large.n == small.n+2 and len(layers) == 4
    out = 0
    for layer, graph in enumerate(layers):
        shift = layer << small.n
        for (x, y), bit in small.bit.items():
            if bit & graph:
                out |= large.bit[x+shift, y+shift]
    for v in large.vertices:
        parity = (v % (1 << small.n)).bit_count() % 2
        w = v ^ 1 << (small.n+parity)
        if v < w:
            out |= large.bit[v, w]
    return out


SEEDS = {
    1: 0x1,
    2: 0x7,
    3: 0xed7,
    4: 0xe7dbe77e,
    5: 0x7ed22d7eddbdbedbd7bd,
    6: 0x1ee3e7796dfbe39ef69fbd7ebdf6e79fd36d7ef9b6cbdb69,
    7: 0x1eebebb4b77d7ddb7bbebee92dd7d779f69fc967f96ff69ef96fc697f69ff96ef69fc967f96ff69e9556fffe3ffc6aa93ffc699696693ffd,
    8: 0xbdd16fed7bcf96f356abebd1c7efe979fddbaf3d7c6777dbe95ed4fe3fb8f7ae8f9f7db7f1dc5aaeb67e7b569f67a7f9726a7fbddf738bfe5fa96d7e9df65a9735d2dae7ecbf3eb4a6af917dee7ae9db7eddf78ea77cb977edb1cb8d69dff7f6edbe9ee73b4fddb17b87fdebf5e9c635b7d7c4b25ee9b5ebdded9bbd5f736e6f,
}


Q6_INTERMEDIATE = (
    0xb6bd9ee7e9727e97dbbd6d6be76d9edb5b7ef6977ad39dde,
    0x36cbd63d69efcbb6dea7bd7bd3bd7efcbd76e79fd6edbd69,
    0xe79e79e697fee6796bfdbd1eb56bd6bd79a76fdbeff179bd,
)


def run():
    cubes = {n: Cube(n) for n in range(1, 9)}
    for n in range(2, 9):
        cube = cubes[n]
        seed = SEEDS[n]
        d, k = divmod(seed.bit_count(), cube.width)
        tail, induced = cube.balanced_tail(seed)
        matching_size = len(tail)-1
        by_size = {g.bit_count(): g for g in tail}
        if matching_size == k:
            regular = tail[0]
        else:
            small = cubes[n-2]
            lifted = lift(small, cube, [SEEDS[n-2]] * 4)
            lift_tail, _ = cube.balanced_tail(lifted)
            regular = lift_tail[0]
            assert regular.bit_count() == d*cube.width
            by_size.update((g.bit_count(), g) for g in lift_tail)
        by_size.update(enumerate(cube.regular_prefixes(regular)))
        if n == 6:
            by_size.update(enumerate(Q6_INTERMEDIATE, start=129))
        assert set(by_size) == set(range(seed.bit_count()+1))
        for m, graph in by_size.items():
            cube.check(graph, m)
        gaps = sorted(set(range(max(by_size)+1)) - by_size.keys())
        print(f"Q{n}: verified {len(by_size)} sizes through {max(by_size)}; gaps {gaps}; "
              f"seed {seed.bit_count()} edges, {2*k} high vertices, "
              f"{induced} induced edges, matching and cover {matching_size}")


if __name__ == "__main__":
    run()
