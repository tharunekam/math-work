"""Check the approximate block-order matching inequality using integer arithmetic."""
from itertools import combinations, product
from collections import Counter
from random import Random


def edges(n):
    return [(x, x ^ (1 << i), i) for i in range(n) for x in range(1 << n) if not x & (1 << i)]


def inspect(n, graph, orders):
    size = 1 << n
    rows = [[0]*size for _ in range(n)]
    adj = [[] for _ in range(size)]
    for k,(x,y,i) in enumerate(edges(n)):
        if graph >> k & 1:
            rows[i][x] = rows[i][y] = 1
            adj[x].append(y)
            adj[y].append(x)
    for i,j in combinations(range(n),2):
        for x in range(size):
            if rows[i][x] and rows[j][x] and rows[i][x ^ (1 << j)] and rows[j][x ^ (1 << i)]:
                return None
    assigned = {}
    def augment(x, seen):
        for y in adj[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in assigned or augment(assigned[y], seen):
                assigned[y] = x
                return True
        return False
    for x in range(size):
        if x.bit_count() % 2 == 0:
            augment(x,set())
    match = len(assigned)
    counts = [[sum(row[x] != row[x ^ (1 << j)] for x in range(size))
               for j in range(n)] for row in rows]
    equal = 0
    lhs = 16*graph.bit_count()-4*n*size
    for order in orders:
        sizes = Counter(order)
        maximum = max(sizes.values())
        rhs = 8*maximum*match
        for i in range(n):
            for j in range(n):
                if order[i] < order[j]:
                    rhs += (2*sizes[order[j]]+maximum)*counts[i][j]
        assert lhs <= rhs
        equal += lhs == rhs
    return equal


def main():
    for n in (2,3):
        orders = [o for k in range(1,n+1) for o in product(range(k),repeat=n) if len(set(o))==k]
        valid = equal = 0
        for graph in range(1 << len(edges(n))):
            result = inspect(n,graph,orders)
            if result is not None:
                valid += 1
                equal += result
        print(f"Q{n}: {valid} graphs, {len(orders)} orders, {valid*len(orders)} checks, {equal} equalities")
    rng = Random(421986)
    for n,word in [(4,"e7dbe77e"),(5,"7ed22d7eddbdbedbd7bd"),
                   (6,"1ee3e7796dfbe39ef69fbd7ebdf6e79fd36d7ef9b6cbdb69"),
                   (7,"1eebebb4b77d7ddb7bbebee92dd7d779f69fc967f96ff69ef96fc697f69ff96ef69fc967f96ff69e9556fffe3ffc6aa93ffc699696693ffd")]:
        orders = [tuple(rng.randrange(n) for _ in range(n)) for _ in range(512)]
        assert inspect(n,int(word,16),orders) is not None
        print(f"Q{n}: 512 additional orders on an explicit {int(word,16).bit_count()}-edge graph")


if __name__ == "__main__":
    main()
