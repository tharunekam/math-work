"""Check all free stars in every positive Q7 glued seed surviving the two known Q6 repairs."""
from collections import Counter
from pathlib import Path


def edge_bit(v, d):
    return 1 << ((v & ((1 << d) - 1)) | ((v >> (d + 1)) << d))


def star_outcomes(graph):
    n = len(graph)
    vertices = range(1 << n)
    current = [sum(1 << d for d in range(n) if graph[d] & edge_bit(v, d)) for v in vertices]
    degree = [s.bit_count() for s in current]
    edges = sum(degree) // 2
    defect = sum(k*(k-1)//2 for k in degree) - (n-1) * edges + n*(n-1)*(1<<n)//8
    for v in vertices:
        # An i,j-square can become full after changing this star iff its other two edges are present.
        adj = [0]*n
        for i in range(n):
            for j in range(i):
                if current[v ^ (1 << i)] >> j & 1 and current[v ^ (1 << j)] >> i & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        neighbor = [degree[v ^ (1 << i)] - ((current[v] >> i) & 1) for i in range(n)]
        incumbent = current[v]
        original_cost = sum(neighbor[i] for i in range(n) if incumbent >> i & 1)
        best = (degree[v], -original_cost)
        best_selection = incumbent
        costs = [0] * (1 << n)
        for s in range(1,1<<n):
            lo = s & -s
            i = lo.bit_length()-1
            rest = s ^ lo
            if costs[rest] is None or (adj[i] & rest):
                costs[s] = None
            else:
                costs[s] = costs[rest] + neighbor[i]
                score = (s.bit_count(),-costs[s])
                if score > best:
                    best, best_selection = score, s
        new_k, neg_cost = best
        delta_edges = new_k - degree[v]
        delta_defect = (new_k*(new_k-1)-degree[v]*(degree[v]-1))//2 - neg_cost - original_cost -(n-1)*delta_edges
        yield (edges, defect, delta_edges, delta_defect, best_selection)


if __name__ == '__main__':
    rows = Path(__file__).resolve().parents[1] / 'erdos86-pair-challenge' / 'glue_seeds.log'
    counts = Counter()
    best_scores=[]
    for line in rows.read_text().splitlines():
        f = line.split()
        if f[0] != 'candidate':
            continue
        pi, tr, e, D = map(int, f[1:5])
        graph = tuple(int(x,16) for x in f[5:])
        outcomes = list(star_outcomes(graph))
        assert all((x[0],x[1])==(e,D) for x in outcomes)
        improvements = [x for x in outcomes if (x[2],-x[3])>(0,0)]
        best = max(((x[2],-x[3]) for x in outcomes))
        counts[len(improvements)] += 1
        best_scores.append((len(improvements),pi,tr,e,D,best))
        if not improvements:
            print('Star-stable seed',line)
    print('Seeds',len(best_scores),'star-stable',counts[0])
    print('Witness vertices with an improvement, histogram',sorted(counts.items()))
    print('Best seed by fewest improvable vertices',min(best_scores))
