"""Exact internal and mixed four-site equations for the 5+8 partition."""
from collections import Counter
from thirteen_multi_algebra import rows, graph, angular_coordinates, model, unary, test
from thirteen_two_eleven import hall, substitute
from thirteen_cross_gram import options, determinant

def circular_eight_path(neighbors, labels):
    for start in range(13):
        if len(neighbors[start]) != 1:
            continue
        path = [start]
        while True:
            steps = [v for v in neighbors[path[-1]] if v not in path]
            if len(steps) != 1:
                break
            path.extend(steps)
        if len(path) != 8 or any(len(neighbors[v]) != 2 for v in path[1:-1]):
            continue
        angles = {labels[neighbors[v][0]] for v in path[1:-1]}
        turns = {(v-u) % 13 < (w-u) % 13 for u,v,w in zip(path,path[1:],path[2:])}
        if len(angles) == len(turns) == 1:
            return True
    return False

def run():
    counts = Counter()
    reductions = Counter()
    for J,K,b,r,size in rows('thirteen_five_eight_ranks.txt'):
        assert size == (5,8)
        _,neighbors,_,parent_arcs,_,_,_ = graph(J,K)
        if circular_eight_path(neighbors,b):
            counts['eight-site circular path'] += 1
            continue
        angles = len(set(b) - {0})
        raw = angular_coordinates(J,K,b)
        if angles == 3:
            pairs = {tuple(sorted(b[j] for j in U)) for t,U in parent_arcs
                     if len(U) == 2 and r[t] == (3,3)}
            assert pairs in [{(1,1)},{(1,2)}]
            pair = next(iter(pairs))
            raw = substitute(raw,pair)
            angles = 2
            reductions[pair] += 1
        assert angles in (1,2)
        equations = model(r,raw)
        if equations is None:
            counts['incompatible ranks'] += 1
            continue
        check = unary if angles == 1 else test
        if check(equations) == []:
            counts['fixed ranks'] += 1
            continue
        equations += hall(r,raw)
        if check(equations) == []:
            counts['rank pigeonhole'] += 1
            continue
        used = []
        for number,_,sites,choices in options(r,raw):
            if number != 1:
                break
            equation = determinant(tuple(group[0] for group in choices))
            if not equation or (equation,) in equations:
                continue
            used.append(sites)
            equations.append((equation,))
            if check(equations) == []:
                break
        else:
            raise AssertionError((J,K,b))
        assert used and check(equations) == []
        print('mixed',J,K,''.join(map(str,b)),'variables',angles,'quartets',used,flush=True)
        counts['mixed determinants'] += 1
    print('angular reductions',dict(reductions))
    print('word tests',dict(counts))
    assert sum(counts.values()) == 181 and counts['mixed determinants'] == 6
    assert sum(reductions.values()) == 4

if __name__ == '__main__':
    run()
