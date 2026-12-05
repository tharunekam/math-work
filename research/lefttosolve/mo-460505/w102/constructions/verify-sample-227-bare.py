"""Replay the translation-invariant obstruction using only the rooted bare sample 227."""
import argparse
from hashlib import sha1
from itertools import combinations
import json
from pathlib import Path

def demand(condition, message):
    if not condition:
        raise ValueError(message)

def load_table(folder):
    def pinned(name, expected):
        body = (folder / name).read_bytes()
        digest = sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()
        demand(digest == expected, f'Unexpected source blob for {name}: {digest}')
        return body
    case = json.loads(pinned('rigid-bose-screen.json', '5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'))['survivors'][227]
    factors = pinned('k10-factorizations.txt', 'f9b1dadfe373c8fd647d8b585bf8b5641dfd642f').decode().splitlines()
    root = case['infinity']
    labels = [a for a in range(10) if a!=root]
    specification = []
    for matching in factors[case['factorization']].split():
        pairs = [(int(matching[i]),int(matching[i+1])) for i in range(0,len(matching),2)]
        opposite, = [b if root==a else a for a,b in pairs if root in (a,b)]
        for a,b in pairs:
            if root not in (a,b):
                specification.append([labels.index(a),labels.index(b),labels.index(opposite)])
    demand(specification==case['specification'], 'Wrong rooted one-factorization')
    D = {}
    def assign(direction, defect):
        for d in [direction,neg(direction)]:
            demand(D.setdefault(d,defect)==defect, 'Inconsistent prescribed defect')
    assign(1,0)
    for a,b,c in specification:
        vs = [encode(case['rows'][i]+[(case['phases'][i]+j)%3]) for i,j in [(a,0),(b,0),(c,1)]]
        t = add(vs[0],add(vs[1],vs[2]))
        G = {proj(sub(x,y)) for x,y in combinations(vs,2)}
        for d in G:
            assign(d,t)
    demand(len(D) == 218, 'Wrong number of directed defects')
    return D

def encode(ds):
    return sum(d*3**i for i,d in enumerate(reversed(ds)))
def add(x,y):
    total=0
    for i in range(7):
        total += 3**i*((x%3+y%3)%3)
        x,y=x//3,y//3
    return total
def neg(x): return add(x,x)
def sub(x,y): return add(x,neg(y))
def proj(x): return min(x,neg(x))

def replay(D):
    def noncollinear(triangle):
        wanted = add(triangle[0], add(triangle[1], triangle[2]))
        for x, y in combinations(triangle, 2):
            d = sub(x, y)
            if d in D and D[d] != wanted:
                return {"pair": [x, y], "direction": d, "known_sum": D[d], "triple_sum": wanted}
        raise ValueError(f"Missing a noncollinearity witness for {triangle}")

    def close(seed):
        points = list(dict.fromkeys(seed))
        joins = []
        for j, y in enumerate(points):
            for x in points[:j]:
                d = sub(x, y)
                if d not in D:
                    continue
                z = sub(D[d], add(x, y))
                if z not in points:
                    joins.append([x, y, z])
                    points.append(z)
                    if len(points) == 28:
                        return points, joins
        return points, joins

    A, B, C = [0,120,729], [1823,1860,1741], [768,851,1092]
    common = [120,1860,1298]
    bridge = [1860,1741,768]
    witnesses = [noncollinear(t) for t in (A,B,C,bridge)]
    X, jx = close(A)
    Y, jy = close(B)
    Z, jz = close(C)
    demand(len(X) == len(Y) == 6 and set(X) & set(Y) == set(common), "Wrong common points")
    U, ju = close(A + B)
    demand(len(U) == 23 and len(Z) == 7 and set(bridge) <= set(U) & set(Z), "Wrong bridge")
    # If the A and B planes were equal, their common plane would contain U.
    # The noncollinear bridge generates a 27-point plane inside both this
    # plane and the C-plane. All three planes would then be equal.
    V = list(dict.fromkeys(U + Z))
    W, jw = close(V)
    demand(len(V) == 26 and len(W) == 28, "The common plane did not exceed 27 points")
    # Thus the first two planes differ and their common triple is collinear.
    forced_sum = add(common[0], add(common[1], common[2]))
    dirs = {d for x,y in combinations(common, 2) for d in (sub(x,y), sub(y,x))}
    demand(forced_sum == 2 and {proj(d) for d in dirs} == {1293,1294,1295}, "Wrong forced orbit")
    for d in dirs:
        demand(D.setdefault(d,forced_sum) == forced_sum, "Inconsistent forced line")
    small = sorted({add(a,b) for a in (0,1,2) for b in (0,1293,neg(1293))})
    demand(len(small) == 9, "Wrong nine-point set")
    small_seed = [0,1,1293]
    demand(set(small_seed) <= set(small), "Missing internal triangle")
    small_witness = noncollinear(small_seed)
    pairs = []
    for x, y in combinations(small, 2):
        d = sub(x,y)
        demand(d in D, "Missing join on the nine-point set")
        z = sub(D[d], add(x,y))
        demand(z in small, "Nine-point set is not closed")
        pairs.append([x,y,z])
    return {"sample":227,"hosts_assumed":0,"underlying_group":"F_3^7",
            "uniform_line_size":3,"uniform_noncollinear_hull_size":27,
            "seeds":[A,B,C],"bridge":bridge,"noncollinearity_witnesses":witnesses,
            "first_fragment":X,"first_joins":jx,"second_fragment":Y,"second_joins":jy,
            "third_fragment":Z,"third_joins":jz,"direct_union_points":U,"direct_union_joins":ju,
            "after_gluing":V,"last_joins":jw,"forced_28_points":W,
            "shared_line":common,"forced_sum":forced_sum,
            "new_projective_directions":sorted({proj(d) for d in dirs}),
            "small_closed_set":small,"small_seed":small_seed,"small_noncollinearity":small_witness,
            "all_36_pair_joins":pairs,
            "conclusion":"No translation-invariant completion of bare sample 227 can have three points on every line and 27 in every noncollinear triangle hull."}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=Path(__file__).resolve().parent)
    print(json.dumps(replay(load_table(parser.parse_args().inputs)), indent=2))
