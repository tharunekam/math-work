"""Check the 11-vertex heavy-star sparse-half certificate with exact rational arithmetic."""
from base64 import b64decode
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import zlib

LABELS = (1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13)
EDGES = {(1,4),(1,6),(1,8),(1,11),(2,6),(2,7),(2,8),(2,11),(4,7),(4,9),
         (4,12),(6,10),(6,13),(7,10),(7,13),(8,9),(8,13),(9,10),(10,11),
         (11,12),(12,13)}
N = len(LABELS)
EDGES_IDX = tuple((LABELS.index(i), LABELS.index(j)) for i,j in EDGES)
IDENTITY = tuple(tuple(int(i == j) for j in range(N)) for i in range(N))
STAR = {4, 9, 12}


def require(test, message):
    if not test:
        raise ValueError(message)


def add(x, y):
    return tuple(a + b for a,b in zip(x,y))


def mask_row(mask):
    return tuple((mask >> i) & 1 for i in range(N))


def ind(row):
    return all(not (row[i] and row[j]) for i,j in EDGES_IDX)


def derive(rows, target, terms):
    """Return a certified lower bound on target.w for nonnegative w of mass one."""
    coeff = [F(0)] * N
    value = F(0)
    used = set()
    for idx, qtext in terms:
        require(isinstance(idx, int) and 0 <= idx <= len(rows) and idx not in used, "dual index")
        used.add(idx)
        q = F(qtext)
        if idx == 0:
            a, b = (1,) * N, F(1)
        else:
            a, b = rows[idx - 1]
            require(q >= 0, "negative inequality multiplier")
        value += q*b
        for i,c in enumerate(a):
            coeff[i] += q*c
    require(all(a <= b for a,b in zip(coeff,target)), "negative coordinate slack")
    return value


def check_symmetries():
    # First the half-turn of the crown orders 9 and 12. Next reflect the
    # two core sides, which exchanges 8 and 10 and fixes 9 and 12.
    for swaps in [[(8,11),(9,12),(10,13)],[(1,7),(2,6),(8,10),(11,13)]]:
        p = dict(zip(LABELS,LABELS))
        for i,j in swaps:
            p[i],p[j] = j,i
        require({tuple(sorted((p[i],p[j]))) for i,j in EDGES} == EDGES, "edge symmetry")
        require({p[i] for i in STAR} == STAR, "heavy-domain symmetry")
    require(sum(1 << v for v in LABELS) == 16342, "original Vega16 label mask")


def verify(packet):
    check_symmetries()
    maximal = []
    for mask in range(1 << N):
        r = mask_row(mask)
        if ind(r) and all(r[i] or not ind(add(r, IDENTITY[i])) for i in range(N)):
            maximal.append(r)
    require(len(maximal) == 15, "independent-set census")
    candidates = [(r,p) for r in maximal for p in range(N) if r[p] == 0]
    alpha = F(packet["alpha"])
    require(0 < alpha <= F(2,5), "independence bound out of range")
    require(packet["orientation"] == [[9,12],[8,10]], "unexpected orientation")
    rows = [(tuple(-x for x in r), -alpha) for r in maximal]
    rows.append((tuple(int(i in STAR) for i in LABELS),F(1,2)))
    for i,j in packet["orientation"]:
        rows.append((tuple(int(v==i)-int(v==j) for v in LABELS), F(0)))
    counts = Counter()
    max_energy = F(0)

    def visit(node):
        nonlocal max_energy
        typ = node[0]
        counts[typ] += 1
        if typ == "b":
            _, coeff, rhs, upper, lower = node
            require(len(coeff)==N and all(isinstance(x,int) for x in coeff), "split normal")
            rows.append((coeff,F(rhs)))
            visit(upper)
            rows[-1] = (tuple(-x for x in coeff),-F(rhs))
            visit(lower)
            rows.pop()
        elif typ == "w":
            _, mask, p, proofs = node
            require(0 <= mask < (1 << N) and 0 <= p < N and not (mask>>p & 1), "mask/pivot")
            take = set(i for i in range(N) if mask>>i & 1)
            keys = [i for i,_ in proofs]
            require(len(keys)==len(set(keys)) and set(keys)==take|{p}, "capacity domains")
            lo = {i:derive(rows, IDENTITY[i], pr) for i,pr in proofs}
            t = [lo.get(i,F(0)) if i in take else F(0) for i in range(N)]
            t[p] = F(1,2) - sum(t)
            require(all(x>=0 for x in t) and t[p]<=lo[p] and sum(t)==F(1,2), "half capacities")
            energy = 2*sum(t[i]*t[j] for i,j in EDGES_IDX)
            require(energy<=F(1,25), "ordered-energy bound")
            max_energy = max(max_energy,energy)
        elif typ == "a":
            _, mask, p, lower_cap, upper_cap, bounds, upper_linear = node
            require(0 <= mask < (1 << N) and 0 <= p < N and not (mask>>p & 1), "affine mask/pivot")
            I = mask_row(mask)
            require(derive(rows,tuple(-x for x in I),lower_cap)>=-F(1,2), "affine nonnegative pivot")
            require(derive(rows,add(I,IDENTITY[p]),upper_cap)>=F(1,2), "affine pivot capacity")
            active = {i for i in range(N) if I[i]}
            keys = [i for i,_,_ in bounds]
            require(len(keys)==len(set(keys)) and set(keys)==active, "affine interval indices")
            c, r = [F(0)]*N, [F(0)]*N
            for i,lpr,upr in bounds:
                lo,hi = derive(rows,IDENTITY[i],lpr), -derive(rows, tuple(-q for q in IDENTITY[i]),upr)
                require(hi>=lo, "unordered interval")
                c[i],r[i] = (lo+hi)/2,(hi-lo)/2
            adj = [[int(tuple(sorted((LABELS[i],LABELS[j]))) in EDGES) for j in range(N)] for i in range(N)]
            neighbors = tuple(x*adj[p][i] for i,x in enumerate(I))
            k = [[adj[i][j]*I[i]*I[j] - I[i]*neighbors[j] - neighbors[i]*I[j]
                  for j in range(N)] for i in range(N)]
            lin = tuple(neighbors[i]+2*sum(k[i][j]*c[j] for j in range(N)) for i in range(N))
            upper = -derive(rows,tuple(-q for q in lin),upper_linear)
            shift = sum(k[i][j]*c[i]*c[j] for i in range(N) for j in range(N))
            err = sum(abs(k[i][j])*r[i]*r[j] for i in range(N) for j in range(N))
            require(upper-shift+err<=F(1,25), "affine ordered-energy bound")
        elif typ == "p":
            _, k, p1, p2 = node
            require(0<=k<len(candidates), "independent-set pivot index")
            I,p = candidates[k]
            neighbors = {i for i,j in EDGES_IDX if j==p}|{j for i,j in EDGES_IDX if i==p}
            require(derive(rows,add(I,IDENTITY[p]),p1)>=F(1,2), "pivot capacity")
            q = tuple((2-int(i in neighbors))*x for i,x in enumerate(I))
            require(derive(rows,q,p2)>=F(3,5), "pivot energy inequality")
        else:
            raise ValueError("invalid node")
    visit(packet["tree"])
    return dict(counts),str(max_energy)


if __name__ == "__main__":
    packed = Path(__file__).with_name("certificate.json.zlib.b64").read_bytes()
    raw = zlib.decompress(b64decode(packed, validate=False))
    packet = json.loads(raw)
    counts, upper_bound = verify(packet)
    print(json.dumps({"sha256":sha256(raw).hexdigest(),"alpha":packet["alpha"],
                      "splits":counts.get("b",0),"fixed_halves":counts.get("w",0),
                      "independent_set_pivots":counts.get("p",0), "affine_halves":counts.get("a",0),
                      "maximum_fixed_ordered_energy":upper_bound},indent=2))
