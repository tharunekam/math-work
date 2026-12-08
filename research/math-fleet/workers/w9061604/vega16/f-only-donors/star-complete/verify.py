"""Check the 11-vertex heavy-star sparse-half certificate with exact rational arithmetic."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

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


PAIRS = tuple((i,j) for i in range(N) for j in range(i,N))
ONES = (1,)*N
ZERO = (0,)*N


def product(left, right):
    """Coefficients of ordinary degree-two monomials of the product of two forms."""
    return [left[i]*right[j] if i==j else left[i]*right[j]+left[j]*right[i] for i,j in PAIRS]


def witness_energy(mask, pivot):
    """Directly expand the original ordered edge sum at the affine half."""
    I = mask_row(mask)
    forms = [IDENTITY[i] if I[i] else ZERO for i in range(N)]
    forms[pivot] = tuple(F(1,2)-x for x in I)
    out = [F(0)]*len(PAIRS)
    for i,j in EDGES_IDX:
        out = [v+2*x for v,x in zip(out,product(forms[i],forms[j]))]
    return out


def verify(packet):
    check_symmetries()
    require(F(packet["alpha"])==F(2,5), "wrong independence bound")
    require(packet["orientation"]==[[9,12],[8,10]], "wrong weight ordering")
    maximal = []
    for mask in range(1<<N):
        r = mask_row(mask)
        if ind(r) and all(r[i] or not ind(add(r,IDENTITY[i])) for i in range(N)):
            maximal.append(r)
    require(len(maximal)==15,"independent-set census")
    rows = [(tuple(-x for x in r),-F(2,5)) for r in maximal]
    rows.append((tuple(int(i in STAR) for i in LABELS),F(1,2)))
    for i,j in packet["orientation"]:
        rows.append((tuple(int(v==i)-int(v==j) for v in LABELS),F(0)))
    stats = []

    def leaf(proof):
        terms, halves = proof
        normals = list(IDENTITY)+[tuple(F(x)-b for x in a) for a,b in rows]
        remain = [F(x,25) for x in product(ONES,ONES)]
        for i,j,weight in terms:
            q = F(weight)
            require(0<=i<=j<len(normals) and q>=0,"invalid nonnegative-product term")
            remain = [v-q*x for v,x in zip(remain,product(normals[i],normals[j]))]
        total = F(0)
        for mask,p,weight,lower_cap,upper_cap in halves:
            q = F(weight)
            require(q>0 and 0<=mask<(1<<N) and 0<=p<N and not (mask>>p&1),"invalid witness")
            I = mask_row(mask)
            require(derive(rows,tuple(-x for x in I),lower_cap)>=-F(1,2),"negative pivot mass")
            require(derive(rows,add(I,IDENTITY[p]),upper_cap)>=F(1,2),"pivot exceeds capacity")
            remain = [v-q*x for v,x in zip(remain,witness_energy(mask,p))]
            total += q
        require(total==1,"witness mixture mass")
        require(all(x>=0 for x in remain),"negative quadratic coefficient residual")
        stats.append({"product_multipliers":len(terms),"feasible_halves":len(halves),
                      "nonzero_monomial_slacks":sum(x>0 for x in remain)})

    def visit(node):
        if node[0]=="r":
            require(len(node)==2,"leaf structure")
            leaf(node[1])
        elif node[0]=="b":
            _,normal,threshold,ge,le = node
            require(len(normal)==N and all(isinstance(x,int) for x in normal),"split normal")
            rows.append((normal,F(threshold)))
            visit(ge)
            rows[-1]=(tuple(-x for x in normal),-F(threshold))
            visit(le)
            rows.pop()
        else:
            raise ValueError("unrecognized node")
    visit(packet["tree"])
    return stats


if __name__=="__main__":
    raw = Path(__file__).with_name("certificate.json").read_bytes()
    packet = json.loads(raw)
    print(json.dumps({"alpha":packet["alpha"],"domain":"11-vertex heavy star",
                      "sha256":sha256(raw).hexdigest(),"leaves":verify(packet)},indent=2))
