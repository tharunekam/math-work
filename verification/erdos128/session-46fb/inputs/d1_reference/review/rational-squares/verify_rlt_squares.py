# Original W9061604 verifier: cab699ae1168696a0bef6ff3be234429737df6b2.
# q-leaf extension: sess-20261211-2255-82f0. Legacy r checks are unchanged.
# Schema: ["q", [products, halves, [[integer_normal, nonnegative_weight], ...]]].
"""Replay a degree-two sparse-half certificate for an explicitly specified ordered graph domain."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
from verify import bits, vega_edges

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--certificate',required=True,type=Path)
parser.add_argument('--mask',type=int)
parser.add_argument('--graph',type=Path,help='JSON containing an ordered vertices array and an undirected edges array')
parser.add_argument('--heavy',required=True,help='Comma-separated vertices whose total weight is at least one half')
parser.add_argument('--alpha',required=True,type=F)
parser.add_argument('--order',action='append',default=[],help='Each i,j means the theorem assumes w(i)>=w(j)')
args=parser.parse_args()
if args.graph is not None:
    graph=json.loads(args.graph.read_bytes())
    LABELS=tuple(graph['vertices'])
    EDGES={tuple(sorted(edge)) for edge in graph['edges']}
else:
    if args.mask is None:parser.error('provide either --graph or --mask')
    LABELS=tuple(bits(args.mask))
    EDGES={edge for edge in vega_edges() if set(edge)<=set(LABELS)}
if (len(set(LABELS))!=len(LABELS) or any(len(e)!=2 or e[0]==e[1] or not set(e)<=set(LABELS) for e in EDGES)):
    parser.error('invalid graph')
N=len(LABELS)
STAR={int(x) for x in args.heavy.split(',')}
ORDER=[list(map(int,o.split(','))) for o in args.order]
if not STAR<=set(LABELS) or any(len(o)!=2 or not set(o)<=set(LABELS) for o in ORDER):
    parser.error('unknown domain label')
EDGES_IDX=tuple((LABELS.index(i),LABELS.index(j)) for i,j in EDGES)
IDENTITY=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))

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
    require(args.alpha==F(packet['alpha']), "independence bound mismatch")
    require(ORDER==packet['orientation'], "weight order mismatch")
    maximal = []
    for mask in range(1<<N):
        r = mask_row(mask)
        if ind(r) and all(r[i] or not ind(add(r,IDENTITY[i])) for i in range(N)):
            maximal.append(r)
    rows = [(tuple(-x for x in r),-args.alpha) for r in maximal]
    rows.append((tuple(int(i in STAR) for i in LABELS),F(1,2)))
    for i,j in packet["orientation"]:
        rows.append((tuple(int(v==i)-int(v==j) for v in LABELS),F(0)))
    stats = []

    def leaf(proof, squares=()):
        terms, halves = proof
        normals = list(IDENTITY)+[tuple(F(x)-b for x in a) for a,b in rows]
        remain = [F(x,25) for x in product(ONES,ONES)]
        for i,j,weight in terms:
            q = F(weight)
            require(0<=i<=j<len(normals) and q>=0,"invalid nonnegative-product term")
            remain = [v-q*x for v,x in zip(remain,product(normals[i],normals[j]))]
        # A q leaf may add arbitrary homogeneous squares. They are NOT
        # added to rows: no sign assumption about their normal is introduced.
        for normal, weight in squares:
            require(isinstance(normal, list) and len(normal)==N and
                    all(type(x) is int for x in normal), "invalid square normal")
            q = F(weight)
            require(q>=0, "negative square multiplier")
            remain = [v-q*x for v,x in zip(remain,product(normal,normal))]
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
                      "square_multipliers":len(squares),
                      "nonzero_monomial_slacks":sum(x>0 for x in remain)})

    def visit(node):
        if node[0]=="r":
            require(len(node)==2,"leaf structure")
            leaf(node[1])
        elif node[0]=="q":
            require(len(node)==2 and isinstance(node[1],list) and
                    len(node[1])==3, "square leaf structure")
            terms, halves, squares = node[1]
            require(isinstance(squares,list), "square list")
            leaf([terms,halves],squares)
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
    raw = args.certificate.read_bytes()
    packet = json.loads(raw)
    print(json.dumps({"alpha":packet["alpha"],"vertices":LABELS,"heavy":sorted(STAR),"order_assumptions":ORDER,
                      "sha256":sha256(raw).hexdigest(),"leaves":verify(packet)},indent=2))
