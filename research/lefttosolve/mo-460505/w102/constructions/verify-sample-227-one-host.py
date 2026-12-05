"""Replay the obstruction to the one-host sample 227 and check every forced join."""
import argparse
from hashlib import sha1
from itertools import combinations
import json
from pathlib import Path

def demand(condition, message):
    if not condition:
        raise ValueError(message)

def load_table(folder, bare_defect=False):
    def pinned(name, expected):
        body = (folder / name).read_bytes()
        digest = sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()
        demand(digest == expected, f'Unexpected source blob for {name}: {digest}')
        return body
    case = json.loads(pinned('rigid-bose-screen.json', '5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'))['survivors'][227]
    factors = pinned('k10-factorizations.txt', 'f9b1dadfe373c8fd647d8b585bf8b5641dfd642f').decode().splitlines()
    frozen = json.loads(pinned('sample-227-one-orbit.json', 'fcc2492d5e547b2799f12542ff19b9588f1b3d4c'))
    demand(frozen['sample_index']==227 and len(frozen['hosts'])==1, 'Wrong frozen assignment')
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
    support = []
    for a,b,c in specification:
        vs = [encode(case['rows'][i]+[(case['phases'][i]+j)%3]) for i,j in [(a,0),(b,0),(c,1)]]
        t = add(vs[0],add(vs[1],vs[2]))
        G = {proj(sub(x,y)) for x,y in combinations(vs,2)}
        for d in G:
            assign(d,t)
        support.append((G|{proj(t)},proj(t)))
    if bare_defect:
        demand(980 not in D and neg(980) not in D, 'Direction 980 already assigned')
        assign(980,30)
        return D
    for host in frozen['hosts']:
        G,h = support[host['orbit']]
        a,v = encode(host['vertex_a']),encode(host['vertex_v'])
        sh,sv = host['signs']
        H = {a}|G|set().union(*(line(d,a) for d in G))
        A,V = line(h,a),line(v,a)
        short = H-(G|A|V)
        demand(len(H)==13 and len(short)==4,'Malformed vector host')
        for d in A-{a}: assign(d,neg(a) if sh else a)
        for d in V-{v}: assign(d,neg(v) if sv else v)
        for d in short: assign(d,0)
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
def line(x,y): return {proj(p) for p in (x,y,add(x,y),sub(x,y))}

def replay(D):
    def nonlinear(points):
        x,y,z = points
        return len(set(points))==3 and any(d in D and D[d]!=add(x,add(y,z)) for d in (sub(x,y),sub(y,z),sub(z,x)))
    def saturate(seed):
        points=list(dict.fromkeys(seed))
        proof=[]
        for j,y in enumerate(points):
            for x in points[:j]:
                d=sub(x,y)
                if d not in D: continue
                z=sub(D[d],add(x,y))
                if z not in points:
                    proof.append([x,y,z])
                    points.append(z)
                    if len(points)==28:return points,proof
        return points,proof
    A,B=[0,120,729],[1823,1860,1741]
    shared=[120,1860,1298]
    demand(nonlinear(A) and nonlinear(B), 'A seed could be collinear')
    X,x_joins=saturate(A)
    Y,y_joins=saturate(B)
    demand(set(X)&set(Y)==set(shared), 'Wrong common triple')
    U,union_joins=saturate(X+Y)
    demand(len(X)==len(Y)==6 and len(set(U))==28, 'The joint hull did not force 28 points')
    # Distinct 27-point planes cannot share a noncollinear triple. Their common
    # triple is consequently a geometric line, as are all its translates.
    forced=add(shared[0],add(shared[1],shared[2]))
    dirs={d for x,y in combinations(shared,2) for d in (sub(x,y),sub(y,x))}
    demand(forced==2 and {proj(d) for d in dirs}=={1293,1294,1295},'Wrong forced line orbit')
    for d in dirs:
        demand(D.setdefault(d,forced)==forced,'The inferred orbit directly conflicts with a prescribed pair')
    # The known native direction and all three new projective directions
    # supply every nonzero difference in this nine-point two-dimensional subspace.
    V={add(a,b) for a in (0,1,2) for b in (0,1293,neg(1293))}
    demand(len(V)==9 and nonlinear([0,1,1293]),'Missing a small noncollinear triangle')
    for x,y in combinations(V,2):
        d=sub(x,y)
        demand(d in D and sub(D[d],add(x,y)) in V,'The nine-point subspace is not closed')
    return {'first_seed':A,'second_seed':B,'first_fragment':X,'second_fragment':Y,
            'first_joins':x_joins,'second_joins':y_joins,'shared_forced_line':shared,
            'joint_hull_points':U,'joint_hull_joins':union_joins,
            'forced_projective_directions':sorted({proj(d) for d in dirs}),
            'forced_defect':forced,'closed_small_subspace':sorted(V),
            'noncollinear_seed_in_small_subspace':[0,1,1293],'checked_small_subspace_pairs':36,
            'conclusion':'The fixed one-host sample-227 assignment has no translation-invariant completion with three points per line and 27 per noncollinear triangle hull.'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--bare-defect', action='store_true', help='Use only the bare rooted sample and D[980] = 30')
    args=parser.parse_args()
    result = replay(load_table(args.inputs,args.bare_defect))
    if args.bare_defect:
        result['conclusion'] = 'The bare sample-227 incidence prescription rules out projective-direction defect D[980] = 30 in any such completion.'
    print(json.dumps(result,indent=2))
