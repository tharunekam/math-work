"""Enumerate linear quotients of the 13 prescribed line families of the W102 obstruction.

Integer labels are least-significant-trit first. In the original seven digits,
trits 2 and 3 agree (numbering from zero); delete trit 3 to obtain F_3^6.
A kernel has a unique reduced row echelon basis, with left-to-right coordinates
in that trit order. The quoted image coordinate list omits the pivot trits.
Every input line prescribes all its translations within the indicated source.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

TRIPLES = [[0,1,2],[0,81,730],[0,82,1861],[0,83,243],[0,120,1215],
           [0,122,567],[0,244,731],[0,283,167],[0,360,8],[0,729,1860],
           [0,1255,1421],[0,1456,1499],[0,1457,722]]
SEEDS = [[0,120,729],[1823,1860,1741],[768,851,1092]]
BRIDGE = [1860,1741,768]
COMMON = [120,1298,1860]
NINE = [0,1,1293]
P = [3**i for i in range(7)]


def digits(x, n):
    return [(x//p)%3 for p in P[:n]]


def encode(xs):
    return sum(v*p for v,p in zip(xs,P))


def remove_duplicate(x):
    v = digits(x,7)
    assert v[2] == v[3]
    return encode(v[:3] + v[4:])


def small_add(x,y):
    return encode([(a+b)%3 for a,b in zip(digits(x,3),digits(y,3))])


SMALL = [[small_add(x,y) for y in range(27)] for x in range(27)]


def add(x,y):
    return 27*SMALL[x//27][y//27] + SMALL[x%27][y%27]


NEG = [add(x,x) for x in range(729)]


def sub(x,y):
    return add(x,NEG[y])


def kernels(codimension):
    for pivots in combinations(range(6),codimension):
        free = [i for i in range(6) if i not in pivots]
        slots = [(r,j) for r,p in enumerate(pivots) for j in free if p<j]
        for coeffs in product(range(3),repeat=len(slots)):
            rows = [[0]*6 for _ in pivots]
            for r,p in enumerate(pivots):
                rows[r][p] = 1
            for (r,j),v in zip(slots,coeffs):
                rows[r][j] = v
            yield pivots,free,rows


def projector(pivots,free,rows):
    r = [encode(v) for v in rows]
    left = [[0,NEG[x],x] for x in r]
    def image(source):
        for i,p in enumerate(pivots):
            source = add(source,left[i][source//P[p]%3])
        return encode([source//P[j]%3 for j in free])
    return lambda x: image(remove_duplicate(x))


def line_table(lines):
    if any(len(set(line))<3 for line in lines):
        return None,'collapsed'
    table = {}
    for x,y,z in lines:
        defect = add(x,add(y,z))
        for a,b in combinations([x,y,z],2):
            for d in (sub(a,b),sub(b,a)):
                if table.setdefault(d,defect) != defect:
                    return None,'inconsistent'
    return table,'consistent'


def join(table,x,y):
    assert x != y
    d = sub(x,y)
    return sub(table[d],add(x,y)) if d in table else None


def noncollinear(table,points):
    if len(set(points))==3:
        for x,y in combinations(points,2):
            z = join(table,x,y)
            if z is not None and z not in points:
                return [x,y,z]
    return None


def closure(table,start,limit=None):
    points = sorted(set(start))
    chosen = set(points)
    steps = []
    for i,y in enumerate(points):
        for x in points[:i]:
            z = join(table,x,y)
            if z is not None and z not in chosen:
                chosen.add(z)
                steps.append([x,y,z])
                points.append(z)
                if len(points)==limit:
                    return points,steps
    return points,steps


def census_instance(image,lines,table):
    def push(src):
        return list(map(image,src))
    seeds = [push(src) for src in SEEDS]
    shared,link,small = map(push,[COMMON,BRIDGE,NINE])
    witness = {'lines':lines,'seeds':seeds,'common':shared,'bridge':link,'small_seed':small}
    closures = [closure(table,s)[0] for s in seeds]
    witness['individual_hull_sizes'] = list(map(len,closures))
    direct = []
    for s,points in zip(seeds,closures):
        if len(points)>=28 and noncollinear(table,s):
            direct.append(s)
    witness['direct_seeds'] = direct
    if not all(noncollinear(table,s) for s in seeds+[link]):
        return 'no_known_noncollinear_bridge',witness
    X,Y,Z = map(set,closures)
    U = set(closure(table,X|Y)[0])
    if not set(link) <= U&Z or len(set(shared))!=3 or not set(shared)<=X&Y:
        return 'missing_bridge_or_common',witness
    V = set(closure(table,U|Z)[0])
    witness['joint_hull_size'] = len(V)
    if len(V)<28:
        return 'joint_smaller_than_28',witness
    forced = dict(table)
    defect = add(shared[0],add(*shared[1:]))
    for x,y in combinations(shared,2):
        for d in (sub(x,y),sub(y,x)):
            if forced.setdefault(d,defect) != defect:
                return 'forced_inconsistency',witness
    points = closure(forced,small)[0]
    if (len(points)!=9 or not noncollinear(forced,small)
            or not all(join(forced,x,y) in points for x,y in combinations(points,2))):
        return 'missing_closed_nine',witness
    witness['closed_nine'] = sorted(points)
    return 'complete_bridge_and_nine',witness


def finite_direct_witness(table,source_lines,seed):
    points,steps = closure(table,seed,28)
    assert len(points)==28
    nc = noncollinear(table,seed)
    assert nc
    # A list with an incidence for each step suffices for arbitrary embeddings.
    # Record the input family and its translation for independent verification.
    translated = []
    for x,y,z in [nc]+steps:
        target = {x,y,z}
        matches = [(i,t) for i,line in enumerate(source_lines,1)
                   for t in target if {add(w,t) for w in line}==target]
        assert matches
        i,t = min(matches)
        translated.append({'line':[x,y,z],'family':i,'translation':t})
    return {'seed':seed,'proves_noncollinear':translated[0],'forced_steps':translated[1:],
            'generated_points':points,'used_families':sorted(set(r['family'] for r in translated))}


def run():
    result = {'original_seven_trit_triples':TRIPLES,'dimensions':{}}
    for codim in (1,2):
        counts = Counter()
        examples = []
        for piv,free,rows in kernels(codim):
            image = projector(piv,free,rows)
            lines = [[image(x) for x in line] for line in TRIPLES]
            table,status = line_table(lines)
            if table is not None:
                status,w = census_instance(image,lines,table)
                ex = {'kernel_rref':rows,'quotient_trits':free,'status':status,**w}
                if w['direct_seeds']:
                    ex['finite_direct_witness'] = finite_direct_witness(table,lines,w['direct_seeds'][0])
                examples.append(ex)
            counts[status] += 1
        expected = {1:364,2:11011}[codim]
        assert sum(counts.values())==expected
        result['dimensions'][6-codim] = {'kernel_count':expected,'counts':dict(counts),'consistent':examples}
    return result


def reduced_rank_four():
    # Restrict to three line families before taking the second quotient.
    # Family numbers refer to the original one-based list of 13 triples.
    first_row = [0,1,0,0,2,1]
    second_row = [1,1,0,2,2]
    chosen = [6,7,11]
    lift = projector([1],[0,2,3,4,5],[first_row])
    r = encode(second_row)
    def image(x):
        y = lift(x)
        z = add(y,[0,NEG[r],r][y%3])
        assert z%3==0
        return z//3
    lines = [[image(x)for x in TRIPLES[i-1]] for i in chosen]
    seed = [image(x)for x in SEEDS[1]]
    assert lines==[[0,32,21],[0,47,19],[0,36,35]] and seed==[14,5,54]
    table,status = line_table(lines)
    assert status=='consistent' and len(table)==18
    proof = finite_direct_witness(table,lines,seed)
    vertices = set(seed)
    for step in proof['forced_steps']:
        a,b,c = step['line']
        assert {a,b} <= vertices and c not in vertices
        assert {a,b,c} == {add(t,step['translation']) for t in lines[step['family']-1]}
        vertices.add(c)
    assert len(vertices)==28 and len(proof['forced_steps'])==25
    return {
        'field':'F_3^4. Coordinate i is the coefficient of 3^i, i=0,1,2,3.',
        'source_family_ids':chosen,'first_kernel_rref_row_in_six_trits':first_row,
        'second_kernel_rref_row_in_five_trits':second_row,'translated_line_families':lines,
        'noncollinear_seed':seed,'finite_incidence_certificate':proof}


def compact_result(result):
    models = result['dimensions'][5]['consistent']
    summary = {}
    for d,data in result['dimensions'].items():
        summary[d] = {'kernel_count':data['kernel_count'],'counts':data['counts']}
    assert summary[5]['counts']=={'collapsed':37,'inconsistent':290,
                                 'complete_bridge_and_nine':33,'forced_inconsistency':4}
    assert summary[4]['counts']=={'collapsed':3888,'inconsistent':7123}
    simple = next(w for w in models if w['kernel_rref']==[[0,0,1,0,0,1]])
    return {
        'scope':'All linear quotients of the specified six-dimensional, 13-family partial design, up to a change of basis in the codomain.',
        'seven_trit_source_line_families':TRIPLES,'counts_by_image_dimension':summary,
        'rank_five_direct_seed_obstructions':sum(bool(w['direct_seeds']) for w in models),
        'rank_five_consistent_kernels':[dict(row=w['kernel_rref'][0],outcome=w['status'],
            hull_sizes=w['individual_hull_sizes'],glued_hull_size=w['joint_hull_size']) for w in models],
        'example_preserving_full_bridge_and_nine':simple,
        'three_family_rank_four_obstruction':reduced_rank_four()}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--check',type=Path)
    a=ap.parse_args()
    result=compact_result(run())
    for d,row in result['counts_by_image_dimension'].items():
        print(d,row['kernel_count'],row['counts'])
    # Use JSON round-trip to normalize integer keys in the dimension map.
    encoded=json.dumps(result,indent=2)+'\n'
    if a.output: a.output.write_text(encoded)
    if a.check: assert a.check.read_bytes()==encoded.encode()
    print('Rank-four three-family certificate: 25 prescribed incidences force 28 distinct points.')
