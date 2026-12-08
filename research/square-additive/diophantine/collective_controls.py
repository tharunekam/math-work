"""Test the incidence matrix, exact squareclass gauges and clique traversal against independent oracles."""
import argparse,itertools,json,math,random
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from collective_gap_frontier import native,conic_moves
from gap_gauge_join import Gauges,common_triples,exact_members
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--binary',required=True,type=Path);p.add_argument('--out',required=True,type=Path);o=p.parse_args()
    rng=random.Random(3099983);G=Gauges()
    for sqrtfree in (2,3,5,7,15,30,91,105,561,1009,1022117):
        source=[]
        for i in range(9):
            f=F(rng.randint(1,2**25),rng.randint(1,2**25));d=sqrtfree*f*f;k,sc=G.locate(d);source.append(k)
            assert G.gaps[k]==sc*d and rational_square(sc)
        assert len(set(source))==1
    assert len(G.gaps)==11
    rows=[F(rng.randint(-100,100),rng.randint(1,100)) for _ in range(71)]+[F(0),F(9,70),F(-144,289)]
    cols=[F(rng.randint(-100,100),rng.randint(1,100)) for _ in range(81)]
    for i in range(28):cols.append(F(i+3,35)**2-rows[i])
    truth=[sum(1<<j for j,x in enumerate(cols) if rational_square(x+t)) for t in rows]
    assert native(rows,cols,o.binary)==truth==exact_members(rows,cols)
    clique_inputs=0;positive=0
    for k in range(60):
        edges=[rng.getrandbits(18) for _ in range(10)]
        for i in range(3):edges[i]|=31
        expected={(a,b,c,edges[a]&edges[b]&edges[c]) for a,b,c in itertools.combinations(range(10),3) if (edges[a]&edges[b]&edges[c]).bit_count()>=5}
        stats,result=common_triples(edges);assert set(result)==expected and expected
        clique_inputs+=1;positive+=len(expected)
    d=F(24);cs={F(1),F(25),F(121)};cs={x for x in cs if rational_square(x+d)}
    generated=conic_moves(cs,d,[F(2),F(1,2),F(3),F(1,3)])
    assert all(rational_square(x) and rational_square(x+d) for x in generated)
    result=dict(input_gaps=99,distinct_squareclasses=len(G.gaps),rational_incidence_controls=len(rows)*len(cols),forced_square_cells=28,synthetic_graphs=clique_inputs,enumerated_positive_triples=positive,conic_columns=len(generated))
    o.out.write_text(json.dumps(result,indent=2)+'\n');print(result)
if __name__=='__main__':main()
