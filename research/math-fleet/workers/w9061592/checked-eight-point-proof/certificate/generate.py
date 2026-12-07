"""Generate the exact three clause families for the registered eight-point sign problem."""
from itertools import combinations, product
from pathlib import Path

ROOT=Path(__file__).resolve().parent

def clauses():
    pts=range(8)
    tri=list(combinations(pts,3));quad=list(combinations(pts,4));five=list(combinations(pts,5))
    tv={q:i+1 for i,q in enumerate(tri)}
    qv={q:len(tri)+i+1 for i,q in enumerate(quad)}
    rows=[]
    for q in quad:
        f=[tv[t] for t in combinations(q,3)]
        for a,b,c,d in product((0,1),repeat=4):
            valid=(a==b==c or (a==b and c==d) or b==c==d)
            convex=(a==b and c==d)
            neg=[-i if v else i for i,v in zip(f,(a,b,c,d))]
            if not valid: rows.append(neg)
            elif convex: rows.append(neg+[qv[q]])
    rows.extend([[-qv[q] for q in combinations(F,4)] for F in five])
    rows.extend([[tv[t] for t in combinations(q,3)] for q in quad])
    assert len(rows)==966
    return rows

def dimacs(cs):
    return 'p cnf 126 '+str(len(cs))+'\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cs)

if __name__=='__main__':
    (ROOT/'eight.cnf').write_text(dimacs(clauses()))
