"""Bind irreducible projected traces and isolate their real roots at a 100-bit dyadic grid."""
import argparse, json
from pathlib import Path
from flint import ctx,fmpz_poly

def isolate(coeffs):
    p=fmpz_poly(list(map(int,coeffs)))
    assert p(2) and p(-2)
    if p.degree()==1:
        from fractions import Fraction
        r=Fraction(-int(p[0]),int(p[1]))
        if not -2<r<2:return []
        x=r*2**100
        return [[str(x.numerator//x.denominator),str(-(-x.numerator//x.denominator))]]
    for prec in (185,350,700,1400):
        ctx.prec=prec
        roots=p.complex_roots()
        assert sum(m for _,m in roots)==p.degree()
        boxes=[]
        for z,m in roots:
            assert m==1
            if not z.imag.contains(0):continue
            if not z.imag.is_zero():break
            r=z.real
            if r>2 or r<-2:continue
            if not (r<2 and r>-2):break
            lo=int((r*2**100).lower().floor().unique_fmpz())
            hi=int((r*2**100).upper().ceil().unique_fmpz())
            if hi-lo>1:break
            boxes.append((lo,hi))
        else:
            boxes.sort()
            if all(a[1]<b[0] for a,b in zip(boxes,boxes[1:])):
                return [[str(a),str(b)] for a,b in boxes]
    raise ArithmeticError('insufficient real root separation')

def bind(rows):
    pool={}
    for row in rows:
        for p in row['polys']:pool.setdefault(tuple(p),[]).append(row['id'])
    supports=[]
    for p,ids in pool.items():
        boxes=isolate(p)
        if boxes:supports.append({'poly':list(p),'recordIds':ids,'realRoots':boxes})
    return {'rawRecords':len(rows),'rawProjectionPolynomials':sum(len(r['polys']) for r in rows),'coprimeParts':len(pool),'wildRecords':[r['id'] for r in rows if r.get('wild')],'supports':supports}

if __name__=='__main__':
    import sys
    root=Path(sys.argv[1]); files=sorted(root.glob(sys.argv[2])); rows=[r for f in files for r in json.loads(f.read_text())]
    d=bind(rows);Path(sys.argv[3]).write_text(json.dumps(d,separators=(',',':'))+'\n');print(len(d['supports']),sum(len(v['realRoots']) for v in d['supports']),sum(len(v['realRoots'])*len(v['recordIds']) for v in d['supports']))
