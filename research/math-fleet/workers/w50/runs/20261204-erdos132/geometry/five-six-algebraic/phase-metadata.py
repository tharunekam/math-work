"""Identify signed unit-phase powers by minimal trace polynomial, conjugate index and imaginary sign."""
from flint import fmpz_poly,ctx
from functools import cache
import runpy
from pathlib import Path
P=Path(__file__).parent;T=runpy.run_path(str(P/'trace-intersections.py'));C=T['C']
@cache
def metadata(h):
    h=tuple(map(int,h));base=fmpz_poly(list(h));x=fmpz_poly([0,1]);cos=[fmpz_poly([2]),x];sin=[fmpz_poly([]),fmpz_poly([1])]
    for _ in range(2,6):cos.append(x*cos[-1]-cos[-2]);sin.append(x*sin[-1]-sin[-2])
    first=C.from_dict({(0,i):c for i,c in enumerate(h) if c});U=C.gen(0)
    support=[]
    for t in cos:
        g=U-C.from_dict({(0,i):c for i,c in enumerate(t.coeffs()) if c});r=T['single'](first.resultant(g,'v'));f=r.factor()[1];assert len(f)==1
        support.append(tuple(map(int,f[0][0].coeffs())))
    for bits in [200,400,800]:
        ctx.prec=bits
        def roots(p):
            from functools import cmp_to_key
            ac=fmpz_poly(list(p)).complex_roots()
            if any(z.imag.contains(0) and not z.imag.is_zero() for z,m in ac):raise ValueError('ambiguous real root')
            real=[z.real for z,m in ac if z.imag.is_zero()]
            def cmp(a,b):
                if a<b:return -1
                if b<a:return 1
                raise ValueError('overlapping conjugates')
            return sorted(real,key=cmp_to_key(cmp))
        try:
            values={p:roots(p) for p in set(support)};hr=roots(h)
        except ValueError:continue
        source=[z for z in hr if z>=-2 and z<=2];out=[];ok=True
        for v in source:
            row=[]
            for k,p in enumerate(support):
                def ev(poly):
                    w=0
                    for c in reversed(poly.coeffs()):w=w*v+int(c)
                    return w
                cv=ev(cos[k]);matched=[i for i,r in enumerate(values[p]) if r.overlaps(cv)]
                if len(matched)!=1:ok=False;break
                sv=ev(sin[k]);sgn=0 if abs(v)==2 or p in [(2,1),(-2,1)] else 1 if sv>0 else -1 if sv<0 else None
                if sgn is None:ok=False;break
                row.append([','.join(map(str,p)),matched[0],sgn])
            out.append(row)
        if ok:return out
    raise ArithmeticError('signed root identification precision')
