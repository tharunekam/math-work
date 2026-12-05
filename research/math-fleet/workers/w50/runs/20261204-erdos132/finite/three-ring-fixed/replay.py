"""Independent power recurrence and Gray-code subset enumeration."""
import json, pathlib, subprocess
from sympy import Poly, Symbol, cyclotomic_poly
ROOT=pathlib.Path(__file__).resolve().parent

def independent_palette(m,radii,phase):
    x=Symbol('x'); p=Poly(cyclotomic_poly(2*m,x),x)
    d=p.degree(); coefficients=[int(p.nth(i)) for i in range(d)]
    powers=[(1,)+(0,)*(d-1)]
    for _ in range(2*m):
        prev=powers[-1]; high=prev[-1]; shift=(0,)+prev[:-1]
        powers.append(tuple(a-high*b for a,b in zip(shift,coefficients)))
    assert powers[2*m]==powers[0]
    sites=[(r,2*i+h) for r,h in zip(radii,phase) for i in range(m)]+[(0,0)]
    values={}; labels=[]
    for i,(r,a) in enumerate(sites):
        for s,b in sites[:i]:
            v=tuple((r*r+s*s if j==0 else 0)-r*s*(powers[(a-b)%(2*m)][j]+powers[(b-a)%(2*m)][j]) for j in range(d))
            assert any(v); labels.append(values.setdefault(v,len(values)))
    return len(sites),len(values),labels

def main():
    manifest=json.loads((ROOT/'manifest.json').read_text())
    lines=[]
    for c in manifest:
        n,k,labels=independent_palette(c['order'],c['radii'],c['phase']); assert n==c['sites'] and k==c['colors']
        lines.append(' '.join(map(str,[c['id'],n,k,*labels])))
    assert '\n'.join(lines)+'\n'==(ROOT/'palettes.txt').read_text()
    subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'replay.cpp'),'-o',str(ROOT/'replay')],check=True)
    with (ROOT/'palettes.txt').open() as src,(ROOT/'replay.tsv').open('w') as dst:
        subprocess.run([str(ROOT/'replay')],stdin=src,stdout=dst,check=True)
    assert (ROOT/'replay.tsv').read_bytes()==(ROOT/'results.tsv').read_bytes()
    print('Exact palette recurrence and Gray-code replay matched all rows.')
if __name__=='__main__': main()
