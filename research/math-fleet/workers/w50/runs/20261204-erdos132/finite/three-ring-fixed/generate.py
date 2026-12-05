"""Exact squared-distance palettes for fixed triples of concentric regular rings."""
import itertools, json, math, pathlib, subprocess
import sympy as sp
ROOT=pathlib.Path(__file__).resolve().parent
X=sp.Symbol('x')
RADII=((1,2,3),(1,2,4),(1,3,4),(2,3,5))
PHASES=((0,0,0),(0,0,1),(0,1,0),(0,1,1))

def palette(m,radii,phase):
    phi=sp.Poly(sp.cyclotomic_poly(2*m,X),X,domain=sp.ZZ)
    def red(p):
        q=sp.Poly(p,X,domain=sp.ZZ).rem(phi)
        return tuple(int(q.nth(i)) for i in range(phi.degree()))
    cosine=[red(X**i+X**((-i)%(2*m))) for i in range(2*m)]
    sites=[(r,2*i+h) for r,h in zip(radii,phase) for i in range(m)]+[(0,0)]
    values={}; labels=[]
    for i,(r,a) in enumerate(sites):
        for s,b in sites[:i]:
            v=list(-r*s*c for c in cosine[(a-b)%(2*m)])
            v[0]+=r*r+s*s; v=tuple(v)
            assert any(v), (m,radii,phase,i)
            labels.append(values.setdefault(v,len(values)))
    return len(sites),len(values),labels

def main():
    manifest=[]; lines=[]
    for m,r,h in itertools.product(range(3,8),RADII,PHASES):
        n,k,l=palette(m,r,h); i=len(manifest)
        manifest.append(dict(id=i,order=m,radii=r,phase=h,sites=n,colors=k))
        lines.append(' '.join(map(str,[i,n,k,*l])))
    (ROOT/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    (ROOT/'palettes.txt').write_text('\n'.join(lines)+'\n')
    subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'search.cpp'),'-o',str(ROOT/'search')],check=True)
    with (ROOT/'palettes.txt').open() as src,(ROOT/'results.tsv').open('w') as dst:
        subprocess.run([str(ROOT/'search')],stdin=src,stdout=dst,check=True)
    rows=[list(map(int,l.split())) for l in (ROOT/'results.tsv').read_text().splitlines()]
    assert len(rows)==sum(c['sites']-4 for c in manifest)
    assert all(t==math.comb(manifest[i]['sites'],s) for i,s,t,b,r in rows)
    assert len({(i,s) for i,s,*_ in rows})==len(rows)
    assert all(b==0 and r>=2 for i,s,t,b,r in rows)
    result=dict(families=len(manifest),cardinality_cases=len(rows),subset_instances=sum(row[2] for row in rows),counterexamples=sum(row[3] for row in rows),minimum_rare=min(row[4] for row in rows),by_order={str(m):sum(t for i,s,t,b,r in rows if manifest[i]['order']==m) for m in range(3,8)})
    (ROOT/'receipt.json').write_text(json.dumps(result,indent=2)+'\n'); print(result)
if __name__=='__main__': main()
