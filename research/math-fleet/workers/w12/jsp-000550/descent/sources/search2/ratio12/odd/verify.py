"""Recompute the complete specializations at 11,13, including coupling between primary parts."""
import argparse
import itertools
import json
import math
import os
import subprocess
from pathlib import Path
from cells import D,ev,getcells

HERE=Path(__file__).resolve().parent


def normalized_quartic(p,r):
    co=[c%p for c in D]
    for _ in range(2):
        q=[0]*(len(co)-1)
        for i in reversed(range(len(q))):
            q[i]=(co[i+1]+r*(q[i+1] if i+1<len(q) else 0))%p
        assert (co[0]+r*q[0])%p==0
        co=q
    return co


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--gp",default="gp")
    gp=ap.parse_args().gp
    results={}
    saved=json.loads((HERE/"coupled.json").read_text())
    for p,root,card in [(11,1,432),(13,-1,504)]:
        d=normalized_quartic(p,root)
        squares=[x*x%p for x in range(p)]
        assert ev(d,root)%p not in squares
        ne=squares.count(d[-1]%p)+sum(squares.count(ev(d,x)%p) for x in range(p))
        assert ne==18 and ne*2*(p+1)==card
        cells=getcells(p)
        assert json.loads((HERE/f"cells{p}.gp").read_text()[8:-2])==[list(c) for c in cells]
        distinct={}
        for ell in ([2,3] if p==11 else [2,3,7]):
            start=f'pr={p};el={ell};\nread("arithmetic.gp");\nread("cells{p}.gp");\n'
            script="specialize.gp" if ell==2 else "mixed.gp"
            log=f"p{p}.txt" if ell==2 else f"p{p}k{ell}.txt"
            run=subprocess.run([gp,"-fq","-s","500M"],input=start+f'read("{script}");\n',
                               text=True,cwd=HERE,capture_output=True,check=True)
            assert not run.stderr and run.stdout==(HERE/log).read_text()
            data=[(s.split(" ",1)[0],json.loads(s.split(" ",1)[1])) for s in run.stdout.splitlines()]
            coords=[(tuple(c),v) for k,value in data if k=="CELL" for c,v in [value]]
            assert [c for c,_ in coords]==cells and min(v for _,v in coords)>=0
            distinct[ell]=len({v for _,v in coords})
            if ell in (3,7):
                g=next(v for k,v in data if k=="GROUP")
                assert g[2]==g[3] and math.prod(r[0] for r in g[4])==g[2]
        results[p]={"component_group_order":2,"nonsplit_torus_order":p+1,"elliptic_order":ne,
                    "full_order":card,"cells":len(cells),"separate_primary_image_sizes":distinct}
    # Exporter groups the same cell across all cofactor projections and converts the group coordinates.
    previous=(HERE/"coupled.json").read_bytes()
    # Construct output under a temporary directory so this verifier leaves canonical inputs untouched.
    import tempfile
    with tempfile.TemporaryDirectory() as where:
        work=Path(where)
        for src in HERE.glob("p*.txt"):
            (work/src.name).write_bytes(src.read_bytes())
        r=subprocess.run([os.sys.executable,str(HERE/"export.py")],text=True,cwd=work,capture_output=True,check=True)
        assert not r.stderr and (work/"coupled.json").read_bytes()==previous
    for p,s in results.items():
        record=saved[str(p)]
        assert math.prod(record["factor_orders"])==s["full_order"]
        assert len(record["allowed"])==s["cells"]
    print(json.dumps(results,indent=2))


if __name__=="__main__":
    main()
