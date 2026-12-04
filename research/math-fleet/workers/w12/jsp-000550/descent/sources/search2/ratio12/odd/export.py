import json
from pathlib import Path

def read(src):
    return [s.split(" ",1) for s in Path(src).read_text().splitlines()]
def conv11(i):return ((i%9+i//9)%9,i//9)
def conv13(i):return (6*(i%3)+i//3)%9
out={}
for p in (11,13):
    prows=[(tag,json.loads(v)) for tag,v in read(f"p{p}.txt")]
    ranks=next(v for k,v in prows if k=="ROWS")
    dat={tuple(row):[j] for k,(row,j) in ((tag,v) for tag,v in prows if tag=="CELL")}
    reducers=[(3,conv11)] if p==11 else [(3,conv13),(7,lambda v:v)]
    if p==11:
        orders=[16,9,3]
    else:orders=[8,9,7]
    cols=[[z] for z in ranks]
    for ell,fun in reducers:
        d=[(k,json.loads(v)) for k,v in read(f"p{p}k{ell}.txt")]
        g=next(v for k,v in d if k=="GROUP")
        assert g[2]==g[3]
        for z,vec in zip(g[5],cols,strict=True):
            im=fun(z);vec.extend(im if isinstance(im,tuple) else [im])
        for k,elem in d:
            if k!="CELL":continue
            cell,z=elem
            assert z>=0
            im=fun(z);dat[tuple(cell)].extend(im if isinstance(im,tuple) else [im])
    out[p]={"factor_orders":orders,"generator_columns":cols,
            "cells_and_complete_coordinates":[[list(c),v] for c,v in dat.items()],
            "allowed":sorted({tuple(v) for v in dat.values()})}
Path("coupled.json").write_text(json.dumps(out,indent=2)+"\n")
for p,obj in out.items():print(p,obj["generator_columns"],len(obj["allowed"]))
