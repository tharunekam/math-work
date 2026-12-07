"""Rebuild inputs for the 60 N=51 placement-repair cases from our worker records."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parent/"n51-cpsat"

def read(root,name):
    return json.loads((root/name).read_bytes())

def inputs():
    original=read(PRIOR,"recursive-176-five.json")
    additional=read(PRIOR,"nested-176-four-additional.json")
    level88=read(PRIOR,"nested-176-level88.json")
    templates=[r["placements176"] for r in original["results"]]
    templates.append(read(PRIOR,"windmill-176-sixth.json")["placements"])
    templates.extend(r["placements"] for r in additional["witnesses"])
    templates.extend(r["placements"] for r in level88["witnesses"])
    squares=[r["square_mask"] for r in read(HERE,"fixed-region-complete.json")["witnesses"]]
    squares.append(read(HERE,"fifth-126-witness.json")["square_mask"])
    assert len(templates)==12 and len(set(squares))==5
    for idx,tiles in enumerate(templates):
        occupied=set()
        for k,x,y,w,h in tiles:
            assert sorted((w,h))==[k,k+1] and 0<=x<=176-w and 0<=y<=176-h
            for i in range(x,x+w):
                for j in range(y,y+h):
                    assert (i,j) not in occupied
                    occupied.add((i,j))
        assert len(occupied)==176*176 and len({p[0] for p in tiles})==len(tiles)
        for square in squares:
            yield " ".join(map(str,[idx,square[2:],len(tiles),*(v for t in tiles for v in t)]))

if __name__=="__main__":
    print("\n".join(inputs()))
