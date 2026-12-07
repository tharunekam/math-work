"""Search complements of reproducible R121 single-square oblong inventories."""
import argparse
import hashlib
import io
import json
import subprocess
import urllib.request
import zipfile

ARCHIVE = "https://github.com/s-sergenton-boop/left-to-solve-contributions/releases/download/mo-314229-R121-v1.0/R121-diffusion-v1.0.zip"
DIGEST = "06d68206e5baefc8d2628927c1e4ad31d16474292d33326a4f6218a0ef6fc6b8"

def load_catalog():
    with urllib.request.urlopen(ARCHIVE, timeout=45) as response:
        raw = response.read()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("The published R121 archive differs from the pinned digest")
    with zipfile.ZipFile(io.BytesIO(raw)) as data:
        name = next(name for name in data.namelist() if name.endswith("R121_familles_tous_residus.json"))
        return json.loads(data.read(name))

from collections import defaultdict
from itertools import combinations
from math import isqrt
def r121_rows(catalog,maxlabel):
    slopes=[row[2] for row in catalog['base']]
    rows={}
    for i, rec in enumerate(catalog['records']):
        offs=tuple(min(box[2:]) for box in rec['offset'])
        last=min((maxlabel-o)//a for a,o in zip(slopes,offs))
        for t in set(rec['finite_t']) | set(range(rec['tail_from'],last+1)):
            inv=tuple(sorted(a*t+o for a,o in zip(slopes,offs)))
            if min(inv)<1 or max(inv)>maxlabel or len(set(inv))!=21:continue
            side=catalog['period']*t+rec['residue']
            assert sum(k*(k+1) for k in inv)==side*side
            rows.setdefault((side,inv),(i,t))
    return rows
def complementary_anchors(rows,maxlabel):
    by_side=defaultdict(list)
    for (side,inv),family in rows.items():
        by_side[side].append((inv,family))
    candidates=[]
    for n in range(39,maxlabel+1):
        total=n*(n+1)*(n+2)//3
        for s, items in by_side.items():
            if total-s*s<256:continue
            z=isqrt(total-s*s)
            if z*z+s*s!=total or z%2:continue
            for inv, family in items:
                if inv[-1]>n:continue
                rest=tuple(k for k in range(1,n+1) if k not in inv)
                if rest[-1]>=z:continue
                candidates.append((n,s,z,inv,rest,family))
    return candidates

def verify(side, labels, placement):
    if sorted(labels) != sorted(box[0] for box in placement):
        raise ValueError("Incomplete inventory")
    if sum(k*(k+1) for k in labels) != side*side:
        raise ValueError("Area mismatch")
    for k, x, y, w, h in placement:
        if sorted((w,h)) != [k,k+1] or min(x,y) < 0 or x+w > side or y+h > side:
            raise ValueError("Invalid rectangle")
    for (_,x,y,w,h),(_,X,Y,W,H) in combinations(placement,2):
        if not (x+w <= X or X+W <= x or y+h <= Y or Y+H <= y):
            raise ValueError("Rectangles overlap")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver")
    parser.add_argument("--max-label", type=int, default=79)
    parser.add_argument("--budget", type=int, default=2000000)
    args = parser.parse_args()
    catalog = load_catalog()
    rows = r121_rows(catalog, args.max_label)
    for n, side, other, chosen, complement, (index,t) in complementary_anchors(rows,args.max_label):
        if other > 256 or len(complement) > 63:
            continue
        rec = catalog["records"][index]
        anchor = []
        for base, offset in zip(catalog["base"], rec["offset"]):
            x,y,w,h = [t*a+b for a,b in zip(base,offset)]
            anchor.append((min(w,h),x,y,w,h))
        verify(side,chosen,anchor)
        output = subprocess.check_output(
            [args.solver,str(other),str(args.budget),*map(str,complement)], text=True
        ).splitlines()
        status, nodes = output[0].split()
        record = dict(n=n, first_side=side, second_side=other, anchor_inventory=chosen,
                      record_index=index, parameter=t, status=status, nodes=int(nodes))
        if status == "WITNESS":
            placed = [tuple(map(int,line.split())) for line in output[1:]]
            verify(other,complement,placed)
            record["placements"] = [anchor,placed]
        print(json.dumps(record),flush=True)

if __name__ == "__main__":
    main()
