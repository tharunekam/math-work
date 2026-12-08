"""Test the signed elliptic spans of known rational rows on arbitrary five-column grids."""
import argparse,hashlib,json,sys
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
from cycle_ratios import qroot

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seeds",type=Path,required=True);p.add_argument("--bound",type=int,required=True)
    p.add_argument("--engine-dir",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--tables",type=int,nargs="*")
    a=p.parse_args();assert a.bound>0
    src=a.engine_dir/"search_lattice.py"
    sys.path.insert(0,str(a.engine_dir.resolve()));from search_lattice import curve_search
    a.out.mkdir(exist_ok=True,parents=True)
    d=json.loads(a.seeds.read_bytes());indices=a.tables or list(range(1,len(d)+1))
    for i in indices:
        fn=a.out/f"table-{i:03d}.json"
        if fn.exists():continue
        anchor,c,_=d[i-1];cols=[v*v for v in c];known=[F(v)**2-cols[0] for v in anchor]
        rr=[[qroot(v+b) for b in cols] for v in known]
        assert all(r is not None for row in rr for r in row)
        scale=lcm(*(r.denominator for row in rr for r in row))
        scaled=[int(scale*scale*r) for r in known];columns=[scale*scale*x for x in cols]
        checks=[];five=set()
        for triple in combinations(range(5),3):
            r=curve_search(scaled,columns,triple,a.bound)
            finite=r['exact_square_abscissas'];new=[F(v)/scale**2 for v in finite if F(v) not in set(scaled)]
            for v in new:assert all(qroot(v+b) is not None for b in cols)
            five.update(new)
            checks.append({"triple":triple,"nonzero_vectors_mod_sign":((2*a.bound+1)**4-1)//2,
                           "all_square_rows":[str(F(x)/scale**2) for x in finite],
                           "exact_infinities":r["exact_infinities"],"exact_non_square_rejections":r['exact_non_square_rejections']})
            if new:break
        receipt={"table":i,"seed_sha256":hashlib.sha256(a.seeds.read_bytes()).hexdigest(),
                 "engine_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"bound":a.bound,
                 "integer_root_scaling":scale,"checks":checks,"new_five_column_rows":sorted(map(str,five))}
        tmp=fn.with_suffix('.tmp');tmp.write_text(json.dumps(receipt,separators=(',',':'))+'\n');tmp.replace(fn)
        if five:print(receipt,flush=True);return
        if i%10==0:print("Completed seed",i,flush=True)
if __name__=="__main__":main()
