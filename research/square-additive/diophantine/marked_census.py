"""Read and verify every raw cell of the ordered 3,596-chart rational census."""
import argparse,gzip,json,math
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

def read_census(path):
    data=gzip.decompress(path.read_bytes());grids=[];cells=0
    for line in data.splitlines():
        idx,cols,offsets,origin=json.loads(line);rs=list(map(F,offsets))
        assert idx==len(grids) and list(sorted(set(cols)))==cols and len(cols)==5 and len(set(rs))==4
        for c in cols:
            for t in rs:
                v=t+c*c;assert v>=0 and math.isqrt(v.numerator)**2==v.numerator and math.isqrt(v.denominator)**2==v.denominator;cells+=1
        grids.append(dict(id=idx,roots=cols,known=set(rs),origins=[origin]))
    return grids,dict(charts=len(grids),exact_cells=cells,uncompressed_sha256=sha256(data).hexdigest(),compressed_sha256=sha256(path.read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('file',type=Path)
    o=p.parse_args();_,s=read_census(o.file);print(json.dumps(s))
if __name__=='__main__':main()
