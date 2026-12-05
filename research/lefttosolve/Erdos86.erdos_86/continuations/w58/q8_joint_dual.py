"""Integer linear-combination bounds for direction-restricted Q8 completions.

Generate certificates with SciPy, or replay an existing certificate archive
with the Python standard library only. The 1,792 Q8 faces keep a fixed order.
"""
import argparse
from collections import Counter
from functools import reduce
import gzip
from itertools import combinations
import json
from math import gcd
import os
from pathlib import Path


def edge(x, i):
    return 128*i+(x & ((1 << i)-1))+((x >> (i+1)) << i)


FACES = [tuple(edge(y,k) for y,k in ((x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j)))
         for i,j in combinations(range(8),2) for x in range(256) if not x & (1<<i | 1<<j)]
FACE_MASKS = [sum(1 << e for e in face) for face in FACES]


class Geometry:
    def __init__(self, axes):
        self.axes = axes
        self.code = sum(1 << i for i in axes)
        self.moving = ((1 << 128)-1)*sum(1 << (i*128) for i in axes)
        ids = {128*i+j:128*k+j for k,i in enumerate(axes) for j in range(128)}
        self.face_rows = []
        for f,edges in enumerate(FACES):
            xs = [ids[e] for e in edges if e in ids]
            if xs:
                frozen = sum(1 << e for e in edges if e not in ids)
                self.face_rows.append((f,xs,frozen))
        self.count = 128*len(axes)

    def constraints(self, g):
        return [(f,xs) for f,xs,frozen in self.face_rows if frozen & g == frozen]


def dual(rows, count):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_array
    rr = []
    cc = []
    for i,(_,sites) in enumerate(rows):
        rr.extend([i]*len(sites));cc.extend(sites)
    matrix = coo_array((np.ones(len(rr)),(np.array(rr,dtype=np.int32),
                       np.array(cc,dtype=np.int32))),shape=(len(rows),count)).tocsr()
    rhs = [len(sites)-1 for _,sites in rows]
    res = linprog(-np.ones(count),A_ub=matrix,b_ub=rhs,bounds=(0,1),method='highs')
    if not res.success:
        raise RuntimeError(res.message)
    scale = 1 << 20
    weights = [max(0,round(-scale*float(x))) for x in res.ineqlin.marginals]
    common = reduce(gcd,weights,scale)
    record = [v for (f,_),w in zip(rows,weights) if w for v in (f,w//common)]
    return scale//common,record


def exact_bound(rows,count,scale,cert):
    assert type(scale) is int and scale > 0 and len(cert)%2 == 0
    lookup = dict(rows)
    capacity = [0]*count
    last = -1
    numerator = 0
    for f,w in zip(cert[::2],cert[1::2]):
        assert type(f) is int and type(w) is int and f>last and f in lookup and w>0
        last = f;xs = lookup[f]
        numerator += (len(xs)-1)*w
        for e in xs:
            capacity[e] += w
    # The residual coefficient is supplied by x_e <= 1, separately on each
    # undercovered column. Excess positive column weight only helps.
    numerator += sum(max(0,scale-cover) for cover in capacity)
    return numerator//scale


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('free',type=int,choices=range(2,9))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',type=Path)
    mode.add_argument('--replay',type=Path)
    p.add_argument('--begin',type=int,default=0)
    p.add_argument('--end',type=int)
    p.add_argument('--reserved',action='store_true',
                   help='write complete gzip members into an already allocated file, checkpointing each subset')
    p.add_argument('--reuse',type=Path,action='append',default=[],
                   help='reuse independently checked records instead of recomputing their duals')
    a = p.parse_args()
    graphs = [int(w,16) for w in a.input.read_text().split()]
    end = len(graphs) if a.end is None else a.end
    assert 0 <= a.begin < end <= len(graphs) and len(graphs)==len(set(graphs))
    assert len(FACES)==1792
    assert all(g.bit_count()==682 and all(g & f != f for f in FACE_MASKS) for g in graphs)
    prior = {}
    for path in a.reuse:
        for line in gzip.decompress(path.read_bytes()).decode().splitlines():
            k,code,scale,cert = json.loads(line)
            prior[k,code] = scale,cert
    if a.replay:
        supplied = iter(gzip.decompress(a.replay.read_bytes()).decode().splitlines())
    elif a.reserved:
        destination = a.write.open('r+b')
        capacity = os.fstat(destination.fileno()).st_size
    else:
        from io import BytesIO
        sink = BytesIO()
        stream = gzip.GzipFile(filename='',mode='wb',fileobj=sink,mtime=0)
    gaps = Counter();total = 0
    for axes in combinations(range(8),a.free):
        geom = Geometry(axes)
        group_lines = []
        cached = {}
        for k in range(a.begin,end):
            g = graphs[k];rows = geom.constraints(g)
            if a.replay:
                idx,code,scale,cert = json.loads(next(supplied))
                assert idx == k and code == geom.code
            else:
                key = g & ~geom.moving
                if (k,geom.code) in prior:
                    scale,cert = prior[k,geom.code]
                elif key in cached:
                    scale,cert = cached[key]
                else:
                    scale,cert = dual(rows,geom.count)
                cached[key] = scale,cert
                line = json.dumps([k,geom.code,scale,cert],separators=(',',':'))
                if a.reserved:
                    group_lines.append(line+'\n')
                else:
                    stream.write(line.encode()+b'\n')
            bound = exact_bound(rows,geom.count,scale,cert)
            gap = bound - (g & geom.moving).bit_count()
            assert gap>=0
            gaps[gap] += 1;total += 1
        if a.reserved and not a.replay:
            chunk = gzip.compress(''.join(group_lines).encode(),mtime=0)
            new_end = destination.tell()+len(chunk)
            if new_end>capacity:
                os.posix_fallocate(destination.fileno(),capacity,new_end-capacity)
                capacity = new_end
            destination.write(chunk);destination.flush();os.fsync(destination.fileno())
    if a.replay:
        assert next(supplied,None) is None
    elif a.reserved:
        destination.truncate(destination.tell());destination.close()
    else:
        stream.close();a.write.write_bytes(sink.getvalue())
    print(f'Q8 seeds [{a.begin},{end}), {a.free} free directions, {total} complete integer bounds.')
    print('Certified upper bound minus 682:',sorted(gaps.items()))


if __name__ == '__main__':
    main()
