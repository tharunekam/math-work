"""All normalized eight-mark rulers in a small window, with edges for rigid two-piece slides."""
from collections import defaultdict, deque
from itertools import combinations
from pathlib import Path
import json
from rigid_slide import affine,sidon


def rulers(k,cap):
    def extend(marks,diffs):
        if len(marks)==k:
            yield tuple(marks)
            return
        for x in range(marks[-1]+1,cap-(k-len(marks)-1)+1):
            new=sum(1<<(x-y) for y in marks)
            if (new&diffs)==0:
                yield from extend(marks+[x],diffs|new)
    yield from extend([0],0)


def keys(r,min_piece):
    positions=set(range(len(r)))
    for size in range(min_piece,len(r)//2+1):
        for idx in combinations(range(len(r)),size):
            if size*2==len(r) and 0 not in idx:
                continue
            left=tuple(r[i] for i in idx);right=tuple(r[i] for i in sorted(positions.difference(idx)))
            x=tuple(a-left[0] for a in left);y=tuple(b-right[0] for b in right)
            yield tuple(sorted((x,y)))


def reach(seeds,universe,cap,min_piece):
    index=defaultdict(list)
    for r in universe:
        if r[-1]<=cap:
            for k in keys(r,min_piece):
                index[k].append(r)
    unseen=set(index)
    parents={r:None for r in seeds};todo=deque(seeds)
    while todo:
        r=todo.popleft()
        if r[-1]==34:
            sequence=[]
            while r is not None:
                sequence.append(r);r=parents[r]
            return sequence[::-1]
        for k in keys(r,min_piece):
            if k not in unseen:
                continue
            unseen.remove(k)
            for s in index[k]:
                if s not in parents:
                    parents[s]=r;todo.append(s)
    return None


def moves(path,min_piece):
    if not path:return None
    edges=[]
    for r,s in zip(path,path[1:]):
        key=min(set(keys(r,min_piece)).intersection(keys(s,min_piece)))
        out=[]
        for v in (r,s):
            for i in range(len(v)):
                a={v[i]+d for d in key[0]}
                b=set(v).difference(a)
                if a.issubset(v) and b and tuple(sorted(x-min(b) for x in b))==key[1]:
                    out.append([sorted(a),sorted(b)])
                    break
            else:raise AssertionError('unrealized')
        edges.append(out)
    return dict(rulers=path,pieces_before_after=edges)


if __name__=='__main__':
    root=Path(__file__).parent
    inp=json.loads((root/'slide-8.json').read_text())
    f=affine(inp['parent'],inp['modulus']);seeds={a for a,_ in f}
    seeds.update(tuple(x[-1]-v for v in reversed(x)) for x,_ in f)
    universe=list(rulers(8,41)); sizes={c:sum(x[-1]==c for x in universe) for c in range(34,42)}
    assert min(r[-1] for r in universe)==34
    known=(0,1,4,9,15,22,32,34)
    assert sidon(known) and known in universe
    records=[]
    for m in [1,2,3,4]:
        for cap in range(34,42):
            path=reach(sorted(seeds),universe,cap,m)
            if path:
                records.append(dict(min_piece=m,min_cap=cap,certificate=moves(path,m))); break
        else:records.append(dict(min_piece=m,min_cap=None))
    out=dict(q=8,enumeration_cap=41,global_optimum=34,known_example=known,normalized_counts_by_span=sizes,records=records)
    (root/'order8-graph.json').write_text(json.dumps(out,indent=2)+'\n')
    print(sizes,[(r['min_piece'],r['min_cap'],len(r.get('certificate',{}).get('rulers',[]))) for r in records])
