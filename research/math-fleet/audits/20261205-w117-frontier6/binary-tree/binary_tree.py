"""Replay and archive a binary refutation of an original historical frontier-6 child."""
import argparse
import gzip
import hashlib
import json
import struct
import sys
from pathlib import Path


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pack(data, rows, cube, replay):
    assert data["cube"] == cube and data["frontier"] == 6
    assert data["original_clauses"] == len(rows)
    replay(rows,cube,data["steps"])
    base = len(rows) + len(cube)
    stack, operations = [], []
    for i,(claim,hints) in enumerate(data["steps"],1):
        if max(hints) <= base:
            operations.append(0)
        else:
            assert len(hints) == 2 and len(stack) >= 2
            (right, rc), (left, lc) = stack.pop(), stack.pop()
            assert hints == [left,right] and lc[:-1] == rc[:-1] == claim
            assert lc[-1] < 0 and rc[-1] == -lc[-1] <= 278
            operations.append(-lc[-1])
        stack.append((base+i,claim))
    assert stack == [(base+len(operations),[])]
    return struct.pack("<"+"H"*len(operations),*operations)


def check(ops, rows, cube, oracle, replay):
    nodes, roots = [], []
    for i,num in enumerate(ops):
        if num:
            assert 1 <= num <= 278 and len(roots) >= 2
            r,l = roots.pop(),roots.pop()
            nodes.append((num,l,r))
        else:
            nodes.append(None)
        roots.append(i)
    assert len(roots) == 1
    db = rows + [(v,) for v in cube]
    checked = list(db)
    hint_count = 0
    def check_one(claim, hints):
        nonlocal hint_count
        truth = {-x for x in claim}
        for pos,row in enumerate(hints):
            assert 0 < row <= len(checked)
            c = checked[row-1]
            assert not any(x in truth for x in c)
            free = [x for x in c if -x not in truth]
            if not free:
                assert pos + 1 == len(hints)
                break
            assert len(free) == 1
            truth.add(free[0])
        else:
            raise ValueError("unit chain did not close")
        checked.append(tuple(claim))
        hint_count += len(hints)
        return len(checked)
    def rec(ix, branch):
        node = nodes[ix]
        if node is None:
            conflict, reasons, _ = oracle.propagate(cube,branch)
            assert conflict is not None and conflict > 0, (ix,branch)
            emitted,hints = set(),[]
            def emit(row,positive=None):
                if not row or row in emitted:
                    return
                for v in db[row-1]:
                    if v != positive:
                        emit(reasons[-v],-v)
                emitted.add(row)
                hints.append(row)
            emit(conflict)
        else:
            v,left,right = node
            assert v not in branch and -v not in branch
            hints = [rec(left,branch+[v]),rec(right,branch+[-v])]
        return check_one([-v for v in branch],hints)
    rec(roots[0],[])
    assert len(checked) == len(db) + len(ops) and checked[-1] == ()
    return len(ops),hint_count


def main():
    p = argparse.ArgumentParser()
    p.add_argument("inputs",type=Path)
    p.add_argument("projections",type=Path)
    p.add_argument("path")
    p.add_argument("tree",type=Path)
    p.add_argument("--pack",type=Path)
    p.add_argument("--verify",action="store_true")
    a = p.parse_args()
    sys.path.insert(0,str(a.inputs))
    from residual_rup import read_inputs,OriginalFormula,replay
    rows,_,_ = read_inputs(a.inputs/"inputs")
    original = (a.inputs/"frontier/signed-separation.json").read_bytes()
    assert sha(original) == "71c1d494f7539da69a048e858f690864600738fdcdd4c227983259176f9f5ac0"
    projections = json.loads(a.projections.read_bytes())
    assert projections["base_sha256"] == sha(original)
    parent = json.loads(original)["frontier"][6]
    assert parent["index"] == 6
    split = next(r["split"] for r in projections["projections"] if r["path"] == a.path)
    cube = split + parent["cube"]
    detail = {"frontier":6,"path":a.path,"cube":cube}
    if a.pack:
        b = a.pack.read_bytes()
        data = json.loads(gzip.decompress(b) if a.pack.suffix==".gz" else b)
        assert data["path"] == a.path
        raw = pack(data,rows,cube,replay)
        a.tree.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
        detail.update(source_sha256=sha(b),source_steps=len(data["steps"]),
                     source_hints=sum(len(h) for _,h in data["steps"]))
        del data, b
    compressed = a.tree.read_bytes()
    raw = gzip.decompress(compressed)
    assert len(raw) % 2 == 0
    ops = [v[0] for v in struct.iter_unpack("<H",raw)]
    detail.update(tree_bytes=len(compressed),tree_sha256=sha(compressed),raw_tree_sha256=sha(raw),
                  terminal_conflicts=ops.count(0),binary_resolutions=len(ops)-ops.count(0))
    if a.verify:
        count,hints = check(ops,rows,cube,OriginalFormula(rows),replay)
        detail.update(independent_steps=count,independent_hints=hints)
    print(json.dumps(detail))


if __name__ == "__main__":
    main()
