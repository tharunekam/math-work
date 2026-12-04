"""Give each checked preorder cut tree breadth-first child offsets for Lean."""
import base64
from collections import deque
import itertools
import json
from pathlib import Path
import sys
from measure import digest, deltas, varint
from verify_physical import Reader


def build(src):
    reader=Reader(src)
    tags=reader.take(reader.integer())
    cuts=Reader(reader.take(reader.integer()))
    learned=reader.take(len(src)-reader.pos)
    n=cuts.integer()
    out=bytearray(varint(n));depths=[]
    masks=[0]
    bycell=[[] for _ in range(1089)]
    for r,c,a,b in itertools.product(range(31),range(31),range(2),range(2)):
        cells={(r+i)*33+c+j for i,j in itertools.product(range(3),repeat=2) if i==2*a or j==2*b}
        bit=sum(1<<p for p in cells)
        for p in cells:bycell[p].append(bit)
    for _ in range(n):
        cells=cuts.deltas(cuts.integer())
        seq=Reader(cuts.take(cuts.integer()))
        depth=0
        def parse(occ,d):
            nonlocal depth
            depth=max(depth,d)
            idx=seq.take(1)[0];p=cells[idx]
            assert idx<64 and not (occ>>p)&1
            return (idx,[parse(occ|sh,d+1) for sh in bycell[p] if not occ&sh])
        root=parse(0,1);seq.exhausted()
        queue=deque([root]);rows=[]
        while queue:
            idx,kids=queue.popleft()
            rows.append(idx+64*len(kids));queue.extend(kids)
        out+=varint(len(cells))+deltas(cells)+varint(len(rows))+varint(depth)
        for row in rows:out+=varint(row)
        depths.append(depth)
    cuts.exhausted()
    return bytes(out),varint(len(tags))+tags+varint(len(out))+bytes(out)+learned,depths


def main():
    path,out=map(Path,sys.argv[1:])
    original=path.read_bytes()
    assert digest(original)=="56553b595e0cf301c6eea57c894fb355692badce3a9de809de2064e0c6160eea"
    cuts,wire,depths=build(original)
    (out/"p00-cuts-bfs.wire").write_bytes(cuts)
    (out/"p00-bfs.wire").write_bytes(wire)
    receipt=dict(source_sha256=digest(original),cut_section_bytes=len(cuts),cut_section_sha256=digest(cuts),
                 whole_wire_bytes=len(wire),whole_wire_sha256=digest(wire),
                 whole_wire_base64_bytes=len(base64.b64encode(wire)),depth_bounds=depths)
    (out/"bfs.json").write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt)
if __name__=='__main__':main()
