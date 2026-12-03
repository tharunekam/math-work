"""Compact conditional cuts from a two-V frame and the outer9-hole lemma.

No solver is called. A3x4 or4x3 frame made of two disjoint V-tiles traps
two cells, both necessarily holes. If the pocket is in a17quadrant and
outside its outer9corner, that quadrant has at least four holes.
"""
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode=True
import signed_model as m

ROOT=Path(__file__).resolve().parent


def frame_records():
    lookup={t:i for i,t in enumerate(m.baseline.PYRAMIDS,1)}
    records=[]
    for height,width in ((3,4),(4,3)):
        for r in range(36-height):
            for c in range(36-width):
                if height==3:
                    pairs=[((r,c,0,0),(r,c+1,2,2)),((r,c,2,0),(r,c+1,0,2))]
                else:
                    pairs=[((r,c,0,0),(r+1,c,2,2)),((r,c,0,2),(r+1,c,2,0))]
                box={(rr,cc) for rr in range(r,r+height) for cc in range(c,c+width)}
                border={p for p in box if p[0] in (r,r+height-1) or p[1] in (c,c+width-1)}
                pocket=box-border
                assert len(pocket)==2
                q=next((q for q,region in enumerate(m.QUADS) if pocket<=region),None)
                if q is None:continue
                corner9={m.local(q,64*a+b) for a in range(9) for b in range(9)}
                if not pocket.isdisjoint(corner9):continue
                for a,b in pairs:
                    A,B=m.baseline.cells(a),m.baseline.cells(b)
                    assert A.isdisjoint(B) and A|B==border
                    for rr,cc in pocket:
                        assert {(rr-1,cc),(rr+1,cc),(rr,cc-1),(rr,cc+1)}<=(border|pocket)
                    records.append(dict(quadrant=q,tiles=[a,b],global_tile_ids=[lookup[a],lookup[b]],pocket=sorted(pocket)))
    assert len({(r['quadrant'],tuple(r['global_tile_ids'])) for r in records})==len(records)
    return records


def append_frame_cuts(clauses,quadrant_count_bits,ordered_tiles):
    """Append [quadrant_ge4, -tileA, -tileB] in the caller's exact variable map.

    Requires the independently justified outer9-corner>=2hole theorem and
    exact quadrant thresholds. This helper does not supply their Lean proofs.
    """
    lookup={tuple(t):i for i,t in enumerate(ordered_tiles,1)}
    before=len(clauses)
    for row in frame_records():
        a,b=map(tuple,row['tiles'])
        if a not in lookup or b not in lookup:continue
        clauses.append([quadrant_count_bits[row['quadrant']][3],-lookup[a],-lookup[b]])
    return len(clauses)-before


if __name__=='__main__':
    rows=frame_records()
    data=dict(count=len(rows),by_quadrant={q:sum(r['quadrant']==q for r in rows) for q in range(4)},
              source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              dependency='outer9-corner>=2holes; pinned corner9-proof independently replayed',
              checks='Every pair is physically disjoint, exactly fills a3x4/4x3 rectangle boundary, and traps two cells outside the outer9corner in the named quadrant.',
              scope='A conditional geometric strengthening, not a full-root solution or Lean certificate.',
              records=rows)
    (ROOT/'frame-cut-table.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='records'},indent=2))
