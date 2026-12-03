"""Derive finite geometric separation cuts from a verified interface witness.

This script starts no solver. The cuts are necessary for a full extension,
not consequences of the intentionally relaxed interface CNF alone.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import interface_model as interface
import signed_model as m

ROOT = Path(__file__).resolve().parent


def main():
    model=interface.build()
    metadata=json.loads((ROOT/'interface-model.json').read_text())
    h=hashlib.sha256();h.update(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model['clauses']:h.update((' '.join(map(str,clause))+' 0\n').encode())
    assert h.hexdigest()==metadata['input_sha256']
    witness=json.loads((ROOT/'interface-result.json').read_text())['witness']
    ids={t:i for i,t in enumerate(model['tiles'],1)}
    used={}
    for tile in witness['tiles']:
        tile=tuple(tile)
        for p in m.baseline.cells(tile):
            assert p not in used
            used[p]=ids[tile]
    cross_holes=set(map(tuple,witness['cross_holes']))
    reports=[];cuts=[]
    for row in witness['quadrants']:
        q=row['quadrant'];holes=set(map(tuple,row['holes']))
        selected=next(r for r in model['flags'][q] if r['catalog_index']==row['catalog_index'])
        todo=m.QUADS[q]-set(used)-holes;components=[]
        while todo:
            seed=todo.pop();component={seed};stack=[seed]
            while stack:
                r,c=stack.pop()
                for p in ((r-1,c),(r+1,c),(r,c-1),(r,c+1)):
                    if p in todo:todo.remove(p);component.add(p);stack.append(p)
            components.append(component)
        for component in components:
            score=m.score(component)
            if len(component)%5==0 and score==(0,0,0,0):continue
            boundary=set()
            for r,c in component:
                boundary|={(r-1,c),(r+1,c),(r,c-1),(r,c+1)}
            boundary=(boundary&m.BOARD)-component
            tile_blockers=set();cross_blockers=set();pattern_blockers=set()
            for p in boundary:
                if p in holes:pattern_blockers.add(p)
                elif p in used:tile_blockers.add(used[p])
                elif p in cross_holes:cross_blockers.add(model['cross_holes'][p])
                else:raise AssertionError((q,'unblocked boundary',p))
            assert component.isdisjoint(holes)
            for t in tile_blockers:assert component.isdisjoint(m.baseline.cells(model['tiles'][t-1]))
            clause=[-selected['flag']]+[-x for x in sorted(tile_blockers)]+[-x for x in sorted(cross_blockers)]
            assert len(set(clause))==len(clause)
            cuts.append(dict(quadrant=q,catalog_index=row['catalog_index'],pattern_flag=selected['flag'],
                             cells=sorted(component),area=len(component),area_mod5=len(component)%5,
                             signed_score=score,selected_tile_blockers=sorted(tile_blockers),
                             cross_hole_blocker_variables=sorted(cross_blockers),
                             pattern_boundary_holes=sorted(pattern_blockers),clause=clause,
                             checked_boundary_fully_blocked=True))
        reports.append(dict(quadrant=q,residual_components=sorted(map(len,components)),
                            nondivisible_components=sum(len(c)%5!=0 for c in components),
                            nonzero_score_components=sum(m.score(c)!=(0,0,0,0) for c in components)))
    out=dict(base_cnf_sha256=metadata['input_sha256'],quadrants=reports,cuts=cuts,
             argument=("If the pattern flag and all recorded blocker literals remain true, every cell of S must be covered, "
                       "and every board neighbor outside S is either a fixed hole or covered by a fixed tile disjoint from S. "
                       "A connected V-tile covering a cell of S cannot leave S without meeting a blocker. "
                       "Therefore S must be a disjoint union of whole V-tiles, forcing area0mod5 and zero signed score. "
                       "Each recorded S violates at least one of these necessary conditions."),
             scope='Sound necessary cuts for full extension, with finite boundary checks. No proof that the full interface family is impossible.')
    (ROOT/'interface-component-cuts.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(quadrants=reports,cut_count=len(cuts),cut_lengths=[len(c['clause']) for c in cuts],
                          small_cuts=[dict(q=c['quadrant'],cells=c['cells'],clause=c['clause']) for c in cuts if c['area']<=5]),indent=2))


if __name__=='__main__':main()
