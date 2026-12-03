"""Incremental C3333X3 interface refinement by certified-in-scope separators.

Only this worker owns the interface loop. Exact quadrant oracles, when added,
are maintained separately by the coordinator in quadrant_oracle.py.
"""
from collections import Counter
from datetime import datetime, timezone
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode=True
sys.path.insert(0,'/tmp/w10-180210011b6a-packing/python-sat')
from pysat.solvers import Solver
import interface_model as interface
import signed_model as m

ROOT=Path(__file__).resolve().parent
OUT=Path('/tmp/w10-180210011b6a-packing/strategy/lazy-interface')
SMALL=ROOT/'lazy-results'


def save(path,obj):
    temp=path.with_suffix(path.suffix+'.new')
    temp.write_text(json.dumps(obj,indent=2)+'\n');temp.replace(path)


def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):h.update(block)
    return h.hexdigest()


def separators(model,witness):
    ids={t:i for i,t in enumerate(model['tiles'],1)}
    used={}
    for tile in witness['tiles']:
        tile=tuple(tile)
        for p in m.baseline.cells(tile):
            assert p not in used
            used[p]=ids[tile]
    cross_holes=set(map(tuple,witness['cross_holes']))
    records=[];summary=[]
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
        summary.append(dict(quadrant=q,component_areas=sorted(map(len,components))))
        for component in components:
            component_score=m.score(component)
            if len(component)%5==0 and component_score==(0,0,0,0):continue
            boundary=set()
            for r,c in component:boundary|={(r-1,c),(r+1,c),(r,c-1),(r,c+1)}
            boundary=(boundary&m.BOARD)-component
            blocked_tiles=set();blocked_cross=set();blocked_pattern=set()
            for p in boundary:
                if p in holes:blocked_pattern.add(p)
                elif p in used:blocked_tiles.add(used[p])
                elif p in cross_holes:blocked_cross.add(model['cross_holes'][p])
                else:raise AssertionError(('open separator',q,p))
            for t in blocked_tiles:
                assert component.isdisjoint(m.baseline.cells(model['tiles'][t-1]))
            admissible=[]
            if blocked_pattern:
                clause=[-selected['flag']]
                kind='fixed-pattern-separator'
            else:
                # The full boundary is independent of the selected corner
                # pattern. Consider every possible alternative exactly.
                for alternative in model['flags'][q]:
                    local_holes=set(map(tuple,alternative['holes']))&component
                    if (len(component)-len(local_holes))%5:continue
                    score=m.score(local_holes)
                    if score!=component_score:continue
                    admissible.append(alternative)
                clause=[r['flag'] for r in admissible]
                assert selected['flag'] not in clause
                kind='all-catalog-separator'
            clause += [-x for x in sorted(blocked_tiles)]+[-x for x in sorted(blocked_cross)]
            assert len(set(clause))==len(clause)
            records.append(dict(kind=kind,quadrant=q,selected_catalog_index=row['catalog_index'],
                component_cells=sorted(component),area=len(component),signed_score=component_score,
                tile_blockers=sorted(blocked_tiles),cross_hole_blockers=sorted(blocked_cross),
                pattern_boundary_holes=sorted(blocked_pattern),
                admissible_catalog_indices=[r['catalog_index'] for r in admissible],
                catalog_alternatives_checked=658 if not blocked_pattern else 0,
                clause=clause,full_board_boundary_checked=True))
    return records,summary


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--seconds',type=int,default=600)
    parser.add_argument('--max-models',type=int,default=5000)
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True);SMALL.mkdir(exist_ok=True)
    trajectory=OUT/'models';trajectory.mkdir(exist_ok=True)
    model=interface.build()
    h=hashlib.sha256();h.update(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model['clauses']:h.update((' '.join(map(str,clause))+' 0\n').encode())
    expected=json.loads((ROOT/'interface-model.json').read_text())['input_sha256']
    assert h.hexdigest()==expected
    begun=datetime.now(timezone.utc).isoformat();start=time.monotonic();deadline=start+args.seconds
    source_hash=digest(Path(__file__))
    metadata=dict(started_utc=begun,base_cnf_sha256=expected,source_sha256=source_hash,
                  solver='pysat cadical300',wall_budget_seconds=args.seconds,max_models=args.max_models,
                  trajectory=str(trajectory),cut_log=str(OUT/'cuts.jsonl'),
                  no_proof_trace=True,scope='Only C3333X3 interface relaxation; cuts are necessary for full extension. No full-root theorem is claimed.')
    save(SMALL/'input.json',metadata)
    added=[];seen=set();candidate=0;calls=0;progress={};outcome='UNKNOWN'
    with (OUT/'cuts.jsonl').open('w') as cut_log, Solver(name='cadical300',bootstrap_with=model['clauses'],use_timer=True) as solver:
        solver.configure({'seed':0})
        while time.monotonic()<deadline and candidate<args.max_models:
            solver.conf_budget(10000)
            sat=solver.solve_limited();calls+=1
            progress=dict(elapsed_seconds=time.monotonic()-start,limited_calls=calls,
                           candidate_count=candidate,added_cuts=len(added),stats=solver.accum_stats(),
                           status='UNKNOWN' if sat is None else 'SAT_CANDIDATE' if sat else 'UNSAT_REPORTED')
            save(SMALL/'progress.json',progress)
            if sat is None:continue
            if sat is False:
                outcome='UNSAT_REPORTED';break
            assignment=solver.get_model();true={x for x in assignment if x>0}
            assert all(any((lit>0)==(abs(lit) in true) for lit in clause) for clause in added)
            witness=interface.verify(model,'v '+' '.join(map(str,assignment)))
            candidate+=1
            cuts,components=separators(model,witness)
            record=dict(candidate=candidate,witness=witness,components=components,
                        proposed_cut_count=len(cuts),elapsed_seconds=time.monotonic()-start)
            save(trajectory/f'candidate-{candidate:06d}.json',record)
            if not cuts:
                outcome='COMPONENT_CLEAN_INTERFACE'
                save(SMALL/'component-clean-candidate.json',record)
                break
            count=0
            for cut in cuts:
                clause=cut['clause']
                assert not any((lit>0)==(abs(lit) in true) for lit in clause)
                key=tuple(sorted(clause))
                if key in seen:continue
                seen.add(key);added.append(clause);solver.add_clause(clause);count+=1
                cut.update(candidate=candidate,cut_index=len(added))
                cut_log.write(json.dumps(cut,separators=(',',':'))+'\n')
            cut_log.flush()
            assert count>0,'A satisfied assignment cannot violate only previously inserted cuts.'
            if candidate%10==0 or candidate==1:
                print(json.dumps(dict(candidate=candidate,new_cuts=count,total_cuts=len(added),elapsed_seconds=time.monotonic()-start)),flush=True)
        final=dict(metadata,finished_utc=datetime.now(timezone.utc).isoformat(),
                   elapsed_seconds=time.monotonic()-start,status=outcome,
                   candidate_count=candidate,added_cuts=len(added),limited_calls=calls,
                   stats=solver.accum_stats(),solver_cpu_seconds=solver.time_accum(),
                   proof_certificate_available=False,
                   caveat='UNSAT_REPORTED would require certificate replay and semantic soundness of every added cut. A component-clean interface is not a full tiling.')
    final['cut_log_sha256']=digest(OUT/'cuts.jsonl')
    save(SMALL/'result.json',final)
    print(json.dumps(final,indent=2),flush=True)


if __name__=='__main__':main()
