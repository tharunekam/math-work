"""V3: preserved clauses, shortened saved cores, and live resolution lifting.

The base and prior component run remain immutable. Every added oracle core is
also checked by a persistent MiniSat instance before insertion. D4 transport
uses the independently audited helper maintained by coordination_audit.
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
from lazy_interface import separators,save,digest
from quadrant_oracle import QuadrantOracle
from interface_symmetry import SymmetryTransport
from blocker_lifting import BlockerLifter

ROOT=Path(__file__).resolve().parent
OUT=Path('/tmp/w10-180210011b6a-packing/strategy/lazy-oracle-v3')
SMALL=ROOT/'lazy-oracle-v3-results'


def whole_packing(witness,rows):
    assert len(rows)==4 and all(r['status']=='SAT' and r['verified_exact_quadrant'] for r in rows)
    tiles=[tuple(t) for t in witness['tiles']]
    for row in rows:tiles.extend(map(tuple,row['interior_tiles']))
    used=set()
    for row,col,i,j in tiles:
        assert 0<=row<=32 and 0<=col<=32 and i in (0,2) and j in (0,2)
        points={(row+i,col+k) for k in (0,1,2)}|{(row+k,col+j) for k in (0,1,2)}
        assert len(points)==5 and used.isdisjoint(points)
        assert all(0<=r<35 and 0<=c<35 for r,c in points)
        used|=points
    holes={(r,c) for r in range(35) for c in range(35)}-used
    assert len(tiles)==242 and len(used)==1210 and len(holes)==15
    assert holes==set(map(tuple,witness['proposed_full_board_holes']))
    return dict(verified=True,n=35,tile_count=242,covered_cells=1210,hole_count=15,
                official_tiles=[(r,c,i//2,j//2) for r,c,i,j in tiles],
                source_tiles=tiles,holes=sorted(holes),
                scope='A complete geometric242-tile35-square packing. This settles only n=35, not the all-n prize conjecture.')


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--seconds',type=int,default=600)
    args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True);SMALL.mkdir(exist_ok=True)
    trajectory=OUT/'candidates';trajectory.mkdir(exist_ok=True)
    model=interface.build()
    expected=json.loads((ROOT/'interface-model.json').read_text())['input_sha256']
    h=hashlib.sha256();h.update(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model['clauses']:h.update((' '.join(map(str,clause))+' 0\n').encode())
    assert h.hexdigest()==expected
    old_result=json.loads((ROOT/'lazy-results/result.json').read_text())
    old_log=Path(old_result['cut_log']);assert digest(old_log)==old_result['cut_log_sha256']
    old_cuts=[json.loads(line) for line in old_log.read_text().splitlines()]
    assert len(old_cuts)==old_result['added_cuts']==2239
    initial_cores=json.loads((ROOT/'lazy-results/first-clean-oracle-result.json').read_text())['results']
    stage2=json.loads((ROOT/'lazy-oracle-results/result.json').read_text())
    stage2_log=Path(stage2['added_clause_log'])
    assert digest(stage2_log)==stage2['added_clause_log_sha256']
    preserved=[json.loads(line)['clause'] for line in stage2_log.read_text().splitlines()]
    assert len(preserved)==stage2['added_clauses']
    stage2_parents={r['parent_id']:r for r in map(json.loads,Path(stage2['parent_log']).read_text().splitlines())}
    assert digest(Path(stage2['parent_log']))==stage2['parent_log_sha256']
    lift_receipt=json.loads((ROOT/'blocker-lifting-result.json').read_text())
    lifted_path=Path(lift_receipt['output']);assert digest(lifted_path)==lift_receipt['output_sha256']
    offline_lifts=[json.loads(line) for line in lifted_path.read_text().splitlines()]
    strengthened_path=ROOT.parent/'lean-audit/core-strengthening/20261203T162653Z/ready-clauses.jsonl'
    assert digest(strengthened_path)=='40514c018872781b0e0935e23791b3f5bcdd5d4c2b6bf28b3e9f369673a5d5af'
    strengthened=[json.loads(line) for line in strengthened_path.read_text().splitlines()]
    transform=SymmetryTransport(model)
    lifter=BlockerLifter(model)
    physical_ids={t:i for i,t in enumerate(model['tiles'],1)}
    def source_assignment(parent):
        path=(ROOT/'lazy-results/component-clean-candidate.json') if parent['kind']=='prior-exact-quadrant-core' else Path(stage2['trajectory'])/f"candidate-{parent['candidate']:06d}.json"
        w=json.loads(path.read_text())['witness']
        true={physical_ids[tuple(t)] for t in w['tiles']}|{model['cross_holes'][tuple(h)] for h in w['cross_holes']}
        for q in w['quadrants']:true.add(next(f['flag'] for f in model['flags'][q['quadrant']] if f['catalog_index']==q['catalog_index']))
        return true
    begun=datetime.now(timezone.utc).isoformat();start=time.monotonic();deadline=start+args.seconds
    added=list(preserved);seen={tuple(sorted(c)) for c in preserved};parent_count=0;candidate=0;calls=0;core_status=Counter();replay_status=Counter()
    outcome='UNKNOWN';full_witness=None
    oracle=QuadrantOracle(model)
    verifiers=[Solver(name='minisat22',bootstrap_with=p['clauses']) for p in oracle.parts]
    metadata=dict(started_utc=begun,base_cnf_sha256=expected,source_sha256=digest(Path(__file__)),
                  helper_sha256={name:digest(ROOT/name) for name in ['lazy_interface.py','quadrant_oracle.py','interface_symmetry.py','blocker_lifting.py']},
                  solver='pysat cadical300',independent_core_solver='minisat22',
                  seconds_budget=args.seconds,prior_component_seconds=old_result['elapsed_seconds'],
                  prior_cut_log=str(old_log),prior_cut_log_sha256=old_result['cut_log_sha256'],
                  oracle_manifest=oracle.manifest(),trajectory=str(trajectory),
                  prior_stage2_result=str(ROOT/'lazy-oracle-results/result.json'),
                  preserved_clause_count=len(preserved),preserved_clause_log_sha256=stage2['added_clause_log_sha256'],
                  prior_stage2_seconds=stage2['elapsed_seconds'],offline_lift_receipt=lift_receipt,
                  strengthened_core_file=str(strengthened_path),strengthened_core_sha256=digest(strengthened_path),
                  added_clause_log=str(OUT/'clauses.jsonl'),parent_log=str(OUT/'parents.jsonl'),
                  scope='C3333X3 only. No full-root exclusion or checked proof certificate is inferred from an exploratory UNSAT report.')
    save(SMALL/'input.json',metadata)
    with Solver(name='cadical300',bootstrap_with=model['clauses']+preserved,use_timer=True) as master, \
         (OUT/'clauses.jsonl').open('w') as clause_log, (OUT/'parents.jsonl').open('w') as parent_log:
        master.configure({'seed':0})
        def insert(clause,provenance):
            nonlocal parent_count
            parent_count+=1
            parent=dict(parent_id=parent_count,clause=clause,**provenance)
            parent_log.write(json.dumps(parent,separators=(',',':'))+'\n')
            count=0
            for record in transform.orbit(clause):
                image=record['clause'];key=tuple(sorted(image))
                if key in seen:continue
                seen.add(key);added.append(image);master.add_clause(image);count+=1
                clause_log.write(json.dumps(dict(clause_index=len(added),parent_id=parent_count,
                                                transform_ids=record['transform_ids'],clause=image),separators=(',',':'))+'\n')
            clause_log.flush();parent_log.flush()
            return count
        def replay_core(q,core):
            check=verifiers[q]
            while time.monotonic()<deadline:
                check.conf_budget(10000)
                status=check.solve_limited(assumptions=core)
                replay_status['UNKNOWN' if status is None else 'SAT' if status else 'UNSAT']+=1
                if status is True:raise AssertionError(('independent core replay SAT',q,core))
                if status is False:return True
            return False
        for row in old_cuts:
            insert(row['clause'],dict(kind='prior-component-cut',prior_cut_index=row['cut_index']))
        initial_core_replays=[]
        for row in initial_cores:
            assert row['status']=='UNSAT'
            verified=replay_core(row['quadrant'],row['core'])
            initial_core_replays.append(dict(quadrant=row['quadrant'],verified=verified,core=row['core']))
            if verified:insert(row['learned_clause'],dict(kind='prior-exact-quadrant-core',quadrant=row['quadrant'],core=row['core'],independent_replay='UNSAT'))
        save(SMALL/'initial-core-replays.json',initial_core_replays)
        for lifted in offline_lifts:
            insert(lifted['lifted_clause'],dict(kind='saved-resolution-lifting',source_parent_id=lifted['parent_id'],certificate=lifted))
        for row in strengthened:
            assert row['primary_status']==row['independent_replay']=='UNSAT'
            assert row['master_cnf_sha256']==expected
            assert row['source_snapshot_sha256']==stage2['parent_log_sha256']
            parent=stage2_parents[row['source_parent_id']]
            assert set(row['original_core'])==set(parent['core'])
            assert row['quadrant_cnf_sha256']==oracle.parts[row['quadrant']]['cnf_sha256']
            insert(row['clause'],dict(kind='independently-strengthened-saved-core',certificate=row))
            lifted=lifter.lift(row['core'],source_assignment(parent))
            insert(lifted['lifted_clause'],dict(kind='lifted-strengthened-saved-core',source_parent_id=row['source_parent_id'],certificate=lifted))
        print(json.dumps(dict(resumed_prior_cuts=len(old_cuts),initial_derived_clauses=len(added),preparation_seconds=time.monotonic()-start)),flush=True)
        while time.monotonic()<deadline:
            master.conf_budget(10000);sat=master.solve_limited();calls+=1
            if sat is None:
                save(SMALL/'progress.json',dict(status='UNKNOWN',candidate_count=candidate,added_clauses=len(added),
                     elapsed_seconds=time.monotonic()-start,master_stats=master.accum_stats(),oracle_statuses=dict(core_status)))
                continue
            if sat is False:outcome='UNSAT_REPORTED';break
            assignment=master.get_model();true={v for v in assignment if v>0}
            assert all(any((lit>0)==(abs(lit) in true) for lit in c) for c in added)
            witness=interface.verify(model,'v '+' '.join(map(str,assignment)));candidate+=1
            component_cuts,components=separators(model,witness)
            record=dict(candidate=candidate,witness=witness,components=components,
                        elapsed_seconds=time.monotonic()-start,component_cut_count=len(component_cuts))
            new_count=0
            for index,cut in enumerate(component_cuts):
                assert not any((lit>0)==(abs(lit) in true) for lit in cut['clause'])
                new_count+=insert(cut['clause'],dict(kind='component-cut',candidate=candidate,component_index=index,certificate=cut))
            rows=[]
            # All four oracles persist across candidates and retain learning.
            for q in range(4):
                if time.monotonic()>=deadline:break
                row=oracle.check(q,true,conflict_budget=10000);core_status[row['status']]+=1
                if row['status']=='UNSAT':
                    assert row['core'] and set(row['core'])<=set(row['assumptions'])
                    verified=replay_core(q,row['core']);row['independent_replay']='UNSAT' if verified else 'UNKNOWN'
                    if verified:
                        new_count+=insert(row['learned_clause'],dict(kind='exact-quadrant-core',candidate=candidate,
                             quadrant=q,core=row['core'],quadrant_cnf_sha256=row['cnf_sha256'],independent_replay='UNSAT'))
                        original_parent=parent_count
                        lifted=lifter.lift(row['core'],true)
                        row['blocker_lifting']=lifted
                        new_count+=insert(lifted['lifted_clause'],dict(kind='live-resolution-lifting',candidate=candidate,
                             quadrant=q,source_parent_id=original_parent,certificate=lifted))
                rows.append(row)
            record['oracle_results']=rows;record['new_derived_clauses']=new_count
            save(trajectory/f'candidate-{candidate:06d}.json',record)
            if len(rows)==4 and all(row['status']=='SAT' for row in rows):
                full_witness=whole_packing(witness,rows);save(SMALL/'verified-full-packing.json',full_witness)
                outcome='VERIFIED_242_PACKING';break
            if new_count==0:
                # A still-UNKNOWN oracle must not become a forbidden cube.
                save(SMALL/'unresolved-candidate.json',record)
                outcome='UNKNOWN_QUADRANT_EXTENSION';break
            save(SMALL/'progress.json',dict(status='REFINING',candidate_count=candidate,added_clauses=len(added),
                 parent_cuts=parent_count,elapsed_seconds=time.monotonic()-start,master_stats=master.accum_stats(),
                 oracle_statuses=dict(core_status),independent_core_replays=dict(replay_status)))
            if candidate==1 or candidate%10==0:
                print(json.dumps(dict(candidate=candidate,new_clauses=new_count,total_clauses=len(added),
                    oracle_statuses=dict(core_status),elapsed_seconds=time.monotonic()-start)),flush=True)
        result=dict(metadata,finished_utc=datetime.now(timezone.utc).isoformat(),elapsed_seconds=time.monotonic()-start,
                    status=outcome,candidate_count=candidate,added_clauses=len(added),parent_cuts=parent_count,
                    limited_master_calls=calls,master_stats=master.accum_stats(),oracle_statuses=dict(core_status),
                    independent_core_replays=dict(replay_status),formal_proof_certificate_available=False)
    for check in verifiers:check.delete()
    oracle.close()
    result['added_clause_log_sha256']=digest(OUT/'clauses.jsonl')
    result['parent_log_sha256']=digest(OUT/'parents.jsonl')
    save(SMALL/'result.json',result)
    print(json.dumps(result,indent=2),flush=True)


if __name__=='__main__':main()
