"""Independent finite reconstruction and saved-control audit; no SAT calls."""
from collections import defaultdict
from datetime import datetime, timezone
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent
STRATEGY = ROOT.parent/'strategy'
sys.path.insert(0,str(STRATEGY))
sys.dont_write_bytecode = True
import quadrant_oracle as oracle_module


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cells(tile):
    r,c,a,b = tile
    assert 0 <= r <= 32 and 0 <= c <= 32 and a in (0,2) and b in (0,2)
    return {(r+a,c+k) for k in (0,1,2)} | {(r+k,c+b) for k in (0,1,2)}


def main():
    files = ['quadrant_oracle.py','interface_model.py','signed_model.py',
             'quadrant-oracle-controls.json','interface-result.json']
    before = {name:digest(STRATEGY/name) for name in files}
    controls = json.loads((STRATEGY/'quadrant-oracle-controls.json').read_text())
    assert controls['status']=='PASS'
    assert controls['manifest']['source_sha256'] == before['quadrant_oracle.py']
    # Prevent even accidental construction of a solver through the reviewed API.
    def forbidden_solver(*args,**kwargs):
        raise AssertionError('This independent review must not start a SAT solver')
    oracle_module.Solver = forbidden_solver
    model = oracle_module.interface.build()
    oracle = object.__new__(oracle_module.QuadrantOracle)
    oracle.model = model
    oracle.parts = [oracle._build(q) for q in range(4)]
    board = {(r,c) for r in range(35) for c in range(35)}
    cross = {p for p in board if 17 in p}
    quadrants = [{(r,c) for r in range(35) for c in range(35)
                  if (r>=18 if q>=2 else r<17) and (c>=18 if q%2 else c<17)}
                 for q in range(4)]
    assert sum(map(len,quadrants))+len(cross)==1225
    assert set.union(cross,*quadrants)==board
    all_tiles = [(r,c,a,b) for r in range(33) for c in range(33)
                 for a in (0,2) for b in (0,2)]
    expected_shared = [t for t in all_tiles if cells(t)&cross]
    assert model['tiles']==expected_shared and len(expected_shared)==756
    shared_hash = oracle_module.cnf_hash(model['variables'],model['clauses'])
    assert shared_hash == controls['manifest']['shared_interface_cnf_sha256']
    pattern_source = oracle_module.m.SOURCE/'local-controls.json'
    source_controls = json.loads(pattern_source.read_text())
    quadrant_rows = []
    for q,part in enumerate(oracle.parts):
        quad = quadrants[q]
        shared = [(v,t) for v,t in enumerate(expected_shared,1) if cells(t)&quad]
        internal = [t for t in all_tiles if cells(t)<=quad]
        meeting = {t for t in all_tiles if cells(t)&quad}
        assert len(shared)==252 and len(internal)==900
        assert meeting == {t for _,t in shared}|set(internal)
        assert not ({t for _,t in shared}&set(internal))
        assert part['interface_ids']==[v for v,_ in shared]
        assert part['internal_vars']=={model['variables']+i:t for i,t in enumerate(internal,1)}
        assert all(v>model['variables'] for v in part['internal_vars'])
        assert len(set(part['holes'].values()))==289
        incident = defaultdict(list)
        for v,t in shared+list(part['internal_vars'].items()):
            for point in cells(t)&quad:incident[point].append(v)
        physical = []
        for point in sorted(quad):
            ids = incident[point]+[part['holes'][point]]
            physical.append(ids)
            physical.extend([[-a,-b] for a,b in combinations(ids,2)])
        assert part['clauses'][:len(physical)]==physical
        for flag,row in part['pattern_by_flag'].items():
            codes = source_controls[row['catalog_index']][0]
            expected_holes = {(34-code//64 if q>=2 else code//64,
                               34-code%64 if q%2 else code%64) for code in codes}
            assert len(expected_holes)==3 and set(map(tuple,row['holes']))==expected_holes
            assert expected_holes<=quad
            assert flag<=model['variables'] and flag>len(expected_shared)
        assert part['cnf_sha256']==controls['manifest']['quadrants'][q]['cnf_sha256']
        quadrant_rows.append({'quadrant':q,'shared_placements':252,'internal_placements':900,
                              'all_meeting_placements':len(meeting),
                              'physical_clauses_reconstructed':len(physical),
                              'cnf_sha256':part['cnf_sha256']})
    records = []
    for control in controls['controls']:
        q=control['quadrant'];part=oracle.parts[q];quad=quadrants[q]
        assumptions=control['assumptions']
        assert len(assumptions)==len(set(assumptions))==253
        assert control['cnf_sha256']==part['cnf_sha256']
        positive={lit for lit in assumptions if lit>0}
        assert assumptions==oracle.assumptions(q,positive)
        if control['kind']=='published_local_positive':
            assert control['status']=='SAT' and control['verified_exact_quadrant'] is True
            chosen=[expected_shared[v-1] for v in part['interface_ids'] if v in positive]
            private=[tuple(t) for t in control['interior_tiles']]
            assert all(cells(t)<=quad for t in private)
            used=set()
            for t in chosen+private:
                footprint=cells(t)&quad
                assert not used&footprint
                used|=footprint
            holes=set(map(tuple,control['holes']))
            assert used|holes==quad and not used&holes and len(holes)==3
            codes,raw=source_controls[control['catalog_index']]
            transformed=[]
            for c,r,dc,dr in raw:
                pts={(r+k*dr,c) for k in (0,1,2)}|{(r,c+k*dc) for k in (0,1,2)}
                transformed.append({(34-y if q>=2 else y,34-x if q%2 else x) for y,x in pts})
            source_used=set()
            for pts in transformed:
                assert len(pts)==5 and pts<=board and not source_used&pts
                source_used|=pts
            assert quad-source_used==holes
            records.append({'quadrant':q,'kind':control['kind'],'catalog_index':control['catalog_index'],
                            'independent_geometry_passed':True,'internal_tile_count':len(private)})
        else:
            assert control['kind']=='relaxed_interface_negative' and control['status']=='UNSAT'
            core=control['core'];clause=control['learned_clause']
            assert set(core)<=set(assumptions) and len(core)==len(set(core))
            assert clause==[-lit for lit in core]
            assert all((lit>0)!=(abs(lit) in positive) for lit in clause)
            replay=control['independent_core_replay']
            assert replay['checked_core']==core and replay['status']=='UNSAT'
            assert replay['cnf_sha256']==part['cnf_sha256'] and replay['solver']=='minisat22'
            records.append({'quadrant':q,'kind':control['kind'],'core_length':len(core),
                            'sign_and_scope_checked':True,'saved_other_solver_replay':'UNSAT'})
    after={name:digest(STRATEGY/name) for name in files}
    assert before==after,'Reviewed source changed during reconstruction'
    result={
        'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
        'status':'PASS', 'scope':'Exact quadrant extension and core-to-master semantics within the C3333X3 master/catalog; no full-root result',
        'source_and_control_sha256':before,
        'catalog_sha256':digest(pattern_source),
        'master_variables':model['variables'],'master_cnf_sha256':shared_hash,
        'quadrants':quadrant_rows,'controls_reviewed':records,
        'new_solver_instances_constructed':0,'new_sat_searches':0,
        'full_root_accepted':False,'lean_kernel_checked':False,
        'composition_precondition':'All four SAT interiors must use the same complete, checked master assignment. Union their private geometric tiles with the selected interface tiles once; do not merge private Boolean IDs.',
        'certificate_limitation':'MiniSat replay is independent computational evidence, not a formal UNSAT certificate. Catalog completeness and coverage of other hole-budget cases are separate obligations.',
        'operational_note':'independent_core_check uses unbounded solve(); wrap or budget it before invoking on arbitrary future hard cores.',
    }
    output=ROOT/'verification/quadrant-oracle-independent-review.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'PASS','receipt':str(output),'receipt_sha256':digest(output),
                      'quadrant_count':4,'positive_controls':4,'negative_controls':4,
                      'new_sat_searches':0},indent=2))


if __name__=='__main__':
    main()
