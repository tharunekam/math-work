"""Bounded full-footprint NW17 boundary-profile enumeration.

This is a separate exactly-three-hole local experiment. No fixed pattern or
boundary assumptions, no master search, and no change to existing sources.
"""
from collections import Counter
from datetime import datetime, timezone
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
STRATEGY=ROOT.parent/'strategy'
TMP=Path('/tmp/w10-180210011b6a-packing/profile-enumeration')


def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1<<20),b''):h.update(block)
    return h.hexdigest()


def save(path,data):
    temp=path.with_suffix(path.suffix+'.new')
    temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(path)


def independent_cells(tile):
    """Official V cells, with offset convention 0/2 rather than bits 0/1."""
    row,column,vertical_offset,horizontal_offset=tile
    assert all(type(value) is int for value in tile)
    assert 0<=row<=32 and 0<=column<=32
    assert vertical_offset in (0,2) and horizontal_offset in (0,2)
    points={(row+vertical_offset,column+k) for k in (0,1,2)}
    points|={(row+k,column+horizontal_offset) for k in (0,1,2)}
    assert len(points)==5
    return points


def verify_geometry(part,model,assignment,profile):
    values={abs(literal):literal>0 for literal in assignment}
    assert len(values)==len(assignment) and 0 not in values
    assert all((variable in values) for variable in part['interface_ids'])
    assert profile==[v if values[v] else -v for v in part['interface_ids']]
    chosen_flags=[flag for flag in part['pattern_by_flag'] if values.get(flag)]
    assert len(chosen_flags)==1
    pattern=part['pattern_by_flag'][chosen_flags[0]]
    shared=[(v,model['tiles'][v-1]) for v in part['interface_ids'] if values[v]]
    internal=[(v,tile) for v,tile in part['internal_vars'].items() if values.get(v)]
    quadrant={(row,col) for row in range(17) for col in range(17)}
    board={(row,col) for row in range(35) for col in range(35)}
    used=set()
    for variable,tile in shared+internal:
        footprint=independent_cells(tile)
        assert footprint<=board and used.isdisjoint(footprint)
        if variable in part['internal_vars']:assert footprint<=quadrant
        used|=footprint
    holes=quadrant-used
    assert len(holes)==3
    assert holes==set(map(tuple,pattern['holes']))
    assert holes=={p for p,v in part['holes'].items() if values.get(v)}
    assert len(used&quadrant)==286
    assert len(used)==5*(len(shared)+len(internal))
    assert len(set(part['interface_ids']))==252
    return {
        'complete_shared_assignment':profile,
        'shared_tiles':[{'variable':v,'tile':tile} for v,tile in shared],
        'internal_tiles':[{'variable':v,'tile':tile} for v,tile in internal],
        'selected_pattern':pattern,'quadrant_holes':sorted(holes),
        'outside_quadrant_covered_cells':sorted(used-quadrant),
        'geometric_validation':{'all_placements_legal':True,'full_footprints_pairwise_disjoint':True,
            'quadrant_exactly_covered_except_three_holes':True,'area_identity_checked':True,
            'selected_shared_count':len(shared),'selected_internal_count':len(internal),
            'covered_quadrant_cells':286,'covered_total_cells':len(used)},
    }


def worker(args):
    start=time.monotonic();deadline=start+args.seconds
    output=Path(args.output);temporary=Path(args.temporary)
    sys.path.insert(0,'/tmp/w10-180210011b6a-packing/python-sat')
    sys.path.insert(0,str(STRATEGY));sys.dont_write_bytecode=True
    import pysat
    from pysat.solvers import Solver
    import quadrant_oracle as original
    names=['quadrant_oracle.py','interface_model.py','signed_model.py',
           'lazy_interface_oracle.py','interface_symmetry.py']
    source_hashes={name:sha(STRATEGY/name) for name in names}
    master=original.interface.build()
    shell=object.__new__(original.QuadrantOracle);shell.model=master
    part=shell._build(0)
    expected=json.loads((STRATEGY/'quadrant-oracle-controls.json').read_text())['manifest']
    assert part['cnf_sha256']==expected['quadrants'][0]['cnf_sha256']
    assert len(part['interface_ids'])==252 and len(part['pattern_by_flag'])==658
    quadrant={(r,c) for r in range(17) for c in range(17)}
    footprints={v:independent_cells(master['tiles'][v-1]) for v in part['interface_ids']}
    collisions=[];outside_only=[]
    for a,b in combinations(part['interface_ids'],2):
        overlap=footprints[a]&footprints[b]
        if overlap:
            collisions.append([-a,-b])
            if not overlap&quadrant:outside_only.append([-a,-b])
    clauses=part['clauses']+collisions
    cnf=temporary/'nw17-three-hole-full-footprints.cnf'
    with cnf.open('w') as stream:
        stream.write(f"p cnf {part['variables']} {len(clauses)}\n")
        for clause in clauses:stream.write(' '.join(map(str,clause))+' 0\n')
    metadata={
        'started_at_utc':datetime.now(timezone.utc).isoformat(),'quadrant':0,
        'scope':'NW17, exactly three holes from the658-pattern oracle catalog, complete252-bit shared placement projection; no full-board search',
        'variables':part['variables'],'base_clauses':len(part['clauses']),
        'added_full_footprint_collision_pairs':len(collisions),
        'outside_only_collision_pairs':len(outside_only),'clauses':len(clauses),
        'shared_projection_variables':part['interface_ids'],'pattern_count':658,
        'base_oracle_cnf_sha256':part['cnf_sha256'],'augmented_cnf':str(cnf),
        'augmented_cnf_sha256':sha(cnf),'source_sha256':source_hashes,
        'script_sha256':sha(Path(__file__)),'solver':'cadical300','pysat_version':pysat.__version__,
        'conflict_budget_per_call':args.conflicts,'worker_wall_budget_seconds':args.seconds,
        'max_profiles':args.max_profiles,'fixed_assumptions':[],
        'profile_blocking':'Negation of every one of the252 signed shared-tile assignment literals; no hole flags or interior variables',
        'witnesses':str(temporary/'witnesses.jsonl.gz'),
        'full_sat_assignments':str(temporary/'full-sat-models.jsonl.gz'),
        'blocks':str(temporary/'profile-blocks.jsonl'),
        'formal_exhaustion_certificate_available':False,'full_root_accepted':False,
    }
    save(output/'input.json',metadata)
    seen=set();profiles=0;calls=0;statuses=Counter();pattern_counts=Counter();size_counts=Counter()
    outcome='UNKNOWN_TIME_LIMIT';exhaustion=False
    with Solver(name='cadical300',bootstrap_with=clauses,use_timer=True) as solver, \
         gzip.open(temporary/'witnesses.jsonl.gz','wt',compresslevel=1) as witnesses, \
         gzip.open(temporary/'full-sat-models.jsonl.gz','wt',compresslevel=1) as models, \
         (temporary/'profile-blocks.jsonl').open('w') as blocks:
        solver.configure({'seed':0})
        while time.monotonic()<deadline and profiles<args.max_profiles:
            solver.conf_budget(args.conflicts)
            status=solver.solve_limited(assumptions=[]);calls+=1
            label='UNKNOWN' if status is None else 'SAT' if status else 'UNSAT'
            statuses[label]+=1
            if status is None:continue
            if status is False:
                outcome='PROFILE_EXHAUSTION_REPORTED';exhaustion=True;break
            assignment=solver.get_model()
            signed=set(assignment)
            assert all(v in signed or -v in signed for v in part['interface_ids'])
            profile=[v if v in signed else -v for v in part['interface_ids']]
            key=tuple(profile)
            assert key not in seen,'Projection blocking failed to exclude a prior boundary'
            seen.add(key)
            witness=verify_geometry(part,master,assignment,profile)
            # Geometry is checked independently on every witness. Also evaluate
            # the full static CNF, rather than trusting a model status alone.
            assert all(any(literal in signed for literal in clause) for clause in clauses)
            profiles+=1
            witness.update(profile_index=profiles,elapsed_seconds=time.monotonic()-start,
                complete_projection_variables=252,augmented_cnf_sha256=metadata['augmented_cnf_sha256'])
            witnesses.write(json.dumps(witness,separators=(',',':'))+'\n')
            models.write(json.dumps({'profile_index':profiles,'assignment':assignment},separators=(',',':'))+'\n')
            blocking=[-literal for literal in profile]
            assert len(blocking)==252 and set(map(abs,blocking))==set(part['interface_ids'])
            assert all(literal not in signed for literal in blocking)
            solver.add_clause(blocking)
            blocks.write(json.dumps({'profile_index':profiles,'blocking_clause':blocking},separators=(',',':'))+'\n')
            pattern_counts[witness['selected_pattern']['catalog_index']]+=1
            size_counts[witness['geometric_validation']['selected_shared_count']]+=1
            if profiles%50==0 or profiles==1:
                witnesses.flush();models.flush();blocks.flush()
                progress={'profiles':profiles,'limited_calls':calls,'statuses':dict(statuses),
                          'elapsed_seconds':time.monotonic()-start,'distinct_selected_pattern_witnesses':len(pattern_counts),
                          'stats':solver.accum_stats(),'status':'PARTIAL_ENUMERATION'}
                save(output/'progress.json',progress);print(json.dumps(progress),flush=True)
        if profiles>=args.max_profiles:outcome='UNKNOWN_PROFILE_LIMIT'
        stats=solver.accum_stats();cpu=solver.time_accum()
    source_after={name:sha(STRATEGY/name) for name in names}
    result=dict(metadata,finished_at_utc=datetime.now(timezone.utc).isoformat(),
        elapsed_seconds=time.monotonic()-start,status=outcome,
        solver_reported_exhaustion=exhaustion,profile_catalog_complete=False,
        verified_distinct_profiles=profiles,limited_calls=calls,status_counts=dict(statuses),
        solver_stats=stats,solver_cpu_seconds=cpu,
        selected_pattern_histogram=dict(pattern_counts),selected_shared_tile_count_histogram=dict(size_counts),
        source_after_sha256=source_after,existing_sources_unchanged=source_after==source_hashes,
        artifacts_sha256={name:sha(temporary/name) for name in
                          ['nw17-three-hole-full-footprints.cnf','witnesses.jsonl.gz',
                           'full-sat-models.jsonl.gz','profile-blocks.jsonl']},
        limitation='A finite prefix of complete boundary profiles with actual witnesses. A wall/profile limit is UNKNOWN. Solver-reported exhaustion would still require a checked certificate and semantic completeness proof; no full-board conclusion.')
    save(output/'result.json',result);print(json.dumps(result,indent=2),flush=True)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--worker',action='store_true')
    parser.add_argument('--seconds',type=float,default=110);parser.add_argument('--max-profiles',type=int,default=2000)
    parser.add_argument('--conflicts',type=int,default=2500)
    parser.add_argument('--output');parser.add_argument('--temporary');args=parser.parse_args()
    if args.worker:worker(args);return
    tag=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    output=ROOT/tag;output.mkdir(parents=True)
    temporary=TMP/tag;temporary.mkdir(parents=True)
    save(ROOT/'LATEST.json',{'output':str(output),'temporary':str(temporary)})
    command=[sys.executable,'-B',str(Path(__file__).resolve()),'--worker','--seconds',str(args.seconds),
             '--max-profiles',str(args.max_profiles),'--conflicts',str(args.conflicts),
             '--output',str(output),'--temporary',str(temporary)]
    begin=time.monotonic();timed_out=False
    with (output/'run.log').open('w') as log:
        process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=args.seconds+10)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGTERM)
            try:code=process.wait(timeout=3)
            except subprocess.TimeoutExpired:os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    receipt={'worker_exit_code':code,'timed_out':timed_out,'wall_seconds':time.monotonic()-begin,
             'output':str(output),'command':command,'script_sha256':sha(Path(__file__)),
             'full_root_accepted':False}
    if timed_out:receipt['status']='UNKNOWN_TIME_LIMIT'
    save(output/'supervisor.json',receipt);print(json.dumps(receipt),flush=True)
    if (output/'result.json').exists():
        result=json.loads((output/'result.json').read_text())
        print(json.dumps({k:v for k,v in result.items() if k not in
                          ['shared_projection_variables','selected_pattern_histogram','selected_shared_tile_count_histogram']},indent=2),flush=True)
    elif code:print((output/'run.log').read_text()[-6000:],flush=True)


if __name__=='__main__':main()
