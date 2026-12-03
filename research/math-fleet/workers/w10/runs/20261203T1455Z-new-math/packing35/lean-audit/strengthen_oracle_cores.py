"""Bounded, separate quadrant-core strengthening; never starts a master search.

Snapshot complete core records, remove pattern assumptions first, attempt
deletion minimization, and export only stronger cores checked UNSAT by both
CaDiCaL300 and MiniSat22. Existing loop/oracle files are read only.
"""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
STRATEGY = ROOT.parent/'strategy'
SOURCE_LOG = Path('/tmp/w10-180210011b6a-packing/strategy/lazy-oracle/parents.jsonl')
TEMP_ROOT = Path('/tmp/w10-180210011b6a-packing/oracle-core-strengthening')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, data):
    temp = path.with_suffix(path.suffix+'.new')
    temp.write_text(json.dumps(data,indent=2)+'\n')
    temp.replace(path)


def worker(args):
    started = time.monotonic()
    end = started+args.seconds
    phase_one_end = started+0.42*args.seconds
    phase_two_end = started+0.78*args.seconds
    output = Path(args.output)
    temporary = Path(args.temporary)
    sys.path.insert(0,'/tmp/w10-180210011b6a-packing/python-sat')
    sys.path.insert(0,str(STRATEGY))
    sys.dont_write_bytecode = True
    import pysat
    from pysat.solvers import Solver
    import quadrant_oracle as module
    source_names = ['quadrant_oracle.py','interface_model.py','signed_model.py',
                    'lazy_interface_oracle.py','interface_symmetry.py']
    source_hashes = {name:digest(STRATEGY/name) for name in source_names}
    raw = SOURCE_LOG.read_bytes()
    complete = raw[:raw.rfind(b'\n')+1]
    (temporary/'parents-prefix.jsonl').write_bytes(complete)
    all_rows = [json.loads(line) for line in complete.splitlines()]
    rows = [row for row in all_rows if 'core' in row]
    (output/'snapshot-cores.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows))
    model = module.interface.build()
    oracle = object.__new__(module.QuadrantOracle)
    oracle.model = model
    oracle.parts = [oracle._build(q) for q in range(4)]
    expected = json.loads((STRATEGY/'quadrant-oracle-controls.json').read_text())['manifest']
    master_hash = module.cnf_hash(model['variables'],model['clauses'])
    assert master_hash == expected['shared_interface_cnf_sha256']
    for q,part in enumerate(oracle.parts):
        assert part['cnf_sha256'] == expected['quadrants'][q]['cnf_sha256']
    unique = []
    seen = set()
    for row in rows:
        q=row['quadrant'];core=row['core'];part=oracle.parts[q]
        assert len(core)==len(set(core)) and row['clause']==[-lit for lit in core]
        assert row['independent_replay']=='UNSAT'
        assert row.get('quadrant_cnf_sha256',part['cnf_sha256'])==part['cnf_sha256']
        allowed=set(part['interface_ids'])|set(part['pattern_by_flag'])
        assert all(lit and abs(lit) in allowed for lit in core)
        flags=[lit for lit in core if abs(lit) in part['pattern_by_flag']]
        assert len(flags)<=1 and all(lit>0 for lit in flags)
        key=(q,tuple(sorted(core)))
        if key in seen:continue
        seen.add(key)
        unique.append({'parent_id':row['parent_id'],'quadrant':q,'original_core':core,
                       'core':list(core),'original_pattern_literals':flags,
                       'drop_pattern_status':'NOT_ATTEMPTED','deletion_tests':[],
                       'primary_confirmed':False})
    primary={};verifiers={};queries=Counter();ready=[]
    metadata={
        'started_at_utc':datetime.now(timezone.utc).isoformat(),
        'wall_budget_seconds':args.seconds,'primary_conflict_budget_per_call':args.conflicts,
        'independent_conflict_budget_per_call':args.replay_conflicts,
        'source_log':str(SOURCE_LOG),'snapshot_prefix_bytes':len(complete),
        'snapshot_prefix_sha256':hashlib.sha256(complete).hexdigest(),
        'snapshot_all_parent_rows':len(all_rows),'snapshot_core_rows':len(rows),
        'unique_cores':len(unique),'master_cnf_sha256':master_hash,
        'source_sha256':source_hashes,'pysat_version':pysat.__version__,
        'primary_solver':'cadical300','independent_solver':'minisat22',
        'proof_certificate_available':False,'full_root_accepted':False,
    }
    save(output/'input.json',metadata)

    def query(q, assumptions, independent=False):
        pool=verifiers if independent else primary
        if q not in pool:
            pool[q]=Solver(name='minisat22' if independent else 'cadical300',
                           bootstrap_with=oracle.parts[q]['clauses'],use_timer=True)
        solver=pool[q]
        solver.conf_budget(args.replay_conflicts if independent else args.conflicts)
        before=time.monotonic()
        status=solver.solve_limited(assumptions=assumptions)
        label='UNKNOWN' if status is None else 'SAT' if status else 'UNSAT'
        queries[('independent_' if independent else 'primary_')+label]+=1
        core=None
        if status is False:
            core=solver.get_core()
            assert core is not None and len(core)==len(set(core)) and set(core)<=set(assumptions)
        return label,core,time.monotonic()-before

    try:
        for row in unique:
            if time.monotonic()>=phase_one_end:break
            flags=row['original_pattern_literals']
            trial=[lit for lit in row['core'] if lit not in flags]
            status,core,elapsed=query(row['quadrant'],trial)
            row['drop_pattern_status']=status if flags else 'ALREADY_FREE_'+status
            row['drop_pattern_seconds']=elapsed
            if status=='UNSAT':
                row['core']=core
                row['primary_confirmed']=True
            # A SAT/UNKNOWN query never removes an assumption.
            else:assert row['core']==row['original_core']
        save(output/'pattern-phase.json',{'elapsed_seconds':time.monotonic()-started,
              'statuses':dict(Counter(r['drop_pattern_status'] for r in unique)),
              'queries':dict(queries)})
        candidates=[r for r in unique if r['drop_pattern_status']!='NOT_ATTEMPTED']
        candidates.sort(key=lambda r:(bool(set(r['core'])&set(oracle.parts[r['quadrant']]['pattern_by_flag'])),
                                      -len(r['core']),r['parent_id']))
        for row in candidates:
            if time.monotonic()>=phase_two_end:break
            flags=set(oracle.parts[row['quadrant']]['pattern_by_flag'])
            literals=sorted([lit for lit in row['core'] if abs(lit) not in flags],
                            key=lambda lit:(lit>0,abs(lit)))
            for literal in literals:
                if time.monotonic()>=phase_two_end:break
                if literal not in row['core']:continue
                before=list(row['core'])
                trial=[lit for lit in before if lit!=literal]
                status,core,elapsed=query(row['quadrant'],trial)
                if status=='UNSAT':
                    row['core']=core;row['primary_confirmed']=True
                else:
                    assert row['core']==before
                row['deletion_tests'].append({'literal':literal,'status':status,
                     'seconds':elapsed,'before_length':len(before),'after_length':len(row['core'])})
        improved=[r for r in unique if len(r['core'])<len(r['original_core']) and r['primary_confirmed']]
        improved.sort(key=lambda r:(bool(set(r['core'])&set(oracle.parts[r['quadrant']]['pattern_by_flag'])),
                                    len(r['core']),r['parent_id']))
        with (output/'ready-clauses.jsonl').open('w') as ready_log:
            for row in improved:
                if time.monotonic()>=end:break
                status,_,elapsed=query(row['quadrant'],row['core'],independent=True)
                row['independent_replay']=status
                row['independent_seconds']=elapsed
                if status=='SAT':
                    save(output/'disagreement.json',row)
                    raise AssertionError('Independent solver found SAT for a primary UNSAT core')
                if status!='UNSAT':continue
                q=row['quadrant'];flags=set(oracle.parts[q]['pattern_by_flag'])
                record={
                    'kind':'strengthened-exact-quadrant-core','source_parent_id':row['parent_id'],
                    'quadrant':q,'original_core':row['original_core'],'core':row['core'],
                    'clause':[-lit for lit in row['core']],
                    'original_size':len(row['original_core']),'new_size':len(row['core']),
                    'pattern_free':not any(abs(lit) in flags for lit in row['core']),
                    'primary_solver':'cadical300','primary_status':'UNSAT',
                    'independent_solver':'minisat22','independent_replay':'UNSAT',
                    'quadrant_cnf_sha256':oracle.parts[q]['cnf_sha256'],
                    'master_cnf_sha256':master_hash,
                    'source_snapshot_sha256':metadata['snapshot_prefix_sha256'],
                    'formal_proof_certificate_available':False,
                }
                assert set(record['core'])<set(record['original_core'])
                ready.append(record)
                ready_log.write(json.dumps(record,separators=(',',':'))+'\n');ready_log.flush()
        save(output/'attempts.json',unique)
        source_after={name:digest(STRATEGY/name) for name in source_names}
        statuses=Counter(r['drop_pattern_status'] for r in unique)
        result=dict(metadata,finished_at_utc=datetime.now(timezone.utc).isoformat(),
            status='COMPLETED_BOUNDED_STRENGTHENING',elapsed_seconds=time.monotonic()-started,
            pattern_phase_statuses=dict(statuses),queries=dict(queries),
            improved_primary_cores=len(improved),ready_stronger_cores=len(ready),
            ready_pattern_free_cores=sum(r['pattern_free'] for r in ready),
            ready_original_literals=sum(r['original_size'] for r in ready),
            ready_final_literals=sum(r['new_size'] for r in ready),
            source_after_sha256=source_after,source_files_unchanged_during_audit=source_after==source_hashes,
            ready_clauses=str(output/'ready-clauses.jsonl'),
            ready_clauses_sha256=digest(output/'ready-clauses.jsonl'),
            minimality_claim=False,
            limitation='Only independently replayed smaller clauses are ready. UNKNOWN retains assumptions; untested or unconfirmed strengthenings are not exported. Scope remains the C3333X3 quadrant/catalog base.')
        save(output/'result.json',result)
        print(json.dumps(result,indent=2),flush=True)
    finally:
        for solver in list(primary.values())+list(verifiers.values()):solver.delete()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--worker',action='store_true')
    parser.add_argument('--seconds',type=float,default=110)
    parser.add_argument('--conflicts',type=int,default=1500)
    parser.add_argument('--replay-conflicts',type=int,default=5000)
    parser.add_argument('--output');parser.add_argument('--temporary')
    args=parser.parse_args()
    if args.worker:
        worker(args);return
    tag=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    output=ROOT/'core-strengthening'/tag;output.mkdir(parents=True)
    temporary=TEMP_ROOT/tag;temporary.mkdir(parents=True)
    save(ROOT/'core-strengthening/LATEST.json',{'output':str(output),'temporary':str(temporary)})
    command=[sys.executable,'-B',str(Path(__file__).resolve()),'--worker',
             '--seconds',str(args.seconds),'--conflicts',str(args.conflicts),
             '--replay-conflicts',str(args.replay_conflicts),
             '--output',str(output),'--temporary',str(temporary)]
    started=time.monotonic();timed_out=False
    with (output/'run.log').open('w') as log:
        process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=args.seconds+10)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGTERM)
            try:code=process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    supervisor={'worker_exit_code':code,'timed_out':timed_out,
                'wall_seconds':time.monotonic()-started,'output':str(output),
                'command':command,'source_sha256':digest(Path(__file__))}
    save(output/'supervisor.json',supervisor)
    print(json.dumps(supervisor),flush=True)
    if (output/'result.json').exists():print((output/'result.json').read_text(),flush=True)
    elif code:print((output/'run.log').read_text()[-6000:],flush=True)


if __name__=='__main__':main()
