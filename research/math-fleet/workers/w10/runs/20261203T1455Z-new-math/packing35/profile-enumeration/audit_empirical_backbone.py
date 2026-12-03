"""Test empirical units against the full augmented CNF, without profile blocks."""
from collections import Counter
from datetime import datetime, timezone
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
SAMPLE=ROOT/'20261203T163507Z'


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path,data):
    temp=path.with_suffix(path.suffix+'.new')
    temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(path)


def worker(args):
    output=Path(args.output);started=time.monotonic();deadline=started+args.seconds
    source=json.loads((SAMPLE/'result.json').read_text())
    witnesses=SAMPLE/'witnesses.jsonl.gz'
    assert sha(witnesses)==source['artifacts_sha256']['witnesses.jsonl.gz']
    ids=source['shared_projection_variables'];counts=Counter();count=0
    with gzip.open(witnesses,'rt') as stream:
        for line in stream:
            row=json.loads(line);projection=row['complete_shared_assignment']
            assert [abs(v) for v in projection]==ids
            counts.update(v for v in projection if v>0);count+=1
    assert count==2000
    candidates=[{'variable':v,'hypothesized_unit':v if counts[v]==count else -v,
                 'empirical_true_count':counts[v]} for v in ids if counts[v] in (0,count)]
    report={'started_at_utc':datetime.now(timezone.utc).isoformat(),
            'sample_witness_sha256':sha(witnesses),'sample_profiles':count,
            'candidate_count':len(candidates),'candidates':candidates,
            'no_profile_blocking_clauses':True,'primary_solver':'cadical300',
            'independent_solver':'minisat22','conflict_budget_per_call':args.conflicts,
            'results':[],'ready_units':[],'full_root_accepted':False,
            'formal_proof_certificate_available':False}
    save(output/'input.json',report)
    if not candidates:
        report.update(status='NO_EMPIRICAL_BACKBONE_CANDIDATES',elapsed_seconds=time.monotonic()-started)
        save(output/'result.json',report);print(json.dumps(report),flush=True);return
    sys.path.insert(0,'/tmp/w10-180210011b6a-packing/python-sat')
    sys.path.insert(0,str(ROOT.parent/'strategy'));sys.dont_write_bytecode=True
    from pysat.formula import CNF
    from pysat.solvers import Solver
    import quadrant_oracle as original
    from enumerate_nw17 import verify_geometry
    input_path=Path(source['augmented_cnf'])
    assert sha(input_path)==source['augmented_cnf_sha256']
    cnf=CNF(from_file=str(input_path))
    assert cnf.nv==13104 and len(cnf.clauses)==58696==source['clauses']
    model=original.interface.build()
    shell=object.__new__(original.QuadrantOracle);shell.model=model
    part=shell._build(0)
    assert part['cnf_sha256']==source['base_oracle_cnf_sha256']
    assert part['interface_ids']==ids
    report.update(augmented_cnf_sha256=sha(input_path),variables=cnf.nv,clauses=len(cnf.clauses),
                  source_sha256={name:sha(ROOT.parent/'strategy'/name) for name in
                                 ['quadrant_oracle.py','interface_model.py','signed_model.py']})
    def limited(solver,assumption):
        if time.monotonic()>=deadline:return 'UNKNOWN_TIME_LIMIT',None,0
        solver.conf_budget(args.conflicts);start=time.monotonic()
        value=solver.solve_limited(assumptions=[assumption])
        status='UNKNOWN' if value is None else 'SAT' if value else 'UNSAT'
        core=solver.get_core() if value is False else None
        if core is not None:assert core==[assumption]
        return status,core,time.monotonic()-start
    with Solver(name='cadical300',bootstrap_with=cnf.clauses,use_timer=True) as primary, \
         Solver(name='minisat22',bootstrap_with=cnf.clauses,use_timer=True) as verifier, \
         gzip.open(output/'counterexamples.jsonl.gz','wt',compresslevel=1) as counterexamples:
        primary.configure({'seed':0})
        for candidate in candidates:
            variable=candidate['variable'];assumption=-candidate['hypothesized_unit']
            status,core,elapsed=limited(primary,assumption)
            row=dict(candidate,assumption=assumption,primary_status=status,primary_seconds=elapsed,
                     tile=model['tiles'][variable-1],ready=False)
            if status=='SAT':
                assignment=primary.get_model();signed=set(assignment)
                assert assumption in signed
                assert all(any(lit in signed for lit in clause) for clause in cnf.clauses)
                projection=[v if v in signed else -v for v in ids]
                witness=verify_geometry(part,model,assignment,projection)
                witness.update(counterexample_to_unit=candidate['hypothesized_unit'],full_sat_assignment=assignment)
                counterexamples.write(json.dumps(witness,separators=(',',':'))+'\n')
                row.update(empirical_candidate_refuted=True,counterexample_geometry_checked=True,
                           counterexample_pattern=witness['selected_pattern']['catalog_index'])
            elif status=='UNSAT':
                other,other_core,other_elapsed=limited(verifier,assumption)
                row.update(independent_status=other,independent_seconds=other_elapsed,core=core)
                if other=='SAT':raise AssertionError('Independent solver disagreement on unit consequence')
                if other=='UNSAT':
                    row['ready']=True
                    report['ready_units'].append({'clause':[candidate['hypothesized_unit']],
                        'quadrant':0,'tile':row['tile'],'primary_status':'UNSAT','independent_status':'UNSAT',
                        'augmented_cnf_sha256':source['augmented_cnf_sha256'],
                        'scope':'Exactly three catalogued NW holes and globally disjoint full shared footprints',
                        'formal_proof_certificate_available':False})
            report['results'].append(row)
            save(output/'progress.json',report);print(json.dumps(row),flush=True)
        report['primary_accum_stats']=primary.accum_stats()
        report['independent_accum_stats']=verifier.accum_stats()
    report.update(status='COMPLETED_BOUNDED_UNIT_AUDIT',elapsed_seconds=time.monotonic()-started,
                  finished_at_utc=datetime.now(timezone.utc).isoformat(),
                  counterexamples_sha256=sha(output/'counterexamples.jsonl.gz'),
                  no_empirical_inference_used_as_a_clause=True)
    save(output/'result.json',report);print(json.dumps(report,indent=2),flush=True)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--worker',action='store_true')
    parser.add_argument('--seconds',type=float,default=110);parser.add_argument('--conflicts',type=int,default=20000)
    parser.add_argument('--output');args=parser.parse_args()
    if args.worker:worker(args);return
    output=ROOT/('backbone-'+datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'));output.mkdir()
    save(ROOT/'BACKBONE_LATEST.json',{'output':str(output)})
    command=[sys.executable,'-B',str(Path(__file__).resolve()),'--worker',
             '--seconds',str(args.seconds),'--conflicts',str(args.conflicts),'--output',str(output)]
    started=time.monotonic();timed_out=False
    with (output/'run.log').open('w') as log:
        process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=args.seconds+10)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGTERM)
            try:code=process.wait(timeout=3)
            except subprocess.TimeoutExpired:os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    record={'worker_exit_code':code,'timed_out':timed_out,'elapsed_seconds':time.monotonic()-started,
            'output':str(output),'command':command,'script_sha256':sha(Path(__file__))}
    save(output/'supervisor.json',record);print(json.dumps(record),flush=True)
    if (output/'result.json').exists():print((output/'result.json').read_text(),flush=True)
    elif code:print((output/'run.log').read_text()[-5000:],flush=True)


if __name__=='__main__':main()
