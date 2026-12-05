"""Reconstruct the exact registered Lean proof from its independently checked integer trace."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('support',type=Path,help='sparse checkout of math-work at the support revision')
    parser.add_argument('worker',type=Path,help='W250 worker directory containing replay, fast, and certificates')
    parser.add_argument('output',type=Path,help='destination for the exact source and receipt')
    args=parser.parse_args()
    support=args.support.resolve(); worker=args.worker.resolve(); out=args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    inputs=json.loads((worker/'replay/inputs.json').read_bytes())
    for path,expected in inputs['files'].items():
        actual=git_blob((support/path).read_bytes())
        if actual!=expected:raise ValueError(f'{path}: expected {expected}, got {actual}')
    os.chdir(support)
    sys.path.insert(0,str(support/'verification/w138-e107-solver'))
    import solve
    units=tuple(tuple(x) for x in inputs['units'])
    solve.PINS=units;solve.geometric_cnf.FIXED=units
    solve.VARS,solve.ROWS=solve.geometric_cnf.instance()
    trace=worker/'certificates/unsplit-vivified.lrat.gz'
    decompressed=gzip.decompress(trace.read_bytes())
    assert digest(decompressed)==inputs['lrat_sha256']
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp); cnf=tmp/'geometry.cnf'; start=tmp/'original.lrat'; checked=tmp/'checked.lrat'
        solve.dimacs(cnf,list(range(1,len(solve.VARS)+1)))
        assert digest(cnf.read_bytes())==inputs['cnf_sha256']
        start.write_bytes(decompressed)
        solve.replay(cnf,start,checked)
        assert checked.read_bytes()==decompressed
        from GeometryWriter import write_geometry
        core=tmp/'Geometry.lean'
        counts=write_geometry(trace,units,inputs['problem'],core)
        suffix=(worker/'replay/DirectSuffix.lean').read_bytes()
        assert git_blob(suffix)==inputs['suffix_blob'] and digest(suffix)==inputs['suffix_sha256']
        generated=core.read_bytes()+b'\n'+suffix
    target='proofs/'+inputs['problem']+'.lean'
    assert generated==(worker/'fast'/target).read_bytes()
    assert digest(generated)==inputs['source_sha256'] and git_blob(generated)==inputs['source_blob']
    assert len(generated)==inputs['source_bytes']<=524288
    assert (counts['input_rows'],counts['learned_rows'],counts['physical_variables'],counts['hint_references'])==(
        inputs['input_rows'],inputs['learned_rows'],inputs['physical_variables'],inputs['references'])
    (out/'submission.lean').write_bytes(generated)
    record=dict(scope='Exact full CNF and RUP replay, deterministic generation and byte comparison. Lean kernel acceptance is recorded by the independent stock jobs.',
                problem=inputs['problem'],support_revision=inputs['math_work_support'],cnf_sha256=inputs['cnf_sha256'],
                source_sha256=digest(generated),source_blob=git_blob(generated),source_bytes=len(generated),
                input_variables=len(solve.VARS),input_clauses=len(solve.ROWS),**counts)
    (out/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
if __name__=='__main__':
    main()
