"""Generate, trim, and externally replay the W246 finite certificate without temporary disk storage."""
from argparse import ArgumentParser
from contextlib import ExitStack
from pathlib import Path
import gzip
import hashlib
import importlib.util
import json
import os
import random
import subprocess
import sys
import time
from encoder import instance,TARGET,PINS

def module(name,p):
    spec=importlib.util.spec_from_file_location(name,p)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def main():
    parser=ArgumentParser(description=__doc__)
    for arg in ('encoder','transform','trimmer','solver','checker','output'):
        parser.add_argument(arg,type=Path)
    parser.add_argument('--seed',type=int,default=13)
    parser.add_argument('--options',default='--plain,--stabilizeonly,--no-chrono',
                        help='Comma-separated CaDiCaL options')
    parser.add_argument('--core',type=Path,
                        help='Use the original clauses occurring in this prior compressed trace')
    args=parser.parse_args()
    hash256=lambda b: hashlib.sha256(b).hexdigest()
    assert hash256(args.transform.read_bytes())=='32c40bc47d0cc2bd38a1d68926b5cf186fb0a9d95f5746832bf559d1772f87f4'
    assert hash256(args.trimmer.read_bytes())=='756ed254224fdd70b6ec2bfb5967ce71c94b4779fab5221b53d8e01427c6b4da'
    sys.path.insert(0,str(args.encoder.resolve().parent))
    transform=module('w246_transform',args.transform)
    trimmer=module('w246_trim',args.trimmer)
    variables,rows=instance(args.encoder)
    ident=list(range(1,len(variables)+1))
    shuffle=ident.copy();random.Random(args.seed).shuffle(shuffle)
    inverse=[0]*len(ident)
    for i,k in zip(ident,shuffle):inverse[k-1]=i
    inputs=list(range(1,len(rows)+1))
    if args.core:
        used=set()
        with gzip.open(args.core,'rt') as previous:
            for line in previous:
                numbers=list(map(int,line.split()))
                separator=numbers.index(0,1)
                used.update(h for h in numbers[separator+1:-1] if 1<=h<=len(rows))
        inputs=sorted(used)
        assert inputs
    options=args.options.split(',')
    with ExitStack() as resources:
        def temporary(label):
            fd=os.memfd_create('w246-'+label,flags=0)
            resources.callback(os.close,fd)
            return fd,Path('/proc/self/fd')/str(fd)
        cf,cnf=temporary('input');pf,permuted=temporary('permuted')
        rf,raw=temporary('raw');_,translated=temporary('renumbered');tf,trimmed=temporary('trimmed')
        transform.write_dimacs(cnf,variables,rows,ident)
        transform.write_dimacs(permuted,variables,[rows[i-1] for i in inputs],shuffle)
        cmd=[str(args.solver.resolve()),*options,'-q','--lrat','--no-binary',str(permuted),str(raw)]
        start=time.monotonic()
        result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,pass_fds=(pf,rf))
        assert result.returncode==20,(result.returncode,result.stderr[-1200:])
        transform.restore_variable_ids(raw,translated,inverse,inputs,len(rows))
        trimmer.replay(cnf,translated,trimmed)
        audit=subprocess.run([str(args.checker.resolve()),str(cnf),str(trimmed)],pass_fds=(cf,tf),capture_output=True,text=True)
        assert audit.returncode==0 and 'c VERIFIED' in audit.stdout.splitlines() and 'WARNING' not in audit.stdout
        proof=trimmed.read_bytes();compressed=gzip.compress(proof,compresslevel=9,mtime=0)
        tmp=args.output.with_suffix('.part')
        tmp.write_bytes(compressed);assert gzip.decompress(tmp.read_bytes())==proof
        tmp.replace(args.output)
        rows_used=[];hints=0
        for line in proof.splitlines():
            q=list(map(int,line.split()));idx=q.index(0,1);hints+=len(q[idx+1:-1]);rows_used.append(len(q[1:idx]))
        assert rows_used[-1]==0
        receipt=dict(target=TARGET,pins=PINS,seed=args.seed,solver_options=options,
                     input_clause_count=len(inputs),input_core_sha256=hash256(args.core.read_bytes()) if args.core else None,
                     variables=len(variables),clauses=len(rows),cnf_sha256=hash256(cnf.read_bytes()),
                     solver_exit=result.returncode,learned_clauses=len(rows_used),ordered_hints=hints,
                     trace_sha256=hash256(proof),gzip_sha256=hash256(compressed),compressed_bytes=len(compressed),
                     checker_exit=audit.returncode,checker_stdout=audit.stdout,checker_stderr=audit.stderr,
                     elapsed_seconds=round(time.monotonic()-start,3))
        args.output.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print(json.dumps(receipt),flush=True)
if __name__=='__main__':main()
