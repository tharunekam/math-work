"""Build the exact finite instance and check the solver's complete LRAT directly in memory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import importlib.util

def encode(encoder, retained, opposite=False):
    spec = importlib.util.spec_from_file_location("geometry", encoder)
    geom = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geom)
    variables, original=geom.instance()
    units=[(key,clause) for key,clause in original if key[0]=='unit']
    if len(units)!=7 or tuple(row[0][1:] for row in units)!=geom.FIXED:
        raise ValueError('Unexpected seven fixed signs')
    keep={units[i][0] for i in retained}
    rows=[(-c[0],) if opposite and k in keep else c for k,c in original if k[0]!='unit' or k in keep]
    data=(f'p cnf {len(variables)} {len(rows)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in rows)).encode()
    signs = [list(units[i][0][1:]) for i in retained]
    if opposite:
        for sign in signs:
            sign[-1] = not sign[-1]
    return data, signs



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("encoder","solver","checker"):
        parser.add_argument(name,type=Path)
    parser.add_argument("indices",type=int,nargs="*")
    parser.add_argument('--opposite',action='store_true',help='reverse the polarity of every retained sign')
    args=parser.parse_args()
    if args.indices!=sorted(set(args.indices)) or any(i not in range(7) for i in args.indices):
        raise ValueError("Use increasing distinct sign indices from zero to six")
    data,signs=encode(args.encoder,args.indices,args.opposite)
    # Each child opens this read-only path separately. No shared file cursor.
    fd=os.memfd_create("finite.cnf");os.write(fd,data)
    formula=f"/proc/self/fd/{fd}"
    solver_args=[str(args.solver.resolve()),'--lrat','--no-binary','-q',formula,'/dev/stdout']
    checker_args=[str(args.checker.resolve()),formula,'/dev/stdin']
    try:
        with subprocess.Popen(solver_args,pass_fds=(fd,),stdout=subprocess.PIPE,stderr=subprocess.PIPE) as solver, \
             subprocess.Popen(checker_args,pass_fds=(fd,),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as checker:
            additions=deletions=proof_bytes=0;empty=False;trace=hashlib.sha256()
            for line in solver.stdout:
                if not line[:1].isdigit():continue
                row=line.split()
                if row[1]==b'd':deletions+=1
                else:
                    additions+=1
                    empty|=row[1]==b'0'
                trace.update(line);proof_bytes+=len(line);checker.stdin.write(line)
            checker.stdin.close();status=solver.wait();out=checker.stdout.read().decode()
            err=checker.stderr.read().decode();checked=checker.wait()
            if status!=20 or checked!=0 or 'c VERIFIED' not in out.splitlines() or 'WARNING' in out or err or not empty:
                raise RuntimeError((status,checked,out,err,solver.stderr.read().decode()))
    finally:
        os.close(fd)
    print(json.dumps(dict(retained_signs=signs,retained_indices=args.indices,cnf_header=data.splitlines()[0].decode(),
        cnf_sha256=hashlib.sha256(data).hexdigest(),encoder_sha256=hashlib.sha256(args.encoder.read_bytes()).hexdigest(),
        solver_command=solver_args[1:],checker_command=checker_args[1:],solver_exit=status,checker_exit=checked,
        additions=additions,deletions=deletions,final_empty=empty,trace_bytes=proof_bytes,
        trace_sha256=trace.hexdigest(),checker_stdout=out,checker_stderr=err),indent=2))

if __name__=='__main__':main()
