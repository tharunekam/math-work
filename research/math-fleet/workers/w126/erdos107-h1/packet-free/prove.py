"""Build and independently replay a packet-free refutation of the 16-point H1 chain conditions."""
import argparse,gzip,hashlib,importlib.util,json,os,subprocess,tempfile
from pathlib import Path

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('encoder',type=Path);parser.add_argument('cadical',type=Path)
    parser.add_argument('lrat_check',type=Path);parser.add_argument('output',type=Path)
    args=parser.parse_args()
    spec=importlib.util.spec_from_file_location('geometry',args.encoder)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    variables,full=mod.instance()
    rows=[c for k,c in full if k[0]!='packet']
    if len(variables)!=1040 or len(full)!=35751 or len(rows)!=21191:raise ValueError('wrong geometric universe')
    cnf=('p cnf %d %d\n'%(len(variables),len(rows))+''.join(' '.join(map(str,c))+' 0\n' for c in rows)).encode()
    with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
        inp=Path(tmp)/'packet-free.cnf';inp.write_bytes(cnf)
        solver_argv=[str(args.cadical.resolve()),'--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary','-q',str(inp),'/dev/stdout']
        with subprocess.Popen(solver_argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as solver, \
             subprocess.Popen([str(args.lrat_check.resolve()),str(inp),'/dev/stdin'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as checker, \
             args.output.open('wb') as packed,gzip.GzipFile(filename='',mode='wb',fileobj=packed,mtime=0) as compressed:
            digest=hashlib.sha256();added=deleted=0;empty=False
            for line in solver.stdout:
                if not line[:1].isdigit():continue
                f=line.split()
                if len(f)<3:raise ValueError('truncated LRAT row')
                if f[1]==b'd':deleted+=1
                else:
                    added+=1
                    if f[1]==b'0':empty=True
                checker.stdin.write(line);compressed.write(line);digest.update(line)
            checker.stdin.close()
            if solver.wait()!=20:raise RuntimeError(solver.stderr.read()[-700:])
            chkout=checker.stdout.read().decode();chkerr=checker.stderr.read().decode()
            if checker.wait()!=0 or 'c VERIFIED' not in chkout.splitlines() or 'WARNING' in chkout or not empty:
                raise RuntimeError(chkout[-500:]+chkerr[-500:])
    print(json.dumps({'variables':len(variables),'input_clauses':len(rows),'removed_packet_clauses':len(full)-len(rows),
          'source_sha256':hashlib.sha256(args.encoder.read_bytes()).hexdigest(),'cnf_sha256':hashlib.sha256(cnf).hexdigest(),
          'solver_flags':solver_argv[1:-2],'solver_exit':20,'added_rows':added,'deletion_commands':deleted,
          'saw_empty_clause':empty,'lrat_sha256':digest.hexdigest(),'lrat_gzip_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
          'gzip_bytes':args.output.stat().st_size,'checker_exit':0,'checker_stdout':chkout,'checker_stderr':chkerr},indent=2))
if __name__=='__main__':main()
