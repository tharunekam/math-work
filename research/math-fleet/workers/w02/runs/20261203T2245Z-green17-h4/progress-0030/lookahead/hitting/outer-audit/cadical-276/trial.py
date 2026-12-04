"""Run an exact original-H4 outer cube with bounded binary LRAT capture."""
from pathlib import Path
import hashlib,json,os,subprocess,time,zlib
here=Path(__file__).resolve().parent
hit=here.parent.parent
solver=Path('/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical')
original=hit.parent.parent/'certificate/h4.cnf'
cube=list(map(int,(hit/'root-tail/cube-276.txt').read_text().split()))
assert cube==list(range(-262,-276,-1))+[276]
record=original.read_bytes()
assert hashlib.sha256(record).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
header,remainder=record.split(b'\n',1)
formula=here/'conditioned.cnf'
formula.write_bytes(b'p cnf 278 21617\n'+remainder+''.join(f'{v} 0\n' for v in cube).encode())
fifo=here/'proof.pipe'
if fifo.exists():fifo.unlink()
os.mkfifo(fifo)
t=time.monotonic();args=[str(solver),'--lrat','--binary','-t','120',str(formula),str(fifo)]
maximum=64*1024**2;received=stored=0;stream=hashlib.sha256();complete_capture=True
capfile=here/'candidate.lrat.gz';z=zlib.compressobj(1,zlib.DEFLATED,31)
with (here/'run.log').open('w') as log:
    proc=subprocess.Popen(args,stdout=log,stderr=subprocess.STDOUT)
    with fifo.open('rb') as pipe,capfile.open('wb') as dump:
        while buf:=pipe.read(1024**2):
            received+=len(buf);stream.update(buf)
            if complete_capture:
                piece=z.compress(buf)
                if stored+len(piece)>maximum:complete_capture=False
                else:dump.write(piece);stored+=len(piece)
        if complete_capture:
            last=z.flush()
            if stored+len(last)<=maximum:dump.write(last);stored+=len(last)
            else:complete_capture=False
    ret=proc.wait()
fifo.unlink()
# Incomplete/full UNKNOWN traces are measurements. Retain a proof file only for a complete refutation.
if ret!=20 or not complete_capture:capfile.unlink()
res={'command':args[1:-2]+['conditioned.cnf','proof.pipe'],'original_sha256':hashlib.sha256(record).hexdigest(),
     'exact_raw_cube':cube,'base_and_cube_sha256':hashlib.sha256(formula.read_bytes()).hexdigest(),
     'solver_sha256':hashlib.sha256(solver.read_bytes()).hexdigest(),'seconds':time.monotonic()-t,
     'exit':ret,'solver_status':{0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(ret,'ERROR'),
     'binary_LRAT_stream_bytes':received,'stream_sha256':stream.hexdigest(),
     'capture_gzip_limit':maximum,'capture_complete':complete_capture,'capture_bytes_before_limit_or_end':stored,
     'full_refutation_saved':capfile.exists()}
(here/'report.json').write_text(json.dumps(res,indent=2)+'\n')
print(res)
