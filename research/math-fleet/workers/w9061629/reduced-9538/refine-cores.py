"""Validate reductions of the exact order-type CNF while retaining original clause IDs."""
from collections import Counter
from pathlib import Path
import gzip,hashlib,json,os,re,subprocess,time

root=Path(__file__).resolve().parent
formula=root/'registered.cnf'
assert hashlib.sha256(formula.read_bytes()).hexdigest()=='a77c8b7d8e37f9bf509527e98464a37e901bd70529ac1147704305743bfab264'
def parse(data):
 lines=data.decode().splitlines()
 head=next(x for x in lines if x.startswith('p cnf ')); _,_,vs,rs=head.split()
 clauses=[tuple(map(int,l.split()[:-1]))for l in lines if l and l[0]not in 'cp']
 assert int(vs)==1925 and len(clauses)==int(rs)
 assert all(x and len(set(map(abs,x)))==len(x)for x in clauses)
 return clauses
original=parse(formula.read_bytes())
key=lambda c:tuple(sorted(c))
source={key(c):i for i,c in enumerate(original)}
assert len(source)==len(original)
def get_ids(data):
 ids=sorted(source[key(c)] for c in parse(data))
 assert len(ids)==len(set(ids))
 return ids
def mask(ids):return sum(1<<i for i in ids)
def evidence(ids):
 n=mask(ids)
 return {'clauses':len(ids),'selection_little_endian_hex':n.to_bytes((len(original)+7)//8,'little').hex(),
         'selected_indices_sha256':hashlib.sha256(','.join(map(str,ids)).encode()).hexdigest()}
def run(args,fds):
 t=time.monotonic()
 p=subprocess.run(args,pass_fds=fds,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=500)
 return {'command':args,'seconds':round(time.monotonic()-t,3),'exit':p.returncode,
         'stdout':p.stdout.decode(errors='replace').splitlines(),'stderr':p.stderr.decode(errors='replace').splitlines()}
def bytes_from(fd):
 os.lseek(fd,0,0)
 with os.fdopen(os.dup(fd),'rb')as f:return f.read()
ids=get_ids(gzip.decompress((root/'global-core.gz').read_bytes()))
history=[]
for k in range(1,7):
 f,p,c=(os.memfd_create(n)for n in ['cnf','drat','result'])
 path=lambda fd:'/proc/self/fd/'+str(fd)
 inp=(f'p cnf 1925 {len(ids)}\n'+''.join(' '.join(map(str,original[i]))+' 0\n'for i in ids)).encode()
 os.write(f,inp);os.lseek(f,0,0)
 file=root/'selected.cnf';file.write_bytes(inp)
 s=run([str(root/'kissat'),'-q','-f','--time=150',str(file),path(p)],(f,p))
 if s['exit']!=20:print('incomplete',k,s['exit'],s['stderr'],flush=True);break
 os.lseek(f,0,0);os.lseek(p,0,0)
 v=run([str(root/'drat-trim'),str(file),path(p),'-i','-c',path(c),'-t','240'],(f,p,c))
 assert v['exit']==0 and any('s VERIFIED' in x for x in v['stdout']),v
 core=bytes_from(c);new=get_ids(core)
 assert set(new)<=set(ids)
 stage={'stage':k,'input':evidence(ids),'parent_input_sha256':hashlib.sha256(inp).hexdigest(),'output':evidence(new),'output_dimacs_sha256':hashlib.sha256(core).hexdigest(),'proof_sha256':hashlib.sha256(bytes_from(p)).hexdigest(),'solver':s,'independent_check':v}
 history.append(stage)
 (root/'refined-core-verification.json').write_text(json.dumps(history,indent=2)+'\n')
 (root/'refined-core.gz').write_bytes(gzip.compress(core,mtime=0))
 for fd in (f,p,c):os.close(fd)
 print('verified',k,len(ids),len(new),s['seconds'],v['seconds'],flush=True)
 if len(new)==len(ids):break
 ids=new
