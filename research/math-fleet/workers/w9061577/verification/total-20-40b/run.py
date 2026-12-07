import concurrent.futures,datetime,hashlib,json,os,pathlib,re,subprocess,sys,tempfile,time
from pathlib import Path
exe=Path(sys.argv[1]);r=Path('/workspaces/w9061574');ref='research/math-fleet/w9061577';local=Path.cwd();H=256_000_000_000
assert hashlib.sha256(exe.read_bytes()).hexdigest()=='b95fdb56f9d847fe7665981a4ae33f6406be3733e420b81752affac5fac751be'
def git(*args,cwd=r):
 return subprocess.run(['git',*args],cwd=cwd,check=True,capture_output=True,text=True).stdout.strip()
def push(files,label):
 tmp=Path(tempfile.mkdtemp()); snap='refs/fleet-snapshot/'+tmp.name
 git('fetch','-q','--no-write-fetch-head','--refmap=','origin',ref+':'+snap);wt=tmp/'w';git('worktree','add','--detach','-q',str(wt),snap)
 dest=wt/'research/math-fleet/workers/w9061577/verification/total-20-40b';dest.mkdir(exist_ok=True,parents=True)
 for f in files:(dest/f.name).write_bytes(f.read_bytes())
 git('add',str(dest),cwd=wt)
 if subprocess.run(['git','diff','--cached','--quiet'],cwd=wt).returncode==1:
  git('commit','-qm','OEIS A000330: '+label+' (0 sorry added)',cwd=wt)
  for retry in range(12):
   p=subprocess.run(['git','push','-q','origin','HEAD:refs/heads/'+ref],cwd=wt)
   if p.returncode==0:break
   git('fetch','-q','--refmap=','origin',ref,cwd=wt);git('rebase','FETCH_HEAD',cwd=wt)
  else:raise RuntimeError('checkpoint push')
 git('worktree','remove',str(wt))
def run(job):
 lo,hi,begin,end=job;p=local/'chunks'/f'{lo}_{hi}_{begin}_{end}.json'
 if p.exists():return json.loads(p.read_text())
 argv=[str(exe),'--total','8782',str(lo),str(hi),str(H),str(begin),str(end)]
 start=time.monotonic();x=subprocess.run(['nice','-n','12',*argv],capture_output=True,text=True,check=True)
 lines=x.stdout.splitlines();stat=[l for l in lines if l.startswith('total 8782 ')];assert len(stat)==1,lines
 f=stat[0].split();assert list(map(int,f[2:6]))==[begin,end,lo,hi]
 counts={k:int(v) for k,v in (z.split('=') for z in f[6:])};assert counts['excludedHeight']==H and counts['unsignedJ']==end-begin+1
 o=dict(argv=argv,exit=0,seconds=round(time.monotonic()-start,3),stdout=x.stdout,sha256=hashlib.sha256(x.stdout.encode()).hexdigest())
 tmp=p.with_suffix('.part');tmp.write_text(json.dumps(o)+'\n');tmp.replace(p)
 if counts['witnesses']:
  for line in lines:
   if line.startswith('witness '):
    abc=list(map(int,line.split()[1:4]));assert sum(z*(z+1)*(2*z+1)//6 for z in abc)==8782
    (local/'WITNESS.json').write_text(json.dumps({'abc':abc,'record':o},indent=2)+'\n')
  assert (local/'WITNESS.json').exists()
 return o
def main():
 (local/'provenance.json').write_text(json.dumps({'executable_sha256':hashlib.sha256(exe.read_bytes()).hexdigest(),'height':H,'prerequisite_height_commit':'35e8a7f073df12fcaaa942930fb07211bf355278','lower_total_exclusion':'b59eacfc3c70ac172b63426512e526203de64cdd','source_problem':8782,'coordinates':'signed integer arguments'},indent=2)+'\n')
 push([local/'provenance.json',local/'run.py'],'pin resumable total search from 20 to 40 billion')
 for upper in range(22_000_000_000,40_000_000_001,2_000_000_000):
  lower=upper-1_999_999_999;cap=(upper**3+210768)//(6*H*(H-3*upper//2)); block=80000
  jobs=[(lower,upper,j,min(j+block-1,cap)) for j in range(1,cap+1,block)]
  receipts=[];clock=time.monotonic();first=1
  with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
   for job,row in zip(jobs,pool.map(run,jobs)):
    receipts.append(row)
    wit=local/'WITNESS.json'
    if wit.exists():push([wit],'verify candidate witness for 8782');print('WITNESS',flush=True);return
    if time.monotonic()-clock>900 or job==jobs[-1]:
     out=local/f'{lower}_{upper}_{first}_{job[3]}.jsonl';out.write_text(''.join(json.dumps(i)+'\n' for i in receipts));push([out],f'verify total interval {lower}..{upper}, pair indices {first}..{job[3]}');first=job[3]+1;receipts=[];clock=time.monotonic()
  print('complete',lower,upper,cap,len(jobs),flush=True)
if __name__=='__main__':main()
