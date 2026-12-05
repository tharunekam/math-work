"""Produce and independently verify an original-variable LRAT refutation under reflection lex constraints."""
import sys,subprocess,time,hashlib,json,gzip
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from lex import build,solver,CERT
sys.path.insert(0,str(CERT));from certify import replay
Q=Path(__file__).resolve().parent
def certify(mode):
 data,_=build(mode); lines=data.decode().splitlines();vn,base=map(int,lines[0].split()[2:]);db={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate(lines[1:],1)};assert len(db)==base;t=time.monotonic();hstat={};end=None;last=base;cmd=[solver(),'--quiet','--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary','-','-'];p=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE);raw=hashlib.sha256()
 def feed():
  with p.stdin as f:f.write(data)
 with ThreadPoolExecutor(1) as pool:
  job=pool.submit(feed)
  for l in p.stdout:
   raw.update(l);w=l.split()
   if len(w)<3 or not w[0].isdigit() or w[1]==b'd':continue
   ns=list(map(int,w));i=ns[0];z=ns.index(0,1);c=tuple(ns[1:z]);hs=ns[z+1:-1];assert i>last and ns[-1]==0 and all(0<j<i for j in hs);last=i;hstat[i]=replay(c,hs,db);db[i]=c
   if not c:end=i
  job.result()
 assert p.wait()==20 and end;todo=[end];needed=set()
 while todo:
  i=todo.pop()
  if i in needed:continue
  needed.add(i);todo.extend(hstat.get(i,()))
 inputs=sorted(i for i in needed if i<=base);steps=sorted(i for i in needed if i>base);archive=Q/(mode+'.lrat.gz');hashraw=hashlib.sha256()
 with archive.open('wb') as f,gzip.GzipFile(fileobj=f,mode='wb',filename='',mtime=0) as gz:
  for i in steps:
   assignment={-l for l in db[i]}
   for j,rid in enumerate(hstat[i]):
    clause=db[rid];assert not any(l in assignment for l in clause);unset=[l for l in clause if -l not in assignment]
    if j==len(hstat[i])-1:assert not unset
    else:assert len(unset)==1;assignment.add(unset[0])
   line=(' '.join(map(str,[i,*db[i],0,*hstat[i],0]))+'\n').encode();gz.write(line);hashraw.update(line)
 report={'mode':mode,'target':mode.split('-')[0],'inputs':len(inputs),'used_extra':sum(i>35750 for i in inputs),'retained':len(steps),'hints':sum(len(hstat[i]) for i in steps),'literals':sum(len(db[i]) for i in steps),'all_checked_rows':len(hstat),'raw_solver_digest':raw.hexdigest(),'cnf_sha256':hashlib.sha256(data).hexdigest(),'base':base,'variables':vn,'empty':end,'complete_positive_rup_replay':True,'gzip_bytes':archive.stat().st_size,'gzip_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'ascii_sha256':hashraw.hexdigest(),'elapsed':round(time.monotonic()-t,2)};(Q/(mode+'-cert.json')).write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)
if __name__=='__main__':
 for m in sys.argv[1:]:certify(m)

