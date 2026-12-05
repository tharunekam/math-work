"""Generate hard RUP rows for supported geometric implicates on the original W386 database."""
import json,time,sys,hashlib,subprocess,re
from pathlib import Path
from prime_clauses import generate,solver
Q=Path(__file__).resolve().parent
def derive():
 v,clauses,goals,_=generate(2);db=[None]+[list(c) for c in clauses]
 def litidx(z):return 2*abs(z)+(z<0)
 watches=[[] for _ in range(2*len(v)+2)];units=[]
 def add(i):
  c=db[i]
  if len(c)==1:units.append(i)
  else:
   watches[litidx(c[0])].append(i);watches[litidx(c[1])].append(i)
 for i in range(1,len(db)):add(i)
 def verify(goal):
  vals=[0]*(len(v)+1);why={};queue=[];logging=[]
  def status(l):return vals[abs(l)]*(1 if l>0 else -1)
  def setl(l,id):vals[abs(l)]=(1 if l>0 else -1);why[abs(l)]=id;queue.append(l)
  for x in goal:setl(-x,0)
  conflict=0
  for id in units:
   lit=db[id][0];s=status(lit)
   if s<0:conflict=id;break
   if not s:setl(lit,id);logging.append(id)
  pos=0
  while not conflict and pos<len(queue):
   new=queue[pos];pos+=1;wv=watches[litidx(-new)];i=0
   while i<len(wv):
    id=wv[i];row=db[id]
    if row[0]==-new:row[0],row[1]=row[1],row[0]
    if row[1]!=-new:raise ValueError((id,new,row))
    if status(row[0])>0:i+=1;continue
    target=next((c for c in range(2,len(row)) if status(row[c])>=0),None)
    if target is not None:
     row[1],row[target]=row[target],row[1];wv[i]=wv[-1];wv.pop();watches[litidx(row[1])].append(id);continue
    if status(row[0])<0:conflict=id;break
    setl(row[0],id);logging.append(id);i+=1
  if not conflict:return None
  used=set();todo=[conflict]
  while todo:
   i=todo.pop()
   if i in used:continue
   used.add(i)
   for l in db[i]:
    if status(l)<0 and why[abs(l)] and why[abs(l)]!=i:todo.append(why[abs(l)])
  return [i for i in logging if i in used]+[conflict]
 out=[];failed=[];start=time.monotonic()
 for g in sorted(goals,key=lambda c:(len(c),c)):
  h=verify(g)
  if not h:failed.append(g);continue
  db.append(list(g));ix=len(db)-1;add(ix);out.append((ix,g,h))
 # Independent replay on untouched signed literal sets with exactly the retained ordered hints.
 replay={i+1:c for i,c in enumerate(clauses)}
 for ix,g,h in out:
  assigned={-l for l in g}
  for j,ci in enumerate(h):
   c=replay[ci];assert not any(l in assigned for l in c);unset=[l for l in c if -l not in assigned]
   if j==len(h)-1:assert not unset
   else:assert len(unset)==1;assigned.add(unset[0])
  replay[ix]=g
 record={'base':len(clauses),'possible':len(goals),'rup':len(out),'failed':len(failed),'hints':sum(len(z[2]) for z in out),'seconds':round(time.monotonic()-start,2)};print(record,flush=True);(Q/'anchored-rup-report.json').write_text(json.dumps(record,indent=2)+'\n');(Q/'anchored-rup.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 raw=(f'p cnf {len(v)} {len(clauses)+len(out)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in [*clauses,*[x[1] for x in out]])).encode();return raw
if __name__=='__main__':
 data=derive();t=time.monotonic();p=subprocess.run(['nice','-n','7',solver(),'--plain','--stabilizeonly','--no-chrono','-t','120','-c','65000'],input=data,capture_output=True);h=re.search(rb'(?m)^c conflicts:\s*(\d+)',p.stdout);record={'exit':p.returncode,'conflicts':int(h[1]) if h else None,'elapsed':round(time.monotonic()-t,2),'sha256':hashlib.sha256(data).hexdigest()};(Q/'anchored-rup-solve.json').write_text(json.dumps(record,indent=2)+'\n');print(record,flush=True)

