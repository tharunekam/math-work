"""Translate positive-hint LRAT into explicit, independently checkable binary resolution.

This translator never relies on deleting clauses or validating an external solver result.
A derived row records the conflict clause, live unit reasons and the exact resolvent masks.
"""
import argparse,gzip,json,time,hashlib
from pathlib import Path
class Proof:
 def __init__(self):
  self.rows={};self.sources={};self.base=0;self.empty=None;self.maxvar=0;self.stats={}
 def literals(self,lits):
  p=n=0
  for q in lits:
   assert q
   self.maxvar=max(self.maxvar,abs(q))
   if q>0:p|=1<<q
   else:n|=1<<-q
  return p,n
 def cnf(self,file):
  for l in file.read_text().splitlines():
   if not l or l.startswith(('p','c')):continue
   nums=list(map(int,l.split()));assert nums.pop()==0
   self.base+=1;self.rows[self.base]=self.literals(nums)
 def add(self,k,target,refs):
  pos,neg=target
  assigned_yes,assigned_no=neg,pos
  assert not assigned_yes&assigned_no
  units=[];conflict=None
  for rid in refs:
   assert rid>0
   p,n=self.rows[rid]
   if p&assigned_yes or n&assigned_no:continue
   yp=p&~assigned_no;np=n&~assigned_yes
   if not yp|np:conflict=rid;break
   assert not yp or not np,(k,rid,'two signs')
   bit=yp|np
   assert bit&(bit-1)==0,(k,rid,'two units')
   if yp:assigned_yes|=bit
   else:assigned_no|=bit
   units.append((bit, bool(yp),rid))
  assert conflict is not None,k
  a,b=self.rows[conflict];trail=[]
  for bit,pol,rid in reversed(units):
   p,n=self.rows[rid]
   if pol:
    if not b&bit:continue
    a=(p&~bit)|a;b=n|(b&~bit)
   else:
    if not a&bit:continue
    a=(a&~bit)|p;b=b|(n&~bit)
   trail.append((bit.bit_length()-1 if pol else 1-bit.bit_length(),rid))
  assert not a&~pos and not b&~neg,(k,'invalid weakening')
  self.rows[k]=(a,b);self.sources[k]=(conflict,trail)
  if not a|b:self.empty=k
 def trace(self,file):
  with gzip.open(file,'rt') as f:
   for line in f:
    if self.empty is not None:break
    vals=line.split()
    if not vals or not vals[0].isdigit() or len(vals)<3 or vals[1]=='d':continue
    vals=list(map(int,vals));assert vals.pop()==0
    divider=vals.index(0);self.add(vals[0],self.literals(vals[1:divider]),vals[divider+1:])
  assert self.empty is not None
 def reachable(self):
  seen=set();stack=[self.empty]
  while stack:
   j=stack.pop()
   if j in seen:continue
   seen.add(j)
   if j in self.sources:
    c,t=self.sources[j];stack.append(c);stack.extend(r for p,r in t)
  return sorted(seen)
 def manifest(self):
  live=self.reachable();derived=[i for i in live if i in self.sources]
  return dict(base_inputs=self.base,learned_seen=len(self.sources),used_initial=len(live)-len(derived),
              used_learned=len(derived),resolution_steps=sum(len(self.sources[i][1]) for i in derived),
              max_clause_id=self.empty,variables=self.maxvar,
              max_steps=max((len(self.sources[i][1]) for i in derived),default=0))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path);p.add_argument('out',type=Path)
 a=p.parse_args();f=Proof();f.cnf(a.cnf);f.trace(a.lrat);result=f.manifest()
 result['inputs']={z.name:hashlib.sha256(z.read_bytes()).hexdigest() for z in (a.cnf,a.lrat)}
 a.out.write_text(json.dumps(result,indent=2)+'\n');print(result)
