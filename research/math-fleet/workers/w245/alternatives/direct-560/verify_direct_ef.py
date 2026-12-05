"""Independently decode a W245 Elias–Fano direct source and check its emitted LRAT."""
from pathlib import Path
import gzip,hashlib,json,os,re,subprocess,sys
from collections import Counter
root=Path(__file__).resolve().parents[1];sdir=root/'solver'
support=root/'render/support'
pool=root/'render1040/w140/alternatives/rule-pool-8/reproduce'
sys.path[:0]=[str(support),str(pool)]
from verify_payload import unpack_table,decode_original
from case_spec import CaseSpec
from finite_case import generate
from verify import learned_rows
from inputs import chunks
def digest(b):return hashlib.sha256(b).hexdigest()
def memfile(name):
 fd=os.memfd_create(name);return fd,Path('/proc/self/fd/'+str(fd))
def main():
 file=Path(sys.argv[1]);source=file.read_text()
 case=CaseSpec.load(root/'render/H2.json')
 b=int(re.search(r'private abbrev batch := checkRows original learned hints (\d+) \d+',source)[1])
 fuel=int(re.search(r'private abbrev batch := checkRows original learned hints \d+ (\d+)',source)[1])
 rows=1+int(re.search(r'have hz : learned (\d+) = \(0,0\)',source)[1])
 group=int(re.search(r'getPool \(ci / (\d+)\)',source)[1]);limit=int(re.search(r'recoverRefs (\d+) \(c.2,c.1\)',source)[1])
 efbudget=int(re.search(r'readPoolBits w (\d+) \(v >>>',source)[1]);lookup=unpack_table(source,'originalTable')
 original_cnf=[tuple(row) for _,_,row in generate(case)]
 dictionary={frozenset(c):i+1 for i,c in enumerate(original_cnf)}
 orig=[tuple(decode_original(lookup(i),case.anchors)) for i in range(b)]
 ids=[dictionary[frozenset(c)] for c in orig]
 if len(set(ids))!=b: raise ValueError('duplicate selected base row')
 learned=[[((v//2)+1)*(1 if v%2 else -1) for v in r] for r in learned_rows(source,rows)]
 if learned[-1] or any(not r for r in learned[:-1]):raise ValueError('final empty clause missing')
 pools=[]
 for packed in chunks(source,'antecedents',(rows+group-1)//group,32):
  width=packed&15;count=(packed>>4)&1023;hi=packed>>(14+width*count);low=(packed>>14)%(1<<(width*count))
  if hi.bit_length()>efbudget: raise ValueError('EF fuel mismatch')
  selection=[];j=0
  for t in range(hi.bit_length()):
   if (hi>>t)&1:
    selection.append(((t-j)<<width)+((low>>(j*width))%(1<<width)))
    j+=1
  if len(selection)!=count or selection!=sorted(set(selection)):raise ValueError('EF payload')
  pools.append(selection)
 ids.extend(range(len(original_cnf)+1,len(original_cnf)+rows+1))
 clauses=orig+learned
 masks=[(sum(1<<(v-1) for v in c if v>0),sum(1<<(-v-1) for v in c if v<0)) for c in clauses]
 refcount=checks=sweeps=0;cnf_fd,cnf=memfile('W245-full-W116-geometry');pf,lrat=memfile('W245-direct-ordered-LRAT')
 with cnf.open('w') as out:
  print('p cnf',560,len(original_cnf),file=out)
  for c in original_cnf: print(*c,0,file=out)
 with lrat.open('w') as out:
  for i,c in enumerate(learned):
   row=b+i
   tmask,fmask=masks[row][1],masks[row][0]
   work=[j for j in reversed(pools[i//group]) if j<row]; used=[]
   for turn in range(1,limit+1):
    begin=(tmask,fmask);rest=[];done=False
    for j in work:
     checks+=1;p,n=masks[j]
     if (p&tmask) or (n&fmask):continue
     open_p=p&~fmask;open_n=n&~tmask
     if open_p==open_n==0:used.append(j);done=True;break
     if open_n==0 and (open_p & (open_p-1))==0:
      used.append(j);tmask|=open_p
     elif open_p==0 and (open_n & (open_n-1))==0:
      used.append(j);fmask|=open_n
     else:rest.append(j)
    if done:break
    if begin==(tmask,fmask): raise ValueError(('failed resolution',i,turn))
    work=list(reversed(rest))
   else:raise ValueError('sweep bound exhausted')
   if len(used)>fuel:raise ValueError('RUP replay fuel insufficient')
   sweeps=max(sweeps,turn); refcount+=len(used)
   print(ids[row],*c,0,*(ids[h] for h in used),0,file=out)
 checker=sdir/'lrat-check'; proc=subprocess.run([str(checker),str(cnf),str(lrat)],pass_fds=(cnf_fd,pf),capture_output=True,text=True)
 if proc.returncode or 'c VERIFIED' not in proc.stdout.splitlines():raise ValueError(proc.stderr+' '+proc.stdout)
 receipt=dict(source_sha256=digest(file.read_bytes()),source_bytes=file.stat().st_size,prerequisite_git_blob='fed3527ea7c3182327813dc1d80cbc78b6fcfbeb',
   branch_case_sha256=digest((root/'render/H2.json').read_bytes()),cnf_sha256=digest(cnf.read_bytes()),source_geometric_rows=b,source_learned_rows=rows,
   full_geometric_universe=len(original_cnf),exact_reference_count=refcount,actual_candidate_scans=checks,max_sweeps=sweeps,proof_hints_fuel=fuel,
   independently_renumbered_lrat_sha256=digest(lrat.read_bytes()),checker_sha256=digest(checker.read_bytes()),checker_exit=proc.returncode,
   checker_stdout=proc.stdout,static_lint=json.loads((root/'direct-ef-lint/lint.json').read_text()),canonical_catalog_git_blob='a9ce8999fa8f93813d0477e74a15f82f63133996',
   canonical_linter_git_blob='1de1860775096b64aa201a05483e73a5b8309d61',kernel_status='Awaiting pinned stock Lean check')
 Path(sys.argv[2]).write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps(receipt))
if __name__=='__main__': main()
