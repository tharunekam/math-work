"""Read the generated H2 source, reconstruct every encoded rule and learned clause, regenerate the unit-propagation trace and verify it with the standalone lrat-check C binary."""
import collections,gzip,hashlib,io,json,os,pathlib,re,subprocess,sys
from render_h2 import here,case,solver,cnf,ids,rows,used,base,steps,reasons,clauses,memfile,pool,load,leaf_fuel,split_fuel
from inspect import getsource
verify=load('w245_source_reader',pool/'verify.py')
from inputs import chunks
digest=lambda b:hashlib.sha256(b).hexdigest()
options=json.loads((here/'layout.json').read_text())
src=(here/'candidate.lean').read_bytes()
s=src.decode();g=options['group'];b=len(base)
assert digest(src)==options['source_sha256']
fd,cnfpath=memfile(cnf)
source_rows=verify.rule_rows(s,len(ids),b,cnfpath)
assert source_rows[:b]==rows[:b] and all(sorted(c)==sorted(d) for c,d in zip(source_rows[b:],rows[b:]))
assert source_rows[-1]==[]
phys=[int(x) for x in re.search(r'^def physical : Array Nat := #\[([^\n]*)\]',s,re.M)[1].split(',')]
from geometric_cnf import instance
variables,bulk=instance()
assert phys==[256*a+16*b0+c+4096*(k=='auxiliary') for i in used for k,a,b0,c in [variables[i-1]]]
poolsrc=getsource(verify.decode_pools).replace("if group != 8: raise ValueError('Unexpected subgroup')","if group != %s: raise ValueError('Unexpected subgroup')"%g)
env=dict(vars(verify));exec(poolsrc,env);pools=env['decode_pools'](s,len(steps))
assert pools==[sorted({j for hs in reasons[i:i+g] for j in hs}) for i in range(0,len(reasons),g)]
masks=[sum(1<<v for v in r) for r in source_rows]
recovered=io.StringIO();sweeps=collections.Counter();total_refs=0;total_checks=0
for k,(claim,orig_refs) in enumerate(zip(source_rows[b:],reasons)):
 i=k+b;marks=masks[i];usedrefs=[];opts=[(j,masks[j]) for j in pools[k//g] if j<i]
 for pass_no in range(1,len(used)*2+2):
  before=marks
  for j,word in opts:
   total_checks+=1
   available=word-(word&marks)
   if not available:
    usedrefs.append(j);break
   if not (available&(available-1)):
    implied=1<<((available.bit_length()-1)^1)
    if not marks&implied:
     marks|=implied;usedrefs.append(j)
  else:
   if marks==before:raise ValueError(('stalled',i,pass_no))
   continue
  break
 else:raise ValueError(('fuel',i))
 sweeps[pass_no]+=1;total_refs+=len(usedrefs)
 print(ids[i],*clauses[i],0,*(ids[j] for j in usedrefs),0,file=recovered)
trace_bytes=recovered.getvalue().encode()
fd2,trace_path=memfile(trace_bytes)
proc=subprocess.run([str(solver/'lrat-check'),str(cnfpath),str(trace_path)],pass_fds=(fd,fd2),capture_output=True)
assert proc.returncode==0 and b'c VERIFIED' in proc.stdout.splitlines()
os.close(fd);os.close(fd2)
receipt=dict(sha256=digest(src),bytes=len(src),input_cnf_sha256=digest(cnf),official_parent_blob='fed3527ea7c3182327813dc1d80cbc78b6fcfbeb',W140_donor=(here/'w140-sha').read_text().strip(),all_geometric_rules=len(bulk),used_geometric_rules=b,learned_rows=len(steps),final_empty=True,physical_atoms=len(used),propagation_pool_group=g,maximum_candidate_pool=max(map(len,pools)),max_sweeps=max(sweeps),reference_count=total_refs,candidate_checks=total_checks,literal_tree_fuel=leaf_fuel,split_tree_fuel=split_fuel,reconstructed_lrat_sha256=digest(trace_bytes),c_checker_sha256=digest((solver/'lrat-check').read_bytes()),c_checker_exit=proc.returncode,c_checker_stdout=proc.stdout.decode(),kernel_verdict='pending official stock checker')
(here/'source-replay.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
