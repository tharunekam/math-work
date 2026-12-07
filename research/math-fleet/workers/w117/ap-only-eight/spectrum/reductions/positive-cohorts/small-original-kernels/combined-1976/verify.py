"""Prove every listed maximal guard from original input plus its named source components."""
from pathlib import Path
import json,hashlib,sys,subprocess
def line(row):return (' '.join(map(str,row))+' ' if row else '')+'0'
p=Path(sys.argv[1]); data=json.load((p/'relative.json').open());cnf=Path(sys.argv[2])
original=cnf.read_bytes();assert hashlib.sha256(original).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[list(map(int,l.split()[:-1])) for l in original.decode().splitlines()[1:]]
rows += [[-x for x in inp['guard']] for inp in data['inputs']]
base=len(rows); selectors=list(range(279,279+len(data['roots']))); query=[selectors];formula=rows+[x['row'] for x in data['trace']]
needed=[]
for sel,b in zip(selectors,data['roots']):
    target=formula[b['source_id']-1];assert all(-x in b['full_guard'] for x in target)
    s=[]
    for x in target:
        query.append([-sel,-x]);s.append(base+len(query))
    needed.append(s)
def fmt(rs):return ''.join(line(r)+'\n' for r in rs)
(p/'verify.cnf').write_text(f'p cnf {selectors[-1]} {base+len(query)}\n'+fmt(rows+query))
off=len(query);m=base+off;closed=[]
def post(w,cl,h):
    global m
    m+=1;w.write(f'{m} '+line(cl)+' '+line(h)+'\n');return m
def ref(j):return j+(off if j>base else 0)
with (p/'verify.lrat').open('w') as f:
    for t in data['trace']:
        assert post(f,t['row'],list(map(ref,t['hints'])))==ref(t['id'])
    for s,b,hs in zip(selectors,data['roots'],needed):
        closed.append(post(f,[-s],hs+[ref(b['source_id'])]))
    post(f,[],closed+[base+1])
cmd=[sys.argv[3],'--forward','--no-trim','--rup',str(p/'verify.cnf'),str(p/'verify.lrat')]
v=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
summary={'original_rows':21602,'named_inputs':len(data['inputs']),'historical_count':data['coverage'],'maximal_guards':len(data['roots']),'geometric_joins':len(data['trace']),'last_empty':m,'exit_code':v.returncode,'stdout':v.stdout,'command':cmd,'dimacs_sha256':hashlib.sha256((p/'verify.cnf').read_bytes()).hexdigest(),'lrat_sha256':hashlib.sha256((p/'verify.lrat').read_bytes()).hexdigest()}
print(json.dumps(summary,indent=2));assert v.returncode==20
(p/'external.json').write_text(json.dumps(summary,indent=2)+'\n')
