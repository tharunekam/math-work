"""Replay alternating signed-incidence closure and translated plane equality.
Usage: python3 alternate-closures.py MARK19 MARK33 FIRST_LEDGER FIRST_EQUATIONS
The starting ledger must already be scientifically established for this native pair.
Fresh-point mode completes quickly; all-anchor mode also examines signed
noncollinearity of triples whose membership was already true in the base ledger.
"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

left,right,first_ledger,first_equations=sys.argv[1:]
prefix=Path('closure-'+left+'-'+right)
prefix.mkdir(exist_ok=True)
initial=Path(first_ledger)
equations_in=Path(first_equations)
n=2187
def neg(x):return sum((-(x//i)%3)*i for i in (1,3,9,27,81,243,729))
def key(line):
    f,g,s=map(int,line.split()[:3])
    return min((f,g,s),(g,f,neg(s)))
def parse(p):
    out={}
    for line in p.read_text().splitlines():
        if not line:continue
        k=key(line);assert k not in out
        out[k]=line
    return out
def digest(p):return sha256(p.read_bytes()).hexdigest()
def launch(cmd):
    result=subprocess.run(cmd,capture_output=True,text=True)
    return result.returncode,result.stdout+result.stderr
def archive(r):
    tmp=prefix/('stage'+str(r['stage'])+'.tmp')
    tmp.write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
    tmp.replace(prefix/('stage'+str(r['stage'])+'.json'))
known=parse(equations_in)
prior=initial
for stage in range(1,33):
    record={'scope':[19,int(left),33,int(right)],'stage':stage,'prior_ledger_sha256':digest(prior),'equations_before':len(known)}
    eq=prefix/('eq'+str(stage)+'.txt')
    eq.write_text(''.join(x+'\n' for x in known.values()))
    record['equations_in_sha256']=digest(eq)
    ledger=prefix/('ledger'+str(stage)+'.bin')
    rc,log=launch(['./signed-after-pair-equations',left,right,str(ledger),str(prior),str(eq)])
    record['signed_closure']={'exit':rc,'log':log}
    if rc:
        record['status']='candidate signed contradiction' if rc in (3,4) else 'implementation failure'
        archive(record);print(json.dumps(record),flush=True);sys.exit(rc)
    record['ledger_sha256']=digest(ledger)
    previous=prior.read_bytes();current=ledger.read_bytes()
    assert len(previous)==len(current)==3481*2187
    assert all(old in (0,new) for old,new in zip(previous,current))
    record['positive']=current.count(1);record['exterior']=current.count(2)
    record['new_positive']=record['positive']-previous.count(1)
    record['new_exterior']=record['exterior']-previous.count(2)
    found=prefix/('discovered'+str(stage)+'.txt')
    rc,log=launch(['./all-pair-plane-equations',left,right,str(ledger),str(found),'all'])
    record['all_triangle_lookup']={'exit':rc,'log':log}
    if rc:
        record['status']='triangle pass implementation failure';archive(record);print(json.dumps(record),flush=True);sys.exit(rc)
    relations=parse(found)
    bad=[line for line in relations.values() if int(line.split('|')[1].split()[3])>=0 or int(line.split('|')[1].split()[4])>27]
    additions={a:b for a,b in relations.items() if a not in known}
    record['new_equations']=len(additions);record['all_observed_equations']=len(relations)
    record['all_observed_equations_sha256']=digest(found)
    record['immediate_oppositions_or_oversize']=bad
    if bad:record['status']='candidate geometric contradiction'
    elif not additions:record['status']='fixed point of signed propagation and complete common-triangle gluing'
    else:record['status']='advanced'
    archive(record);print(json.dumps(record),flush=True)
    if bad:sys.exit(3)
    if not additions:sys.exit(0)
    known.update(additions);prior=ledger
raise RuntimeError('32 durable stages reached; inspect saved ledgers and resume from last equations')
