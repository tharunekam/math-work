"""Reproduce both exact interpolation tables and preserve the observed outputs."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import datetime, hashlib, json, subprocess, sys

p=Path(__file__).resolve().parents[1]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
cubic=[]
for plus,minus in product((-1,1),repeat=2):
 A,B=Fraction(plus-minus,2),Fraction(plus+minus,2)
 for r,s in product((-1,0,1),repeat=2):
  if r*r-r*s+s*s!=1:continue
  a=Fraction(r-B+2*A-2*s,3);b=A-a-s;c=A-a;e=B-b
  cs=[a,b,c,e]
  if any(x.denominator!=1 for x in cs) or not e:continue
  positive_degree=next((i for i,x in enumerate(cs) if x),3)
  if positive_degree==3 or cs[positive_degree]<0:continue
  cubic.append([plus,minus,r,s,list(map(int,cs))])
assert cubic==[[-1,-1,0,-1,[1,0,-1,-1]],[1,-1,-1,-1,[1,1,0,-1]]]
script=p/'global_forcing/quartic_replay.py'
assert sha(script)=='22f48608687fedb1326a24ae121a30d08bf497be5c9571c24e1739a72385c86b'
run=subprocess.run([sys.executable,str(script)],capture_output=True,text=True,check=False)
assert run.returncode==0 and run.stderr==''
assert json.loads(run.stdout)==json.loads((p/'global_forcing/quartic_replay.json').read_text())
receipt={
 'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'cubic_interpolation_cases':24,'cubic_survivors':cubic,
 'quartic_source_sha256':sha(script),'quartic_exit_code':run.returncode,
 'quartic_stdout':run.stdout,'quartic_stderr':run.stderr,
 'quartic_reference_sha256':sha(p/'global_forcing/quartic_replay.json'),
 'all_checks_passed':True,'whole_problem_solved':False,
 'scope':'Exact coefficient tables and polynomial/rational endpoint checks; ordinary mathematical bridge reviewed separately.'
}
out=p/'review/progression_tables_receipt.json'
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'all_checks_passed':True,'receipt_sha256':sha(out)}))
