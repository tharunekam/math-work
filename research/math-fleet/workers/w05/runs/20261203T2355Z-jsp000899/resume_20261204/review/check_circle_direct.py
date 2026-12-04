"""Independently check every finite-field radius, without quadratic-root enumeration."""
import datetime, hashlib, json, pathlib, subprocess, time

here=pathlib.Path(__file__).resolve().parent
source=here/'circle_direct.cpp'
author=here.parent/'concurrent_review'
certificate=author/'circle_grid_bound.json'
data=json.loads(certificate.read_text())
assert [r['q'] for r in data['rows']]==list(range(3,72))
text=''.join(f"{r['q']} {r['p']} {r['w']} {r['maxima_by_axis_parity'][0]} {r['maxima_by_axis_parity'][1]}\n" for r in data['rows'])
binary=here/'circle_direct.bin'
compile_command=['g++','-std=c++17','-O2','-Wall','-Wextra','-Werror',str(source),'-o',str(binary)]
started=time.monotonic()
build=subprocess.run(compile_command,text=True,capture_output=True)
if build.returncode:raise RuntimeError(build.stdout+build.stderr)
result=subprocess.run([str(binary)],input=text,text=True,capture_output=True)
(here/'circle_direct.log').write_text(result.stdout+result.stderr)
assert result.returncode==0,result.stderr
rows=[list(map(int,line.split())) for line in result.stdout.splitlines()]
counts=[0,0];minimum=[None,None]
for eps in (0,1):
 for d in range(6,36):
  for k in range(1,2*d+eps+1):
   if 3*k<=4*d+2*eps:continue
   for q in range(k,2*d+eps+1):
    if not eps and q%2:continue
    row=rows[q-3]
    margin=q//2+(k+1)//2-d-max(row[3:])
    assert margin>0,(eps,d,k,q,margin)
    counts[eps]+=1
    minimum[eps]=margin if minimum[eps] is None else min(minimum[eps],margin)
assert counts==data['case_counts'] and minimum==data['least_margins']
receipt={'scope':'Independent direct finite-field evaluation for populated-circle proof; not original-target Lean verification.',
 'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'compile_command':compile_command,
 'compile_exit_code':build.returncode,'exit_code':result.returncode,'seconds':time.monotonic()-started,
 'orders':len(rows),'case_counts_antipodal_general':counts,'minimum_margins':minimum,
 'files_sha256':{str(p.relative_to(here.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [source,here/'check_circle_direct.py',here/'circle_direct.log',certificate,author/'circle_grid_bound.py',author/'populated_circle.md']}}
(here/'circle_direct_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
