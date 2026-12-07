from pathlib import Path
import hashlib,json,subprocess,time
root=Path(__file__).resolve().parent
source=root/'checked/verify_subboards.cpp'; exe=root/'checked/verify_subboards'
cmd=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(exe)]
p=subprocess.run(cmd,capture_output=True,text=True,check=True);assert not p.stdout+p.stderr
index=root/'balanced-crossings.tsv'; rows=root/'exact-subboards.tsv';summary=json.loads((root/'exact-subboards.json').read_bytes())
args=[str(exe),str(index),str(rows)];t=time.monotonic();p=subprocess.run(args,capture_output=True,text=True,check=True)
assert not p.stderr
by_size={int(k):int(v) for k,v in summary['maximum_sizes'].items()}
for k,v in by_size.items(): assert f'maximum {k} boards {v}\n' in p.stdout
assert 'verified 4433 explicit_40 '+str(summary['distinct_size40_witnesses'])+' ' in p.stdout
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
report=dict(compile=cmd,command=args,exit_status=0,stderr=p.stderr,stdout=p.stdout,source_sha256=sha(source),table_sha256=sha(rows),domain_sha256=sha(index),seconds=round(time.monotonic()-t,2))
(root/'exact-subboards-independent.json').write_text(json.dumps(report,indent=2)+'\n');print(p.stdout,flush=True)
