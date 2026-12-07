"""Recreate the reduced 3-by-4 classification and certify each weighted inequality."""
from hashlib import sha1
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys

root=Path(__file__).resolve().parent

def blob(path):
    data=path.read_bytes()
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def run(argv):
    job=subprocess.run(list(map(str,argv)),text=True,capture_output=True)
    assert job.returncode==0 and not job.stderr,(job.returncode,job.stderr)
    return dict(command=list(map(str,argv)),stdout=job.stdout,stderr=job.stderr,exit_status=job.returncode)

classification=run([sys.executable,root/'enumerate.py',4])
types=json.loads(classification['stdout'])
assert [(x['code'],len(x['squares']),len(x['covers']))for x in types]==[(30,5,256),(46,4,64),(106,5,256),(60,6,292)]
with TemporaryDirectory()as td:
    tmp=Path(td);exe=tmp/'product';cases=tmp/'cases'
    with cases.open('w')as f:
        for x in types:
            print(x['code'],*x['left'],*x['right'],len(x['covers']),file=f)
            for row in x['covers']:print(len(row),*row,file=f)
    build=run(['g++','-pipe','-O3','-std=c++20',root/'product.cpp','-o',exe])
    proof=run([exe,cases,0,6,15])
    stats=[]
    for x,line in zip(types,proof['stdout'].splitlines(),strict=True):
        code,K,n,nodes,bern,small,splits,polars,depth=map(int,line.split())
        assert (code,K,n)==(x['code'],6,18432) and nodes==n+2*splits and nodes==bern+small+splits and depth<=15
        stats.append(dict(type=code,roots=n,nodes=nodes,bernstein_leaves=bern,short_mass_leaves=small,bisections=splits,polar_evaluations=polars,maximum_depth=depth))
    record=dict(sources={f:blob(root/f)for f in ['enumerate.py','product.cpp','replay_four.py']},classification=classification,subprocess_build=build,checker=proof,stats=stats)
Path(sys.argv[1]).write_text(json.dumps(record,indent=2)+'\n')
