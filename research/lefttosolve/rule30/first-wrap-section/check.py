from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile, time
parser=argparse.ArgumentParser()
parser.add_argument('--receipt',type=Path)
parser.add_argument('--objects',type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
manifest=json.loads((here/'receipt.json').read_text())
lean=shutil.which('lean')
if not lean: raise SystemExit('Pinned lean executable not on PATH')
version=subprocess.check_output([lean,'--version'],text=True).strip()
if manifest['compiler_commit'] not in version:raise SystemExit('Wrong compiler: '+version)
logs=[]
def verify(objects):
    objects.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(objects)+os.pathsep+os.environ.get('LEAN_PATH',''))
    for row in manifest['modules']:
        source=here.parent/row['path']
        actual=hashlib.sha256(source.read_bytes()).hexdigest()
        if actual!=row['source_sha256']:raise RuntimeError('Source hash mismatch: '+str(source))
        command=[lean,'-j1','-M550','-DElab.async=false','-DwarningAsError=true','-o',str(objects/(row['name']+'.olean')),source.name]
        start=time.monotonic()
        proc=subprocess.run(command,cwd=source.parent,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        result=dict(name=row['name'],source_sha256=actual,argv=command,exit=proc.returncode,elapsed=round(time.monotonic()-start,3),stdout=proc.stdout)
        logs.append(result)
        print(row['name'],proc.returncode,result['elapsed'],flush=True)
        if proc.returncode or proc.stdout!=row['stdout']:raise RuntimeError(str(source)+'\n'+proc.stdout)
        for line in proc.stdout.splitlines():
            if 'does not depend on any axioms' in line:continue
            m=re.search(r'depends on axioms: \[([^\]]*)\]$',line)
            if not m or set(m[1].split(', '))-{'propext','Classical.choice','Quot.sound'}:raise RuntimeError(line)
if args.objects:verify(args.objects.resolve())
else:
    with tempfile.TemporaryDirectory() as directory:verify(Path(directory))
if args.receipt:args.receipt.write_text(json.dumps(dict(compiler=version,modules=logs),indent=2)+'\n')
print('Clean modules',len(logs),'axiom reports',sum(len(r['stdout'].splitlines()) for r in logs))
