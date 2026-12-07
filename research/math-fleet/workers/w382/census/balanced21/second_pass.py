from pathlib import Path
import hashlib,json,subprocess,time
base=Path(__file__).resolve().parent
begin=time.monotonic()
pop=base.parent/'original-src/census/population21'
d=json.loads((pop/'manifest.json').read_bytes())
cmd=[str(base/'two_sided')]
for c in d['chunks']:
 p=pop/c['name']
 assert hashlib.sha256(p.read_bytes()).hexdigest()==c['sha256']
 cmd.extend([str(p),str(c['prior'])])
args=['c++','-std=c++20','-O3',str(base/'two_sided.cpp'),'-o',cmd[0]]
subprocess.run(args,check=True)
cmd.append(str(base/'balanced-crossings.tsv'))
p=subprocess.run(cmd,stdout=subprocess.PIPE,text=True,check=True)
out=dict(source_sha256=hashlib.sha256((base/'two_sided.cpp').read_bytes()).hexdigest(),
    inputs=d['unpacked_uint64_le_sha256'],compile=args,run=cmd,stdout=p.stdout,exit_status=0,
    seconds=round(time.monotonic()-begin,2))
(base/'two-sided.json').write_text(json.dumps(out,indent=2)+'\n');print(p.stdout,flush=True)
