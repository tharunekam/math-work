from pathlib import Path
import hashlib,json,os,re,subprocess,time
from classify import D,prepare
dest=D/'cube46';parts,name,receipt=prepare(dest,46,True)
root=D.parents[3];tool=root/'checker-env/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
path=[dest,D,D.parent,D.parent.parent,root/'ap-work/cert',root/'ap-work/window/check',root/'ap-work']
env=os.environ|{'LEAN_PATH':':'.join(map(str,path))};receipt['independent_modules']={}
for p in [D/'DigitClassBase.lean',*[dest/(x+'.lean') for x in parts],dest/(name+'.lean')]:
    st=time.monotonic();out=(p.parent/(p.stem+'.olean'));log=p.with_suffix('.log');temp=out.with_suffix('.stage')
    with log.open('w') as f:
        r=subprocess.run([str(tool),'-j1','-o',str(temp),str(p)],cwd=p.parent,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=300)
    if r.returncode or not temp.is_file() or temp.stat().st_size==0:raise ValueError((p.stem,r.returncode,log.read_text()[-1300:]))
    temp.replace(out);receipt['independent_modules'][p.stem]={'seconds':round(time.monotonic()-st,3),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    print(p.stem,receipt['independent_modules'][p.stem]['seconds'],flush=True)
receipt['axioms']=(dest/(name+'.log')).read_text().strip()
match=re.search(r'depends on axioms:\s*\[([^]]*)\]',receipt['axioms'],re.S)
assert match and {x.strip() for x in match[1].split(',')} == {'propext','Classical.choice','Quot.sound'}
(D/'checked-cube46.json').write_text(json.dumps(receipt,indent=2)+'\n')
