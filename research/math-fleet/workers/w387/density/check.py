"""Pinned research check for the arithmetic and bounded-decoding lemmas of H1."""
import hashlib,json,os,re,subprocess,sys
from pathlib import Path

P=Path(__file__).resolve().parent;R=Path('results').resolve()
T='opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form'
S='OMAStatements.S_'+T.replace('-','_')
FORMAL='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
def git(d,*a):return subprocess.check_output(['git','-C',str(d),*a])
def sha(x):return hashlib.sha256(x).hexdigest()
def keep(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
req=json.loads((P/'request.json').read_bytes())
if sys.argv[1]=='prepare':
    assert git('evidence','rev-parse','HEAD').decode().strip()==os.environ['GITHUB_SHA']
    assert git('checker','rev-parse','HEAD').decode().strip()==req['base']
    R.mkdir(exist_ok=True);(R/'sources').mkdir(exist_ok=True)
    b=git('checker','show',req['base']+':statements/'+T+'.lean')
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='7f613956b1b95ac13e037eab306755e1a2431961'
    (R/'sources'/'statement.lean').write_bytes(b)
    for name,hashval in req['sources'].items():
        data=(P/name).read_bytes();assert sha(data)==hashval
        (R/'sources'/name).write_bytes(data)
    (R/'request.json').write_bytes((P/'request.json').read_bytes())
else:
    root=Path('formal').resolve();assert git(root,'rev-parse','HEAD').decode().strip()==FORMAL
    assert sha((root/'lake-manifest.json').read_bytes())=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
    pins={r['name']:r['rev'] for r in json.loads((root/'lake-manifest.json').read_bytes())['packages']}
    assert pins['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
    for k,v in pins.items():assert git(root/'.lake/packages'/k,'rev-parse','HEAD').decode().strip()==v
    obj=root/'W387Objects';obj.mkdir();(obj/'OMAStatements').mkdir()
    runner=['lake','env','bash','-c','export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"','w387',str(obj)]
    source=R/'sources';rows={};deps=True
    for mod,rawname,imports in [(S,'statement.lean',''),('W387Arithmetic','Arithmetic.lean',''),
                                ('W387Header','Header.lean','import '+S+'\nimport W387Arithmetic\n'),
                                *[(m,n,'') for m,n in req.get('additional_modules',[])]]:
        file=Path(*mod.split('.')).with_suffix('.lean');f=root/file;f.parent.mkdir(exist_ok=True)
        f.write_bytes(imports.encode()+(source/rawname).read_bytes())
        dst=obj/file.with_suffix('.olean');dst.parent.mkdir(exist_ok=True)
        r=subprocess.run([*runner,'-o',str(dst),str(file)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (R/(mod+'.log')).write_bytes(r.stdout);rows[mod]={'compile_exit':r.returncode,'staged_sha256':sha(f.read_bytes())}
        print(mod,r.returncode,r.stdout.decode(errors='replace')[-11000:],flush=True)
        if mod!=S and r.returncode==0:
            names=req['theorems'][mod]
            (root/'W387Audit.lean').write_text('import '+mod+'\n'+''.join('#print axioms '+d+'\n' for d in names))
            a=subprocess.run([*runner,'W387Audit.lean'],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            reports=a.stdout.decode().strip().splitlines();(R/(mod+'.axioms.log')).write_bytes(a.stdout)
            clean=a.returncode==0 and len(reports)==len(names)
            for line,name in zip(reports,names):
                pat=re.fullmatch(re.escape("'"+name+"' depends on axioms: ")+r'\[([^\]]+)\]',line)
                clean=clean and (line=="'"+name+"' does not depend on any axioms" or bool(pat and set(pat[1].split(', '))<={'propext','Classical.choice','Quot.sound'}))
            rows[mod]['axioms_checked']=clean;deps=deps and clean
        deps=deps and r.returncode==0
    keep(R/'research-receipt.json',{'run':os.environ['GITHUB_RUN_ID'],'commit':os.environ['GITHUB_SHA'],'formal':FORMAL,'packages':pins,'modules':rows,'all_compiled':deps})
    if not deps:raise SystemExit(1)
