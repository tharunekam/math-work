"""Compile the off-axis matching theorem and complete second-shell arithmetic under native Lean."""
import hashlib,json,os,re,runpy,shutil,subprocess,sys,time
from pathlib import Path

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
WORK=ROOT/'packed-build'
WORK.mkdir(exist_ok=True)
OBJ=ROOT/'objects';OBJ.mkdir(exist_ok=True)
RESULT=ROOT/'result';RESULT.mkdir(exist_ok=True)
FORMAL=ROOT/'formal'
def sha(content):return hashlib.sha256(content).hexdigest()
def save(path,record):path.write_bytes((json.dumps(record,indent=2)+'\n').encode())
def git(path,*args):return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()
def checked(args,cwd,env=None):
    return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
def run():
    mode=sys.argv[1]
    slot=int(sys.argv[2]) if mode=='rows' else None
    loader=ROOT/'native-loader'/'research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py'
    assert git(ROOT/'native-loader','hash-object',str(loader))=='8c0b8fb00eb8392100d37c716d3695d96b1bbb6f'
    api=runpy.run_path(str(loader));api['TEMP'].mkdir(exist_ok=True)
    lean=api['toolchain']()
    os.environ['PATH']=str(lean.parent)+os.pathsep+os.environ['PATH']
    version=checked([lean,'--version'],ROOT)
    assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    src_commit=git(ROOT/'proofs','rev-parse','HEAD')
    assert src_commit==os.environ['SOURCE_PIN']
    environment=dict(os.environ);environment['LEAN_PATH']=str(OBJ)
    math=mode in ('matching','join')
    if math:
        assert git(FORMAL,'rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
        lake=lean.parent/'lake.exe'
        with (RESULT/'cache.log').open('wb') as log:
            subprocess.run([lake,'exe','cache','get'],cwd=FORMAL,stdout=log,stderr=subprocess.STDOUT,check=True)
        assert git(FORMAL/'.lake/packages/mathlib','rev-parse','HEAD')=='0df444a360eaa60ab8c11dca51a86af692955474'
        paths=checked([lake,'env',sys.executable,'-c','import os; print(os.environ["LEAN_PATH"])'],FORMAL)
        absolute=[]
        for part in paths.split(os.pathsep):
            if part:absolute.append(str((FORMAL/part).resolve()))
        environment['LEAN_PATH']=os.pathsep.join([str(OBJ)]+absolute)
    save(RESULT/'platform.json',dict(toolchain=version,source=src_commit,mode=mode,slot=slot,
        run=os.environ['GITHUB_RUN_ID'],mathlib='0df444a360eaa60ab8c11dca51a86af692955474' if math else None))
    source=ROOT/'proofs'/'research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/kernel-arithmetic-B32'
    if mode=='matching':source=ROOT/'proofs'/'research/math-fleet/workers/w47/runs/a154258/analysis/prime-matching-census/exact-fifteen'
    for x in source.glob('*.lean'):shutil.copyfile(x,WORK/x.name)
    if mode=='rows':
        subprocess.run([sys.executable,str(source/'gen_intervals.py'),'--output',str(WORK)],check=True)
        for x in ['rowparts.py','gen_coverage.py']:
            shutil.copyfile(source/x,WORK/x);subprocess.run([sys.executable,str(WORK/x)],check=True)
    if mode in ('rows','join'):
        collection=ROOT/'incoming'
        for obj in collection.rglob('*.olean*'):
            dest=OBJ/obj.name
            if dest.exists():assert sha(dest.read_bytes())==sha(obj.read_bytes())
            else:shutil.copyfile(obj,dest)
    done=set();stack=set();receipts=[]
    def build(name):
        if name in done:return
        if (OBJ/(name+'.olean')).exists():return
        if name in stack:raise RuntimeError('cycle: '+name)
        stack.add(name)
        file=WORK/(name+'.lean');src=file.read_bytes();content=src.decode()
        for dep in re.findall(r'^(?:public )?import ([a-zA-Z0-9_]+)$',content,re.M):
            if (WORK/(dep+'.lean')).is_file():build(dep)
        if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',content):raise RuntimeError(name+' unsafe source')
        path=OBJ/(name+'.olean')
        cmd=[str(lean),'-DwarningAsError=true','-o',str(path),file.name]
        start=time.monotonic();p=subprocess.run(cmd,cwd=WORK,env=environment,capture_output=True)
        rec=dict(module=name,source_sha256=sha(src),command=cmd,cwd=str(WORK),exit=p.returncode,
                 stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'),seconds=time.monotonic()-start)
        if p.returncode==0:rec['olean_sha256']=sha(path.read_bytes())
        for decl in re.findall(r'^#print axioms (\w+)$',content,re.M):
            prefix='A154258.PrimeMatching.' if mode=='matching' else 'A154258.CoreShell32.'
            if p.returncode==0:rec.setdefault('axioms',{})[decl]=api['axioms'](rec['stdout'],prefix+decl)
        save(RESULT/(name+'.json'),rec)
        if p.returncode!=0:raise RuntimeError(name+' '+rec['stdout']+' '+rec['stderr'])
        receipts.append([name,rec['source_sha256'],rec['olean_sha256']])
        done.add(name);stack.remove(name)
    if mode=='base':
        build('CoreShell32Coverage')
    elif mode=='rows':
        assert 0<=slot<8 and (OBJ/'CoreShell32Coverage.olean').is_file()
        for index in range(slot,23,8):build('CoreShell32Cover'+str(index*16).zfill(3))
    elif mode=='matching':
        build('FifteenNatPrime')
    elif mode=='join':
        assert all((OBJ/('CoreShell32Cover'+str(k).zfill(3)+'.olean')).is_file() for k in range(0,355,16))
        build('CoreShell32AllNatFib')
    else:raise ValueError(mode)
    digest=RESULT/('complete-'+mode+(str(slot) if slot is not None else '')+'.json')
    save(digest,dict(modules=receipts,lean=version,exit=0,source=src_commit))
    print(mode,slot,len(receipts),'kernel-accepted',flush=True)
    if mode in ('base','rows'):
        export=ROOT/'export';export.mkdir(exist_ok=True)
        for name,_,_ in receipts:
            for obj in OBJ.glob(name+'.olean*'):shutil.copyfile(obj,export/obj.name)

if __name__=='__main__':run()
