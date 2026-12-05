"""Cleanly rebuild the deletion theorem and audit its imported dependencies."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,re,shutil,subprocess,sys,time

here=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
modules=['BoundaryData','BoundaryTypes','BoundaryDepthData','BoundaryMask2','BoundaryMask3',
    'BoundaryMask4',*[f'BoundaryFive{i}' for i in range(5)],'BoundaryMask5','BoundaryMask6','BoundarySound','BoundaryWitness','BoundaryComplete']
report={'compiler':version,'compiler_sha256':sha256(lean.read_bytes()).hexdigest(),'models':48,'vertices':15,'modules':{}}
with TemporaryDirectory(dir=here) as temp:
    build=Path(temp);env=dict(os.environ,LEAN_PATH=str(build))
    for module in modules+['Audit']:
        file=module+'.lean';data=(here/file).read_bytes();(build/file).write_bytes(data)
        cmd=[str(lean),'-j1','-M','1200','-DmaxRecDepth=100000','-DmaxHeartbeats=0']
        if module!='Audit':cmd+=['-o',module+'.olean']
        cmd.append(file);start=time.monotonic()
        p=subprocess.run(cmd,cwd=build,env=env,capture_output=True,text=True,timeout=360)
        log=p.stdout+p.stderr
        record={'source_sha256':sha256(data).hexdigest(),'command':cmd,'exit':p.returncode,'seconds':round(time.monotonic()-start,3),'log':log}
        report['modules'][module]=record
        if p.returncode or 'warning:' in log:
            raise RuntimeError(f'{module}: {p.returncode}: {log[-1600:]}')
        if module!='Audit':record['object_sha256']=sha256((build/(module+'.olean')).read_bytes()).hexdigest()
        else:
            outputs=re.findall(r"'(W386Boundary\.[A-Za-z_0-9]+)' depends on axioms: \[([^\]]*)\]",log)
            assert {n for n,s in outputs}=={'W386Boundary.'+n for n in ('deletion_boundaries','hasNegativeFive','noNegativeSix','allSigns')}
            assert all(set(v.split(', '))<={'propext','Classical.choice','Quot.sound'} for n,v in outputs)
        print(module,record['exit'],record['seconds'],flush=True)
report['rebuild']='accepted';(here/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
