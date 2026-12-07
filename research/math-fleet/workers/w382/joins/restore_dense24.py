"""Restore the exact accepted 24-point classifier for the join with the 22-point bound."""
from pathlib import Path
from zipfile import ZipFile
import hashlib,json,os,re,subprocess,sys
here=Path(__file__).resolve().parent
worker=here.parent
build,prior,compiler=map(lambda x:Path(x).resolve(),sys.argv[1:4])
sys.path[:0]=[str(worker/'forest'),str(worker/'census')]
from check_full22 import configure
stock,version=configure(compiler)
url='repos/'+os.environ['GITHUB_REPOSITORY']+'/actions/artifacts/16017816960/zip'
archive=build/'original-P24.zip'
with archive.open('wb') as stream:subprocess.run(['gh','api',url],stdout=stream,check=True)
assert archive.stat().st_size==13407001 and hashlib.sha256(archive.read_bytes()).hexdigest()=='7f5fb11621fbbe1eb72f9288de01ecd56a825ee6a80288047ccf9c37b323f22f'
allowed={'propext','Quot.sound','Classical.choice'}
with ZipFile(archive) as z:
    assert z.testzip() is None
    receipt=json.loads(z.read('dense-24-receipt.json'))
    assert receipt['worker']=='922c7e82745ff2a7959c7a40b758ab6438bed3fd' and receipt['run']=='47702718476'
    assert receipt['exit_status']==0 and receipt['population']==24 and receipt['count']==2
    assert set(receipt['axioms']['Erdos142Interval90.DensePopulation.P24.upper'])<=allowed
    names={n for n in z.namelist() if re.fullmatch(r'(?:DensePhysical24(?:Data|Page[0-9]+|Complete)|DensePopulation)\.(?:lean|olean)',n)}
    source={n[:-5] for n in names if n.endswith('.lean')};objects={n[:-6] for n in names if n.endswith('.olean')}
    assert source==objects and len(source)==131
    for n in names:
        content=z.read(n);path=build/n
        if path.exists() and n.endswith('.lean'):
            assert path.read_text(encoding='utf-8')==content.decode().replace('\r\n','\n'),n
        if not path.exists():path.write_bytes(content)
archive.unlink()
seen=set()
def ensure(module):
    if module=='Std' or module in seen:return
    seen.add(module)
    src=build/(module+'.lean');obj=build/(module+'.olean')
    if not src.exists():
        if module in stock.BASE:src.write_bytes(stock.pinned_input(module,prior)[1])
        else:
            origin=next(d/(module+'.lean') for d in [worker/x for x in ['census','boundary','forest','lean','unit','affine','halves','joins','extrema']]+[prior] if (d/(module+'.lean')).is_file())
            src.write_bytes(origin.read_bytes())
    for dep in stock.imports(src):ensure(dep)
    if not obj.exists():stock.kernel(build,module)
ensure('DensePhysical24Complete')
probe=[str(compiler),'-DwarningAsError=true','-j1','--stdin']
env=os.environ|{'LEAN_PATH':str(build)}
test=subprocess.run(probe,input='import DensePhysical24Complete\n#print axioms Erdos142Interval90.DensePopulation.P24.upper\n',cwd=build,env=env,text=True,capture_output=True)
(build/'P24-platform-probe.log').write_text(test.stdout+test.stderr)
if test.returncode:
    rebuilt=set()
    def replay(n):
        if n not in source or n in rebuilt:return
        for dep in stock.imports(build/(n+'.lean')):replay(dep)
        stock.kernel(build,n);rebuilt.add(n)
    replay('DensePhysical24Complete')
    assert rebuilt==source
stock.kernel(build,'DensePhysical24Complete')
(build/'restored-P24.json').write_text(json.dumps(dict(original=receipt,archive_sha256='7f5fb11621fbbe1eb72f9288de01ecd56a825ee6a80288047ccf9c37b323f22f',compiler=version,modules=len(seen),exit_status=0),indent=2)+'\n')
