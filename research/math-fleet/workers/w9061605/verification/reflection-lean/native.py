"""Build the coverage router, leaf kernels, or final join under the pinned native Lean."""
import hashlib,json,os,re,subprocess,sys,tarfile
from pathlib import Path

here=Path(__file__).resolve().parent
root=Path.cwd();formal=root/'formal';result=root/'result';result.mkdir(exist_ok=True)
mode=sys.argv[1];prefix='research/math-fleet/workers/w160/';lean=root/'lean-reflection-build';lean.mkdir(exist_ok=True)
archive=here.parent/'grotzsch-reflection/certificate.json.xz'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='77db2cb8a7cefc3c8d8723ddd2b080fe9970df92bd4e61da18d227e5c2dad748'
env=os.environ.copy();env.update(json.loads((root/'support/runtime.json').read_bytes())['vars']); reports={}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run_module(name, emit=True):
    src=formal/(name+'.lean');out=formal/(name+'.olean');argv=['lean','-j1'];
    if emit:argv+=['-o',str(out)]
    argv.append(str(src));p=subprocess.run(argv,cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=2400);log=p.stdout.decode(errors='replace');print(name,p.returncode,log[-8000:],flush=True);(result/(name+'.log')).write_bytes(p.stdout)
    assert p.returncode==0 and not re.search(r"sorryAx|declaration uses 'sorry'|error:",log)
    entry={'source':sha(src),'exit':p.returncode,'log':hashlib.sha256(p.stdout).hexdigest()}
    if emit:assert out.stat().st_size>0;entry['object']=sha(out)
    reports[name]=entry;return log

def audit(names):
    source='import '+ ('ReflectionConclusion' if mode=='join' else 'ReflectionDomain')+'\n'
    if mode=='smoke':source+='import ReflectionRoot01\n'
    source+=''.join('#check '+n+'\n#print axioms '+n+'\n' for n in names);(formal/'FreshReflectionReceipt.lean').write_text(source);log=run_module('FreshReflectionReceipt',False);axioms={}
    for n in names:
        m=re.search(re.escape("'"+n+"' depends on axioms:")+r'\s*\[([^\]]+)\]',log)
        if m: ax=set(x.strip() for x in m.group(1).split(','))
        else: assert "'"+n+"' does not depend on any axioms" in log;ax=set()
        assert ax<={'Classical.choice','Quot.sound','propext'};axioms[n]=sorted(ax)
    (result/'axioms.json').write_text(json.dumps(axioms,indent=2)+'\n')

old=root/'historical'/prefix/'verification/face-fan'; sources=root/'candidate'/prefix/'vega16/nine';templates={f.stem:f for f in old.glob('*.lean')};templates.update({k:sources/(k+'.lean') for k in ['Midpoint','Interpolation']});templates['ReflectionHalf']=here/'ReflectionHalf.lean'
for n in ['Interpolation','Midpoint','ReflectionHalf']:
    (formal/(n+'.lean')).write_bytes(templates[n].read_bytes());run_module(n)
if mode in {'smoke','join'}:
    geom=here/'geometry'
    for n in ['ClosedMesh','FaceFan','ConeCovers','SpanBasis','SpanIntegers','MeshNodes','IntegerNode','RouterFinal']:
        (formal/(n+'.lean')).write_bytes(templates[n].read_bytes());run_module(n)
    subprocess.run(['node',here/'emit-router.mjs',geom/'polytope.json',geom/'triangulation.json',geom/'fan.json',geom/'span.json',lean],check=True)
    subprocess.run([sys.executable,here/'emit_bridge.py',archive,geom/'polytope.json',lean],check=True)
    manifest=json.loads((lean/'modules.json').read_bytes());assert manifest==json.loads((geom/'modules.json').read_bytes())
    for n in [d['module'] for d in manifest['modules']]+['ReflectionDomain']:
        (formal/(n+'.lean')).write_bytes((lean/(n+'.lean')).read_bytes());run_module(n)
if mode!='join':
    roots=[1] if mode=='smoke' else json.loads((here/'root-groups.json').read_bytes())[int(sys.argv[2])]
    subprocess.run([sys.executable,here/'emit_cells.py',archive,lean,*map(str,roots)],check=True)
    for e in json.loads((lean/'cell-modules.json').read_bytes()):
        n=e['module']; f=lean/(n+'.lean');(formal/f.name).write_bytes(f.read_bytes());run_module(n)
    if mode=='smoke':audit(['W9061605Half.check_sound','W9061605Reflection.heavy_mesh','W9061605Reflection.sparse_for_reflection_of_cells','W9061605Half.ReflectionRoot01.sparse'])
    else:
        dst=result/('shard-'+sys.argv[2]+'.tar.gz')
        with tarfile.open(dst,'w:gz',compresslevel=4) as bundle:
            for f in sorted(formal.glob('ReflectionRoot*.olean*')):bundle.add(f,arcname=f.name)
else:
    shards=sorted((root/'downloads').glob('**/shard-*.tar.gz'));assert len(shards)==8
    for f in shards:
        with tarfile.open(f) as bundle:
            for member in bundle:
                assert re.fullmatch(r'ReflectionRoot[0-9]+(?:Part[0-9]+)?\.olean(?:\.[a-z]+)?',member.name) and member.isfile()
                out=formal/member.name;assert not out.exists();out.write_bytes(bundle.extractfile(member).read())
    (formal/'ReflectionConclusion.lean').write_bytes((lean/'ReflectionConclusion.lean').read_bytes());run_module('ReflectionConclusion');audit(['W9061605Reflection.reflection_sparse_half'])
(result/'checked-modules.json').write_text(json.dumps(reports,sort_keys=True)+'\n')
