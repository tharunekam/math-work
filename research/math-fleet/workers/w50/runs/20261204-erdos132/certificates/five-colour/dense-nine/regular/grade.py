"""Independently check the signed cubic and Euclidean diameter certificates."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"HeptagonAxisArithmetic.lean":"550b8652b85a06a3f875c24a90f46c12731ff575e74aa7e8570e61cd443dd571","HeptagonAxis.lean":"25f6997f009342587033196fa4b892c7d1dd1b50d04c36b1fb71be0fe28c7249","HexagonDiameterArithmetic.lean":"61226c998cac8928c210dc45490765eabb2ff96894edc0057fb52ee97ecae4d6","HexagonDiameter.lean":"7c861a354d5e4120bef9f3ab29dbe6666f293ce1a453a9f161cfd7dfef3a651c","HeptagonOnePoint.lean":"d4681073accde9b8d55abd5f610c5c4c498cb88ec5ca93e22dafb4b2ffcaa6a7","HeptagonEuclidean.lean":"375dfca720e643d01ee0013b608ddc7f2205db340e16e3d1fa6ec8db285baab6","HeptagonCycle.lean":"081b83cedbdebe5bd1ebe56d1c9d2b31cda403c48ee0372de197ec30a05ecd07","Heptagon5483.lean":"ca7c0b67687b1e465fa7079db7b5b85c1699ff5f71f6f6baef1d36ff5a59eb3c","HexagonCircle.lean":"173d72ff7d3f7fe954b09310ce0b61ed9900138aea7f556d49d377df725e460c","Hexagon5471.lean":"41e7f513e9cdf162fe330e3b3ac360b99e94ef256bce88e82023b0d6b8214486"}
lean=shutil.which('lean')
version=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ.get('LEAN_PATH',''))
reports={}
for name,expected in versions.items():
    f=source/name
    assert hashlib.sha256(f.read_bytes()).hexdigest()==expected
    text=f.read_text()
    assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide)\b',text)
    object_name=name[:-5]+'.olean'
    command=[lean,'-j1','-R',str(source),'-o',str(out/object_name),str(f)]
    print('+',' '.join(command),flush=True)
    p=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
    print(p.stdout,flush=True)
    (out/(name+'.log')).write_text(p.stdout,encoding='utf-8')
    p.check_returncode()
    for decl in re.findall(r'^#print axioms (\S+)',text,re.M):
        assert "'"+decl+"' depends on axioms:" in p.stdout or "'"+decl+"' does not depend on any axioms" in p.stdout
    for line in p.stdout.splitlines():
        if 'depends on axioms:' in line:
            axes=line.split('depends on axioms:')[1].strip().strip('[]').split(', ')
            assert set(axes)<={'propext','Quot.sound','Classical.choice'}
    reports[name]={'sha256':expected,'object_sha256':hashlib.sha256((out/object_name).read_bytes()).hexdigest(),'command':command,'exit':0,'stdout':p.stdout}
    (out/'regular-axis-receipt.json').write_text(json.dumps({'compiler':version,'modules':reports},indent=2)+'\n')
