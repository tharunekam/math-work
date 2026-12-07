"""Check every exact primitive integer obstruction and its general real-coordinate consequence."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"HexagonBareData.lean":"721c4b14dd85be239d649ac6e229d3c6fb99f22078583f2838d7d8de75007c57","HexagonBareGroup0.lean":"5d9c959446080cfbff8462ef8eaff187d0c4e63072fd83eef051eb261c9658d5","HexagonBareGroup1.lean":"cd7b83fec5df24a6090d9eaa88e5dcf05389a1501039a364b5dceea343224a63","HexagonBareGroup2.lean":"15d577d3149ac336d673de3d21d82aad0e2a1e29b287ab447453182724fd4156","HexagonBareGroup3.lean":"9d36b02639b6379085318fd7d6a62a0b4da16595818372379b993efad2f25bb1","HexagonBareGroup4.lean":"8519fd8f9d04a2b2c95f80343c3cc01f8ce9303d5c15baafff5081aeb8f5e501","HexagonBareGroup5.lean":"c7a05d2214b3195f7fc63f3c2deba4b9dd4dcbe7731b71c0424fa9ec34d70ace","HexagonBareGroup6.lean":"8859f40cd4cb44cbd94d593bdf476b4d4c1de1d2d853b93f5db4e752258301b1","HexagonBareComplete.lean":"6d938fe187cc54aa403791d1bf82c89c0424a67e45197db617f3f48a7244c7f3","HexagonBareGeometry.lean":"c36800f1dbc121d09772733d244ee2c079a4c9e068e00c24f1d04438b68e9447"}
lean=shutil.which('lean')
version=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ.get('LEAN_PATH',''))
reports={}
failed={}
blocked={}
for name,expected in versions.items():
    f=source/name
    assert hashlib.sha256(f.read_bytes()).hexdigest()==expected
    text=f.read_text()
    assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide)\b',text)
    direct = [x+'.lean' for x in re.findall(r'^import (\S+)',text,re.M)]
    missing = [x for x in direct if x in failed or x in blocked]
    if missing:
        blocked[name]=missing
        print('Skipped',name,'after failed prerequisite',missing,flush=True)
        continue
    object_name=name[:-5]+'.olean'
    command=[lean,'-j1','-R',str(source),'-o',str(out/object_name),str(f)]
    print('+',' '.join(command),flush=True)
    p=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
    print(p.stdout,flush=True)
    (out/(name+'.log')).write_text(p.stdout,encoding='utf-8')
    if p.returncode:
        failed[name]={'command':command,'exit_code':p.returncode,'stdout':p.stdout}
        continue
    for decl in re.findall(r'^#print axioms (\S+)',text,re.M):
        assert "'"+decl+"' depends on axioms:" in p.stdout or "'"+decl+"' does not depend on any axioms" in p.stdout
    for line in p.stdout.splitlines():
        if 'depends on axioms:' in line:
            axes=line.split('depends on axioms:')[1].strip().strip('[]').split(', ')
            assert set(axes)<={'propext','Quot.sound','Classical.choice'}
    reports[name]={'sha256':expected,'object_sha256':hashlib.sha256((out/object_name).read_bytes()).hexdigest(),'command':command,'exit':0,'stdout':p.stdout}
    (out/'regular-axis-receipt.json').write_text(json.dumps({'compiler':version,'modules':reports},indent=2)+'\n')
(out/'regular-axis-status.json').write_text(json.dumps({'compiler':version,'passed':list(reports),'failed':failed,'blocked':blocked},indent=2)+'\n')
if failed or blocked:
    raise SystemExit(1)
