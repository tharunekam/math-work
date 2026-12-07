"""Independently check the signed cubic and Euclidean diameter certificates."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"UnitCircleSpokes.lean":"4a899520a9cb112d45f97b0b0b3f2ae4e468793ae1700c4157ab89f3c8aa0264","HeptagonAxisArithmetic.lean":"550b8652b85a06a3f875c24a90f46c12731ff575e74aa7e8570e61cd443dd571","HexagonDiameterArithmetic.lean":"61226c998cac8928c210dc45490765eabb2ff96894edc0057fb52ee97ecae4d6","HeptagonAxis.lean":"7c18b8fc6e3315f2a50c8fdb20423c5c26f6032c519cbb2e4e4aa8797f7387e2","HexagonDiameter.lean":"7c861a354d5e4120bef9f3ab29dbe6666f293ce1a453a9f161cfd7dfef3a651c","HeptagonCycle.lean":"7d5a97ba2d74ad7a7e71253a5ef0b54258b542496c7f00ae09196d530f84283d","HexagonCircle.lean":"3724906aa1174397e70377a1a0bff3771689958407f6b5ba79711d257f7841a0","HeptagonOnePoint.lean":"d4681073accde9b8d55abd5f610c5c4c498cb88ec5ca93e22dafb4b2ffcaa6a7","HeptagonEuclidean.lean":"11b5bf76e32052e936cf62c5c8bdc4838df63d2b07fa24909aca7443b57acb14","Hexagon5471.lean":"41e7f513e9cdf162fe330e3b3ac360b99e94ef256bce88e82023b0d6b8214486","Heptagon5483.lean":"49946cc53563e134c3e528c8ca88903f83394fecfaac723385bb8ac67afa5b54"}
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
