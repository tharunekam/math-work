"""Check every marked-spoke gluing chart and all 45 physical terminals."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"MarkedDistanceWord.lean":"20c42c31bb4590ee82b62bc2d808b2fad6988f0bcc2d84cecfd50ca0a0868a85","MarkedJoinCore.lean":"cca1c6139a05a10ad53e4bfb436946452c2e57cc0fa18abc94bda831d36fcade","MarkedJoinBank.lean":"1fd1f25bf80a9820042e15f1b69568be52d25e0f71847bc2ddf91ea5ab3331f7","MarkedJoinGroup0.lean":"faf7b497f028d46c552df760b3718ad608951d3a5ce806f3d2d8ea11d913b8bb","MarkedJoinGroup1.lean":"8a90d490155a8677acff93f858e67a9be7a1e289d9738f142ae636072388f92d","MarkedJoinGroup2.lean":"47facd55911f6a66d9b7d24ad5b7056742e18fa80ed8a9c9b64efdd488da4677","MarkedJoinGroup3.lean":"16926bff83dd0ff222d926081510f292a63b20c9c4e5c2afc278ab0108a4283e","MarkedJoinGroup4.lean":"75b2c7bb6a5d828718ce4b4ad3fe98ec955226b653265818b5bbe056767736c1","MarkedJoinGroup5.lean":"d3a8cacf645e163620771100a6478bc225d87ddd546cafd10615de849428f0c2","MarkedJoinGroup6.lean":"31f1465226c881bf3d4adad98d2c83c5b707d888fac1645fbb56a6ba5a24b90f","MarkedJoinGroup7.lean":"a17855cbf3a6c5245ea8d492674ca5ee2a04dd754e4457479566503af8c199bd","MarkedJoinGroup8.lean":"de8597aa9bf0d00314956ec592c333c70a77b478f2dd3ca5c36997215eca6014","MarkedJoinGroup9.lean":"dd909707d8cb72593119a47705c182b67f0dc6966ea7840c86f64d28baf2d6ba","MarkedJoinGroup10.lean":"1de56f3c28344ef0dc338b808c195ab620f0e59754ad8e21137d45404cc8aa0a","MarkedJoinGroup11.lean":"f28e5f78a44e3129a570e0e8dab3c85e22f9f61844de2ac0f5efd07906f58067","MarkedJoinGroup12.lean":"bbdc3bb863ff48e6e7ad7b97d5214f0a8a2e261b9216a2225bed97910624ca55","MarkedJoinGroup13.lean":"f1c97603dbd7fe7b4c3a0d7358d39565a5832bec526b977813086af12fabc011","MarkedJoinGroup14.lean":"c506e29e089a019ad772b4455d2a6f22059be4205251ab067276401b1f60a69e","MarkedJoinGroup15.lean":"aa94cbcde8e8e2ab7882b6ccf65d0a146b43a8084332b0d8a62e78262080a07e","MarkedJoinGroup16.lean":"2255df1930418b4a61b9968abd80f3587d410da60b1c90142594b0c3b196e980","MarkedJoinComplete.lean":"8b55c0f700bbdff16a3c8e86aa091b23369bfed9b9ef7bb402a0741020874d7a","FourNineTerminals.lean":"c0eb2a531673928f03220c9471b254df0158013ee84fc226b241fb4fa8e974be","FourNineTerminalGeometry.lean":"ccba859a5718db6cc805236acb3327a0d54976bdae527b5f9531f472ea85ca86","MarkedTerminalGeometry.lean":"471c2ba8368494fc216c10864640b58930f28d60bc40aef5f1401b684fca96f7","MarkedAllTerminalWords.lean":"67167b7c863f90f1b52531e1ca02460fa482c3df2f19dfab784b3003477574d6"}
if len(sys.argv)>2 and sys.argv[2]=='core':
    versions = {n:h for n,h in versions.items() if n.startswith('MarkedJoin') or n=='MarkedDistanceWord.lean'}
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
