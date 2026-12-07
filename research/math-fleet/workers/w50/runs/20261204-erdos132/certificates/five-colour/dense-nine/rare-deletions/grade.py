"""Prove the seven-site and six-site reduction for arbitrary colour classes."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"DoubleMatchingJoin.lean":"bec8cd43c0e066b826bf4491783a93655b690d8b6d8a3b6b2f174bb2e51d8561","DoubleMatchingJoinGroup0.lean":"485a11bea035c9807e5559f5e4fbb1c7ef239cbc1a623ecfa775c445a89f189e","DoubleMatchingJoinGroup1.lean":"2d7dac04860b07f361eecc1174b459546051a51d3cced8e31c9123068beadd65","DoubleMatchingJoinGroup2.lean":"e4547e6cd5a9eb89bebdf7463b318fc1a6c712e8455e5e8f3fbfee082595a5db","DoubleMatchingJoinGroup3.lean":"59a22432fa520c525b0181fe5322bf9fa5d971f163650d76338432043f59f7e9","DoubleMatchingJoinGroup4.lean":"e314fef7246870ade233bd7ac81ebc2853e3c56f716f0235f05a23625db92f01","DoubleMatchingJoinGroup5.lean":"d55ef87dd28e43eea7253a67b50d48dc58533caa3eaa1e882ea65a1ac9177cef","DoubleMatchingJoinGroup6.lean":"8bf4266ce518ff9b021fb6f00d6b12d678d424f94c1d7e884f0d5670044c2f2b","DoubleMatchingJoinGroup7.lean":"4da4ef9ca84c24c9a6a7b188ee8168d6bb31cce32c67138241bbb404ef2fad0a","DoubleMatchingJoinGroup8.lean":"70bcbca0ec7518cf4d8816628dfc8421805a19751e02c315b97a28ff0c656412","DoubleMatchingJoinComplete.lean":"02399f774eaeef7b14435d8f17374e5880d8b873373a402c172c5e3a0a540425","NineSpokeWeight.lean":"0c47ed1fa0f7cf3ac40f2a49f8ba08086382aa67e19b34bb8f568d1d15300fc8","DoubleMatchingSelection.lean":"4fb1adb781dbbbe8e5c06cdd7410eac13f163f79f7fc704135addb1f4bf34e59","RareEdgeDeletion.lean":"33807294f935eacd9a0aac1386c51f4cf7dbc3e72a9165cadd327cc8ac948a56","MatchingEndpoints.lean":"d42febff3ff92fe9aa3a531c992cfcb0142e654f28cc3d9994d888be857677a1"}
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
