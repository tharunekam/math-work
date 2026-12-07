"""Prove the seven-site and six-site reduction for arbitrary colour classes."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"NineSpokeWeight.lean":"0c47ed1fa0f7cf3ac40f2a49f8ba08086382aa67e19b34bb8f568d1d15300fc8","DoubleMatchingSelection.lean":"4fb1adb781dbbbe8e5c06cdd7410eac13f163f79f7fc704135addb1f4bf34e59","RareEdgeDeletion.lean":"33807294f935eacd9a0aac1386c51f4cf7dbc3e72a9165cadd327cc8ac948a56","MatchingEndpoints.lean":"d42febff3ff92fe9aa3a531c992cfcb0142e654f28cc3d9994d888be857677a1"}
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
