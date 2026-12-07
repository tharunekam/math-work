"""Prove every marked two-site deletion and all surviving seven-site shapes."""
import hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

source=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
versions={"ExceptionalMarkCover.lean":"51eef3d9d75b4926e74c11e4b1b37d43d3d5caae76c4bd19d3c7d018651538e5","ExceptionalMarkCoverGroup0.lean":"73d66dba4796c76389fe7e89b9b11a1a5fa36a05dd32c2f1bcf91499404c8760","ExceptionalMarkCoverGroup1.lean":"7386fb979a543e9f6db1b25142f79ae9c6ea1c5bca79e4a6a65d1ffce571efc3","ExceptionalMarkCoverGroup2.lean":"74e7a6ea129261caf3a79acf3d493609b7b98e1ac1b151ed3440997abe0d41d6","ExceptionalMarkCoverGroup3.lean":"8afea71bc70ce1d9b26493361f9002a3cc1e3d561d5039e6a049e9a2ca337963","ExceptionalMarkCoverGroup4.lean":"af397c2257ea9ac7bf3a9b1ac47e36c5cc9080c32bf85c156a662fba0a2b280e","ExceptionalMarkCoverGroup5.lean":"aea095be8c19f7e042639913b5abd7e916d55a642fbfe54d8d91da6749ab5345","ExceptionalMarkCoverGroup6.lean":"7f085f4b336a8508ead7df3f2e904df5b7dab5f17f2ea64d287a8654e332a773","ExceptionalMarkCoverGroup7.lean":"126e315ac99014fe0b538991499239dde4ccac17439158abb1fc764c17379ab2","ExceptionalMarkCoverGroup8.lean":"de087c3f1710c24db66faaa1d7e47fb25de0f3d7a59a49911762ceecee4470ca","ExceptionalMarkCoverGroup9.lean":"75f55741ed6afa36d3c83235d850c8514fe99d1abcb323940a83a4ae56a7fbc3","ExceptionalMarkCoverGroup10.lean":"dc43c5dcf72e8190629e50f14b67443f1d8bc29f06e86d5ad5e52d6352f26dbd","ExceptionalMarkCoverComplete.lean":"90e30d8ba1207ae58539e946de1e1f795f0a097ff2eed129959a537ad45c44b3"}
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
