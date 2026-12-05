"""Compile exact unaugmented canonical adapters for independently verified source-unit and hard-blue facts."""
from pathlib import Path
import hashlib,json,os,subprocess,time,resource,re,tempfile
D=Path(__file__).resolve().parent;R=D.parent;fc=Path('/workspace/scratch/09373218be96/lean-audit/fc');lean=fc.parent/'installed-lean-4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert subprocess.check_output(['git','-C',str(fc),'rev-parse','HEAD'],text=True).strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git','-C',str(fc/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
for rel,h in [('kernel/KernelBridge.olean','1818330f7b47f09acad552fdeab9356fe8306fb8b86b42e1fae7add6e8f5555a'),('kernel/ResidualCases.olean','7e304592916f8c19c96f3dd2da29758605be1f7df360d2a8b03c0d1b9e7afb2f'),('kernel/SparseCore.olean','ee138c49e1077fca64b3f0d1b4a4ddab7bd33533a91e3620bda2061f4bbc8d7c'),('strengthened/F6OriginalModel.olean','74eb6da20e6bfea3e0258a77e1eddfceb1527efe78457db8c65dea62182eaa6f')]:assert sha(R/rel)==h
paths=[D,D/'hard-five-blue',R/'strengthened',R/'strengthened/shared-units',R/'kernel',R/'fast-propagation',fc/'.lake/build/lib/lean']+[i/'.lake/build/lib/lean' for i in sorted((fc/'.lake/packages').iterdir())]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
for directory,m,k in [(D/'hard-five-blue','F6OriginalDeepHardBlue',3),(D,'F6OriginalTerminalUnits',1)]:
    cmd=[str(lean),'-j1','-o',m+'.olean',m+'.lean'];before=time.monotonic();
    with tempfile.TemporaryFile(mode='w+') as logfile:
        proc=subprocess.Popen(cmd, cwd=directory, env=env, stdout=logfile, stderr=subprocess.STDOUT)
        _,status,usage=os.wait4(proc.pid,0); returncode=os.waitstatus_to_exitcode(status);proc.returncode=returncode
        logfile.seek(0); stdout=logfile.read()
    verdict=directory/(m+'.olean');report=dict(formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',lean=subprocess.check_output([str(lean),'--version'],text=True).strip(),cmd=cmd,source_sha256=sha(directory/(m+'.lean')),exit=returncode,seconds=round(time.monotonic()-before,4),peak_rss_kib=usage.ru_maxrss,stdout=stdout)
    if returncode==0:
        report['olean_sha256']=sha(verdict)
        matches=re.findall(r'depends on axioms: \[([^\]]*)\]',report['stdout'])
        assert len(matches)==k and all({a.strip() for a in s.split(',')}<={'propext','Quot.sound','Classical.choice'} for s in matches) and not re.search(r'error:|warning:|sorryAx',report['stdout'])
    (directory/(m+'-receipt.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
    if returncode:raise SystemExit(returncode)

