"""Check the six-view upper bound with the pinned Lean compiler and the saved planar dependencies."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json, os, re, subprocess, sys, time

here = Path(__file__).resolve().parent
planar = here.parent/'planar'
binary = Path(sys.argv[1]).resolve()
version = subprocess.check_output([str(binary),'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
mods=['SixData','SixBits','SixMask2','SixMask3',*['SixFour'+str(i) for i in range(5)],'SixMask4',*['SixFive'+str(i) for i in range(15)],
      'SixMask5','SixMask6','SixSound','SixViews',*['SixView'+str(i) for i in range(6)],'SixCover','SixAudit']
def digest(p):return sha256(p.read_bytes()).hexdigest()
base={}
def visit(n):
    if n in base:return
    p=planar/(n+'.lean')
    if not p.is_file():return
    ob=planar/(n+'.olean')
    assert ob.is_file(),(n,'rebuild planar/ dependencies first')
    base[n]=dict(source_sha256=digest(p),object_sha256=digest(ob))
    for v in re.findall(r'^import (\w+)',p.read_text(),re.M):visit(v)
for name in ['PlanarWitness','PlanarGeometry','PlanarTransfer']:visit(name)
report={'compiler':version,'binary_sha256':digest(binary),'coordinate_input_sha256':digest(planar/'six-lists.json'),
        'dependencies':base,'modules':{}}
with TemporaryDirectory(dir=here) as tmp:
    build=Path(tmp)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[build,planar])))
    for n in mods:
        src=here/(n+'.lean')
        (build/src.name).write_bytes(src.read_bytes())
        cmd=[str(binary),'-j1','-M650','-DmaxRecDepth=100000','-DmaxHeartbeats=1000000','-DwarningAsError=true']
        if n!='SixAudit':cmd+=['-o',n+'.olean']
        cmd.append(src.name)
        start=time.monotonic()
        run=subprocess.run(cmd,cwd=build,env=env,capture_output=True,text=True,timeout=180)
        log=run.stdout+run.stderr
        row=dict(source_sha256=digest(src),command=cmd,exit=run.returncode,seconds=round(time.monotonic()-start,3),log=log)
        report['modules'][n]=row
        if run.returncode or 'warning:' in log:
            (here/'first-failure.json').write_text(json.dumps(report,indent=2)+'\n')
            sys.exit(n+' failed: '+log[-3500:])
        if n!='SixAudit':row['object_sha256']=digest(build/(n+'.olean'))
        print(n,row['seconds'],flush=True)
    output=report['modules']['SixAudit']['log']
    ax=re.findall(r"'W386SixCover\.(\w+)' depends on axioms: \[([^\]]*)\]",output)
    absent=set(re.findall(r"'W386SixCover\.(\w+)' does not depend on any axioms",output))
    assert absent|{k for k,v in ax}=={'six_cover','view_properties','seed_transform','similarity','reindex_inverse'},output
    assert all(set(v.split(', '))<={'propext','Classical.choice','Quot.sound'} for k,v in ax)
report['status']='accepted'
(here/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
