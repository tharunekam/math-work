"""Rebuild both source archives, the registered catalogue helper and the explicit numerical theorem."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tarfile,time
old=Path(sys.argv[1]).resolve();new=Path(sys.argv[2]).resolve();out=Path(sys.argv[3]).resolve();out.mkdir(parents=True,exist_ok=False)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def unpack(archive,want,dest):
    assert sha(archive)==want
    with tarfile.open(archive)as a:
        for line in a.extractfile('SHA256SUMS').read().decode().splitlines():
            h,s=line.split('  ',1);p=Path(s)
            assert not p.is_absolute() and '..' not in p.parts
            b=a.extractfile(s).read();assert hashlib.sha256(b).hexdigest()==h
            q=dest/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
unpack(old/'769551-source-and-receipts.tar.gz','e934d996adec3fdadcbed52573b005c42e344a049f3a57d5d59ed6168086e02b',out/'old')
unpack(new/'810047-source-and-receipts.tar.gz','055d4a276c79907793a476591a6b8b3b62010842d8417ec5d704a75dc16d2ff1',out/'new')
shutil.copy(old/'PrimeProgressions.lean',out/'old'/'PrimeProgressions.lean')
lean=shutil.which('lean');ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '4.33.1' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'in ver
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x)for x in [out/'new',out/'old',out/'old/support',out/'old/slices'])+os.pathsep+os.environ['LEAN_PATH']);rec=[]
def compile(p,want,expected=None):
    if expected is not None:assert sha(p)==expected
    dest=p.with_suffix('.olean');cmd=[lean,'-j1','-M2800','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(p.parent),'-o',str(dest),str(p)]
    start=time.monotonic();v=subprocess.run(cmd,cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    items=[json.loads(x)for x in v.stdout.splitlines()if x];aud=[i['data']for i in items if 'axioms'in i['data']]
    ax={z for msg in aud for group in re.findall(r'\[([^\]]*)\]',msg)for z in group.split(', ')}
    ok=v.returncode==0 and want==len(aud) and all(i['severity']=='information'for i in items) and ax<={'Classical.choice','Quot.sound','propext'} and dest.exists()
    rec.append(dict(source=str(p.relative_to(out)),source_sha256=sha(p),output_sha256=sha(dest)if dest.exists()else None,argv=cmd,exit=v.returncode,accepted=ok,elapsed_seconds=round(time.monotonic()-start,3),stdout=v.stdout.decode()))
    (out/'all-receipts.json').write_text(json.dumps(dict(version=ver,modules=rec),indent=2)+'\n')
    print(p.stem,v.returncode,len(aud),ok,flush=True)
    if not ok:raise SystemExit(1)
for n in ['CoverBlock','BitCover']:
    p=out/'old/support'/(n+'.lean');compile(p,len(re.findall('(?m)^#print axioms ',p.read_text())))
sdir=out/'old/slices';m=json.loads((sdir/'slices.json').read_bytes())
for n in m['order']:
    p=sdir/(n+'.lean');compile(p,0 if n in ['Bit769552Anchor','Bit769552LightAnchor']else 1,m['sources'][p.name])
compile(out/'old/PrimeProgressions.lean',1)
newdir=out/'new';m=json.loads((newdir/'order.json').read_bytes())
for n in m['modules']:
    p=newdir/(n+'.lean');compile(p,0 if n=='ExtensionConstants'else (2 if n=='Cover810047'else 1),m['hashes'][n])
compile(newdir/'Canonical810047.lean',1)
