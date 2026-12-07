"""Compile the eight core proofs, the authenticated original CNF adapter, and the conditional projected root."""
import hashlib,json,os,re,shutil,subprocess,tarfile,time
from pathlib import Path
repo=Path('input').resolve()
formal=Path('formal').resolve()
out=Path('receipts').resolve();out.mkdir(exist_ok=True)
build=Path('build').resolve();build.mkdir(exist_ok=True)
root=repo/'research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/direct-original-eight/'
source_projection=root.parent/'combined-2071/relative-root/Core237.lean'
def sha(b):return hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
old={'KernelBridge':'160c74affb663471fcd49024ed41b737ce860d8b','ResidualCases':'036839ef13f34119d631416887f3dfc7f9fb4034','CaseTree':'076515e97807e4096ee64b1d327701cab92ebe57'}
for name,g in old.items():
    b=subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json','repos/tharunekam/math-work/git/blobs/'+g])
    assert gitblob(b)==g,(name,len(b))
    (build/(name+'.lean')).write_bytes(b)
shutil.copyfile(root.parent/'HistoricalRUPBase.lean',build/'HistoricalRUPBase.lean')
assert gitblob((build/'HistoricalRUPBase.lean').read_bytes())=='c3d780dadd3e519a75e987c34a9ccbeddeb8cff2'
for name in ['EightDirect','CanonicalEight','ProjectedOriginal']:shutil.copyfile(root/(name+'.lean'),build/(name+'.lean'))
shutil.copyfile(source_projection,build/'Core237.lean')
assert sha((build/'Core237.lean').read_bytes())=='7db51b1b80dbe845d346cc96bb3fe5aba8e346e0bd8e02c20a56fe20863b6ba4'
assert sha((build/'EightDirect.lean').read_bytes())==json.loads((root/'source-map.json').read_text())['typed_source_sha256']
data=json.loads((root/'source-map.json').read_text())
assert sha((build/'CanonicalEight.lean').read_bytes())==data['canonical_source_sha256']
assert data['removed_assumptions']==177
def rev(cwd):return subprocess.check_output(['git','rev-parse','HEAD'],cwd=cwd,text=True).strip()
fc=rev(formal);ml=rev(formal/'.lake/packages/mathlib')
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(build)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
lean=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
ids=[552,758,761,951,1171,1535,1846,1964]
expected={'Core237':['W117Projected2071.refute'],'EightDirect':['W117Case'+str(i)+'.historical' for i in ids],'CanonicalEight':['W117DirectOriginal.model_of_original']+['W117DirectOriginal.canonical'+str(i) for i in ids]+['W117DirectOriginal.strong'+str(i) for i in ids],'ProjectedOriginal':['W117DirectOriginal.projected_of_original']}
steps=[]
for name in ['Core237','EightDirect','KernelBridge','ResidualCases','CaseTree','HistoricalRUPBase','CanonicalEight','ProjectedOriginal']:
    t=time.monotonic();cmd=['lean','-j1','-M','5300','-s','65536','-o',name+'.olean',name+'.lean']
    r=subprocess.run(cmd,cwd=build,env=env,capture_output=True,text=True)
    output=r.stdout+r.stderr;(out/(name+'.log')).write_text(output)
    row={'module':name,'seconds':time.monotonic()-t,'command':cmd,'exit':r.returncode,'source_sha256':sha((build/(name+'.lean')).read_bytes()),'stdout_sha256':sha(output.encode())}
    steps.append(row);(out/'steps.json').write_text(json.dumps(steps,indent=2)+'\n')
    print(name,r.returncode,round(row['seconds'],3),output[-700:],flush=True)
    if r.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',output):raise RuntimeError(name+': '+output[-1900:])
    row['object_sha256']=sha((build/(name+'.olean')).read_bytes())
    for th in expected.get(name,[]):
        no="'"+th+"' does not depend on any axioms"
        if no in output:continue
        hit=re.search("'"+re.escape(th)+r"' depends on axioms: \[([^\]]*)\]",output)
        assert hit and set(hit[1].split(', '))<={'propext','Classical.choice','Quot.sound'},(name,th)
        assert name not in ['Core237','EightDirect'],(name,'core proof used axioms')
with tarfile.open(out/'sources-objects.tar.gz','w:gz') as archive:
    for f in sorted(build.iterdir()):
        if f.suffix in ('.lean','.olean'):archive.add(f,arcname=f.name)
proof={'strictly_stronger_original_exclusions':ids,'removed_original_signed_antecedents':177,'original_cases':ids,'whole_H4':False,'relative_root_open_guards':120,'lean':lean,'input_head':rev(repo),'formal':fc,'mathlib':ml,'steps':steps,'archive_sha256':sha((out/'sources-objects.tar.gz').read_bytes())}
(out/'verified.json').write_text(json.dumps(proof,indent=2)+'\n')
