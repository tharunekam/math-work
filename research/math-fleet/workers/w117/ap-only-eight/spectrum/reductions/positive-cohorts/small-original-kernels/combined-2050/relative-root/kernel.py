"""Restore the genuine canonical reduction and bind the exact signed residual root."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,zipfile
here=Path(__file__).resolve().parent
root=Path.cwd().resolve(); work=root/'work';pack=root/'receipts';work.mkdir(exist_ok=True);pack.mkdir(exist_ok=True)
formal=root/'formal';plan=json.load((here/'source-plan.json').open())
sha=lambda b:hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
def member(z,name):
    n=[s for s in z.namelist() if s.split('/')[-1]==name];assert len(n)==1,(name,n)
    return z.read(n[0])
def restore_base(path):
    binary=path.read_bytes();old=plan['base_artifact'];assert len(binary)==old['bytes'] and sha(binary)==old['sha256']
    with zipfile.ZipFile(io.BytesIO(binary)) as z:
        r=json.loads(member(z,'verified.json'));bundle=member(z,'sources-and-objects.tgz')
        assert sha(bundle)==r['archive_sha256'] and r['formal']==plan['upstream_FormalConjectures'] and r['mathlib']==plan['mathlib']
        with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as t:
            for n in ['PureCut','OriginalBridge','SignedOfCut','HistoricalCover','CaseTree','ResidualCases','KernelBridge']:
                for ext in ['lean','olean']:
                    nm=n+'.'+ext;b=t.extractfile(nm).read();assert sha(b)==r['source_object_sha256'][nm]
                    (work/nm).write_bytes(b)
    return {'original_artifact_id':old['id'],'original_artifact_sha256':old['sha256'],'original_archive':r['archive_sha256']}
base=restore_base(Path(sys.argv[1]))
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()==plan['upstream_FormalConjectures']
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()==plan['mathlib']
env=dict(os.environ,LEAN_PATH=str(work)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
def check(n,expected=None):
    c=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean']
    t=pack/(n+'.time');print('Checking',n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(t),*c],cwd=work,env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(pack/(n+'.log')).write_text(log)
    rec={'module':n,'command':c,'elapsed_rss_exit':t.read_text().strip(),'exit':p.returncode,'stdout':log}
    with (pack/'steps.jsonl').open('a') as f: f.write(json.dumps(rec)+'\n')
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-2300:]))
    if expected:
        axioms=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log)
        assert any(prop==expected for prop,_ in axioms),(expected,log)
        assert all(set(s.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,s in axioms)
    return rec
mods=['RelativeCore','Relative141','EndpointReflection','CanonicalRelative141']
for name in mods:
    file = (root/'input'/"research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/boundary-reflection/EndpointReflection.lean") if name=='EndpointReflection' else here/(name+'.lean')
    if name=='EndpointReflection': assert git(file.read_bytes())=='d7b32e12d801f9eaab081037b869906e2e3a4f81'
    shutil.copy2(file,work/(name+'.lean'))
    expected={'RelativeCore':'W117Relative.entail','Relative141':'W117Relative141.relative_root','CanonicalRelative141':'W117Relative141.canonical_H4'}
    check(name,expected.get(name))
hashes={}
with tarfile.open(pack/'source-and-objects.tgz','w:gz',compresslevel=4) as t:
    for name in mods:
        for ext in ['lean','olean']:
            p=work/(name+'.'+ext)
            hashes[p.name]=sha(p.read_bytes())
            t.add(p,arcname=p.name)
rec={'scope':'conditional original H4 with 263 signed premises and a 96-step positive-unit proof','source_git':os.environ['GITHUB_SHA'],'lean':lean,'formal':plan['upstream_FormalConjectures'],'mathlib':plan['mathlib'],'physical_base':base,'roster_sha256':plan['roster_sha256'],'covered_at_frozen_snapshot':2050,'frozen_outstanding':141,'source_premises':263,'original_rows_used':19,'positive_steps':96,'hints':386,'hashes':hashes,'archive_sha256':sha((pack/'source-and-objects.tgz').read_bytes()),'actual_unconditional_H4':False}
(pack/'canonical-relative.json').write_text(json.dumps(rec,indent=2)+'\n')
