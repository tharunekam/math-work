"""Check the fourteen original signed AP witnesses on the blue261 side of the five-red exclusion."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,zipfile
here=Path(__file__).resolve().parent
root=Path.cwd().resolve(); work=root/'work';pack=root/'receipts';work.mkdir(exist_ok=True);pack.mkdir(exist_ok=True)
formal=root/'formal';plan=json.load((here/'kernel-inputs.json').open())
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
base=restore_base(Path(sys.argv[2]))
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
def archive(mods,scope,details):
    hashes={}
    with tarfile.open(pack/'objects.tgz','w:gz',compresslevel=4) as t:
        for n in mods:
            for e in ['lean','olean']:
                file=n+'.'+e;hashes[file]=sha((work/file).read_bytes());t.add(work/file,arcname=file)
    x={'source_root_git':os.environ['GITHUB_SHA'],'formal':plan['upstream_FormalConjectures'],'mathlib':plan['mathlib'],'lean':lean,'base':base,'scope':scope,'details':details,'source_object_hashes':hashes,'bundle_sha256':sha((pack/'objects.tgz').read_bytes()),'complete_H4':False}
    (pack/'verified-blue-five.json').write_text(json.dumps(x,indent=2)+'\n')
def compute(group):
    prod=root/'producer'/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/direct-1200-1800'
    assert git((prod/'kernel_case.py').read_bytes())=='79852a2ff6e4fd64144fbfe39f2c52771a69b15c'
    assert git((prod/'emit_signed.py').read_bytes())=='97cc51136c381020dba30a3278ed91240666d3f2'
    assert git((prod/'Canonical.lean.in').read_bytes())=='ea0daeab8b320d234394ee2cd64e09188cc6a8a1'
    mods=[];results=[]
    for i in plan['groups'][group]['ids']:
        item=plan['components'][i-1];assert item['index']==i;rec=item['record'];pieces=[]
        for row in item['parts']:
            b=(root/'input'/row['path']).read_bytes();assert git(b)==row['sha'];pieces.append(b)
        b=b''.join(pieces);raw=gzip.decompress(b) if item['codec']=='gzip' else b
        assert len(raw)==2*rec['words'] and sha(raw)==rec['sha256']
        gz=gzip.compress(raw,3,mtime=0);(work/'input.gz').write_bytes(gz)
        header={'canonical_id':1932,'component':'Choice'+str(100+i),'source_checked':True,'source_roster_git':'858730a9e0d947ca88c10b054d97980925d7640e','guard':rec['guard'],'original_proof':{'nodes':rec['words']},'original_ordinal_sha256':sha(raw),'compressed_sha256':sha(gz)}
        (work/'guard.json').write_text(json.dumps(header))
        subprocess.run([sys.executable,str(prod/'kernel_case.py'),str(work/'guard.json'),str(work/'input.gz'),str(work)],check=True)
        prefix='CanonicalCase1932Choice'+str(100+i);m=json.load((work/(prefix+'-sources.json')).open())
        assert m['true_AP_words']==rec['words'] and m['canonical_id']==1932 and m['maximum_chunk_height']<=19
        assert m['zero_based_reds']==[l-1 for l in rec['guard'] if l>0]
        assert m['zero_based_blues']==[-l-1 for l in rec['guard'] if l<0]
        for n in m['modules']:
            assert sha((work/(n+'.lean')).read_bytes())==m['source_sha256'][n]
            theorem='GreenHitting.'+prefix+'.signedOriginal' if n==prefix+'Original' else None
            check(n,theorem);mods.append(n)
        results.append({'index':i,'signed_original_guard':rec['guard'],'raw_sha256':sha(raw),'words':rec['words'],'cut_count':m['chunk_count'],'modules':len(m['modules']),'theorem':'GreenHitting.'+prefix+'.signedOriginal'})
        shutil.copyfile(work/(prefix+'-sources.json'),pack/(prefix+'-sources.json'))
    archive(mods,'original numeric cofactors',results)
def final(paths):
    verified=[];indices=set()
    for file in sorted(paths.glob('*.zip')):
        with zipfile.ZipFile(file) as z:
            d=json.loads(member(z,'verified-blue-five.json'));b=member(z,'objects.tgz')
            assert d['scope']=='original numeric cofactors' and d['formal']==plan['upstream_FormalConjectures'] and sha(b)==d['bundle_sha256']
            for a in d['details']:
                k=a['index'];assert k not in indices and a['raw_sha256']==plan['components'][k-1]['record']['sha256'];indices.add(k)
            with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:
                for name,h in d['source_object_hashes'].items():
                    assert re.fullmatch(r'CanonicalCase1932Choice1[0-9][0-9][0-9A-Za-z]+\.(?:lean|olean)',name)
                    x=t.extractfile(name).read();assert sha(x)==h;(work/name).write_bytes(x)
            verified.append({'source_job_artifact':file.name,'artifact_sha256':sha(file.read_bytes()),'components':sorted(x['index'] for x in d['details'])})
    assert indices==set(range(1,15))
    shutil.copyfile(here/'BlueBound1932.lean',work/'BlueBound1932.lean');r=check('BlueBound1932','W117FiveBlue1932.blue_original')
    assert 'W117FiveBlue1932.original_of_red261' in r['stdout']
    archive(['BlueBound1932'],'genuine blue261 exclusion and five-red consequence assuming the separate red261 theorem',{'source_arms':verified,'original_signed_one_based':plan['blue_target'],'original_cnf_lean_theorem':'W117FiveBlue1932.blue_original','oracle_free_kernel':r})
if sys.argv[1]=='final':final(Path(sys.argv[3]))
else:compute(int(sys.argv[1]))
