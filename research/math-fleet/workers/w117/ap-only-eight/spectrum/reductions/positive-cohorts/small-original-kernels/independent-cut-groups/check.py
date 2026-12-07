"""Check regenerated cut groups for two historical original proofs and their canonical parent."""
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

from concurrent.futures import ThreadPoolExecutor
input_root=root/"input"
producer=root/"producer/research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/direct-1200-1800"
details=[]
allmods=[]
for item in plan["choices"]:
    record=json.loads((input_root/item["path"]).read_text())
    raw=bytearray()
    for part in record["parts"]:
        data=(input_root/part["path"]).read_bytes()
        assert len(data)==part["bytes"] and sha(data)==part["sha256"] and git(data)==part["git"]
        raw.extend(data)
    assert sha(raw)==item["sha256"]==record["raw_sha256"] and len(raw)==item["words"]*2
    (work/"original.u16").write_bytes(raw)
    (work/"header.json").write_text(json.dumps(item))
    subprocess.run([sys.executable,str(here/"emit.py"),str(producer),str(work/"header.json"),str(work/"original.u16"),str(work)],check=True)
    m=json.loads((work/(item["module"]+"-sources.json")).read_text())
    assert m["words"]==item["words"] and m["guard"]==item["guard"]
    assert all(sha((work/(n+".lean")).read_bytes())==h for n,h in m["source_sha256"].items())
    first,*others=m["independent_groups"]
    check(first,"GreenHitting."+item["module"]+".B0000.solve")
    with ThreadPoolExecutor(max_workers=2) as pool:
        for _ in pool.map(check,others):pass
    for n in m["links"]:check(n)
    check(item["module"]+"Numerical","GreenHitting."+item["module"]+".signedNumerical")
    check(item["module"]+"Original","GreenHitting."+item["module"]+".signedOriginal")
    shutil.copyfile(work/(item["module"]+"-sources.json"),pack/(item["module"]+"-sources.json"))
    allmods.extend(m["modules"])
    details.append({k:m[k] for k in ["module","guard","words","cuts","boundary_states","maximum_chunk_height","maximum_group_inputs"]})
d=here.parent
extra=[(d/"combined-2050/relative-root/RelativeCore.lean","RelativeCore",None),(d/"HistoricalRUPBase.lean","HistoricalRUPBase",None),(here/"Close980.lean","Close980","W117Original980.canonical")]
for file,n,declaration in extra:
    shutil.copyfile(file,work/(n+".lean"));check(n,declaration);allmods.append(n)
hashes={}
with tarfile.open(pack/"ordinary-objects.tgz","w:gz",compresslevel=4) as tar:
    for n in allmods:
        for ext in ["lean","olean"]:
            key=n+"."+ext
            hashes[key]=sha((work/key).read_bytes())
            tar.add(work/key,arcname=key)
receipt={"source_ref":os.environ["GITHUB_SHA"],"source_sha256":plan["choices"],"formal":plan["upstream_FormalConjectures"],"mathlib":plan["mathlib"],"lean":lean,"authentic_base":base,"checked":details,"modules":len(allmods),"source_objects_sha256":hashes,"object_archive_sha256":sha((pack/"ordinary-objects.tgz").read_bytes()),"final":"W117Original980.canonical","final_oracle_audit":(pack/"Close980.log").read_text(),"whole_H4":False}
(pack/"verified-980.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("CANONICAL 980 KERNEL SUCCESS",sum(x["words"] for x in details),len(allmods),receipt["object_archive_sha256"],flush=True)
