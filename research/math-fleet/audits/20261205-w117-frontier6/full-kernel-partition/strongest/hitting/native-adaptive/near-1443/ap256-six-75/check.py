from pathlib import Path
import hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,zipfile
root=Path(sys.argv[1]).resolve();formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
hist=root/'full-kernel-partition/strongest/historical-six';packet=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
record=json.loads((packet/'results.json').read_bytes());v=record['trials'][0]
assert v['sha256']=='277aee4b167bcc17122b779e990536a1df01fdf3d8903c07c9af90dcbbe2cab9' and v['g']==[75,90,111,114,118,148]
raw=b''.join((packet/p['name']).read_bytes()for p in record['parts'])
assert sha(raw)==v['sha256'] and len(raw)==2009346
ind=subprocess.check_output(['node',str(packet.parent/'audit-trials.cjs'),str(packet)],text=True);(out/'original-replay.log').write_text(ind);print(ind,flush=True)
base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip';assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
with zipfile.ZipFile(base)as z:
 hs={n:h for h,n in (l.split()for l in z.read('sources.sha256').decode().splitlines())}
 with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
  for name in ['KernelBridge','ResidualCases']:
   f=name+'.lean';b=t.extractfile(f).read();assert sha(b)==hs[f];(formal/f).write_bytes(b)
with zipfile.ZipFile(root/'full-kernel-partition/strongest/hitting/six-direct/case3/lean-sources.zip')as z:
 md=json.loads(z.read('verified-inputs.json'))
 for nm in ['PureCut','OriginalBridge']:
  b=z.read(nm+'.lean');assert sha(b)==md['source_sha256'][nm];(formal/(nm+'.lean')).write_bytes(b)

bases={'APCore':'bd3640025ec469dc8e4767b496ea597fe4617ac0','APWindow':'7a34b51dc57beaa285db126afecf90d3841c37f9','APAnyPattern':'7a39c8310d0e26d04dd3b7704a8772336d2fe596','APFromModel':'5e416a33ed02d99b5f6f96251aa2c92971936b02'}
for n,h in bases.items():
    content=(packet/(n+'.lean')).read_bytes();assert git(content)==h;(formal/(n+'.lean')).write_bytes(content)
shutil.copyfile(packet/'OriginalSix.lean',formal/'OriginalSix.lean')
mods=['KernelBridge','ResidualCases','PureCut','OriginalBridge','APCore','APWindow','APAnyPattern','APFromModel']
dest=Path('partition').resolve();dest.mkdir();(dest/'original.u16').write_bytes(raw)
subprocess.run([sys.executable,str(packet/'generate.py'),str(dest/'original.u16'),str(dest),'--limit','220','--shards','14'],check=True)
info=json.loads((dest/'partition.json').read_bytes());assert info['true_AP_words']==1004673
(out/'partition.json').write_bytes((dest/'partition.json').read_bytes())
ns='GreenAP256'
states=(dest/'APStates.lean').read_text().splitlines(); lines=[x for x in states if x.startswith('def s')]
assert len(lines)==info['chunk_count']
state_parts=[]
for i in range(0,len(lines),384):
    n='APSState'+str(i//384).zfill(3);state_parts.append(n)
    (formal/(n+'.lean')).write_text('import APCore\nnamespace '+ns+'\n'+'\n'.join(lines[i:i+384])+'\nend '+ns+'\n')
(formal/'APStates.lean').write_text(''.join('import '+n+'\n' for n in state_parts));mods+=state_parts+['APStates']
def declarations(src):
    found = re.findall(r"(?m)^theorem step(\d+) [^\n]*\n  refuteChunk [^\n]+\n", src)
    spans = re.findall(r"(?m)^theorem step\d+ [^\n]*\n  refuteChunk [^\n]+\n", src)
    assert spans and len(spans)==len(found)==src.count("theorem step")
    return list(zip(map(int,found),spans))
def parts(name,src):
    decl = declarations(src)
    header = src[:src.index("theorem step")]
    out = {}
    for i in range(0,len(decl),12):
        name_i = f"{name}Part{i//12:02}"
        group = decl[i:i+12]
        out[name_i] = header + "".join(s for _,s in group) + "end GreenAP256\n" + "".join(f"#print axioms GreenAP256.step{x}\n" for x in dict.fromkeys([group[0][0],group[-1][0]]))
    aggregator = "".join(f"import {p}\n" for p in out) + f"#print axioms GreenAP256.step{decl[0][0]}\n"
    return out, aggregator
for i in range(14):
    n=f'APShard{i:02}';blocks,fac=parts(n,(dest/(n+'.lean')).read_text())
    for key,value in blocks.items():(formal/(key+'.lean')).write_text(value);mods.append(key)
    (formal/(n+'.lean')).write_text(fac);mods.append(n)
joined=(dest/'APJoined.lean').read_text()
a=joined.index('theorem p0 ');b=joined.index('def seed :');common=joined[:a];prooflines=joined[a:b].strip().splitlines()
assert len(prooflines)==info['chunk_count'] and all(x.startswith('theorem p') for x in prooflines)
last=None
for i in range(0,len(prooflines),384):
 n=f'APSixJoin{i//384:03}'
 header=common if last is None else 'import '+last+'\nnamespace '+ns+'\nset_option maxRecDepth 200000\nset_option maxHeartbeats 160000000\n'
 (formal/(n+'.lean')).write_text(header+'\n'.join(prooflines[i:i+384])+'\nend '+ns+'\n')
 mods.append(n);last=n
assert last
(formal/'APJoined.lean').write_text('import '+last+'\nnamespace '+ns+'\nset_option maxRecDepth 200000\nset_option maxHeartbeats 160000000\n'+joined[b:])
mods.extend(['APJoined','OriginalSix']);assert len(set(mods))==len(mods)
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}
for n in mods:
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time');print('Checking '+n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True);log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    record=dict(module=n,command=cmd,exit=p.returncode,stdout=log,time=timer.read_text().strip())
    with (out/'steps.jsonl').open('a')as f:f.write(json.dumps(record)+'\n')
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    for declaration in log.splitlines():
        if " depends on axioms: [" in declaration:
            name,_,axioms=declaration.partition(" depends on axioms: [")
            assert axioms.endswith(']');axioms=axioms[:-1];name=name.strip().strip("'")
            assert set(axioms.split(', '))<={'propext','Classical.choice','Quot.sound'};decls[name]=axioms
        elif declaration.endswith(' does not depend on any axioms'):
            name=declaration.removesuffix(' does not depend on any axioms').strip().strip("'");decls[name]=''
    for ext in ['lean','olean']:
        file=formal/(n+'.'+ext);objects[file.name]=sha(file.read_bytes())
expected=['GreenAP256.templateSix','Green17PureSix.originalForward','Green17PureSix.originalBackward']
assert all(n in decls for n in expected),(expected,decls)
archive=out/'all-sources-and-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4) as tar:
    for f in objects:tar.add(formal/f,arcname=f)
receipt=dict(head=os.environ['GITHUB_SHA'],formal=fc,mathlib=ml,lean=version,words=1004673,red_cells=v['g'],raw_sha256=v['sha256'],modules=len(mods),placements=46,source_object_sha256=objects,decls={n:decls[n] for n in expected},archive_sha256=sha(archive.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(receipt,indent=2)+'\n');print('ORDINARY ORIGINAL 46',len(mods),flush=True)
