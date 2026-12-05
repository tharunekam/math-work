"""Run the ordinary Lean kernel on each frozen original six-red cut and its historical consequence."""
from pathlib import Path
import os,sys,hashlib,json,zipfile,io,tarfile,re,subprocess
d=Path(sys.argv[1]).resolve(); formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
base=d/'kernel-receipts/historical6-rTTTTT-47501172084.zip'
b=base.read_bytes();assert sha(b)=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
z=zipfile.ZipFile(io.BytesIO(b))
base_names=['KernelBridge','ResidualCases','SparseCore']
hashes={n:h for h,n in (l.split() for l in z.read('sources.sha256').decode().splitlines())}
with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz') as t:
 for n in base_names:
  f=n+'.lean';c=t.extractfile(f).read();assert sha(c)==hashes[f];(formal/f).write_bytes(c)
import gzip,shutil,tempfile,time
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
root=d/'full-kernel-partition/strongest'
hist=root/'historical-six'
packet=hist/'shared-25-prefix'
request=packet/'signed-ap-kernel'
state=json.loads((packet/'guard-minimization.json').read_bytes())
guard=state['strongest_verified_guard']
assert guard==[-263,-264,-265,-266,-267,-269,-270,-272,276,-259,260,-247,245,-229,238,-207,202,219]
source=json.loads((packet/'entire-25-prefix.json').read_bytes())
assert source['all_canonical_ids']==list(range(1997,2043)) and source['raw_sha256']=='92f495b62f1b2f6a0eb4a2826ef232a6f25979666b4c68d3c8508ec376b121e3' and state['source_replay_of_18']['audit']['unit_conflicts']==319188
form=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
formula_bytes=form.read_bytes();assert sha(formula_bytes)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
native=Path('prefix18-native').resolve();native.mkdir()
(nsource:=native/'hitting.cpp').write_bytes((root/'hitting/hitting.cpp').read_bytes())
subprocess.run([sys.executable,str(root/'hitting/make_tree.py')],cwd=native,check=True)
cpp=native/'hitting_tree.cpp';src=cpp.read_text();assert src.count('proof_words>250000')==1
cpp.write_text(src.replace('proof_words>250000','proof_words>8000000'))
subprocess.run(['g++','-O3','-std=c++20',str(cpp),'-o',str(native/'source_search')],check=True)
(native/'guard.txt').write_text(' '.join(map(str,guard))+'\n')
t0=time.monotonic()
p=subprocess.run([str(native/'source_search'),str(form),'1200','cube','guard.txt'],cwd=native,text=True,capture_output=True)
(out/'source-search.log').write_text(p.stdout+p.stderr)
if p.returncode!=20 or p.stdout.splitlines()[-1]!='UNSAT':raise RuntimeError(('signed native source',p.returncode,p.stdout[-1000:],p.stderr[-1000:]))
cert=native/'hitting-certificate.bin';data=cert.read_bytes();assert len(data)>0 and len(data)%2==0
(out/'prefix18-original-ap.u16.gz').write_bytes(gzip.compress(data,6,mtime=0))
native_info=dict(direct_postfix_source=source['raw_sha256'],guard=guard,source_formula_sha256=sha(formula_bytes),producer_sha256=sha(cpp.read_bytes()),original_producer_sha256=sha(nsource.read_bytes()),raw_sha256=sha(data),ordinals=len(data)//2,compressed_sha256=sha((out/'prefix18-original-ap.u16.gz').read_bytes()),search_seconds=round(time.monotonic()-t0,3))
(out/'native.json').write_text(json.dumps(native_info,indent=2)+'\n')
print('Original 18-cell AP proof',native_info,flush=True)
dest=native/'grammar'
shards=min(16,max(1,len(data)//960))
subprocess.run([sys.executable,str(request/'emit_geometry.py'),str(cert),str(dest),'--limit','240','--shards',str(shards),'--expected-sha',sha(data)],check=True)
info=json.loads((dest/'partition.json').read_bytes());assert info['true_AP_words']==len(data)//2 and info['original_positive_edges']==2279
(out/'partition.json').write_bytes((dest/'partition.json').read_bytes())
archive=zipfile.ZipFile(root/'hitting/six-direct/case3/lean-sources.zip')
basis=json.loads(archive.read('verified-inputs.json'))
for n in ['PureCut','OriginalBridge']:
 b=archive.read(n+'.lean');assert sha(b)==basis['source_sha256'][n];(formal/(n+'.lean')).write_bytes(b)
assert sha((formal/'PureCut.lean').read_bytes())=='34bb8e47d97a0e0e73f2e085721b21a449beea0d61a0602d97e89489b6627c9c'
for n,h,f in [('CaseTree','076515e97807e4096ee64b1d327701cab92ebe57',hist/'CaseTree.lean'),('HistoricalCover','858730a9e0d947ca88c10b054d97980925d7640e',hist/'HistoricalCover.lean'),('SignedOfCut','6f86e8c65790adc0ffac3b4da3a3f846366b8c7e',request/'SignedOfCut.lean')]:
 b=f.read_bytes();assert git(b)==h;(formal/(n+'.lean')).write_bytes(b)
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
        out[name_i] = header + "".join(s for _,s in group) + "end GreenHitting.F6Prefix18\n" + "".join(f"#print axioms GreenHitting.F6Prefix18.step{x}\n" for x in dict.fromkeys([group[0][0],group[-1][0]]))
    aggregator = "".join(f"import {p}\n" for p in out) + f"#print axioms GreenHitting.F6Prefix18.step{decl[0][0]}\n"
    return out, aggregator

ns='GreenHitting.F6Prefix18'
mods=[*base_names,'CaseTree','HistoricalCover','PureCut','SignedOfCut']
states=(dest/'APStates.lean').read_text().splitlines()
lines=[x for x in states if x.startswith('def s')]
assert len(lines)==info['chunk_count']
state_parts=[]
for i in range(0,len(lines),512):
 n='APSState'+str(i//512).zfill(3);state_parts.append(n)
 (formal/(n+'.lean')).write_text('import PureCut\nnamespace '+ns+'\n'+'\n'.join(lines[i:i+512])+'\nend '+ns+'\n')
(formal/'APStates.lean').write_text(''.join('import '+n+'\n' for n in state_parts))
mods.extend(state_parts+['APStates'])
for i in range(shards):
 n=f'APShard{i:02}';s=(dest/(n+'.lean')).read_text();blocks,fac=parts(n,s)
 for key,value in blocks.items():(formal/(key+'.lean')).write_text(value);mods.append(key)
 (formal/(n+'.lean')).write_text(fac);mods.append(n)
joined=(dest/'APJoined.lean').read_text()
a=joined.index('theorem p0 ');b=joined.index('def seed :');common=joined[:a];prooflines=joined[a:b].strip().splitlines()
assert len(prooflines)==info['chunk_count'] and all(x.startswith('theorem p') for x in prooflines)
last=None
for i in range(0,len(prooflines),384):
 n=f'APSPrefixJoin{i//384:03}'
 header=common if last is None else 'import '+last+'\nnamespace '+ns+'\nset_option maxRecDepth 200000\nset_option maxHeartbeats 160000000\n'
 (formal/(n+'.lean')).write_text(header+'\n'.join(prooflines[i:i+384])+'\nend '+ns+'\n')
 mods.append(n);last=n
assert last
(formal/'APJoined.lean').write_text('import '+last+'\nnamespace '+ns+'\nset_option maxRecDepth 200000\nset_option maxHeartbeats 160000000\n'+joined[b:])
shutil.copyfile(request/'Prefix18Original.lean',formal/'Prefix18Original.lean')
mods+=['APJoined','OriginalBridge','Prefix18Original'];assert len(set(mods))==len(mods)
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
formal_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()
mathlib_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert formal_rev=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib_rev=='0df444a360eaa60ab8c11dca51a86af692955474'

observed={};results=[]
for n in mods:
 c=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];print('Ordinary Lean',n,flush=True)
 timing=out/(n+'.time');proc=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timing),*c],cwd=formal,env=env,capture_output=True,text=True)
 log=proc.stdout+proc.stderr;(out/(n+'.log')).write_text(log)
 rec=dict(module=n,command=c,exit=proc.returncode,time=timing.read_text().strip(),stdout=log)
 with (out/'steps.jsonl').open('a') as f:f.write(json.dumps(rec)+'\n')
 if proc.returncode or re.search(r'warning:|error:|sorryAx|Lean\.ofReduceBool',log):raise RuntimeError((n,proc.returncode,log[-1800:]))
 if n in ['APJoined','Prefix18Original']:
  axs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
  assert axs and all({a.strip() for a in ls.split(',')}<={'propext','Classical.choice','Quot.sound'} for _,ls in axs)
  if n=='Prefix18Original':assert [k.rsplit('.',1)[-1] for k,_ in axs]==['signedOriginal','allFortySix']
 results.append(rec)
 for ext in ['lean','olean']:
  name=n+'.'+ext;observed[name]=sha((formal/name).read_bytes())
arte=out/'source-objects.tgz'
with tarfile.open(arte,'w:gz') as t:
 for name in observed:t.add(formal/name,arcname=name)
report=dict(head=os.environ['GITHUB_SHA'],formal=formal_rev,mathlib=mathlib_rev,lean=lean,formula_sha256=sha(formula_bytes),native=native_info,partition=info,modules=mods,source_object_sha256=observed,object_archive_sha256=sha(arte.read_bytes()),canonical_guard_ids=list(range(1997,2043)),original_coverage=319188,whole_H4_proved=False,axiom_log=(out/'Prefix18Original.log').read_text())
(out/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
