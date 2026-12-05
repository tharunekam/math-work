"""Create optionally restartable submodules for one certified transfer between two fixed literal tries."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib,json,lzma,os,re,shutil,subprocess,sys,tarfile,time,zipfile
p=ArgumentParser(description=__doc__)
p.add_argument("package",type=Path);p.add_argument("out",type=Path);p.add_argument("mode",choices=["wave","seed","final","root","prepare"])
p.add_argument("--wave",type=int,default=0);p.add_argument("--restore",type=Path);p.add_argument("--generate-only",action="store_true");p.add_argument("--emit-objects",action="store_true")
a=p.parse_args();base=a.package.resolve();w=a.out.resolve();w.mkdir(parents=True,exist_ok=True);here=Path(__file__).resolve().parent
lean=shutil.which("lean");assert lean and "819816b2" in subprocess.check_output([lean,"--version"],text=True)
version=subprocess.check_output([lean,"--version"],text=True).strip()
report=w/"report";report.mkdir(exist_ok=True);h=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ,LEAN_PATH=str(w)+(":"+os.environ["LEAN_PATH"] if os.environ.get("LEAN_PATH") else ""))
receipts=[];owned=[]
def allowed_axioms(stdout):
    for group in re.findall(r"depends on axioms: \[([^\]]*)\]", stdout):
        if not {x.strip() for x in group.split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"}:
            return False
    return True
def check(name,*,own=True):
    src=w/(name+".lean");obj=w/(name+".olean");rec=w/(name+".json")
    if own:owned.append(name)
    if a.generate_only:return
    if not obj.is_file() or not rec.is_file() or json.loads(rec.read_bytes()).get("source_sha256")!=h(src.read_bytes()) or json.loads(rec.read_bytes()).get("exit")!=0:
        cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",obj.name,src.name]
        before=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
        info=dict(command=cmd,version=version,seconds=round(time.monotonic()-before,3),exit=r.returncode,source_sha256=h(src.read_bytes()),olean_sha256=h(obj.read_bytes()) if obj.exists() else None,stdout=r.stdout,stderr=r.stderr)
        rec.write_text(json.dumps(info,indent=2)+"\n");print(name,info["seconds"],r.returncode,flush=True)
        if not allowed_axioms(r.stdout) or r.returncode or r.stderr or "sorryAx" in r.stdout or "warning:" in r.stdout or "error:" in r.stdout:raise RuntimeError(str(info)[-1500:])
    info=json.loads(rec.read_bytes());assert info["exit"]==0 and info["olean_sha256"]==h(obj.read_bytes());receipts.append(name)
def copy(name,folder):
    shutil.copyfile(folder/(name+".lean"),w/(name+".lean"))
if a.mode=="root":
    assert a.restore is not None
    bundles=sorted(a.restore.glob("**/objects.tar.gz"))
    expected={str(i) for i in range(22)}|{"prepare","seed","final"}
    assert {b.parent.name.removeprefix("w40-directed-boundary-") for b in bundles}==expected
    verified={}
    for pack in bundles:
        part=pack.parent.name.removeprefix("w40-directed-boundary-")
        receipts_in=json.loads((pack.parent/"receipts.json").read_bytes())
        with tarfile.open(pack) as src:
            for m in src:
                assert m.isfile() and Path(m.name).name==m.name and m.name.endswith((".olean",".json",".lean"))
                target=w/m.name;data=src.extractfile(m).read()
                if m.name.endswith((".olean",".lean")):
                    name=target.stem;rec=receipts_in[name]
                    assert allowed_axioms(rec["stdout"]) and rec["exit"]==0 and "819816b2" in rec["version"] and rec["stderr"]=="" and all(bad not in rec["stdout"] for bad in ["sorryAx","warning:","error:"])
                    assert h(data)==rec["source_sha256" if target.suffix==".lean" else "olean_sha256"]
                if target.exists():assert target.read_bytes()==data or m.name.endswith(".json"),m.name
                else:target.write_bytes(data)
        verified[part]=receipts_in
    (report/"component-receipts.json.xz").write_bytes(lzma.compress(json.dumps(verified,separators=(",",":")).encode()))
which=list({("seed",0),("final",22)}.intersection({(a.mode,0),(a.mode,22)}))
if a.mode=="wave":wanted=[a.wave,a.wave+1]
elif which:wanted=[which[0][1]]
else:wanted=[]
subprocess.run([sys.executable,str(here/"boundaries.py"),str(base),str(w),"--boards",*map(str,wanted)],check=True)
actual=json.loads((w/"boundaries.json").read_bytes());pinned=json.loads((here/"boundaries.json").read_bytes())
for n,(x,y) in enumerate(zip(actual,pinned,strict=True)):
    assert x["index"]==y["index"]==n and x["columns_sha256"]==y["columns_sha256"] and x["conflicted_worlds"]==y["conflicted_worlds"] and x["steps"]==y["steps"]
for name,folder in [("DirectedBlocks",here.parent),("DirectedChunks",here.parent)]:copy(name,folder)
for name in ["Common","DirectedBlocks","DirectedChunks"]:check(name,own=a.mode=="prepare")
for n in wanted:check("WaveBoundary"+str(n))
if a.mode=="prepare":
    copy("RowAudit",base/"sliced8779");check("RowAudit")
elif a.mode=="seed":
    copy("SeedChunks",base/"trie");check("SeedChunks")
    with zipfile.ZipFile(base/"trie/global-seed-checkpoints.zip") as z:
        for i in range(15):
            for prefix in ["GlobalSeed","GlobalPrefix"]:
                name=prefix+str(i);(w/(name+".lean")).write_bytes(z.read(name+".lean"));check(name)
    copy("GlobalInitial",base/"trie");check("GlobalInitial");copy("BoundaryInitial",here);check("BoundaryInitial")
elif a.mode=="final":
    copy("BoundaryFinal",here);check("BoundaryFinal")
elif a.mode=="wave":
    wave=a.wave;assert 0<=wave<22
    directions=json.loads(lzma.decompress((base/"schedules/directed.json.xz").read_bytes()))
    rank={j:i for i,j in enumerate(sorted({j for d in directions for j,_ in d}))}
    visits=[0]*35
    for j,_ in directions[wave]:visits[rank[j]//256]+=1
    name=f"WaveTransfer{wave}";start=f"WaveBoundary{wave}.board";end=f"WaveBoundary{wave+1}.board"
    # Each checkpoint contains its own state and equality. Good propagates through every chosen visit.
    # Empty pages are skipped because the global closure needs only sound inferences on the actual rows.
    last_module="";previous=start;certs=[]
    for page,n in enumerate(visits):
        if n==0:continue
        stepname=f"Wave{wave}Page{page}";s=f'import {last_module or "DirectedBlocks"}\n'
        if not last_module:s+=f'import WaveBoundary{wave}\n'
        s+=f'namespace {stepname}\nopen W40DirectedWorlds W40PackedBoard\nset_option maxRecDepth 131072\nset_option maxHeartbeats 100000000\n'
        for i in range(0,n,128):
            rows=f'(((directedBlock {wave} {page}).drop {i}).take 128)'
            s+=f'def p{i} : {{b : Board // applyRows W40Joint.read ((1 <<< 17329)-1) {rows} {previous} = b}} := by\n  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n'
            certs.append((stepname+'.p'+str(i),previous,rows));previous=stepname+'.p'+str(i)+'.val'
        s+=f'end {stepname}\n#print axioms {stepname}.p0\n';(w/(stepname+'.lean')).write_text(s);check(stepname);last_module=stepname
    s=f'import {last_module}\nimport WaveBoundary{wave+1}\nnamespace {name}\nopen W40PackedBoard W40DirectedWorlds\nset_option maxRecDepth 131072\nset_option maxHeartbeats 100000000\n'
    s+=f'theorem exact_end : {previous} = {end} := by rfl\n'
    s+=f'theorem transfer {{v : Nat → Bool}} {{r : Nat}} (rows : ∀ j, modelsClause v (W40Joint.read j)) (initial : Good v r {start}) : Good v r {end} := by\n'
    for k,(step,before,xs) in enumerate(certs):
        s+=f'  have g{k} : Good v r {step}.val := by\n    rw [←{step}.property]\n    exact apply_good W40Joint.read rows _ {xs} {before} '+('initial' if k==0 else 'g'+str(k-1))+'\n'
    s+=f'  rw [←exact_end]\n  exact g{len(certs)-1}\nend {name}\n#print axioms {name}.transfer\n'
    (w/(name+'.lean')).write_text(s);check(name)
elif a.mode=="root":
    # Generate the whole reflected 22,500-pair-to-goal covering proof on the identical W40Joint base.
    src=lzma.decompress(next((base/"sliced8779").glob("*.lean.xz")).read_bytes()).decode()
    raw=src[src.index("namespace W40FullCover"):src.index("namespace W40Joint\nset_option",src.index("namespace W40FullCover"))]
    # The preceding W40FullPairs.Passed binds the *old* monolithic check. Recreate only the identical
    # structural covering argument under a fresh namespace with the new kernel-bound proof source.
    raw=raw[:raw.index("theorem W40FullCover.exactTarget")];raw=raw.replace("W40FullPairs.Passed","W40BoundPairs.Passed").replace("W40FullPairs.pair_target","W40BoundPairs.pair_target").replace("namespace W40FullCover","namespace W40BoundCover").replace("end W40FullCover","end W40BoundCover")
    raw=raw.replace("(passes : Passed)","(passes : W40BoundPairs.Passed)").replace("exact pair_target ","exact W40BoundPairs.pair_target ").replace("apply pair_target ","apply W40BoundPairs.pair_target ")
    imports="import WaveOuter\nimport BoundaryInitial\nimport BoundaryFinal\nimport RowAudit\n"+"".join(f"import WaveTransfer{i}\n" for i in range(22))
    body=(here/"RootBody.lean.txt").read_text()
    split=body.index("private theorem maskBit")
    (w/"WaveOuter.lean").write_text("import Common\n"+body[:split]+"end W40BoundPairs\n"+raw+"\n#print axioms W40BoundCover.cover\n")
    check("WaveOuter")
    core="namespace W40BoundPairs\nset_option maxRecDepth 131072\nset_option maxHeartbeats 10000000\nopen W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs\n"+body[split:]
    (w/"WaveRoot.lean").write_text(imports+core+"\ntheorem W40BoundCover.solved : ∀ h : W40Coloring.Coloring, W40Reflection.Target h := W40BoundCover.cover W40BoundPairs.solved\n#print axioms W40BoundCover.solved\n")
    check("WaveRoot")
if not a.generate_only:
    (report/"receipts.json").write_text(json.dumps({name:json.loads((w/(name+".json")).read_bytes()) for name in receipts},separators=(',',':'))+'\n')
    if a.emit_objects:
        with tarfile.open(report/"objects.tar.gz","w:gz",compresslevel=2) as t:
            for name in dict.fromkeys(owned):
                for ext in [".lean",".olean",".json"]:t.add(w/(name+ext),arcname=name+ext)
