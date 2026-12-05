"""Reproduce the previously audited C04/C08 public geometry and seal identical source bytes."""
import os, sys, base64, io, json, tarfile, hashlib, tempfile, subprocess, shutil, time
from pathlib import Path
ws=Path(os.environ["GITHUB_WORKSPACE"]); evidence=ws/"evidence"; work=evidence/"research/math-fleet/workers/w113"
release=ws/"vega113/release";release.mkdir(parents=True,exist_ok=True)
def digest(data):return hashlib.sha256(data).hexdigest()
def read(p):return json.loads(p.read_bytes())
def untar(raw,folder):
    folder.mkdir(parents=True,exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:xz") as t:t.extractall(folder,filter="data")
def extract_packet(p,dest):
    m=read(work/"release"/p);data=base64.b64decode(m["archive"],validate=True);assert digest(data)==m["sha256"];untar(data,dest)
    for name,sha in m["files"].items():assert digest((dest/name).read_bytes())==sha
extract_packet("all-strata-producers.json",release)
extract_packet("three-strata-verification.json",release)
bridge=ws/"vega113-analytic/bridge";bridge.mkdir(parents=True,exist_ok=True)
import lzma
b=lzma.decompress(base64.b64decode((work/"bridge/H1Bridge.lean.xz.b64").read_bytes()));assert digest(b)=="779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3";(bridge/"H1Bridge.lean").write_bytes(b)
def edit(name,before,after):
    p=release/name;s=p.read_text();assert s.count(before)==1,(name,before);p.write_text(s.replace(before,after))
edit("geo_tree.py"," out+=('oldP ' if any(b for _,b in path) else '')"," out+=('cut ' if path else '')+('oldP ' if any(b for _,b in path) else '')")
edit("geo_tree.py"," out+='  let cut := '+maskterm+'\\n'"," if not path:out+='  let cut := '+maskterm+'\\n'")
edit("geo_terminals.py"," := by\\n  intro w '+('hpos '"," := by\\n  intro w cut '+('hpos '")
edit("geo_terminals.py","'h1 h2 l0 l3 l4 hn hmass hp h10 h30 h43 hP hD hI","'h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI")
edit("geo_terminals.py","guard=('h' if j in (1,2) else 'l')+str(j)","guard=('h' if j in (1,2) else 'low')+str(j)")
edit("geo_terminals.py","      simp only [f, number_agrees, Equiv.apply_symm_apply]\n      split <;> simp","      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]")
edit("geo_terminals.py","  out+=f'    have v{ch} : Valid t{ch} x := by\\n      apply push_valid 38 t{pa} _ x v{pa}\\n'","  row=f'⟨l{pa}, false⟩' if positive else f'⟨negLinear l{pa}, true⟩'\n  out+=f'    have v{ch} : Valid t{ch} x := by\\n      refine push_valid 38 t{pa} {row} x v{pa} ?_\\n'")
cases={
 4:("1572ced4e1d4fa8765d349ba5682f8545f60dee7a79bf7698b3dcd2ca8a4ccdd","2ffbec3d3192a4b7c1323cdc5d4c6197a75ce71f4c6fce2fe5a61e80573d0518",82,2000),
 8:("d07d44c88983a310c597773e6a7360da12c8d193127b8ef3de365bce7d8fbae4","1894a62592c1fae1bdffe942f0e14b2d95438fec248aa54724e63a968a505818",154,3134)}
files={}
prefix="Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1"
for c,(archive_sha,expected,count,leaves) in cases.items():
    tag=f"C{c:02}";hdir=ws/"vega113-compute/hosted-cells"/tag
    region_bytes=(work/"bridge"/f"H1{tag}-hosted-modules.tar.xz").read_bytes();assert digest(region_bytes)==archive_sha
    tmp=ws/("extracted"+tag);untar(region_bytes,tmp)
    ctx=next(tmp.rglob(f"H1{tag}Contexts.lean"));modules=ctx.parent
    hdir.mkdir(parents=True,exist_ok=True);(hdir/"modules").symlink_to(modules,target_is_directory=True)
    with (hdir/f"H1Cell{c:02}.lean").open("wb") as out:
        for f in sorted(modules.glob("*.lean")):
            with f.open("rb") as handle:shutil.copyfileobj(handle,out)
            out.write(b"\n")
    dest=ws/("out"+tag);env=dict(os.environ,VEGA_REGION=str(c),VEGA_DEST=str(dest))
    subprocess.run([sys.executable,str(release/"geo_terminals.py")],check=True,env=env)
    records=read(dest/(tag+"-physical-files.json"));assert len(records)==count
    parents=["reductions/"+prefix+".lean","reductions/"+prefix+f".H{c//4+1}.R1.lean"]
    paths={n:release/n for n in parents};paths.update((rec["file"],dest/rec["file"]) for rec in records)
    hashes={};buf=io.BytesIO()
    with tarfile.open(fileobj=buf,mode="w:xz",preset=3) as t:
        for name,p in paths.items():
            data=p.read_bytes();assert len(data)<=524288
            hashes[name]=digest(data);h=tarfile.TarInfo(name);h.size=len(data);h.mode=0o644;t.addfile(h,io.BytesIO(data))
    packed=buf.getvalue();assert digest(packed)==expected,(tag,digest(packed),expected)
    parts=[];root=f"research/math-fleet/workers/w113/release/physical/{tag}/"
    for begin in range(0,len(packed),340000):
        raw=packed[begin:begin+340000];name=f"sources-{len(parts):02d}.xz.b64"
        parts.append({"path":name,"sha256":digest(raw),"bytes":len(raw)});files[root+name]=base64.b64encode(raw)+b"\n"
    manifest={"region":c,"sha256":expected,"parts":parts,"paths":list(paths),"files":hashes,"physical_cases":[{k:v for k,v in rec.items() if k in ("file","node","signed_path","source_bytes")} for rec in records]}
    files[root+"manifest.json"]=(json.dumps(manifest,separators=(",",":"))+"\n").encode()
    print(tag,len(records),leaves,expected,flush=True)
def git(*args,data=None,env=None,check=True):
    return subprocess.run(["git","-C",str(evidence),*args],input=data,env=env,check=check,capture_output=True)
objects={}
for path,data in files.items():objects[path]=git("hash-object","-w","--stdin",data=data).stdout.decode().strip()
branch="research/math-fleet/w113";ref="refs/heads/"+branch
for attempt in range(15):
    git("fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","origin",ref)
    parent=git("rev-parse","FETCH_HEAD").stdout.decode().strip()
    changes={}
    for path,oid in objects.items():
        old=git("ls-tree",parent,"--",path).stdout.split()
        if old:assert old[2].decode()==oid,(path,old,oid)
        else:changes[path]=oid
    if not changes:print("Exact packet already present",parent);break
    with tempfile.TemporaryDirectory() as tmp:
        env=dict(os.environ,GIT_INDEX_FILE=tmp+"/index")
        git("read-tree",parent,env=env)
        for path,oid in changes.items():git("update-index","--add","--cacheinfo",f"100644,{oid},{path}",env=env)
        tree=git("write-tree","--missing-ok",env=env).stdout.decode().strip()
        commit=git("-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit-tree",tree,"-p",parent,"-m","Erdos128 H1: preserve 5134 exact C04/C08 leaves in 236 audited upstream-sized files, zero sorry").stdout.decode().strip()
        if git("push","--quiet","origin",commit+":"+ref,check=False).returncode==0:print("Sealed",commit);break
    time.sleep(2+attempt)
else:raise RuntimeError("worker branch continued changing during each push")
