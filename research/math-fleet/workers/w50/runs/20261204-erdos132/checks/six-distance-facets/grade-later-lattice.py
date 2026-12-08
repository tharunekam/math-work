"""Grade frozen 15/16 lattice coordinates and preserve every proof receipt."""
from hashlib import sha1,sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys

asset,build,receipt=map(lambda p:Path(p).resolve(),sys.argv[1:])
packet=Path(__file__).resolve().parent
build.mkdir(parents=True,exist_ok=True);receipt.mkdir(parents=True,exist_ok=True)
pins={"DeletionAverages":"a3648827d78b36bc23a203922ca57fba926463ac","DeletionLists":"6cb84a3175ded59c571830e31112fbe5dfd9dfb1","DeletionEdgeLists":"9758f574f2fbe99d1396f97a2ee9eabe172f534e","UpperPairClasses":"3bb2260a1e88f0c42e11ff2e5f8e4cd90343af84"}
def gitblob(data):return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def digest(data):return sha256(data).hexdigest()
for name,expected in pins.items():
    raw=(packet/(name+".lean")).read_bytes()
    assert gitblob(raw)==expected,(name,expected,gitblob(raw))
    (build/(name+".lean")).write_bytes(raw)
assert gitblob(asset.read_bytes())=="93dc0f859fcef39af2b74940cb505f4f0b5ce8dc"
subprocess.run([sys.executable,str(packet/"emit-later-lattice.py"),str(asset),str(build)],check=True)
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
names=[*pins,"LaterLatticeCore",*(p.stem for p in sorted(build.glob("LaterLattice*Model*.lean"))),"LaterLatticeCensus"]
assert len(names)==23
data=dict(lean=version,git_head=os.environ.get("GITHUB_SHA"),problem="erdos-132",release="alonamit1729/planar-distance-sets@f60293a1805d5574a842e128c09d9d1d884dc78c",asset_git_blob=gitblob(asset.read_bytes()),pins=pins,modules={})
data["lean_release_sha256"]=os.environ.get("LEAN_RELEASE_SHA256")
for name in names:
    src=build/(name+".lean");obj=build/(name+".olean")
    cmd=["lean","-j1","-s","65536","-o",obj.name,src.name]
    print("+",*cmd,flush=True)
    p=subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf8");print(log,flush=True);print("exit",p.returncode,name,flush=True)
    (receipt/(name+".log")).write_bytes(p.stdout)
    rec={"source_sha256":digest(src.read_bytes()),"source_blob":gitblob(src.read_bytes()),"command":cmd,"exit":p.returncode,"stdout_sha256":digest(p.stdout)}
    data["modules"][name]=rec
    if p.returncode==0:
        rec["object_sha256"]=digest(obj.read_bytes())
        rec["declared_axioms"]={n:a or "" for n,a in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)}
        for declaration,axes in rec["declared_axioms"].items():
            assert {a.strip() for a in axes.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},(declaration,axes)
        if "Model" in name:
            assert len(rec["declared_axioms"])==3
            assert all(v=="" for v in rec["declared_axioms"].values()),(name,rec["declared_axioms"])
        if name=="LaterLatticeCensus":assert len(rec["declared_axioms"])==2
    (receipt/"receipt.json").write_text(json.dumps(data,indent=2)+"\n")
    assert p.returncode==0 and "sorryAx" not in log and "declaration uses" not in log
    if name.startswith("LaterLattice"):
        (receipt/"sources").mkdir(exist_ok=True)
        shutil.copyfile(src,receipt/"sources"/src.name)
