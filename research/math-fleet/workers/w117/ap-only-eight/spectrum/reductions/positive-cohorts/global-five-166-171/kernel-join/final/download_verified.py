"""Authenticate the original 23-root prerequisite and all 28 new physical kernel cuts."""
import hashlib,json,subprocess,sys,zipfile
from pathlib import Path
packet,dest=(Path(p).resolve() for p in sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
old171=packet.parent.parent/"global-five-171-204"/"kernel-join"
def download(target,a):
    with target.open("wb") as out:subprocess.run(["gh","api","/repos/tharunekam/math-work/actions/artifacts/"+str(a["artifact_id"])+"/zip"],stdout=out,check=True)
    assert target.stat().st_size==a["bytes"]
    assert hashlib.sha256(target.read_bytes()).hexdigest()==a["sha256"]
for family,n,manifest in [("171",8,old171/"kernel-artifacts.json"),("166",6,packet/"final"/"kernel-artifacts.json")]:
    lanes=json.loads(manifest.read_text())["lanes"]
    assert [q["lane"] for q in lanes]==list(range(n))
    for q in lanes:
        folder=dest/family/str(q["lane"]);folder.mkdir(parents=True,exist_ok=True)
        tmp=folder.with_suffix(".zip");download(tmp,q)
        with zipfile.ZipFile(tmp) as f:
            assert "complete.json" in f.namelist()
            assert all(not s.startswith(("/","\\")) and ".." not in Path(s).parts for s in f.namelist())
            f.extractall(folder)
        tmp.unlink()
external=json.loads((packet/"twenty-eight-roots.json").read_text())["preexisting_ordinary_global_five"]["external"]["artifact"]
download(dest/"prior171.zip",{"artifact_id":external["id"],"bytes":external["bytes"],"sha256":external["digest"].split(":")[-1]})
