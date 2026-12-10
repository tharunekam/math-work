import hashlib,json,os,re,shutil,subprocess,tarfile,time,urllib.request
from pathlib import Path
import zstandard
ROOT=Path("/workspace/scratch/3f1898b75758/runtime")
ROOT.mkdir(parents=True,exist_ok=True)
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
EXPECTED="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
class Hashed:
    def __init__(self,raw):self.raw,self.hash,self.n,self.last=raw,hashlib.sha256(),0,0
    def read(self,n=-1):
        data=self.raw.read(n);self.hash.update(data);self.n+=len(data)
        if self.n-self.last>200*1024*1024:
            print("stream bytes",self.n,flush=True);self.last=self.n
        return data
    def readable(self):return True
def extract(label,select):
    begin=time.monotonic()
    hashed=Hashed(urllib.request.urlopen(URL,timeout=90))
    reader=zstandard.ZstdDecompressor().stream_reader(hashed)
    manifest=[];chosen=[]
    with tarfile.open(fileobj=reader,mode="r|") as archive:
        for item in archive:
            manifest.append({"name":item.name,"size":item.size,"type":item.type.decode(),"link":item.linkname})
            if not select(item.name):continue
            if not item.name.startswith(PREFIX) or ".." in Path(item.name).parts:
                raise ValueError("Unexpected archive path")
            dst=ROOT/item.name;dst.parent.mkdir(parents=True,exist_ok=True)
            if item.isreg():
                if shutil.disk_usage(ROOT).free<item.size+64*1024*1024:raise RuntimeError("Insufficient disk reserve")
                h=hashlib.sha256()
                with archive.extractfile(item) as src,dst.open("wb") as out:
                    while data:=src.read(1024*1024):
                        out.write(data);h.update(data)
                dst.chmod(item.mode)
                chosen.append({"path":item.name,"bytes":item.size,"sha256":h.hexdigest()})
            elif item.issym():
                if Path(item.linkname).is_absolute() or ".." in Path(item.linkname).parts:
                    raise ValueError("Unexpected archive symlink")
                dst.symlink_to(item.linkname)
                chosen.append({"path":item.name,"symlink":item.linkname})
            else:raise ValueError("Unexpected selected member type")
    while reader.read(1024*1024):pass
    while hashed.read(1024*1024):pass
    if hashed.hash.hexdigest()!=EXPECTED:raise RuntimeError("Release hash mismatch; DO NOT EXECUTE")
    receipt={"release_url":URL,"release_sha256":EXPECTED,"compressed_bytes":hashed.n,
             "extracted_bytes":sum(x.get("bytes",0) for x in chosen),
             "seconds":time.monotonic()-begin,"members":chosen}
    (ROOT/(label+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(label,"VERIFIED",receipt["extracted_bytes"],"bytes",flush=True)
    return manifest,receipt
def base(name):
    return (name in (PREFIX+"bin/lean",PREFIX+"bin/leanchecker")
        or (name.startswith(PREFIX+"lib/lean/") and name.endswith(".so") and name.count("/")==3)
        or (name.startswith(PREFIX+"lib/") and name.count("/")==2 and ".so" in name
            and not any(x in name for x in ("LLVM","clang")))
        or (name.startswith(PREFIX+"src/lean/Init") and name.endswith(".lean")))
manifest,first=extract("verified-base",base)
(ROOT/"release-manifest.json").write_text(json.dumps(manifest,separators=(",",":")))
roots=["Init.Data.List.Count","Init.Data.List.Pairwise","Init.Data.List.Nat.Range",
"Init.Data.List.Nat.Sum","Init.Data.Nat.Lemmas","Init.Omega","Init.Classical",
"Init.Data.List.Range","Init.Data.List.Nat","Init.Data.Nat.Mod","Init.ByCases",
"Init.Data.Nat.MinMax"]
queue=roots[:];seen=set();source_root=ROOT/PREFIX/"src/lean"
while queue:
    module=queue.pop()
    if module in seen:continue
    seen.add(module);source=source_root/Path(module.replace(".","/")+".lean")
    queue.extend(re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)",source.read_text()))
selected=set()
for entry in manifest:
    name=entry["name"];prefix=PREFIX+"lib/lean/"
    if not name.startswith(prefix):continue
    for ext in (".olean.private",".olean.server",".olean",".ir.sig",".ir"):
        if name.endswith(ext) and name[len(prefix):-len(ext)].replace("/",".") in seen:
            selected.add(name);break
size=sum(x["size"] for x in manifest if x["name"] in selected)
print("import closure",len(seen),"modules",len(selected),"files",size,"bytes",flush=True)
(ROOT/"import-closure.json").write_text(json.dumps({"roots":roots,"modules":sorted(seen),"members":sorted(selected),"bytes":size},indent=2)+"\n")
_,second=extract("verified-core",lambda name:name in selected)
lean=ROOT/PREFIX/"bin/lean"
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "version 4.33.1" in version
result={"kind":"exact-minimal-core-runtime","release_sha256":EXPECTED,"version":version,
"lean_root":str(ROOT/PREFIX),"initial_direct_imports":roots,"closure_modules":len(seen),
"all_selected_bytes_unchanged":True,"source_imports_modified":False,"files":len(selected),
"base_receipt_sha256":hashlib.sha256((ROOT/"verified-base.json").read_bytes()).hexdigest(),
"core_receipt_sha256":hashlib.sha256((ROOT/"verified-core.json").read_bytes()).hexdigest(),
"lean_binary_sha256":hashlib.sha256(lean.read_bytes()).hexdigest(),
"leanchecker_binary_sha256":hashlib.sha256((ROOT/PREFIX/"bin/leanchecker").read_bytes()).hexdigest()}
(ROOT/"runtime-provenance.json").write_text(json.dumps(result,indent=2)+"\n")
print("RUNTIME_READY",json.dumps(result),flush=True)
