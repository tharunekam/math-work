"""Authenticate original-envelope kernel checks and enumerate every physical source/object receipt."""
from pathlib import Path
from io import BytesIO
import argparse, hashlib, json, re, tarfile, zipfile
p=argparse.ArgumentParser()
p.add_argument("archive",type=Path)
p.add_argument("bytes",type=int)
p.add_argument("sha256")
p.add_argument("output",type=Path)
args=p.parse_args()
def digest(data):
    return hashlib.sha256(data).hexdigest()
assert args.archive.stat().st_size==args.bytes,"metadata byte size"
assert digest(args.archive.read_bytes())==args.sha256,"signed job digest"
with zipfile.ZipFile(args.archive) as z:
    assert z.testzip() is None
    files={i.filename:z.read(i) for i in z.infolist() if not i.is_dir()}
members={}
source_hashes={}
object_hashes={}
auth_hashes=[]
for name,raw in list(files.items()):
    if name.endswith((".tar.xz",".tar.gz")):
        with tarfile.open(fileobj=BytesIO(raw)) as t:
            selected={a.name.lstrip("./"):t.extractfile(a).read() for a in t if a.isfile()}
        members[name]={n:digest(v) for n,v in selected.items()}
        for n,v in selected.items():
            if n.endswith(".lean"):
                source_hashes[name+"::"+n]=digest(v)
            if ".olean" in n:
                object_hashes[name+"::"+n]=digest(v)
for name,raw in files.items():
    if name.endswith(".lean"):
        source_hashes[name]=digest(raw)
    if name.endswith(".olean"):
        object_hashes[name]=digest(raw)
    if re.search(r"(?:sha256|hashes)(?:\.txt)?$",name,re.I):
        for h,ref in re.findall(r"^([a-f0-9]{64})\s+\*?(.+?)\s*$",raw.decode(),re.M):
            options=[v for n,v in {**source_hashes,**object_hashes,**{n:digest(v) for n,v in files.items()}}.items() if n==ref or n.endswith("::"+ref) or n.endswith("/"+ref) or ref.endswith("/"+n) or ref.endswith("/"+n.split("::")[-1])]
            if options:
                assert h in options,(name,ref,h,options)
                auth_hashes.append([ref,h])
assert source_hashes and object_hashes
result={"bytes":args.bytes,"sha256":args.sha256,"zip_crc":"ok","files":{n:{"bytes":len(v),"sha256":digest(v)} for n,v in files.items()},"archived_objects":object_hashes,"archived_sources":source_hashes,"validated_hash_records":auth_hashes,"member_archives":members}
args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print({"files":len(files),"objects":len(object_hashes),"sources":len(source_hashes),"validated":len(auth_hashes),"names":sorted(files)[:25]})
