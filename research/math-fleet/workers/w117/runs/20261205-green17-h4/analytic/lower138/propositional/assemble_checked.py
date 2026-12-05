"""Import all authenticated ordinary objects for the 138-cell proof after both prerequisite runs pass."""
from pathlib import Path
from io import BytesIO
import hashlib,json,os,shutil,sys,tarfile,urllib.parse,urllib.request,zipfile

CODE,WORK,RECEIPTS=map(lambda p:Path(p).resolve(),sys.argv[1:4])
RECEIPTS.mkdir(parents=True,exist_ok=True)
API="https://api.github.com/repos/tharunekam/math-work/actions"
HEADERS={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"green17-original-kernel","Accept":"application/vnd.github+json"}
verified=[];imported={}
class ArtifactRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,newurl):
        forwarded=super().redirect_request(request,fp,code,msg,headers,newurl)
        if forwarded is not None and urllib.parse.urlsplit(request.full_url).netloc!=urllib.parse.urlsplit(newurl).netloc:
            forwarded.remove_header("Authorization")
        return forwarded
opener=urllib.request.build_opener(ArtifactRedirect())
def http(url):
    return opener.open(urllib.request.Request(url,headers=HEADERS),timeout=240)
def api(url):
    with http(url) as r:return json.load(r)
def datahash(data):return hashlib.sha256(data).hexdigest()
def materialize(name,data,origin):
    if "/" in name or not name.endswith((".olean",".lean")):raise ValueError(name)
    target=WORK/name;d=datahash(data)
    if target.exists():
        old=datahash(target.read_bytes())
        assert old==d,(name,origin,old,d)
    else:target.write_bytes(data)
    imported.setdefault(name,{"sha256":d,"origins":[]})["origins"].append(origin)
def unpack(data,origin):
    with tarfile.open(fileobj=BytesIO(data)) as t:
        for e in t:
            if not e.isfile():continue
            name=e.name.removeprefix("./")
            if "/" not in name and name.endswith(".olean"):materialize(name,t.extractfile(e).read(),origin)
def artifacts(run,head):
    j=api(f"{API}/runs/{run}")
    assert j["head_sha"]==head and j["status"]=="completed" and j["conclusion"]=="success",(run,j["head_sha"],j["status"],j["conclusion"])
    return {a["name"]:a for a in api(f"{API}/runs/{run}/artifacts?per_page=100")["artifacts"]}
def checked_zip(meta):
    path=RECEIPTS/(meta["name"]+".zip")
    with http(meta["archive_download_url"]) as r,path.open("wb") as f:shutil.copyfileobj(r,f)
    with path.open("rb") as f:d=hashlib.file_digest(f,"sha256").hexdigest()
    assert path.stat().st_size==meta["size_in_bytes"] and meta["digest"]=="sha256:"+d
    z=zipfile.ZipFile(path)
    assert z.testzip() is None
    verified.append({"id":meta["id"],"name":meta["name"],"bytes":path.stat().st_size,"sha256":d})
    return path,z
def staged(zkey,fn,meta):
    path,z=checked_zip(meta)
    with z:
        unpack(z.read(zkey),fn)
        if fn=="original-geometric-binders":
            for module in ["PrefixSemantics","Typed138","Changes138","IntervalCounts","H4From138"]:
                for ext in [".lean",".olean"]:
                    materialize(module+ext,z.read(module+ext),fn)
    path.unlink()
def localzip(paths,expected):
    data=b"".join(p.read_bytes() for p in sorted(paths))
    assert datahash(data)==expected
    return zipfile.ZipFile(BytesIO(data))
with localzip((CODE/"upper/canonical-21-96-archive").glob("part-*"),"4499bbc261e879dcb6d089081d2399bc2a0dc082c802f64212fca7d51b00557d") as z:
    assert z.testzip() is None
    for ext in [".lean",".olean"]:materialize("H4Range96"+ext,z.read("H4Range96"+ext),"signed-range21-96")
pack=(CODE/"upper/pair/ordinary-upper96-local.tar.xz").read_bytes()
assert datahash(pack)=="708fc532f17e8b40c0e573e00524fb3caaa26b12a2b5f2418182670fb617cc58"
unpack(pack,"checked-upper96")
base=api(f"{API}/artifacts/15935712228")
assert base["name"]=="green17-bool138-base" and base["digest"]=="sha256:a19edb34daa52e63f3f246e88dce3fa58a31595baa210cd3b4e3b30b2a3508f1"
assert base["workflow_run"]["id"]==47521165645 and base["workflow_run"]["head_sha"]=="1703e81ce72de8eb94aba852d07b51387bc70d20"
num=artifacts(47537208980,"360dc55f1e37eaf27c01cb23d29d31d4f53ea7f1")
geom=artifacts(47521946863,"c920e36daf5fc4e29a33703e79811b8d6d69a6b7")
staged("prepare-objects.tar.xz","numerical-base",base)
for j in range(8):staged(f"shard{j}-objects.tar.xz",f"numerical-shard-{j}",num[f"green17-bool138-shard-{j}"])
staged("link-objects.tar.xz","numerical-topology",num["green17-bool138-final-derivation"])
staged("geometric-binding-objects.tar.xz","original-geometric-binders",geom["green17-138-original-inputs-and-h4"])
for module in ["BoolFacts0184","OriginalInputs138","H4From138","H4Range96","Final96"]:
    assert (WORK/(module+".olean")).is_file(),module
common={k:v for k,v in imported.items() if len(v["origins"])>1}
assert len(common)>=130,len(common)
(RECEIPTS/"certificate-inputs.json").write_text(json.dumps({"artifacts":verified,"objects_and_sources":imported,"identical_shared_object_count":len(common)},indent=2,sort_keys=True)+"\n")
print("Authenticated archives",len(verified),"shared objects",len(common),"materialized",len(imported),flush=True)
