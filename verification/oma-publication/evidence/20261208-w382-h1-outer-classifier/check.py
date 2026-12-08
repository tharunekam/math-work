"""Replay the original Windows kernel flags on the owner's exact finite judgment."""
import base64, hashlib, json, os, pathlib, re, subprocess, sys, time, urllib.request, zipfile
sys.stdout.reconfigure(encoding="utf-8")
exe=pathlib.Path(os.environ["E142_NATIVE"]).resolve()
build=pathlib.Path("h1-objects").resolve(); build.mkdir(exist_ok=True)
out=pathlib.Path("h1-receipt").resolve(); out.mkdir(exist_ok=True)
version=subprocess.check_output([str(exe),"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
def sha(raw):return hashlib.sha256(raw).hexdigest()
def gitsha(raw):return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
bundle=pathlib.Path("original-fibre/fibre21-base.zip"); assert sha(bundle.read_bytes())=="8ade34de1f250d30f19eca176109e38d00601dd7082f8670b59f38d3d5af7877"
with zipfile.ZipFile(bundle) as archive:
    manifest=json.loads(archive.read("manifest.json"))
    assert manifest["run"]=="47705347330"
    restored={}
    for name,digest in manifest["files"].items():
        if not name.endswith((".olean",".olean.server",".olean.private",".ir")): continue
        assert pathlib.PurePosixPath(name).name==name
        raw=archive.read(name);assert sha(raw)==digest
        (build/name).write_bytes(raw);restored[name]=digest
def original(oid):
    hdr={"User-Agent":"math-fleet-w382-original-kernel","Authorization":"Bearer "+os.environ["GH_TOKEN"]}
    url="https://api.github.com/repos/tharunekam/math-work/git/blobs/"+oid
    with urllib.request.urlopen(urllib.request.Request(url,headers=hdr),timeout=45) as response:
        raw=base64.b64decode(json.load(response)["content"])
    assert gitsha(raw)==oid
    return raw
def check(name,raw):
    (build/(name+".lean")).write_bytes(raw)
    command=[str(exe),"-DwarningAsError=true","-M4096","-j1","-o",name+".olean",name+".lean"]
    start=time.monotonic()
    with (out/(name+".log")).open("wb") as output:
        try:status=subprocess.run(command,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=output,stderr=subprocess.STDOUT,timeout=1700).returncode
        except subprocess.TimeoutExpired:status=124
    log=(out/(name+".log")).read_bytes()
    record={"command":command,"git_blob":gitsha(raw),"source_sha256":sha(raw),"stdout_sha256":sha(log),"exit":status,"seconds":round(time.monotonic()-start,3)}
    print("H1_ORIGINAL_KERNEL",name,json.dumps(record),flush=True)
    if status: print(log.decode(errors="replace")[:5000],flush=True)
    assert status==0 and not re.search(rb"(?m)\b(?:warning|error):",log)
    record["object_sha256"]=sha((build/(name+".olean")).read_bytes())
    return record,log.decode()
records={};refs=[["IntervalSearch.lean","1bbbe429f44a6dda2b5e2012ffb5fef9845e069d"],["SpanBounds.lean","c668dac475b0d8d28a563153d86c74aa5e26c02e"],["extrema/Extrema.lean","a91c26ff6ca9e331a49b816bf8dda6ea87b0f67c"]]
for path,oid in refs:
    name=pathlib.PurePosixPath(path).stem
    if name+".olean" not in restored: records[name],_=check(name,original(oid))
    else: records[name]={"original_object_sha256":restored[name+".olean"],"supplier_source":oid}
info=json.loads(pathlib.Path("verification/oma-publication/evidence/20261208-w382-h1-outer-classifier/partition.json").read_bytes())
src=original("bd82436fcd4ce05eafde2fa088ef1ae7cc90c955");records["OuterTail14"],output=check("OuterTail14",src)
axioms=dict(re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output,re.M))
assert set(axioms)=={"FourTermInterval.OuterTwenty.fourteen_covers","FourTermInterval.OuterTwenty.fourteen_weight"}
assert all(set(v.split(", "))<={"propext","Classical.choice","Quot.sound"} for v in axioms.values())
result={"original_failure":info,"compiler":version,"restored_original_fibre":sha(bundle.read_bytes()),"modules":records,"axioms":axioms,"accepted":True}
(out/"verified.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print("H1_PARTITION_PASS",json.dumps(result,separators=(",",":")),flush=True)
