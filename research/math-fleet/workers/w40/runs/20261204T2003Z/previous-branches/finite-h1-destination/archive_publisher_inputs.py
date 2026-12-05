"""Bind filed source and publisher inputs to their verified object and archive hashes."""
import base64, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, zipfile
def h(b):return hashlib.sha256(b).hexdigest()
def cmd(*a):
    p=subprocess.run(a,capture_output=True,timeout=135)
    if p.returncode:raise RuntimeError(p.stderr.decode(errors="replace")[-350:])
    return p.stdout
def packed(tag,b):
    z=base64.b64encode(gzip.compress(b,mtime=0)).decode();print(tag+"_SHA",h(b))
    for i in range(0,len(z),6000):print(tag+"_CHUNK",i//6000,z[i:i+6000])
def obj(src,rev,fp,blob):
    path="objects-"+src.split("/")[0]
    if not pathlib.Path(path).exists():
        cmd("git","init","--bare","-q",path)
        cmd("git","-C",path,"remote","add","origin","https://github.com/"+src+".git")
        cmd("git","-C",path,"config","remote.origin.promisor","true")
        cmd("git","-C",path,"config","remote.origin.partialclonefilter","blob:none")
        cmd("git","-C",path,"fetch","--no-tags","--quiet","--depth=1","--filter=blob:none","origin",rev)
    ident=cmd("git","-C",path,"rev-parse",rev+":"+fp).strip().decode();assert not blob or ident==blob
    b=cmd("git","-C",path,"cat-file","blob",ident);assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==ident
    return {"blob":ident,"sha256":h(b),"text":b.decode()}
R="ef6a314f451d110b08cb416efbdb694c3b6366ae";F="DiscoCharlie/open-math-agents";T="Erdos1191.erdos_1191.parts.i"
out={"run":os.environ["GITHUB_RUN_ID"],"at":dt.datetime.now(dt.timezone.utc).isoformat(),"gaps":{}}
for fp,b in [("reductions/"+T+".R4.lean","f26a3e9b711ad8abd9ac2fa80ff7282c838e0b5d"),("proofs/"+T+".R4.H1.lean","752d6bc7d90fcaa4d6992ba093f65a02aa86c0cc")]:
    out.setdefault("filed_192800",{})[fp]=obj(F,R,fp,b)
c="d860fe51720928163517278bc65bd0bd5a495e56"
out["publisher_library"]=obj("lefttosolve2/open-math-agents",c,"tools/batch_lib.sh",None)
for repo,ident,digest in [("tharunekam/math-work",15915173602,"70d258e1442ca9692f3a5a4347b92d01764117067e12544885dee91cc7f08b70"),("lefttosolve2/open-math-agents",15890939108,"61d3256c61d97891aecbd85ac2bb312dcd0e05c8eb7310bff2dd8db164e06696")]:
    try:
        a=cmd("gh","api","repos/"+repo+"/actions/artifacts/"+str(ident)+"/zip");assert h(a)==digest
        with zipfile.ZipFile(io.BytesIO(a)) as z:
            if ident==15915173602:
                for fp in ["batches.tsv","batches.tsv.paths"]:
                    b=z.read(fp);pathlib.Path(fp).write_bytes(b);packed("UNIVERSAL_"+("PATHS" if fp.endswith(".paths") else "ROSTER"),b)
                out["publisher_index_files"]={fp:{"sha256":h(z.read(fp)),"size":len(z.read(fp))} for fp in ["batches.tsv","batches.tsv.paths"]}
            else:
                found=[]
                for fi in z.infolist():
                    if fi.is_dir():continue
                    b=z.read(fi)
                    if fi.filename.endswith(".json") and (b"193655" in b or "193655" in fi.filename or b"Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4" in b):
                        v=json.loads(b);found.append({"entry":fi.filename,"sha256":h(b),"verdict":v})
                out["193655_official_archive"]={"archive":ident,"sha256":digest,"found":found}
    except Exception as e:out["gaps"][str(ident)]=str(e)
raw=(json.dumps(out,ensure_ascii=True,indent=2)+"\n").encode();pathlib.Path("public-source-and-official-index.json").write_bytes(raw);packed("PUB_ART",raw)
