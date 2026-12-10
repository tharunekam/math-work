import sys,io,hashlib,json,zipfile,urllib.request
def digest(b):return hashlib.sha256(b).hexdigest()
try:
    archive=urllib.request.urlopen(sys.stdin.readline().strip(),timeout=30).read()
except Exception as e:
    print(type(e).__name__,getattr(e,"code",None));sys.exit(2)
target=sys.argv[1]
assert digest(archive)==target
z=zipfile.ZipFile(io.BytesIO(archive))
assert z.testzip() is None
names=z.namelist()
assert len(names)==len(set(names))
def select(s):
    matches=[n for n in names if n.endswith("/"+s) or n==s]
    assert len(matches)==1,(s,len(matches))
    return z.read(matches[0])
r=json.loads(select("receipts/receipt.json"))
reports={}
for c in r["commands"]:
    for stream in ["stdout","stderr"]:
        p=c[stream];b=select("receipts/"+p)
        assert digest(b)==c[stream+"_sha256"],p
        reports[p]=digest(b)
files={n:{"bytes":z.getinfo(n).file_size,"sha256":digest(z.read(n))} for n in names if not n.endswith("/")}
for f in r["sources"]:
    assert digest(select("sources/"+f["path"]))==f["sha256"]
    if "olean_sha256" in f:
        assert digest(select("receipts/project/"+f["path"].removesuffix(".lean")+".olean"))==f["olean_sha256"]
for fn,sha in r["harness_files"].items():assert digest(select("sources/"+fn))==sha
print(json.dumps(dict(source_commit=r["source_commit"],run_url=r["run_url"],zip_sha256=digest(archive),archive_bytes=len(archive),zip_crc_passed=True,command_outputs_verified=len(reports),manifest=files,executed_sources_verified=len(r["sources"]),olean_files_verified=sum("olean_sha256" in f for f in r["sources"]),harness_files_verified=len(r["harness_files"]))))
