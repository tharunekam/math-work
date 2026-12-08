"""Read the four registered W406 paths as a group and retain the unedited first-party answers."""
import datetime, hashlib, json, pathlib, sys, urllib.parse, urllib.request
here=pathlib.Path(__file__).resolve().parent
group=json.loads((here/"w406-group.json").read_bytes())
paths=[x["path"] for x in group]
assert len(paths)==4 and all(group[i]["prerequisite_blob"]==group[i-1]["blob"] for i in range(1,4))
out=pathlib.Path("w406-public");out.mkdir(exist_ok=True)
def read(route,params,filename):
    url="https://lefttosolve.com"+route+"?"+urllib.parse.urlencode(params)
    with urllib.request.urlopen(urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"open-math-agents-original-worker-release-readback/1"}),timeout=35) as r:
        raw=r.read();assert r.status==200
    (out/filename).write_bytes(raw);return json.loads(raw)
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
common={"paths":",".join(paths),"view":"earliest"}
responses={"signed":read("/api/queue",common,"all-author-signed.json")}
for author in ["tharunekam","lefttosolve2"]:
    responses[author]=read("/api/pending",dict(common,by=author),"pending-"+author+".json")
assert responses["signed"]["enabled"] is True and responses["signed"]["live"] is True
result={"observed":now,"parent_signed_receipt":50488,"original_four":[dict(path=x["path"],blob=x["blob"],sha256=x["sha256"],original_checker=x["checker_run"],prerequisite_blob=x["prerequisite_blob"]) for x in group],"public":responses}
(out/"readback.json").write_text(json.dumps(result,indent=2)+"\n")
print("W406_FOUR_FILE_ORIGINAL_LIVE "+json.dumps(result,sort_keys=True,separators=(",",":")),flush=True)
