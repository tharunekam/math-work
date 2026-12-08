"""Recover authenticated stock successes before assigning a second native compiler."""
import io
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

PRIOR = [
  (48047820411,"894817fc5f4eabab3e8ffd22ef9c4a2ba3fbbf57","w382-registered-intel-stock.yml"),
  (48038365169,"b0ce3edda6935bb7cd497b34683bff3e69aad4d4","w382-h3-suffix-stock.yml"),
  (48036625384,"f3d29bb20476e49517feec3ef0c903fd27fada7d","w382-h2-exact-stock.yml"),
  (48025477043,"bce275320e8450cb91b5c42c39383c5faca84afb","w382-h3-integral-stock.yml"),
  (48010616105,"026fa529605ae30b7e93e5c3fe95deab42121dd8","w382-h3-physical-stock.yml"),
  (48001164704,"4ecfd2b9811bd0ce347d1cbafbfcd32cfadcfef0","w382-boolean-stock.yml"),
]

def read(endpoint):
    r=subprocess.run(["gh","api","repos/tharunekam/math-work/"+endpoint],capture_output=True,timeout=45)
    return r.stdout if r.returncode==0 else b""

def main():
    out=Path("intel-stock")
    out.mkdir(exist_ok=True)
    cases=json.loads(Path(__file__).with_name("intel-cases.json").read_text())
    accepted={}
    for run,head,workflow in PRIOR:
        raw=read(f"actions/runs/{run}")
        if not raw:
            continue
        meta=json.loads(raw)
        if meta.get("head_sha")!=head or not meta.get("path","").endswith(workflow) or meta.get("conclusion")!="success":
            continue
        raw=read(f"actions/runs/{run}/artifacts")
        if not raw:
            continue
        for a in json.loads(raw).get("artifacts",[]):
            if a["expired"] or not 0<a["size_in_bytes"]<16_000_000 or "stock" not in a["name"].lower():
                continue
            data=read(f"actions/artifacts/{a['id']}/zip")
            if not data:
                continue
            with zipfile.ZipFile(io.BytesIO(data)) as archive:
                for member in archive.infolist():
                    if not member.filename.endswith("verdict.json") or member.file_size>1_000_000:
                        continue
                    v=json.loads(archive.read(member))
                    source_blobs=set()
                    for obj in archive.infolist():
                        if obj.filename.endswith(".lean") and obj.file_size<2_000_000:
                            data_source=archive.read(obj)
                            source_blobs.add(hashlib.sha1(b"blob "+str(len(data_source)).encode()+b"\0"+data_source).hexdigest())
                    for c in cases:
                        if (c["blob"] in source_blobs and v.get("file")==c["path"] and v.get("theorem")=="OMA.solution" and v.get("target")==c["target"]
                                and v.get("ok") is True and v.get("errors")==[] and v.get("verdict")=="accepted"):
                            accepted[c["key"]]={"run":run,"workflow_head":head,"artifact":a["id"],"verdict":v}
    (out/"previous.json").write_text(json.dumps(accepted,indent=2)+"\n")
    (out/"needed.json").write_text(json.dumps([c for c in cases if c["key"] not in accepted],indent=2)+"\n")
    print("Official stock results already preserved:",sorted(accepted))

if __name__=="__main__":
    main()
