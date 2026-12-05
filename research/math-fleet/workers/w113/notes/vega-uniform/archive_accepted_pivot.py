"""Re-read a completed pivot's actual source, object and compiler transcript."""
import argparse
import hashlib
import io
import json
import lzma
from pathlib import Path
import tarfile

def digest(data):
    return hashlib.sha256(data).hexdigest()

def archive(root, pivot, out):
    prefix = f"RayP{pivot:02d}"
    raw = (root/(prefix+"-accepted.json")).read_bytes()
    result = json.loads(raw)
    assert result["pivot"] == pivot and result["native_exit"] == 0 and result["certified_policy_count"] == 4096
    assert result["axioms"] == [] and f"'VegaRayPolicies.pivot{pivot}' does not depend on any axioms" in (root/(prefix+".log")).read_text()
    records = dict(result["modules"])
    records["RayPolicySteps"] = json.loads((root/"RayPolicySteps.json").read_bytes())
    stream = io.BytesIO()
    def add(tar, name, contents):
        ent = tarfile.TarInfo(name)
        ent.size = len(contents)
        tar.addfile(ent,io.BytesIO(contents))
    with tarfile.open(fileobj=stream,mode="w") as tar:
        for n, rec in sorted(records.items()):
            assert rec["native_exit"] == 0
            assert json.loads((root/(n+".json")).read_bytes()) == rec
            for suffix, field in [(".lean","source_sha256"), (".olean","object_sha256"), (".log","log_sha256")]:
                data = (root/(n+suffix)).read_bytes()
                assert digest(data)==rec[field], n+suffix
                add(tar,n+suffix,data)
            add(tar,n+".json",(root/(n+".json")).read_bytes())
        add(tar,prefix+"-accepted.json",raw)
    raw_bundle = lzma.compress(stream.getvalue(),preset=2)
    out.mkdir(parents=True,exist_ok=True)
    chunks = []
    for i in range(0,len(raw_bundle),250000):
        data=raw_bundle[i:i+250000]
        name=f"originals.tar.xz.{i//250000:02d}"
        (out/name).write_bytes(data)
        chunks.append({"name":name,"bytes":len(data),"sha256":digest(data)})
    info={"pivot":pivot,"policies":4096,"module_records":len(records),"axioms":[],
          "compiler":result["binding"]["compiler"],"root_object":result["object_sha256"],
          "bundle_size":len(raw_bundle),"bundle_sha256":digest(raw_bundle),"parts":chunks}
    (out/"verified.json").write_text(json.dumps(info,indent=2)+"\n")
    return info

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("root",type=Path)
    parser.add_argument("pivot",type=int)
    parser.add_argument("out",type=Path)
    a=parser.parse_args()
    print(json.dumps(archive(a.root,a.pivot,a.out)))
