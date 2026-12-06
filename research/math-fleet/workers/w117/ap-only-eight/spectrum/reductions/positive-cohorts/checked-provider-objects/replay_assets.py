"""Restore every proved AP tree from its authenticated artifact and stage its Git blob."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile

packet=Path(sys.argv[1]).resolve()
work=Path(sys.argv[2]).resolve()
lane=int(sys.argv[3])
work.mkdir(exist_ok=True, parents=True)
sys.path.insert(0,str(packet.parent))
sys.path.insert(0,str(packet.parent/"ranked-previous-guards"))
sys.path.insert(0,str(packet.parents[1]/"lean"/"exact87"))
from verify_ordinal import source_verifier
from check_cases import original_rows
from github_checkpoint import blob
def sha(data): return hashlib.sha256(data).hexdigest()

manifest=json.loads((packet/"native-assets.json").read_bytes())
form=work/"original.cnf"
form.write_text("p cnf 278 21602\n"+"".join(" ".join(map(str,c))+" 0\n" for c in original_rows()))
assert sha(form.read_bytes())==manifest["original_sha256"]
verify=source_verifier(form)
result=[]
for a in manifest["groups"][lane::3]:
    uri="/repos/tharunekam/math-work/actions/artifacts/"+str(a["artifact"])+"/zip"
    raw=subprocess.run(["gh","api",uri],check=True,capture_output=True).stdout
    assert len(raw)==a["bytes"] and sha(raw)==a["sha256"]
    records=[]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        expected={c["member"] for c in a["certificates"]}
        assert expected=={s for s in archive.namelist() if s.endswith(".zip")}
        for c in a["certificates"]:
            packed=archive.read(c["member"])
            assert sha(packed)==c["member_sha256"]
            with zipfile.ZipFile(io.BytesIO(packed)) as tree:
                trace=tree.read("source.u16")
            assert sha(trace)==c["raw_sha256"] and len(trace)==2*c["verification"]["nodes"]
            verified=verify(trace,c["guard"])
            assert all(verified[k]==v for k,v in c["verification"].items())
            records.append(dict(member=c["member"],raw_sha256=c["raw_sha256"],verified=verified))
    stage=blob(raw)
    out=dict(artifact=a["artifact"],group=a["group"],bytes=len(raw),sha256=a["sha256"],git_blob=stage,
             source_witnesses=len(records),words=sum(z["verified"]["nodes"] for z in records))
    print("W117_VERIFIED_NATIVE_BLOB",json.dumps(out),flush=True)
    result.append(dict(summary=out,records=records))
    (work/"checked-blobs.json").write_text(json.dumps(result,indent=2)+"\n")
