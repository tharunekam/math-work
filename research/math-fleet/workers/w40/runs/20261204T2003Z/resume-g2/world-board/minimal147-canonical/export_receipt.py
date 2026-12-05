"""Re-read committed successful Lean proof receipts and reproduce compact source archives."""
import base64
import hashlib
from io import BytesIO
import json
import lzma
from pathlib import Path
import tarfile

base=Path(__file__).resolve().parent
out=Path("bundles");out.mkdir()
h=lambda data:hashlib.sha256(data).hexdigest()
physical=next(base.glob("*.lean")).read_bytes()
assert h(physical)=="000e13369ff1656b02bd3ab11c2323ecad2fe12db0994c815451590f4e59bbb5"
for mode in ["archived","physical"]:
    folder=base/mode
    if not (folder/"module-receipts.json").exists():
        continue
    completed=json.loads((folder/"canonical.json").read_bytes())
    assert completed["conclusion"]=="success"
    root=completed["canonical"]
    records=json.loads((folder/"module-receipts.json").read_bytes())
    assert root["source_sha256"]==h(physical) and root["final"]==records["ActualCanonical"]
    assert root["mode"]==mode and root["final"]["stdout"].strip()=="'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    fs={"corrected-source.lean":physical,"canonical.json":(folder/"canonical.json").read_bytes(),
        "module-receipts.json":(folder/"module-receipts.json").read_bytes()}
    for name,r in records.items():
        data=(folder/"modules"/(name+".lean")).read_bytes()
        assert h(data)==r["source_sha256"] and r["exit"]==0 and not r["stderr"] and "warning:" not in r["stdout"]
        fs["modules/"+name+".lean"]=data
    buf=BytesIO()
    with tarfile.open(fileobj=buf,mode="w",format=tarfile.USTAR_FORMAT) as t:
        for name,data in sorted(fs.items()):
            inf=tarfile.TarInfo(name);inf.size=len(data);inf.mode=0o644;inf.mtime=0
            t.addfile(inf,BytesIO(data))
    packed=lzma.compress(buf.getvalue(),preset=6)
    artifact=out/(mode+"-verified-lean-sources.tar.xz");artifact.write_bytes(packed)
    encoded=base64.b64encode(packed).decode()
    for i in range(0,len(encoded),4096):
        print("W40_SOURCES_"+mode+"_"+str(i//4096).zfill(3)+"="+encoded[i:i+4096])
    manifest={"mode":mode,"source_files":len(records),"archive_bytes":len(packed),"archive_sha256":h(packed),
        "git_blob":hashlib.sha1(b"blob "+str(len(packed)).encode()+b"\0"+packed).hexdigest(),"root_olean":root["final"]["olean_sha256"],
        "original_proof_job":completed["job"],"original_artifact":completed["artifact"]}
    (out/(mode+"-manifest.json")).write_text(json.dumps(manifest,indent=2)+"\n")
    print("W40_SOURCES_MANIFEST "+json.dumps(manifest,separators=(",",":")),flush=True)
