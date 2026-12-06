import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
def cut(source,dest):
    dest.mkdir(parents=True,exist_ok=True)
    data=source.read_bytes()
    receipt=json.loads(source.with_suffix(".receipt.json").read_text())
    assert receipt["sha256"]==hashlib.sha256(data).hexdigest() and receipt["bytes"]==len(data)
    chunks=[]
    for i,j in enumerate(range(0,len(data),1300000)):
        part=data[j:j+1300000]; name=f"{i:03d}.part"
        out=dest/name;out.write_bytes(part)
        chunks.append(dict(name=name,bytes=len(part),sha256=hashlib.sha256(part).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(part)).encode()+bytes([0])+part).hexdigest()))
    receipt["parts"]=chunks
    receipt["format_version"]=2
    (dest/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt
if __name__=="__main__":
    root=Path("/home/agent/w117-ranked-archive")
    for archive in sorted(root.glob("*.zip")):
        dest=root/"parts"/archive.stem
        if (dest/"receipt.json").is_file() and json.loads((dest/"receipt.json").read_text()).get("format_version")==2:continue
        print(archive.stem,cut(archive,dest)["sha256"])
