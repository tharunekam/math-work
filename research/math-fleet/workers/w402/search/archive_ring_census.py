"""Create deterministic original-certificate archives for every complete ring length."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile

from stream_certificate import verify_archive


def add(tar,name,data):
    info=tarfile.TarInfo(name)
    info.size=len(data)
    info.mtime=0
    info.mode=0o644
    tar.addfile(info,io.BytesIO(data))


def split_cases(cases):
    batch=[]
    bytes_used=0
    for row in cases:
        size=len(row[1])+len(row[2])+2048
        if batch and bytes_used+size>1400000:
            yield batch
            batch=[]
            bytes_used=0
        batch.append(row)
        bytes_used+=size
    if batch:
        yield batch


def run(census,out,length):
    cases=[]
    for arc in range(2,length//2+1):
        folder=census/f"ring-{length}-{arc}"
        archive=folder/"certificate.json.gz"
        pilot=census.parent/f"ring-{length}-{arc}"
        if not archive.exists() and (pilot/"certificate.json.gz").exists():
            folder=pilot
            archive=folder/"certificate.json.gz"
        receipt=(folder/"status.json").read_bytes()
        seen=json.loads(receipt)
        audited=verify_archive(archive)
        if any(audited[k]!=seen[k] for k in ("longest","arc","rows","witnesses","sha256")):
            raise ValueError(f"invalid witness census at length {length} and arc {arc}")
        cases.append((arc,archive.read_bytes(),receipt))
    out.mkdir(parents=True,exist_ok=True)
    manifest=[]
    for i,batch in enumerate(split_cases(cases),start=1):
        name=f"length{length}-part{i}.tar.gz"
        dest=out/name
        temp=out/(name+".tmp")
        with temp.open("wb") as disk,gzip.GzipFile(filename="",fileobj=disk,mode="wb",mtime=0) as zipped:
            with tarfile.open(fileobj=zipped,mode="w|",format=tarfile.USTAR_FORMAT) as tar:
                for arc,raw,receipt in batch:
                    add(tar,f"arc{arc}/certificate.json.gz",raw)
                    add(tar,f"arc{arc}/status.json",receipt)
        with tarfile.open(temp,"r:gz") as tar:
            for arc,raw,receipt in batch:
                assert tar.extractfile(f"arc{arc}/certificate.json.gz").read()==raw
                assert tar.extractfile(f"arc{arc}/status.json").read()==receipt
        temp.replace(dest)
        manifest.append({"archive":name,"archive_sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),
                         "bytes":dest.stat().st_size,"cases":[{"arc":a,**{k:json.loads(r)[k] for k in
                            ("rows","sha256","witnesses")}} for a,_,r in batch]})
    path=out/f"length{length}.json"
    path.write_text(json.dumps(manifest,indent=2)+"\n")
    print(length,len(cases),sum(c["rows"] for b in manifest for c in b["cases"]),len(manifest),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("length",nargs="+",type=int)
    args=parser.parse_args()
    for length in args.length:run(args.census,args.out,length)
