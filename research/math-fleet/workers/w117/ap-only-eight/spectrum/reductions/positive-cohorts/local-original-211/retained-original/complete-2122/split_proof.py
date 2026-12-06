"""Split a verified proof into independently addressable Git blobs."""
import argparse
import hashlib
import json
from pathlib import Path

def main(src,root):
    root.mkdir(exist_ok=True,parents=True)
    all_parts=[]
    whole=hashlib.sha256()
    with src.open("rb") as f:
        while True:
            chunk=f.read(1300000)
            if not chunk:break
            name=f"{len(all_parts):03d}.part"
            (root/name).write_bytes(chunk)
            whole.update(chunk)
            git=hashlib.sha1(b"blob "+str(len(chunk)).encode()+b"\0"+chunk).hexdigest()
            all_parts.append(dict(name=name,bytes=len(chunk),sha256=hashlib.sha256(chunk).hexdigest(),git_blob=git))
    info=dict(filename=src.name,reassembled_bytes=src.stat().st_size,sha256=whole.hexdigest(),parts=all_parts)
    (root/"parts.json").write_text(json.dumps(info,indent=2)+"\n")
    print(len(all_parts),info["reassembled_bytes"],info["sha256"],flush=True)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("source",type=Path);a.add_argument("root",type=Path)
    args=a.parse_args();main(args.source,args.root)
