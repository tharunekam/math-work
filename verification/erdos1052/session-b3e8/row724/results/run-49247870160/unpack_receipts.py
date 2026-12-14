#!/usr/bin/env python3
"""Restore exact authenticated receipt texts, checking every byte/hash/Git blob."""
import argparse,hashlib,json
from pathlib import Path,PurePosixPath
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--bundle",type=Path,default=Path("full-text-receipts.json"))
p.add_argument("--output",type=Path,default=Path("unpacked"))
a=p.parse_args();root=a.output.resolve();bundle=json.loads(a.bundle.read_text())
assert bundle["omitted"]==[], "incomplete transport bundle"
for name,entry in bundle["files"].items():
 rel=PurePosixPath(name)
 assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in name
 data=entry["text"].encode("utf-8")
 assert len(data)==entry["bytes"] and hashlib.sha256(data).hexdigest()==entry["sha256"]
 assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==entry["git_blob"]
 dest=root.joinpath(*rel.parts)
 assert dest.resolve().is_relative_to(root)
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists(): assert not dest.is_symlink() and dest.read_bytes()==data
 else: dest.write_bytes(data)
print(json.dumps({"status":"exact receipt texts restored","files":len(bundle["files"]),"output":str(root)}))
