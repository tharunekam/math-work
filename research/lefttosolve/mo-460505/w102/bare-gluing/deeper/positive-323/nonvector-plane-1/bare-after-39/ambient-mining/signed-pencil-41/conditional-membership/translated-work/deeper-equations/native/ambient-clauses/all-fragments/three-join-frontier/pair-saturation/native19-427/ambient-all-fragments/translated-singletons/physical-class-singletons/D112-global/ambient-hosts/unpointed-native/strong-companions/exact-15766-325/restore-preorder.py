"""Restore one exact physical branch preorder from its archived proof manifest."""
import argparse
import base64
import hashlib
import json
import zlib
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("manifest",type=Path)
parser.add_argument("destination",type=Path)
args=parser.parse_args()
manifest=json.loads(args.manifest.read_bytes())
def sha(data):
    return hashlib.sha256(data).hexdigest()
if "preorder_zlib_base64" in manifest:
    packed=base64.b64decode(manifest["preorder_zlib_base64"])
elif "preorder_zlib_blob" in manifest:
    info=manifest["preorder_zlib_blob"]
    packed=(args.manifest.parent/Path(info["path"]).name).read_bytes()
    if len(packed)!=info["bytes"] or sha(packed)!=info["sha256"]:
        raise ValueError("Invalid binary proof blob")
else:
    pieces=[]
    for piece in manifest["preorder_zlib_chunks"]:
        path=args.manifest.parent/Path(piece["path"]).name
        raw=base64.b64decode(path.read_bytes())
        if len(raw)!=piece["bytes"] or sha(raw)!=piece["sha256"]:
            raise ValueError(f"Invalid proof part {path}")
        pieces.append(raw)
    packed=b"".join(pieces)
if "preorder_zlib_sha256" in manifest and sha(packed)!=manifest["preorder_zlib_sha256"]:
    raise ValueError("Invalid packed preorder")
tree=zlib.decompress(packed)
if len(tree)!=manifest["checked_nodes"] or sha(tree)!=manifest["preorder_raw_sha256"]:
    raise ValueError("Invalid raw preorder")
args.destination.write_bytes(tree)
print(len(tree),sha(tree))
