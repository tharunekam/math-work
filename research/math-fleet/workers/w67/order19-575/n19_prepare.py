"""Rebuild the canonical 2028 old-parent rows and pinned auxiliary arrays."""
import argparse, gzip, hashlib, io, json, tarfile
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument("--encoded-masks", type=Path, required=True)
parser.add_argument("--array-archive", type=Path, required=True)
parser.add_argument("--array-manifest", type=Path, required=True)
parser.add_argument("--dest",type=Path,default=Path("."))
args=parser.parse_args()
def checked(path,sha):
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=sha:
        raise ValueError(f"incorrect digest for {path}")
    return raw
rows=gzip.decompress(args.encoded_masks.read_bytes())
if len(rows)!=2028*85 or hashlib.sha256(rows).hexdigest()!="67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9":
    raise ValueError("incorrect canonical order-17 input masks")
parents=[int.from_bytes(rows[j:j+85],"little") for j in range(0,len(rows),85)]
if len(set(parents))!=2028 or any(p.bit_count()!=405 for p in parents):
    raise ValueError("duplicate or invalid 405-edge family")
manifest=json.loads(args.array_manifest.read_bytes())
archive=checked(args.array_archive,"54e9833f9cac06c6f812e7181499a50fbe14f53c2cb7bdc6096320314b3a1f20")
args.dest.mkdir(parents=True,exist_ok=True)
with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as tar:
    seen=set()
    for member in tar:
        name=member.name
        if not member.isfile() or name!=Path(name).name or name not in manifest or name in seen:
            raise ValueError(f"invalid array archive entry {name}")
        seen.add(name)
        raw=tar.extractfile(member).read()
        if len(raw)!=manifest[name]["bytes"] or hashlib.sha256(raw).hexdigest()!=manifest[name]["sha256"]:
            raise ValueError(f"array hash mismatch for {name}")
        (args.dest/name).write_bytes(raw)
    if seen!=set(manifest):raise ValueError("incomplete array archive")
decimal="".join(f"{p}\n" for p in parents).encode()
if hashlib.sha256(decimal).hexdigest()!="935c22a6eead9f9cca6005f0f07776b749cda76624d94378fb517b03faf745d8":
    raise ValueError("unexpected little-endian decimal decoding")
(args.dest/"published17masks.txt").write_bytes(decimal)
(args.dest/"order19-data-manifest.json").write_bytes(args.array_manifest.read_bytes())
print(json.dumps({"rows":len(parents),"arrays":len(seen),"parent_sha256":hashlib.sha256(decimal).hexdigest()}))
