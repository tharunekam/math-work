"""Package the 153 verified geometric sources in a deterministic .tar.xz."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import tarfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path, help="directory containing the semantic base and 150 leaf .lean files")
    parser.add_argument("complete", type=Path, help="verified Complete.lean")
    parser.add_argument("cover", type=Path, help="verified Cover.lean")
    parser.add_argument("manifest", type=Path, help="verified-geometric-sources.json with 153 module_files digests")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_bytes())
    hashes = manifest["module_files"]
    if len(hashes) != 153 or manifest["members"] != len(hashes):
        raise ValueError("Expected 153 verified module sources")
    special = {"Complete.lean": args.complete, "Cover.lean": args.cover}
    if not {*special, "W40SemanticBase.lean"} <= hashes.keys():
        raise ValueError("A required root module is missing")
    temporary = args.output.with_suffix(".tmp")
    byte_count = 0
    try:
        with tarfile.open(temporary, "w:xz", preset=2) as tar:
            for name, expected in sorted(hashes.items()):
                if Path(name).name != name:
                    raise ValueError("Invalid source module file name")
                path = special.get(name, args.sources / name)
                data = path.read_bytes()
                if sha(data) != expected:
                    raise ValueError("Source hash mismatch for " + name)
                info = tarfile.TarInfo(name)
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
                byte_count += len(data)
        archive_hash = sha(temporary.read_bytes())
        if byte_count != manifest["source_bytes"] or temporary.stat().st_size != manifest["bytes"]:
            raise ValueError("Source or archive size mismatch")
        if archive_hash != manifest["sha256"]:
            raise ValueError("Archive hash mismatch: " + archive_hash)
        temporary.replace(args.output)
        print(f"{archive_hash}  {args.output} ({len(hashes)} modules, {byte_count} source bytes)")
    finally:
        if temporary.is_file():
            temporary.unlink()


if __name__ == "__main__":
    main()
