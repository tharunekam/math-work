#!/usr/bin/env python3
"""Validate the seven immutable historical research bundles; never execute them."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def verify():
    expected = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        sha, name = line.split("  ", 1)
        require(len(sha) == 64 and all(c in "0123456789abcdef" for c in sha), "invalid digest")
        require(Path(name).name == name and name.endswith(".zip") and name not in expected, "invalid name")
        expected[name] = sha
    require(len(expected) == 7, "expected seven original bundles")
    require(set(expected) == {p.name for p in ROOT.glob("*.zip")}, "missing or unexpected archive")
    entries = checked = manifests = 0
    for name, sha in expected.items():
        path = ROOT / name
        require(digest(path.read_bytes()) == sha, f"{name}: SHA-256 mismatch")
        with zipfile.ZipFile(path) as z:
            names = [i.filename for i in z.infolist() if not i.is_dir()]
            require(len(names) == len(set(names)), f"{name}: duplicate ZIP entry")
            require(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names), f"{name}: unsafe path")
            require(z.testzip() is None, f"{name}: CRC failure")
            entries += len(names)
            for mname in (n for n in names if PurePosixPath(n).name == "MANIFEST.json"):
                manifests += 1
                obj = json.loads(z.read(mname))
                files = obj.get("files", obj)
                if isinstance(files, list):
                    files = {v["path"]: v for v in files}
                prefix = mname.rsplit("/", 1)[0] + "/" if "/" in mname else ""
                require({prefix + f for f in files} == set(names) - {mname}, f"{name}: manifest coverage mismatch")
                for f, record in files.items():
                    data = z.read(prefix + f)
                    require(len(data) == record.get("bytes", record.get("size")), f"{name}: {f} size mismatch")
                    require(digest(data) == record["sha256"], f"{name}: {f} digest mismatch")
                    checked += 1
        print(f"OK {name}")
    require((entries, manifests, checked) == (120, 6, 111), "unexpected inventory totals")
    print(f"Verified {len(expected)} archives, {entries} file entries, {manifests} manifests, {checked} payload hashes.")

if __name__ == "__main__":
    verify()
