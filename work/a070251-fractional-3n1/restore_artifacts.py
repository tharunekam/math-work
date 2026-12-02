"""Restore verified original public proof archive and PDF; no write to Git or network bypass."""
import hashlib
from pathlib import Path, PurePosixPath
import stat
import urllib.request
import zipfile
import io

ROOT = Path(__file__).resolve().parent
ARTIFACTS = ROOT / "restored"
SPECS = {
    "A070251-proof-packet.zip": ("https://github.com/user-attachments/files/35736001/A070251-proof-packet.zip", "f9418e336394e5df19b46f739b959cfb6983b97d5c06b62cccea63c604206130"),
    "A070251-complete-proofs.pdf": ("https://github.com/user-attachments/files/35737383/A070251-complete-proofs.pdf", "540bc7cd583b9d87ee399b09a94263f92623921fb6f173731bd2fccde3c8638a"),
}
def digest(data):
    return hashlib.sha256(data).hexdigest()
def check(data, expected, label):
    actual = digest(data)
    if actual != expected:
        raise ValueError(f"{label}: hash mismatch {actual}")
def main():
    ARTIFACTS.mkdir(exist_ok=True)
    for name, (url, expected) in SPECS.items():
        path = ARTIFACTS / name
        if path.exists():
            data = path.read_bytes()
        else:
            with urllib.request.urlopen(url, timeout=45) as response:
                data = response.read(10_000_001)
            if len(data) > 10_000_000:
                raise ValueError("Unexpected oversized attachment")
        check(data, expected, name)
        if name.endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                infos = z.infolist()
                if len(infos) != 37 or len({i.filename for i in infos}) != 37:
                    raise ValueError("Unexpected archive member set")
                for i in infos:
                    p = PurePosixPath(i.filename)
                    if p.is_absolute() or ".." in p.parts or stat.S_ISLNK(i.external_attr >> 16):
                        raise ValueError(f"Unsafe archive member {i.filename}")
                prefix = "A070251-proof-packet/"
                manifest = z.read(prefix + "MANIFEST.sha256").decode("utf-8").splitlines()
                if len(manifest) != 36:
                    raise ValueError("Wrong manifest size")
                paths = set()
                for line in manifest:
                    hash_, rel = line.split("  ", 1)
                    member = prefix + rel
                    check(z.read(member), hash_, member)
                    paths.add(member)
                if paths | {prefix + "MANIFEST.sha256"} != set(z.namelist()):
                    raise ValueError("Unexpected unmanifested members")
                # Never overwrite an existing different extracted file.
                for i in infos:
                    out = ARTIFACTS / i.filename
                    member = z.read(i.filename)
                    if out.exists() and out.read_bytes() != member:
                        raise ValueError(f"Existing extracted file differs: {out}")
                    out.parent.mkdir(parents=True, exist_ok=True)
                    if not out.exists():
                        out.write_bytes(member)
                print("Verified and restored 36/36 proof payloads")
        if not path.exists():
            path.write_bytes(data)
        print(name, expected, "OK")
if __name__ == "__main__":
    main()
