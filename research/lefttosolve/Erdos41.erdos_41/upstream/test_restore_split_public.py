"""Exercise the split public-import restorer without downloading a runtime."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import zipfile
import restore_split_public as restore

def test():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        files = {"Mathlib.olean": b"public-object", "Test/G.olean": b"lemma",
                 "Test/G.ir.sig": b"IR-signature", "Test/G.ir": b"IR"}
        objects = {p: {"bytes": len(v), "sha256": hashlib.sha256(v).hexdigest(),
                       "original": "formal/.lake/packages/test/.lake/build/lib/lean/"+p}
                   for p, v in files.items()}
        payload = io.BytesIO()
        with tarfile.open(fileobj=payload, mode="w") as archive:
            members = {"lib/lean/"+k: v for k, v in files.items()}
            members["imports.json"] = json.dumps(objects).encode()
            for name, value in members.items():
                item = tarfile.TarInfo(name)
                item.size = len(value)
                archive.addfile(item, io.BytesIO(value))
        packed = subprocess.check_output(["zstd", "-qc"], input=payload.getvalue())
        locators = {}
        def make_zip(name, data):
            path = root / (name+".zip")
            with zipfile.ZipFile(path, "w") as archive:
                archive.writestr(name, data)
            locators[name] = {"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        parts=[]
        for i in range(3):
            name = f"part-{i:02d}"
            block = packed[i*len(packed)//3:(i+1)*len(packed)//3]
            make_zip(name,block)
            parts.append({"name": name, "bytes": len(block), "sha256": hashlib.sha256(block).hexdigest()})
        manifest = {**restore.PIN, "objects": len(files), "uncompressedObjectBytes": sum(map(len, files.values())),
                    "combinedSHA256": hashlib.sha256(packed).hexdigest(), "parts": parts}
        make_zip("manifest.json", json.dumps(manifest).encode())
        restore.materialize(locators, root/"out", root)
        assert all((root/"out"/"lib"/"lean"/p).read_bytes() == v for p,v in files.items())
        locators["part-01"]["sha256"] = "0"*64
        try:
            restore.materialize(locators, root/"invalid", root)
        except ValueError as error:
            assert str(error) == "GitHub artifact SHA mismatch for part-01"
            assert not (root/"invalid").exists()
        else:
            raise AssertionError("corrupt artifact accepted")
        print("Exact three-part round trip; corrupt middle ZIP rejected by SHA and no sysroot published.")

if __name__ == "__main__":
    test()
