"""Restore the immutable ordinary-kernel certificate of all 46 interval capacities."""
import hashlib
import io
import json
import os
from pathlib import PurePosixPath
import subprocess
import zipfile

ARTIFACT = 15966876837
SHA256 = "78f9685c06e90293f1f3eecbda3e10ae775300219a1e6cedd95bc90170cdec51"
SOURCE = "7d141bd4fa3c7aec925b70ccbafdabbbe1900ac1"


def restore_capacities(build, compiler):
    raw = subprocess.check_output(["gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ARTIFACT}/zip"])
    assert hashlib.sha256(raw).hexdigest() == SHA256
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        files = {}
        for path in archive.namelist():
            if not path.endswith("/"):
                name = PurePosixPath(path).name
                if name in files:
                    raise ValueError("duplicate archive member " + name)
                files[name] = path
        receipt = json.loads(archive.read(files["forward-caps.receipt.json"]))
        assert receipt["compiler"] == compiler and receipt["worker"] == SOURCE and receipt["exit_status"] == 0
        assert receipt["generated_modules"] == 45 and len(receipt["capacities"]) == 46
        assert len(receipt["timings"]) == 45 and all(r["exit_status"] == 0 for r in receipt["timings"])
        assert set(receipt["exports"]["FourTermInterval.Capped.ForwardCap45.all"]) <= {
            "propext", "Quot.sound", "Classical.choice"}
        for name, expected in receipt["sources"].items():
            assert name.endswith(".lean") and name == PurePosixPath(name).name
            data = archive.read(files[name])
            assert hashlib.sha256(data).hexdigest() == expected, name
            destination = build / name
            if destination.exists():
                assert destination.read_bytes() == data
            else:
                destination.write_bytes(data)
            obj = destination.with_suffix(".olean")
            if obj.name in files and not obj.exists():
                obj.write_bytes(archive.read(files[obj.name]))
    assert (build / "ForwardCap45.olean").stat().st_size
    return receipt
