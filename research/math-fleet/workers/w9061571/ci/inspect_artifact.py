"""Print hash-bound original checker diagnostics and recoverable bytes."""

import base64
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import zipfile


def get(path):
    return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + path], timeout=180)


def main():
    request = json.loads((Path(__file__).parent / "inspect-artifact.json").read_bytes())
    for name in ("run","job","attempt","artifact_id","bytes"):
        assert type(request[name]) is int and request[name] > 0
    assert re.fullmatch("[0-9a-f]{40}",request["worker"])
    assert re.fullmatch("[0-9a-f]{64}",request["sha256"])
    assert request["conclusion"] in ("success","failure")
    run = json.loads(get(f"actions/runs/{request['run']}"))
    job = json.loads(get(f"actions/jobs/{request['job']}"))
    art = json.loads(get(f"actions/artifacts/{request['artifact_id']}"))
    assert run["id"] == job["run_id"] == art["workflow_run"]["id"] == request["run"]
    assert run["head_sha"] == art["workflow_run"]["head_sha"] == request["worker"]
    assert run["run_attempt"] == request["attempt"]
    assert job["id"] == request["job"]
    assert job["status"] == run["status"] == "completed"
    assert job["conclusion"] == run["conclusion"] == request["conclusion"]
    assert not art["expired"] and art["id"] == request["artifact_id"]
    assert art["name"] == request["artifact_name"] and art["size_in_bytes"] == request["bytes"]
    assert art["digest"] == "sha256:" + request["sha256"]
    archive = get(f"actions/artifacts/{request['artifact_id']}/zip")
    assert len(archive) == request["bytes"]
    assert hashlib.sha256(archive).hexdigest() == request["sha256"]
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        names = z.namelist()
        assert len(names) == len(set(names))
        assert all(Path(name).name == name and name not in (".","..") for name in names)
        members = {name:z.read(name) for name in names}
    sums = {}
    for line in members["SHA256SUMS"].decode().splitlines():
        checksum, name = line.split("  ./",1)
        assert name not in sums
        sums[name] = checksum
    assert sums == {n:hashlib.sha256(v).hexdigest() for n,v in members.items() if n != "SHA256SUMS"}
    print("W9061571_ORIGINAL_MEMBERS " + json.dumps(sums,separators=(",",":")))
    for name in ("verdict.json","checker.stdout","checker.stderr","checker.exit","execution.json"):
        if name in members:
            print("W9061571_DIAGNOSTIC " + json.dumps([name,members[name].decode()],ensure_ascii=True))
    count = (len(archive)+3071)//3072
    print("W9061571_ARTIFACT " + json.dumps({**request,"chunks":count},separators=(",",":")))
    for i in range(count):
        encoded = base64.b64encode(archive[i*3072:(i+1)*3072]).decode()
        print(f"W9061571_ZIP {i}/{count} {encoded}")


if __name__ == "__main__":
    main()
