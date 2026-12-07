"""Recover the unchanged ZIPs and original leaf lint verdicts before interpreting them."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
from urllib.request import Request, urlopen
import zipfile


def recover(run, artifact, size, digest):
    url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact}/zip"
    req = Request(url, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"], "User-Agent": "w402-result-recovery"})
    with urlopen(req, timeout=60) as response:
        data = response.read()
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("original archive differs for " + str(run))
    folder = Path("result/previous") / str(run)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "original.zip").write_bytes(data)
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        [name] = [name for name in archive.namelist() if name.endswith("Leaf-lint.json")]
        source = archive.read(name)
    (folder / "Leaf-lint.json").write_bytes(source)
    info = json.loads(source)
    if info["ok"] is not False:
        raise ValueError("unexpected historical lint status")
    print("W402_HISTORICAL_LINT " + json.dumps({"run": run, "artifact": artifact, "sha256": hashlib.sha256(source).hexdigest(),
          "base64": base64.b64encode(source).decode("ascii")}), flush=True)


if __name__ == "__main__":
    recover(47774859650, 16057277005, 153306, "fa0f1ac4e7519dcf41132485893bf75a47f5bd3817c20b6dea1f9b422a2d8c52")
    recover(47772691989, 16049166679, 110858, "7d30920ed62a14b66d6693dc39feb7751630400cc02092366b13f2645d641f94")
