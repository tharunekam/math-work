"""Check every source against the original Windows Lean 4.33.1 kernel and record its receipt."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REPO = "tharunekam/math-work"
ORIGINAL = "afaa22550b97ac63032f2a10f5b96afc83771980"
SOURCES = "429e54a0228236ca0bcfc22307f8d4835c1adb6b"
PRIOR = "ea256c557a19175ef7970286c71faa34f7479641"
VERSION = "Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"

def prepare(worker, prior, exe, build, output, foundations=("WholeMask","InitialEven14")):
    build.mkdir(parents=True, exist_ok=True)
    output.mkdir(parents=True, exist_ok=True)
    assert not any(build.iterdir())
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w382"
    def sha(data):
        return sha256(data).hexdigest()

    def git(path, *args):
        return subprocess.check_output(["git", "-C", path, *args], text=True).strip()

    def api(endpoint):
        return subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{endpoint}"])

    assert git(worker, "rev-parse", "HEAD") == SOURCES and git(prior, "rev-parse", "HEAD") == PRIOR
    sys.path.insert(0, str(worker / "census"))
    from fibre_archives import restore
    from native_project import configure

    stock, version, _ = configure(build, prior, exe)
    assert version == VERSION
    meta = json.loads(api("artifacts/16016791668"))
    assert meta["workflow_run"]["id"] == 47705347330 and meta["workflow_run"]["head_sha"] == ORIGINAL
    original_hash = "3cebfd2e8454d2654fad02a8bb0d9a406061bbbea63857550ce8eae67d6d87cb"
    assert meta["size_in_bytes"] == 22764287 and meta["digest"] == "sha256:" + original_hash and not meta["expired"]
    job = json.loads(api("jobs/146258520286"))
    assert job["run_id"] == 47705347330 and job["conclusion"] == "success"
    raw = api("artifacts/16016791668/zip")
    assert len(raw) == 22764287 and sha(raw) == original_hash
    with ZipFile(BytesIO(raw)) as package:
        assert package.testzip() is None and len(package.namelist()) == len(set(package.namelist()))
        data = package.read("fibre21-base.zip")
    assert sha(data) == "8ade34de1f250d30f19eca176109e38d00601dd7082f8670b59f38d3d5af7877"
    inner = build.parent / "original-fibre21-base.zip"
    inner.write_bytes(data)
    receipt = restore(inner, build, {"worker": ORIGINAL, "run": "47705347330", "compiler": VERSION,
                                     "kind": "base", "exit_status": 0})
    assert receipt["pilot"]["declaration"] == "checked0131to0132"
    assert (build / "MaskCapacity20Complete.olean").stat().st_size > 64
    inner.unlink()

    deadline = time.monotonic() + 4 * 3600
    records = []
    def process(cwd, log, *argv):
        remaining = deadline - time.monotonic()
        if remaining < 5:
            raise TimeoutError("Proof budget reached")
        command = [str(exe), "-DwarningAsError=true", "-M4096", *argv]
        start = time.monotonic()
        with log.open("wb") as stream:
            run = subprocess.run(command, cwd=cwd, env=dict(os.environ, LEAN_PATH=str(cwd)),
                                 stdout=stream, stderr=subprocess.STDOUT, timeout=min(2700, remaining))
        stdout = log.read_text(encoding="utf-8")
        result = {"command": command, "source_sha256": sha((cwd / argv[-1]).read_bytes()),
                  "exit_status": run.returncode, "stdout": stdout, "seconds": time.monotonic()-start}
        if run.returncode == 0 and "-o" in argv:
            obj = cwd / argv[argv.index("-o")+1]
            assert obj.stat().st_size > 64
            result["object_sha256"] = sha(obj.read_bytes())
        records.append(result)
        (output / (log.stem + ".json")).write_text(json.dumps(result) + "\n", encoding="utf-8")
        if run.returncode or re.search(r"(?m)\b(?:warning|error):", stdout):
            raise RuntimeError(log.stem + "\n" + stdout[-6000:])
        print(log.stem, round(result["seconds"], 2), flush=True)

    stock.checked_process = process
    folders = [worker / p for p in ("census/physical-checked", "census", "boundary", "near45",
                                     "lean", "extrema", "affine", "unit", "joins", "halves", "forest")]
    seen = set()
    def ensure(name):
        if name == "Std" or name in seen:
            return
        seen.add(name)
        source = build / (name + ".lean")
        if not source.exists():
            if name in stock.BASE:
                source.write_bytes(stock.pinned_input(name, prior)[1])
            else:
                origin = next(p / source.name for p in folders if (p / source.name).is_file())
                shutil.copyfile(origin, source)
        for dependency in stock.imports(source):
            ensure(dependency)
        if not source.with_suffix(".olean").exists():
            stock.kernel(build, name)
    for name in ("PhysicalMaskedDecision", "PackedFree"):
        ensure(name)
    for name in ("PhysicalMaskedDecision", "PhysicalDecision", "PhysicalDecisionCore", "PhysicalDecisionJoin"):
        assert (build / (name+".lean")).read_bytes() == (worker / "census/physical-checked" / (name+".lean")).read_bytes()
    for module in foundations:
        shutil.copyfile(HERE / (module+".lean"), build / (module+".lean"))
        stock.kernel(build, module)
    return stock, meta, original_hash, records
