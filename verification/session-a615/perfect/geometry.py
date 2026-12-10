"""Check seven consecutive rungs, their local projection and numerical tags."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

CAPSULE_SHA256 = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
PREVIOUS_RUN = 47716471019

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def restore_checked_module(directory, module, source_sha256):
    receipt = json.loads((directory / (module + ".json")).read_text())
    assert receipt["status"] == "VERIFIED", (module, receipt)
    assert receipt["source_sha256"] == source_sha256, module
    assert receipt["formal"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert receipt["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert receipt["lean"].startswith("Lean (version 4.33.1,")
    assert set().union(*(set(xs) for xs in receipt["axioms"].values())) <= {
        "propext", "Classical.choice", "Quot.sound"
    }
    assert module + ".olean" in receipt["objects"]
    for name, expected in receipt["objects"].items():
        assert Path(name).name == name
        source = directory / name
        assert digest(source) == expected, name
        shutil.copy2(source, name)
    return receipt



import io
import zipfile
import urllib.request
import urllib.error
from tempfile import TemporaryDirectory

def unpack(raw, expected, dest):
    assert hashlib.sha256(raw).hexdigest() == expected, str(dest)
    dest.mkdir(exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        for name in z.namelist():
            assert not Path(name).is_absolute() and ".." not in Path(name).parts
        z.extractall(dest)

def fetch(artifact_id):
    endpoint = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact_id}/zip"
    req = urllib.request.Request(endpoint, headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"]})
    class StripAuth(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            out = super().redirect_request(req, fp, code, msg, headers, newurl)
            if out is not None:
                out.remove_header("Authorization")
            return out
    opener = urllib.request.build_opener(StripAuth)
    with opener.open(req, timeout=90) as response:
        return response.read()

root = Path("../evidence").resolve()
capsule_file = root / "research/math-fleet/workers/w878/search/pinned-programs-capsule.json"
assert digest(capsule_file) == CAPSULE_SHA256
capsule = json.loads(capsule_file.read_text())
entry = capsule["files"]["pinned_programs.py"]
raw = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
Path("pinned_programs.py").write_bytes(raw)
sys.path.insert(0, str(Path.cwd()))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
with TemporaryDirectory() as temp:
    reuse = {}
    for label, asset, sha, names in [
        ("distance",16360568175,"e35a13add1634428e9e60aafdbfb9cf8eb0b923c021a8b1b268eff987214db8f",
         ["Normal35","Excess","Geometry","RootCounts","RootMoments","ClassifierDistanceBalance","ClassifierDistanceBudget","ClassifierRootDistance","ClassifierMaxRoot","ClassifierGlobalRoot"]),
        ("projection",16363223843,"fac6d2663cb9d9b44a34bf31b9b146130b11df03a6ced3692f494239c07a665c",
          ["ClassifierStripGeometry","ClassifierStripNode","ClassifierStripGirth","ClassifierFirstUse","ClassifierSevenOverlap","ClassifierStripRoutes","ClassifierStripTags","ClassifierPerfectStrip"]),
        ("matrix",16365438661,"0cca4b17da9af429338f123b1b35faafe9c594a971f2db1c51537ca12656511f",["ClassifierStripRename","TwinsTree","TwinsDown","TwinsMatching","TwinsBounds","ClassifierTwinsMatrix","TwinsCrossMatrix","TwinsWing"]),
        ("starts",16364481669,"f43acbc8b71816b53449c0b1abb6c87f87923af85b8fcb8901116cb48e09c54d",["ClassifierStripShape","ClassifierStripStarts","SparseBits","SparseTable","SparseFresh","SparseSeed"]),
        ("binary",16365107290,"13c3e8d91e5fd744a60983d534ecc7a7eed80528bc5f3a3368ad4a4b53e79323",["SparseBounds","SparseRules","SparsePropagation","SparseTree","SparsePacked","SparsePilot10","SparsePilot01","SparsePilot11","SparsePilot00","SparseSeven"]),
        ("construction",16363899234,"7123c28058d10144df49208411e8b19b963f6f700883b1746bf8be0397ccf05d",["TwinsBinary","TwinsAlign","TwinsAllot","TwinsBuild"]),
        ("forest",16364608916,"e4999cf109c7d91f34031860912883681dfc9b18cdb5923bbcbb5fcad679813c",["TwinsBranches","TwinsPath","TwinsCross","TwinsNormalize","TwinsReorder","TwinsAttach","ClassifierTwinsRows","ClassifierTwinsFinite"])]:
        dest = Path(temp) / label
        unpack(fetch(asset),sha,dest)
        for module in names:
            src = dest / (module + ".lean")
            if module == "ClassifierTwinsMatrix":
                actual = (root/"lemmas"/src.name).read_text().strip()
                assert actual in (src.read_text().strip(),src.read_text().strip()+"\n\n#print axioms Cage70.Twins.seed",src.read_text().strip()+"\n#print axioms Cage70.Twins.seed")
            elif label in ("projection","matrix","construction","forest"):
                assert digest(root/"lemmas"/src.name) == digest(src)
            reuse[module] = restore_checked_module(dest,module,digest(src))
            assert digest(dest/(module+".stdout")) == reuse[module]["stdout_sha256"]
del os.environ["GH_TOKEN"]
(results/"reused.json").write_text(json.dumps(reuse,indent=2)+"\n")
folder = root/"verification/session-a615/perfect"
targets = [(m,root/"lemmas"/(m+".lean")) for m in ["ClassifierTwinsCover","ClassifierTwins","TwinsFinal"]]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "compiler": version,
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "scope": "Prove has_start, placing every hypothetical counterexample in the 174 computed charts.",
}
started = time.monotonic()
try:
    failures = []
    requires = {}
    for module, source in targets:
        if any(not (results/(dep+".olean")).is_file() for dep in requires.get(module, [])):
            print("Blocked by an earlier failed dependency:",module,flush=True)
            failures.append((module,"dependency not built"))
            continue
        shutil.copy2(source, results / source.name)
        try:
            pinned_programs.compile_module(module, source, results, timeout=900)
        except Exception as err:
            failures.append((module,str(err)))
        finally:
            for suffix in [".stdout", ".json"]:
                path = results / (module + suffix)
                if path.exists():
                    print(json.dumps({"file": path.name, "content": path.read_text()}), flush=True)
    if failures:
        raise RuntimeError(str(failures))
    receipt["status"] = "KERNEL_VERIFIED_HELPERS"
except Exception as exc:
    receipt["status"] = "FAILED"
    receipt["error"] = str(exc)
    raise
finally:
    receipt["seconds"] = time.monotonic() - started
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
