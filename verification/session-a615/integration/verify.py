"""Check distance budgets and connect all closed cases to the exact upstream module."""
import argparse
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
evidence = root / "verification/session-a615/verified"
capsulefile = root / "research/math-fleet/workers/w878/search/pinned-programs-capsule.json"
assert digest(capsulefile) == CAPSULE_SHA256
capsule = json.loads(capsulefile.read_text())
code = capsule["files"]["pinned_programs.py"]
raw = gzip.decompress(base64.b64decode(code["gzip_base64"], validate=True))
assert hashlib.sha256(raw).hexdigest() == code["sha256"]
Path("pinned_programs.py").write_bytes(raw)
sys.path.insert(0, str(Path.cwd()))
import pinned_programs
compiler = pinned_programs.verify_environment()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
# The verifier prepends cwd and results to LEAN_PATH. A clean worktree
# prevents source packages from taking precedence over their full Lake
# artifacts (including IR for initialization and module linters).
lake_lib = Path(".lake/build/lib/lean").resolve()
assert (lake_lib/"FormalConjecturesUtil.olean").is_file()
assert (lake_lib/"FormalConjectures/ErdosProblems/64.olean").is_file()
for src in sorted(Path("OMAReductions").glob("*.lean")):
    obj = lake_lib / "OMAReductions" / src.with_suffix(".olean").name
    assert obj.is_file(), obj
    print("Verified prerequisite build", obj.name, digest(obj), flush=True)
old_path = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
os.environ["LEAN_PATH"] = os.pathsep.join([str(lake_lib), *old_path])
replay = Path("isolated_replay").resolve()
replay.mkdir()
# The pinned verifier checks both git commits from its working directory
# after each compilation. Retain access to the original dependency checkout.
(replay/".lake").symlink_to(Path(".lake").resolve(), target_is_directory=True)
os.chdir(replay)
assert pinned_programs.verify_environment() == compiler
artifacts = [[16363578085,"paired-4699","d8fd4b4c1b4e24317a9e3d65d5c2c1a018c688342c418f46c77997fa2ae93656"],[16364990384,"paired-4396","7f2c3a107401880cde000ae3bd6cc828f2ae462a2f52fb44da81ddc156812728"],[16358009564,"hall-proof","6ceb2f5d11ee12c020654bf526a22c69f205cf8f163363ff804547af80884398"],
             [16360288866,"hall-4732","aa7ba3c275932cba7dea5721a3a49004adbf803fb3e01d4d5ad54c61189096b3"],
             [16264291796,"w878-program-accepted-M4412","2a459abd1593b15009d9f1d7a77835513871bcb402e81ae503ee6978bf97cd1f"],[16263919441,"w878-program-accepted-M4414","433334211f6acd2bd92511ba0ef53a04a8e8d279a34c08dc3395a5269209468a"],[16260883900,"w878-program-accepted-M4382","eb7995f0e37fb13704a3a44d461c7334d6ebaaf6d5399221332d48587c3b92a3"],[16255642752,"w878-program-accepted-M4398","32088603df2da9486a847462e7857295e29a80c080689909f09e147c3f73dccd"],[16147918494,"w878-program-M4702-L0","2007f5b34c569770d65a528e277a48139acd9861bf51fe5b234d5a469b97555e"],[16137616873,"w878-program-M4459-L0","2f6a991461c4db720bf262b61f18b4439f92d96a368538b18455742a131b4f35"],[16134710055,"w878-program-M4412-L0","09e2526f6eb7722e632a89b07999d2b38ccefc32dd9c778f1b8dc588049b4872"],[16133021924,"w878-program-M4398-L0","29f03e72f9a246b270c440c05021c05d72b7b3689159d0b3c9e72712c02629d8"],[16132487663,"w878-program-M4414-L0","a0301fcdc6e4b5722be30ed0c1171c44b44d6deaa7877bea91f757cbcf28c8eb"],[16131042514,"w878-program-M4382-L0","40cdd57416bf7e9772c3590d33eed483ff66c17fe27fa483542d489c1bf4bdf9"],[16033811793,"w878-program-base","5f7b8d72d615125ced0f536f1098250fb0e5f84846ced006752b560f79c55fc9"]]
saved = {4459:"6e8a0984e4005f3127b66de8339b811b8e63c0416e27708429decfca28d14177",
         4702:"ec6ddf8860704d47af32d91c1f06f364e235027d59eba9b1665bf1a26224088c"}
reused = {}
def restore(directory):
    for proof in sorted(directory.rglob("*.json")):
        rec = json.loads(proof.read_text())
        if not isinstance(rec, dict) or rec.get("status") != "VERIFIED" or not rec.get("objects"):
            continue
        module = proof.stem
        expected = capsule["files"].get(module + ".lean", {}).get("sha256", rec["source_sha256"])
        if module in reused:
            assert rec["source_sha256"] == reused[module]["source_sha256"]
            assert rec["objects"] == reused[module]["objects"]
            continue
        assert digest(proof.with_suffix(".stdout")) == rec["stdout_sha256"]
        reused[module] = restore_checked_module(proof.parent, module, expected)
with TemporaryDirectory() as folder:
    for identifier, name, sha256 in artifacts:
        dest = Path(folder) / name
        unpack(fetch(identifier), sha256, dest)
        restore(dest)
    for mask, sha256 in saved.items():
        capsule = json.loads(capsulefile.read_text())
        data = json.loads((evidence / f"mask{mask}-artifact.json").read_text())
        dest = Path(folder) / str(mask)
        unpack(base64.b64decode(data["zip_base64"], validate=True), sha256, dest)
        restore(dest)
del os.environ["GH_TOKEN"]
(out / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
print("Restored", sorted(reused), flush=True)
with TemporaryDirectory() as temp:
    arc = json.loads((evidence / "dual-eight-artifact.json").read_text())
    unpack(base64.b64decode(arc["zip_base64"],validate=True), "0dfa0667516c5ba044c90d28f7795f594d0eccd70a9794b24be61af0a5e3a229", Path(temp))
    restore(Path(temp))
    for module in ("ClassifierDual","ClassifierEightCases"):
        assert digest(root / "lemmas" / (module + ".lean")) == reused[module]["source_sha256"]
(out / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
excess = root / "research/math-fleet/workers/w878/excess"
chosen = [(m, excess / (m+".lean")) for m in ["Excess","Geometry","RootCounts"]]
chosen.extend((m, root / "lemmas" / (m+".lean")) for m in ["ClassifierTenCases","ClassifierTwelveTarget","RootMoments","ClassifierDistanceBalance","ClassifierDistanceBudget","ClassifierRootDistance"])
for module,source in chosen:
    shutil.copy2(source, out / source.name)
    try:
        pinned_programs.compile_module(module,source,out,timeout=600)
    finally:
        for extension in (".stdout",".json"):
            path = out / (module+extension)
            if path.exists():
                print(json.dumps({"name":path.name,"text":path.read_text()}),flush=True)
rec = {"session_id":"sess-20261210-0059-a615","commit":os.environ["GITHUB_SHA"],
       "run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
       "upstream_commit":"429658331daccea06b9dd313aeff7900bbfc092d",
       "upstream_import":"OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1",
       "upstream_prerequisite_blob":"c8d6e2b17edd334aca4e02370ba035aa93f27e95",
       "remaining":[4397,4458,4680,4681,4697,4698,4700,4972],
       "scope":"Exact registered H2 conditional on eight remaining normalized cases, plus generic maximal-root count bounds. This is not a final stock verdict.",
       "base_archives":artifacts,"new_archives":saved,"capsule":CAPSULE_SHA256}
(out/"receipt.json").write_text(json.dumps(rec,indent=2)+"\n")
