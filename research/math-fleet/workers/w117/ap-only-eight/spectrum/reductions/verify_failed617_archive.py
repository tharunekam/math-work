"""Authenticate the old partially written archive and exercise the corrected numeric limit."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import os
import resource
import subprocess
import sys
import zipfile

source, formula, roots, oldzip, oldcpp, dest = map(lambda v: Path(v).resolve(), sys.argv[1:])
dest.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(source / "positive-cohorts"))
from verify_ordinal import source_verifier
sys.path.insert(0, str(source / "lean" / "exact87"))
from github_checkpoint import publish

sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(oldzip.read_bytes()) == "72bd7f58a31a86c1cc884c57c809fe47093e2643a1464e2f8feac2d782dec0f6"
assert sha(roots.read_bytes()) == "31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
roster = json.loads(roots.read_bytes())
verify = source_verifier(formula)
old_receipt = source / "primary1078-pass1" / "recovered-47543956188" / "recovery.json"
expected = {v["id"]: v["source_sha256"] for v in json.loads(old_receipt.read_bytes())["recovered"]}
recovered = []
with zipfile.ZipFile(oldzip) as outer:
    member = next(n for n in outer.namelist() if n.endswith("block-0.zip"))
    with zipfile.ZipFile(io.BytesIO(outer.read(member))) as origin:
        assert origin.testzip() is None
        for name in origin.namelist():
            if not name.endswith(".json"):
                continue
            row = json.loads(origin.read(name))
            i = row["id"]
            assert row["guard"] == roster[i]
            if row["exit"] != 20:
                continue
            z = origin.read(str(i) + ".u16.gz")
            raw = gzip.decompress(z)
            assert sha(z) == row["gzip_sha256"] and sha(raw) == row["raw_sha256"]
            check = verify(raw, roster[i])
            assert check["nodes"] == row["checked"]["nodes"]
            if i in expected:
                assert expected[i] == sha(raw)
            recovered.append(dict(id=i, raw_sha256=sha(raw), check=check))
assert set(expected) <= {v["id"] for v in recovered}

def run_case(binary, case, region):
    region.mkdir(exist_ok=True, parents=True)
    (region / "guard").write_text(" ".join(map(str, roster[case]))+"\n")
    def cap_core():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    cmd = [str(binary), str(formula), "120", "cube", "guard"]
    proc = subprocess.run(cmd, cwd=region, capture_output=True, text=True,
                          timeout=160, preexec_fn=cap_core)
    return dict(command=cmd, case=case, exit=proc.returncode,
                stdout=proc.stdout[-2500:], stderr=proc.stderr[-500:],
                words=(region/"hitting-certificate.bin").stat().st_size//2)

old_exe = dest / "old-hit"
new_exe = dest / "bounded-three-hit"
subprocess.run(["g++","-O3","-std=c++20",str(oldcpp),"-o",str(old_exe)],check=True)
subprocess.run(["g++","-O3","-std=c++20","-DW117_PROOF_WORD_LIMIT=3",str(source/"search.cpp"),"-o",str(new_exe)],check=True)
original = run_case(old_exe, 1980, dest/"old1980")
small = run_case(new_exe, 1975, dest/"cap-three")
assert small["exit"] == 0 and small["words"] == 3 and "bounded proof output limit 3 words" in small["stdout"]
report = dict(old_run=47543956188, old_job=145748244709, old_artifact=15947639855,
              artifact_sha256=sha(oldzip.read_bytes()), original_case1980=original,
              old_word_limit_exception_reproduced=(original["exit"] == -6 and "bounded proof output exceeded" in original["stderr"]),
              fixed_three_word_boundary=small, bytewise_reconciled=recovered)
body = (json.dumps(report,indent=2)+"\n").encode()
(dest/"boundary-and-archive.json").write_bytes(body)
print(publish("research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/primary1078-pass1",
              "recovery-145748244709/preflight", {"receipt.json":body,"prior-partial.zip":oldzip.read_bytes()},
              "W117: reconcile the actual partial worker archive and check the native proof-word limit"),flush=True)
