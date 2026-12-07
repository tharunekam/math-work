"""Restore the authentic five-rank kernel graph and check the interval-cover transfer."""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import zipfile

workspace = Path.cwd()
formal = workspace / "formal"
canonical = workspace / "canonical"
sources = workspace / "work/research/math-fleet/workers/w854/rank/original-cover"
out = workspace / "results"
out.mkdir(exist_ok=True)
objects = formal / ".lake/build/lib/lean"
objects.mkdir(exist_ok=True, parents=True)
target = "OeisA247824.conjecture_2"
sha = lambda b: hashlib.sha256(b).hexdigest()
artifact = 16049843763
zip_hash = "02ec9cbdfd87d551cfcd9fce3d6e6fc5d207bf87ca95f2cc772230c61f628c02"

def capture(label, command, cwd=formal):
    log = out / (label + ".log")
    with log.open("wb") as stream:
        run = subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
    data = log.read_text(encoding="utf-8-sig", errors="replace")
    print(label, run.returncode, data[-8000:], flush=True)
    if run.returncode:
        raise RuntimeError(label + " failed")
    return data

def compile_file(relative, data, root_name, expected):
    src = formal / relative
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(data)
    dst = objects / relative.with_suffix(".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lake", "env", "lean", "-j", "2", "-DautoImplicit=true", "-DrelaxedAutoImplicit=true",
           "-o", str(dst), relative.as_posix()]
    log = capture(root_name, cmd)
    flat = " ".join(log.split())
    for theorem in expected:
        if f"'{theorem}' depends on axioms:" not in flat and f"'{theorem}' does not depend on any axioms" not in flat:
            raise ValueError("Missing axiom report: " + theorem)
    if not dst.is_file() or not dst.stat().st_size:
        raise ValueError("Missing theorem object: " + str(dst))
    return {"source_sha256":sha(data),"object_sha256":sha(dst.read_bytes()),
            "command":cmd,"theorems":expected,"exit":0}

registry = {}
analysis_errors = {}

def check_analysis_module(name, namespace, declarations):
    data = (sources / (name + ".lean")).read_bytes()
    try:
        registry[name] = compile_file(Path(name + ".lean"), data, name,
                                     [namespace + "." + d for d in declarations])
        shutil.copy2(objects / (name + ".olean"), out / (name + ".olean"))
    except (RuntimeError, ValueError) as exc:
        analysis_errors[name] = str(exc)
    receipt = {"source_sha256": sha(data), "result": registry.get(name),
               "error": analysis_errors.get(name)}
    (out / (name + "-result.json")).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

check_analysis_module("W854FactorialPrimeBound", "W854.FactorialPrimeBound",
                      ["factorial_ratio_dvd", "block_lcm", "block_count", "high_all"])

capture("catalog-module", ["lake", "build", "FormalConjectures.OEIS.«247824»"])
blob = subprocess.check_output(["gh", "api", f"repos/tharunekam/math-work/actions/artifacts/{artifact}/zip"])
assert len(blob) == 52431789 and sha(blob) == zip_hash
with zipfile.ZipFile(io.BytesIO(blob)) as archive:
    names = archive.namelist()
    def unique(suffix):
        paths = [n for n in names if n == suffix or n.endswith("/" + suffix)]
        if len(paths) != 1:
            raise ValueError((suffix, paths))
        return paths[0]
    original = json.loads(archive.read(unique("all-five/whole-kernel.json")))
    assert original["exit"] == 0
    inventory = json.loads(archive.read(unique("all-five/object-sha256.json")))
    assert inventory["W844AllEndpoints.olean"] == original["olean_sha256"]
    assert "OMAReductions/R_OeisA247824_conjecture_2_R2.olean" in inventory
    for raw, digest in inventory.items():
        rel = PurePosixPath(raw)
        assert not rel.is_absolute() and ".." not in rel.parts and rel.suffix == ".olean"
        content = archive.read(unique("all-five/objects/" + raw))
        assert sha(content) == digest
        dst = objects.joinpath(*rel.parts)
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(content)
    (out / "original-five.json").write_text(json.dumps({"artifact":artifact,"bytes":len(blob),
        "zip_sha256":zip_hash,"original_olean":original["olean_sha256"],"restored":inventory},indent=2)+"\n")
del blob



check_analysis_module("W854AnchoredHigh", "W854.AnchoredHigh", ["theta_band", "five_count_budget", "high_all"])
if not analysis_errors:
    check_analysis_module("W854FactorialAnchors", "W854.FactorialAnchors", ["five_factor_budget", "high_all"])
(out / "anchored-high-result.json").write_text(json.dumps(
    {"original_five_archive": artifact, "results": registry, "errors": analysis_errors}, indent=2) + "\n",
    encoding="utf-8")

for ident in (target+".R1", target+".R2.H2.R1"):
    p = "reductions/" + ident + ".lean"
    expected = subprocess.check_output(["git", "-C", str(canonical), "rev-parse", "HEAD:"+p], text=True).strip()
    data = subprocess.check_output(["git", "-C", str(canonical), "show", "HEAD:"+p])
    git_blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert git_blob == expected
    name = "R_" + ident.replace(".", "_")
    registry[p] = {"blob":git_blob, **compile_file(Path("OMAReductions")/(name+".lean"),data,name,[])}

if "W854FactorialAnchors" in registry:
    check_analysis_module("W854FactorialCriterion", "W854.FactorialCriterion", ["original_of_low_and_middle"])

if os.getenv("PRIOR_OWNS_COVER")=="1":
    if analysis_errors:
        raise RuntimeError(str(analysis_errors))
    raise SystemExit(0)

theorems = {
    "W854OriginalCover":["cut_spec","interval_valid","jump_cover","all_prefixes","residual_suffices"],
    "W854FiveAnchorCover":["fiveAnchorValues","original_intervals","original_of_five","original_of_five_and_four"],
    "W854SieveCover":["compare_sieve","singleton_rank","necessary_sieve","small_argument","wheel_count","low_five","low_five_blocks","sieve_residual_suffices"],
    "W854SievedAnchors":["withSmallAnchorValues","period30030","original_of_sieved_residual"],
}
for mod, decls in theorems.items():
    all_names = ["W854.OriginalCover."+t for t in decls]
    path = "research/math-fleet/workers/w854/rank/original-cover/"+mod+".lean"
    data = subprocess.check_output(["git", "-C", str(workspace/"work"), "show", "HEAD:"+path])
    registry[mod] = compile_file(Path(mod+".lean"),data,mod,all_names)
    shutil.copy2(objects/(mod+".olean"),out/(mod+".olean"))
(out/"kernel.json").write_text(json.dumps({"lean":"4.33.1","native_five_artifact":artifact,
    "canonical":os.environ["BASE"],"results":registry},indent=2)+"\n",encoding="utf-8")

if analysis_errors:
    raise RuntimeError(str(analysis_errors))
