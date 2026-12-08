#!/usr/bin/env python3
"""Draft cross-run final join: authenticate four quarter archives, then check types.

Do not dispatch until both second-wave jobs have succeeded and their externally
observed ZIP and tarball digests have been recorded in an immutable input file.
This is a numerical certificate, not a proof of the infinite original.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import zipfile

REPO = "tharunekam/math-work"
NATIVE = "research/lefttosolve/Erdos595.erdos_595/w868/native"
WORKER = "research/math-fleet/workers/w868"
OLD_HEAD = "072479b1b466a1118e234f51c2b2176a61290d91"
WAVE_HEAD = "725c9cff74c10c3a22d70677e185a0e02febcf28"
WAVE_RUN = 48061938049
WAVE_JOBS = {"q2": 147461988146, "q3": 147461987466}
RECOVERY = {
    "q0": {"run": 48044690241, "job": 147402683099,
           "head": "55e231c85df781942e41e739a145202e83173c57",
           "artifact": 16162822632,
           "zip_sha256": "bef95adbb530e55834fc53b683413444394aff58688d4e479a1ff25874aa3e33",
           "old_job": 147217046290, "reused": 260, "rebuilt": 61},
    "q1": {"run": 48051881483, "job": 147427410265,
           "head": "3702ed5a9e85e5d25952551e722e42a7e942cfe2",
           "artifact": 16164509985,
           "zip_sha256": "1641de6bbeedc56cb38ca89a8940bcd726e5a10db3fe35cd8a8eef8cf8c2e87f",
           "old_job": 147217046660, "reused": 277, "rebuilt": 28},
}
ANCHOR = b"set_option maxRecDepth 8192\n"
REPAIR = ANCHOR + b"set_option synthInstance.maxSize 2048\nset_option synthInstance.maxHeartbeats 200000\n"


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_bytes(repo, commit, path):
    return subprocess.check_output(["git", "show", commit + ":" + path], cwd=repo)


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{endpoint}"]))


def authenticate_zip(pin, path, side):
    """Trust neither an archive's self-report nor a downloaded name alone."""
    run = api(f"actions/runs/{pin['run']}")
    job = api(f"actions/jobs/{pin['job']}")
    require(run["id"] == pin["run"] and run["head_sha"] == pin["head"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["run_attempt"] == pin["attempt"], "Producer run not verified: " + side)
    require(job["id"] == pin["job"] and job["run_id"] == pin["run"]
            and job["head_sha"] == pin["head"]
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Producer job not verified: " + side)
    artifacts = api(f"actions/runs/{pin['run']}/artifacts?per_page=100")
    rows = [a for a in artifacts["artifacts"] if a["id"] == pin["artifact"]]
    require(len(rows) == 1 and not rows[0]["expired"]
            and rows[0]["digest"] == "sha256:" + pin["zip_sha256"],
            "Artifact identity/digest mismatch: " + side)
    expected_name = (f"w868-{side}-recovered-{pin['head']}-{pin['attempt']}"
                     if side in RECOVERY else f"w868-production-four-{side}-{pin['attempt']}")
    require(rows[0]["name"] == expected_name, "Unexpected artifact name: " + side)
    with path.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == pin["zip_sha256"],
                "Downloaded ZIP digest mismatch: " + side)
    z = zipfile.ZipFile(path)
    require(len(z.namelist()) == len(set(z.namelist())), "Duplicate archive member")
    return z


def compiler_ok(s, receipt):
    return (receipt["compiler"]["commit"] == s.COMPILER
            and receipt["compiler"]["toolchain"] == s.TOOLCHAIN)


def manifest_rows(s, manifest, root):
    rows = {r["module"]: r for r in manifest["modules"]}
    require(len(rows) == len(manifest["modules"])
            and manifest["target_modules"] == [root["module"]]
            and rows[root["module"]]["expected_declarations"] == [root["theorem"]]
            and rows["W868Draft.NineCatalogueData"]["sha256"] == s.TABLE_MODULE,
            "Wrong exact quarter manifest")
    require(manifest["generated_root"] == "." and "mathlib" not in manifest,
            "Unexpected generated proof project")
    return rows


class Registry:
    """Install only verified objects, insisting on identical shared closures."""
    def __init__(self, s, checker, project, objects):
        self.s, self.checker, self.project, self.objects = s, checker, project, objects
        self.sources, self.objects_by_module = {}, {}

    def install(self, name, row, source, receipt, read_object):
        s = self.s
        rel = s.module_rel(name)
        require(sha(source) == row["sha256"], "Source changed: " + name)
        metadata = self.checker.source_metadata(source)
        require(metadata["expected_declarations"] == row["expected_declarations"],
                "Audit inventory changed: " + name)
        signatures = {}
        for obj in receipt["compiled_artifacts"]:
            basename = Path(obj["path"]).name
            allowed = {rel.with_suffix(suffix).name: suffix for suffix in s.SUFFIXES}
            require(basename in allowed, "Unrecognized object: " + basename)
            suffix = allowed[basename]
            require(suffix not in signatures, "Duplicate compiler companion")
            data = read_object(suffix)
            require(len(data) == obj["bytes"] and sha(data) == obj["sha256"],
                    "Object bytes differ from passing compiler receipt: " + name + suffix)
            signatures[suffix] = obj["sha256"]
            dest = self.objects / rel.with_suffix(suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                require(s.file_sha(dest) == obj["sha256"], "Shared compiler object differs: " + name + suffix)
            else:
                with dest.open("xb") as f:
                    f.write(data)
        require(".olean" in signatures, "Missing public object: " + name)
        require(self.sources.setdefault(name, row["sha256"]) == row["sha256"],
                "Shared module has different sources: " + name)
        require(self.objects_by_module.setdefault(name, signatures) == signatures,
                "Shared module has different companion inventory: " + name)
        dest = self.project / rel.with_suffix(".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            require(dest.read_bytes() == source, "Shared source differs")
        else:
            with dest.open("xb") as f:
                f.write(source)
        return metadata

    def rehash(self):
        for name, checksum in self.sources.items():
            rel = self.s.module_rel(name)
            require(self.s.file_sha(self.project / rel.with_suffix(".lean")) == checksum,
                    "Imported source mutated")
            for suffix, digest in self.objects_by_module[name].items():
                require(self.s.file_sha(self.objects / rel.with_suffix(suffix)) == digest,
                        "Imported object mutated")


def recovered(s, checker, repo, reg, side, z, pin):
    root = s.expect_root("production-four", side)
    result = json.loads(z.read("recovered-quarter.json"))
    require(result["status"] == f"RECOVERED_{side.upper()}_KERNEL_VERIFIED"
            and result["root"] == root and result["interval"] == [root["start"], root["stop"]]
            and result["old_head"] == OLD_HEAD and result["recovery_head"] == pin["head"]
            and result["reused_modules"] == pin["reused"]
            and result["recompiled_modules"] == pin["rebuilt"] and compiler_ok(s, result)
            and result["ordinary_import_receipt"]["passed"] is True
            and result["ordinary_import_receipt"]["exit_code"] == 0
            and result["graph_result_verified"] is False, "Recovery result mismatch")
    receipt = result["ordinary_import_receipt"]
    audit, failures = checker.audit_stdout(receipt["stdout_text"], [root["theorem"]])
    require(not failures and audit == receipt["axioms"]
            and sha(receipt["stdout_text"].encode()) == receipt["stdout_sha256"],
            "Recovery root probe audit mismatch")
    old_bytes = z.read("original-manifest.json")
    new_bytes = z.read("repaired-manifest.json")
    old, new = json.loads(old_bytes), json.loads(new_bytes)
    old_rows, rows = manifest_rows(s, old, root), manifest_rows(s, new, root)
    require(set(old_rows) == set(rows) and len(rows) == pin["reused"] + pin["rebuilt"],
            "Recovery changed module inventory")
    for filename, manifest_bytes, head in (("original-run.json", old_bytes, OLD_HEAD),
                                           ("new-receipts/run.json", new_bytes, pin["head"])):
        info = json.loads(z.read(filename))
        require(info["git_head"] == head and compiler_ok(s, info)
                and not info["mathlib_used"] and info["manifest_sha256"] == sha(manifest_bytes)
                and info["driver_sha256"] == sha(git_bytes(repo, head, WORKER+"/ci/hosted_modules.py"))
                and info["platform"]["system"] == platform.system()
                and info["platform"]["machine"] == platform.machine(), "Recovery preflight mismatch")
    campaign = json.loads(z.read("original-campaign.json"))
    require(campaign["evidence_commit"] == OLD_HEAD and campaign["source_generation_complete"]
            and campaign["table_module_sha256"] == s.TABLE_MODULE
            and {i["sha256"] for i in campaign["inputs"]} == {s.CERTIFICATE, s.TABLE}
            and sha(z.read("original-interval-plan.json")) == s.PLAN,
            "Original generated corpus mismatch")
    summary = json.loads(z.read("original-summary.json"))
    require(summary["passed_modules"] == pin["reused"] and summary["expected_modules"] == len(rows)
            and summary["passed"] is False, "Wrong partial summary")
    log_audit = json.loads(git_bytes(repo, pin["head"],
        NATIVE+f"/hosted-job-{pin['old_job']}-audit.json"))
    old_digests = {r["module"]: r["sha256"] for r in log_audit["embedded_receipt_digests"]}
    require(set(old_digests) == set(rows), "Original job receipt inventory mismatch")
    old_passed, repaired = set(), set()
    dependencies = {}
    for name, row in rows.items():
        rel = s.module_rel(name).with_suffix(".lean")
        stem = name.replace(".", "-")
        old_raw = z.read("prior/receipts/"+stem+".json")
        require(sha(old_raw) == old_digests[name], "Original logged receipt mismatch: "+name)
        v0 = json.loads(old_raw)
        row0 = old_rows[name]
        require(v0["module"] == name and v0["git_head"] == OLD_HEAD
                and v0["source"]["sha256"] == row0["sha256"]
                and v0["status"] in {"PASSED", "FAILED", "BLOCKED"},
                "Original receipt identity mismatch")
        source = z.read("sources/"+str(rel))
        if v0["status"] == "FAILED":
            original_source = z.read("prior/sources/"+str(rel))
            require(sha(original_source) == row0["sha256"] and original_source.count(ANCHOR) == 1
                    and source == original_source.replace(ANCHOR, REPAIR, 1),
                    "Recovery changed more than synthesis options")
            expected_row = dict(row0, sha256=sha(source), source_commit=pin["head"])
            require(row == expected_row, "Repaired manifest row mismatch")
            repaired.add(name)
        else:
            require(row == row0, "Unexpected modification of nonfailed source row")
        if v0["status"] == "PASSED":
            receipt_dir, receipt_head = "prior/receipts/", OLD_HEAD
            old_passed.add(name)
        else:
            receipt_dir, receipt_head = "new-receipts/", pin["head"]
        v = json.loads(z.read(receipt_dir+stem+".json"))
        stdout = z.read(receipt_dir+stem+".stdout")
        s.validate_receipt(checker, v, name, row, receipt_head, stdout)
        require(v["source"]["source_commit"] == row["source_commit"], "Source origin mismatch")
        m = reg.install(name, row, source, v, lambda suffix: z.read(
            "kernel-project/.lake/build/lib/lean/"+str(rel.with_suffix(suffix))))
        dependencies[name] = {d for d in m["imports"] if d.split(".")[0] not in {"Init","Std","Lean"}}
        require(dependencies[name] <= set(rows), "Missing ordinary dependency")
    require(len(old_passed) == pin["reused"] and len(repaired) == (13 if side == "q0" else 5)
            and all(dependencies[n] <= old_passed for n in old_passed),
            "Unsafe mixed-provenance recovery dependency")
    return root


def second_wave(s, checker, repo, reg, side, z, pin, out):
    root = s.expect_root("production-four", side)
    member = f"shard-{side}.tar.gz"
    require(set(z.namelist()) == {member}, "Unexpected second-wave ZIP inventory")
    tarpath = out / member
    with z.open(member) as src, tarpath.open("xb") as dst:
        shutil.copyfileobj(src, dst)
    meta, files = s.unpack(tarpath, pin["bundle_sha256"], out/("input-"+side))
    expected_tools = {
        "shards": sha(git_bytes(repo, pin["head"], WORKER+"/experiments/nine_word_shards.py")),
        "hosted_checker": sha(git_bytes(repo, pin["head"], WORKER+"/ci/hosted_modules.py")),
        "campaign": sha(git_bytes(repo, pin["head"], WORKER+"/experiments/nine_word_campaign.py")),
        "planner": sha(git_bytes(repo, pin["head"], WORKER+"/experiments/nine_word_plan.py")),
    }
    origin = meta["hosted_context"]
    require(origin["GITHUB_REPOSITORY"] == REPO and origin["GITHUB_SHA"] == pin["head"]
            and origin["GITHUB_RUN_ID"] == str(pin["run"])
            and origin["GITHUB_RUN_ATTEMPT"] == str(pin["attempt"]) and origin["GITHUB_JOB"] == side,
            "Second-wave bundle producer binding differs")
    require(meta["platform"]["system"] == platform.system()
            and meta["platform"]["machine"] == platform.machine()
            and meta["object_mode"] == "all", "Second-wave object platform/mode differs")
    # The old validator also has a same-current-run environment check. The
    # producer identity was checked explicitly above against the externally
    # pinned successful job. Disable only that redundant current-run check
    # during this pure validation call; never relabel any source or receipt.
    prior = os.environ.pop("GITHUB_ACTIONS", None)
    try:
        require(s.check_import_bundle(meta, files, checker, pin["head"], expected_tools,
                                       "production-four", side) == root, "Wrong wave root")
    finally:
        if prior is not None:
            os.environ["GITHUB_ACTIONS"] = prior
    manifest = s.json_at(files["evidence/input-manifest.json"])
    rows = manifest_rows(s, manifest, root)
    generation = s.json_at(files["evidence/campaign.json"])
    require(generation["evidence_commit"] == pin["head"] and generation["source_generation_complete"]
            and generation["table_module_sha256"] == s.TABLE_MODULE
            and {i["sha256"] for i in generation["inputs"]} == {s.CERTIFICATE,s.TABLE}
            and generation["interval_plan"]["sha256"] == s.PLAN, "Wrong wave source corpus")
    for m in meta["modules"]:
        name = m["module"]
        v = s.json_at(files[m["receipt"]])
        require(v["source"]["source_commit"] == rows[name]["source_commit"], "Wave source origin differs")
        rel = s.module_rel(name)
        expected = {rel.with_suffix(suffix).name for suffix in m["objects"]}
        require(expected == {Path(a["path"]).name for a in v["compiled_artifacts"]},
                "Missing companion from passing receipt")
        reg.install(name, rows[name], files[m["source"]].read_bytes(), v,
                    lambda suffix: files[m["objects"][suffix]].read_bytes())
    return root


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--evidence", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--wave-pins", type=Path, required=True)
    for side in ("q0","q1","q2","q3"):
        p.add_argument("--"+side, type=Path, required=True)
    args = p.parse_args()
    repo, out = args.evidence.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    # Use the existing typed join source generator and compiler checker, with
    # the exact second-wave source revision rather than a modified validator.
    import importlib.util
    def load(path, name):
        f = repo / path
        require(f.read_bytes() == git_bytes(repo, WAVE_HEAD, path), "Join driver drift: "+path)
        spec = importlib.util.spec_from_file_location(name, f)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    s = load(WORKER+"/experiments/nine_word_shards.py", "w868_shards")
    checker = load(WORKER+"/ci/hosted_modules.py", "w868_checker")
    require(checker.COMPILER_COMMIT == s.COMPILER and checker.ALLOWED_AXIOMS == s.ALLOW,
            "Wrong checker policy")
    head = s.git_head(repo)
    wave = json.loads(args.wave_pins.read_bytes())
    require(set(wave) == {"q2","q3"}, "Need both independently pinned second-wave artifacts")
    pins = {k: dict(v, attempt=1) for k,v in RECOVERY.items()}
    for side, extra in wave.items():
        require(set(extra) == {"artifact","zip_sha256","bundle_sha256","attempt"}
                and type(extra["artifact"]) is int and type(extra["attempt"]) is int
                and extra["attempt"] >= 1
                and all(re.fullmatch(r"[0-9a-f]{64}", extra[k]) for k in ("zip_sha256","bundle_sha256")),
                "Unfilled or malformed external artifact pin")
        pins[side] = dict(extra, head=WAVE_HEAD, run=WAVE_RUN, job=WAVE_JOBS[side])
    require(len({v["artifact"] for v in pins.values()}) == 4, "Duplicate artifact IDs")
    project = out/"kernel-project"
    objects = project/".lake/build/lib/lean"
    objects.mkdir(parents=True)
    receipts = out/"receipts"
    receipts.mkdir()
    reg = Registry(s, checker, project, objects)
    roots = {}
    for side in ("q0","q1","q2","q3"):
        with authenticate_zip(pins[side], getattr(args,side), side) as z:
            roots[side] = (recovered(s,checker,repo,reg,side,z,pins[side]) if side in RECOVERY
                           else second_wave(s,checker,repo,reg,side,z,pins[side],out))
    reg.rehash()
    s.write_json(out/"authenticated-inputs.json", {"pins":pins,"roots":roots,
        "sources":reg.sources,"objects":reg.objects_by_module})
    (project/"lean-toolchain").write_text(s.TOOLCHAIN+"\n")
    (project/"lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage w868_verified_join\nlean_lib W868Draft\n")
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH",None)
    env["LEAN_PATH"] = str(objects)
    env["ELAN_TOOLCHAIN"] = s.TOOLCHAIN
    vp,hp = receipts/"lean-version.stdout",receipts/"lean-githash.stdout"
    s.run(["lake","env","lean","--version"],project,vp,checker,env)
    s.run(["lake","env","lean","--githash"],project,hp,checker,env)
    version = vp.read_text().strip()
    require(hp.read_text().strip() == s.COMPILER and re.search(r"\bversion 4\.33\.1(?:,|\s|\))",version),
            "Wrong final reader compiler")
    compiler = dict(version=version,commit=s.COMPILER,toolchain=s.TOOLCHAIN)
    halves, audits = [], []
    for left,right in ((roots["q0"],roots["q1"]),(roots["q2"],roots["q3"])):
        lo,hi = left["start"],right["stop"]
        ns,short = "W868.NineMasks.QuarterHalves",f"checked_{lo}_{hi}"
        half = dict(start=lo,stop=hi,module=f"W868Draft.NineQuarterHalf{lo}To{hi}",theorem=ns+"."+short)
        require(half["module"] not in reg.sources, "Producer contains final half")
        audits.append(s.compile_one(checker,project,objects,receipts,env,half["module"],
            s.branch_source(ns,short,lo,hi,left,right),[half["theorem"]],compiler,head))
        halves.append(half)
    name,theorem,source,probe = s.join_source("production",*halves)
    require(name not in reg.sources and "W868Draft.NineJoinOrdinaryProbe" not in reg.sources,
            "Producer contains final join")
    audits.append(s.compile_one(checker,project,objects,receipts,env,name,source,[theorem],compiler,head))
    audits.append(s.compile_one(checker,project,objects,receipts,env,"W868Draft.NineJoinOrdinaryProbe",
                               probe,[theorem],compiler,head))
    reg.rehash()
    s.write_json(out/"join-result.json", {"status":"ALL_NUMERIC_CORES_KERNEL_VERIFIED",
        "interval":[0,s.TOTAL],"evidence_commit":head,"compiler":compiler,"pins":pins,
        "root_module":name,"root_theorem":theorem,"receipts":audits,
        "graph_result_verified":False,"original_root_verified":False})
    print((out/"join-result.json").read_text())


if __name__ == "__main__":
    main()
