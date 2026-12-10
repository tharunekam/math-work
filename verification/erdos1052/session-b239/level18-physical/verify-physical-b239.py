#!/usr/bin/env python3
"""Offline authenticator for the original 53e6 physical level-18 hosted replay.

Usage: python3 verify-physical-b239.py expected.json [artifact.zip] > result.json

Inputs are the frozen expected manifest and the original GitHub artifact bytes.
Manifest keys: evidence, workflow_blob, verifier_blob, sources (repo path to
git_blob and sha256), run, job, artifact. The last three are individual raw
GitHub API objects supplied by the caller. No network requests or Lean runs.
Exit 0 means authenticated, 2 pending, 1 rejected. Never accept missing evidence.
"""
import argparse
from hashlib import sha256
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

REPO = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
RUN, JOB, ATTEMPT = 48455649845, 148842912374, 1
RUN_URL = f"https://github.com/{REPO}/actions/runs/{RUN}"
EVIDENCE = "2416e82f617fae4ae329250be17633e375ca5bbc"
WORKFLOW = "56c344557c5a99ec714e1988408d72c2504152b9"
VERIFIER = "0ee43ca9845534980989decaca530f923b5b40f8"
WORKFLOW_PATH = ".github/workflows/erdos1052-physical-sieve-53e6.yml"
CHECKOUT = "11d5960a326750d5838078e36cf38b85af677262"
MODULE = "OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1"
PINS = {
    "evidence": EVIDENCE,
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "canonical": "d554da95a30acea5ab7c52a4c101982eb0537797",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
VERSION = ("Lean (version 4.33.1, x86_64-unknown-linux-gnu, "
           "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)")
# Frozen in verifier order from the evidence commit's complete Git tree and
# the independently read original UTF-8 bytes of each source blob.
SOURCES = {
    "research/math-fleet/workers/w154/valuation53/Repeated53Levels.lean": (
        "95456554e3cf51df74272fadec2e7688e4425dea",
        "48051836f75e85b0688e983db26d51cee3e24d705ee440a70062e482b93d48b5"),
    "research/math-fleet/workers/w154/valuation53/UnitaryOrdinaryPaths.lean": (
        "855c2f0c7be3cdf31ec796dff1ef3de647ed7880",
        "240e13a05ca3823f1951a4aba758e0fa7d8601b39d53655bc3123c904fb47b30"),
    "lemmas/SeedSuccessorSieveRules53e6.lean": (
        "a0ef5bca4523c31fd9b2c62d61151bf64937f786",
        "acc79ea86d7e156ab01b3ef80281cc53ff779920646a33b97b7c4be18653a789"),
    "lemmas/Level18ProductLaws.lean": (
        "53323258b3f9e530fbe661887efe201c142d5579",
        "df1996e9eed72219e7fba0e6daaa6046087a3631bf645c71269e60716095cbc3"),
    "lemmas/SeedSieveData53e6.lean": (
        "9e2fc8404e265b739e4533e70b62ee66cb10b6ba",
        "4a5ecf8eb85ec5863c2571b7b2764552589b6ae4ede20a308df9d1c927437daa"),
    "lemmas/SeedSieveCert53e6.lean": (
        "e0d70bc95e9454e0af677f35330fc5486e46cedf",
        "cc9d5f0eaa02662bbb80e2bab211b2b030ae1e635bcfe2b0b392481e8d3dae9e"),
    "lemmas/SeedSuccessorSieve53e6.lean": (
        "9119df2568e2113cd34c97429830567007e20fd6",
        "2e31ff3e6d6d0d116aea73d999e596eee4d976391dbfac1ddc19f7e2cd42180b"),
    "verification/erdos1052/level18-seed/stage2/SeedResidues.lean": (
        "949a1d3421037fc81c43fc6d3ce26bd08e892ab1",
        "aca9c302ac6bb4021d697bbcf525be90e570bf3b9a83e9754c37fe10ca1a14ee"),
    "verification/erdos1052/level18-seed/stage2/SeedExponent.lean": (
        "3c5e877e97045eecf7b0439844c523d9776901f0",
        "b43c57a3c091fc5a75c6e2cb7f02fee248c2614cf45992a3e5a71f39455f5144"),
    "verification/erdos1052/level18-seed/stage2/SeedOrder.lean": (
        "6013b900c4966ee89d3f714f8af48daeea0ff74b",
        "91fb9269d5c499a96909d4d4a9608b738ea1fd239e2a741ae9b191439612caac"),
    "verification/erdos1052/level18-seed/stage2/ResidualCofactor.lean": (
        "369852326e0be832bfff09437d1d75847464fdc6",
        "7c1ac31fbc63e0c0587ad65e930b4cd60c63ac6f5009e664c30b95cdebb0ac23"),
    "lemmas/SeedSieveGcd53E6.lean": (
        "c4614c56946b2169e692e0a3d8ec59bc1525d392",
        "39547a9fb68a3bf9301ea01b61ec1cb28c115def8855006aed9f946c029032a7"),
    "lemmas/SeedSieveResidueCover53e6.lean": (
        "23cf7e3b5aff1b8cf4465f82e96277e94dc93082",
        "c7861702ff0c2ce62b70a150ab6995f74fdcc3c4f7e96acda3c14038cfcc9b18"),
    "lemmas/SeedSuccessorSieveRange53e6.lean": (
        "d50afd68fcceb818bb7df97302ed3bc0fee8695b",
        "8d7ec13bb9d40c1f6bbfba309ec0eb2d7e3732b8db0738774bfa53a263c8da99"),
    "lemmas/Level18Physical.lean": (
        "1ce86f1eee037938f935ebfc2acea4037d6c39c1",
        "04d1854e0aa1fe6213575d90aacca3bb5ba7fef0a32b9d4ce50b22cd0d3f565e"),
}
AUDITED = ["Level18Physical." + suffix for suffix in (
    "laws", "seed_residue", "cofactor_passes",
    "pure_cofactor_gt_5000", "triple_cofactor_gt_5000")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STRICT = ["lean", "-j1", "-s", "32768", "-DElab.async=false", "-DwarningAsError=true"]
OBJECTS = "/home/runner/work/math-work/math-work/formal/PhysicalObjects"
ARTIFACT = "level18-cofactor-physical-verdict"
AUDIT_SOURCE = (
    "import Level18Physical\n\n/-! Named axiom checks for the registered physical premises. -/\n\n"
    + "".join(f"#print axioms {name}\n" for name in AUDITED)
).encode()
STEPS = [
    *(["Run actions/checkout@" + CHECKOUT] * 3),
    "Restore the pinned environment",
    "Stage and compile the original registered dependencies",
    "Compile, replay and audit the physical cofactor theorems",
    "Preserve commands, source hashes, compiler and kernel logs",
]


class Pending(Exception):
    """Inputs for a completed verdict are not present yet."""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"duplicate JSON key {key!r}")
            result[key] = value
        return result

    def bad_constant(value):
        raise ValueError(f"nonfinite JSON number {value}")

    value = json.loads(data.decode("utf-8"), object_pairs_hook=unique, parse_constant=bad_constant)
    require(isinstance(value, dict), "JSON object required")
    return value


def check_sources(rows, *, compiled):
    require(isinstance(rows, dict) and set(rows) == set(SOURCES), "wrong 15-source inventory")
    for path, (git_blob, digest) in SOURCES.items():
        row = rows[path]
        require(row["git_blob"] == git_blob and row["sha256"] == digest,
                f"source identity differs for {path}")
        if compiled:
            require(set(row) == {"git_blob", "sha256", "olean_sha256"} and
                    re.fullmatch("[0-9a-f]{64}", row["olean_sha256"]),
                    f"compiled-object report absent or invalid for {path}")


def metadata(expected, archive):
    for key, value in (("evidence", EVIDENCE), ("workflow_blob", WORKFLOW),
                       ("verifier_blob", VERIFIER)):
        require(expected[key] == value, f"wrong {key}")
    check_sources(expected["sources"], compiled=False)
    run, job, art = (expected.get(key) for key in ("run", "job", "artifact"))
    pending = []
    for kind, row, item_id in (("run", run, RUN), ("job", job, JOB)):
        if row is None:
            pending.append(f"missing {kind} metadata")
            continue
        require(row["id"] == item_id and row["run_attempt"] == ATTEMPT and
                row["head_sha"] == EVIDENCE and row["head_branch"] == BRANCH,
                f"wrong {kind} identity")
        if kind == "run":
            require(row["path"] == WORKFLOW_PATH and row["workflow_id"] == 446444337 and
                    row["event"] == "push" and row["repository"]["full_name"] == REPO and
                    row["head_repository"]["full_name"] == REPO and row["html_url"] == RUN_URL,
                    "run does not belong to the original checked workflow/repository")
        else:
            require(row["run_id"] == RUN and row["name"] == "physical" and
                    row["html_url"] == f"{RUN_URL}/job/{JOB}", "wrong physical job")
        if row["status"] != "completed":
            require(row["status"] in {"requested", "queued", "waiting", "pending", "in_progress"}
                    and row["conclusion"] is None, f"invalid {kind} state")
            pending.append(f"{kind} {row['status']}")
            continue
        require(row["conclusion"] == "success", f"{kind} concluded {row['conclusion']}")
        if kind == "job":
            steps = row["steps"]
            require(all(s["status"] == "completed" and s["conclusion"] == "success"
                        for s in steps), "unsuccessful or skipped physical job step")
            require([s["name"] for s in steps if s["name"] in STEPS] == STEPS,
                    "missing, repeated, or reordered checkout, staging, replay or upload step")
    if art is None:
        pending.append("missing artifact metadata")
    else:
        ref = art["workflow_run"]
        require(type(art["id"]) is int and art["id"] > 0 and art["name"] == ARTIFACT and
                ref["id"] == RUN and ref["head_sha"] == EVIDENCE and
                ref["head_branch"] == BRANCH and ref["repository_id"] == 1481102258 and
                ref["head_repository_id"] == 1481102258, "wrong artifact binding")
        require(type(art["size_in_bytes"]) is int and art["size_in_bytes"] > 0 and
                re.fullmatch("sha256:[0-9a-f]{64}", art["digest"]),
                "artifact size/digest absent or invalid")
    if archive is None:
        pending.append("original ZIP not supplied")
    if pending:
        raise Pending(", ".join(pending))
    return art


def commands():
    yield "lean-version", ["lean", "--version"]
    for i, path in enumerate(SOURCES):
        src = PurePosixPath(path)
        opts = ["lean", "-j1"] if i < 2 else STRICT
        yield src.stem, [*opts, "-o", f"{OBJECTS}/{src.stem}.olean", src.name]
    yield "physical-axioms", [*STRICT, "PhysicalAudit.lean"]
    yield "physical-kernel", ["leanchecker", "--fresh", "Level18Physical"]


def archive_members(path, art):
    data = path.read_bytes()
    require(len(data) == art["size_in_bytes"] and
            "sha256:" + sha256(data).hexdigest() == art["digest"],
            "original ZIP differs from the official GitHub artifact digest/size")
    expected = {"receipt.json", "PhysicalAudit.lean"}
    expected.update(name + ext for name, _ in commands() for ext in (".stdout", ".stderr"))
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        infos = z.infolist()
        require(len(infos) == len(expected) == 38 and
                {i.orig_filename for i in infos} == expected, "missing, extra or duplicate ZIP members")
        for i in infos:
            require(i.filename == i.orig_filename and not i.is_dir() and not i.flag_bits & 1
                    and stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG),
                    f"invalid ZIP member {i.filename!r}")
        require(z.testzip() is None, "ZIP CRC mismatch")
        files = {i.filename: z.read(i) for i in infos}
        require(all(len(files[i.filename]) == i.file_size for i in infos), "incomplete ZIP member")
    return files


def read_axioms(raw, names):
    parsed = {}
    for line in raw.decode("utf-8").splitlines():
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(match is not None, f"unrecognized axiom output {line!r}")
        name, values = match.groups()
        axioms = values.split(", ") if values else []
        require(name not in parsed and len(axioms) == len(set(axioms)) and
                set(axioms) <= ALLOWED, f"duplicate or forbidden axiom output for {name}")
        parsed[name] = axioms
    require(list(parsed) == names, "wrong axiom audit names, order or count")
    return parsed


def verify(expected_file, archive):
    manifest_bytes = expected_file.read_bytes()
    expected = parse_json(manifest_bytes)
    art = metadata(expected, archive)
    files = archive_members(archive, art)
    require(files["PhysicalAudit.lean"] == AUDIT_SOURCE, "audit source differs from verifier")
    receipt = parse_json(files["receipt.json"])
    require(receipt["accepted"] is True and receipt["revisions"] == PINS and
            receipt["registered_module"] == MODULE, "nonaccepted receipt or wrong registered pins")
    require(set(receipt) == {"accepted", "revisions", "registered_module",
                             "sources", "commands", "axioms"}, "unexpected receipt schema")
    check_sources(receipt["sources"], compiled=True)
    plan = list(commands())
    rows = receipt["commands"]
    require(isinstance(rows, list) and len(rows) == len(plan) == 18, "wrong command count")
    for (name, argv), row in zip(plan, rows):
        require(set(row) == {"command", "exit", "seconds", "stdout", "stderr"} and
                row["command"] == argv and type(row["exit"]) is int and row["exit"] == 0,
                f"wrong invocation or failed command for {name}")
        elapsed = row["seconds"]
        require(type(elapsed) in (int, float) and math.isfinite(elapsed) and elapsed >= 0,
                f"invalid duration for {name}")
        require(row["stdout"] == name + ".stdout" and row["stderr"] == name + ".stderr",
                f"misbound log for {name}")
        require(files[row["stderr"]] == b"", f"stderr present for {name}")
        # Only the version and the explicit #print commands emit stdout here.
        # The original leanchecker --fresh invocation does not use --verbose.
        if name not in {"lean-version", "SeedSieveGcd53E6", "physical-axioms"}:
            require(files[row["stdout"]] == b"", f"unexpected compiler/kernel output for {name}")
    require(files["lean-version.stdout"] == (VERSION + "\n").encode(), "Lean version mismatch")
    gcd = read_axioms(files["SeedSieveGcd53E6.stdout"],
                      ["SeedSieveGcd53E6.gcd_certificates", "SeedSieveGcd53E6.no_survivor"])
    audits = read_axioms(files["physical-axioms.stdout"], AUDITED)
    require(receipt["axioms"] == audits and list(receipt["axioms"]) == AUDITED,
            "receipt declaration audits differ from actual stdout")
    return {
        "accepted": True,
        "status": "AUTHENTICATED_HOSTED_PHYSICAL_COFACTOR_REPLAY",
        "result_scope": "Level18Physical pure and triple cofactor applications only",
        "evidence": EVIDENCE, "workflow_blob": WORKFLOW, "verifier_blob": VERIFIER,
        "expected_sha256": sha256(manifest_bytes).hexdigest(),
        "run_id": RUN, "job_id": JOB, "run_attempt": ATTEMPT, "job_url": f"{RUN_URL}/job/{JOB}",
        "artifact_id": art["id"], "artifact_bytes": art["size_in_bytes"],
        "artifact_sha256": art["digest"][7:], "zip_members": len(files), "crc_verified": True,
        "member_digests": {name: {"bytes": len(data), "sha256": sha256(data).hexdigest()}
                           for name, data in sorted(files.items())},
        "registered_module": MODULE, "revisions": PINS, "lean": VERSION,
        "source_count": len(SOURCES), "sources": receipt["sources"],
        "compiled_modules": 15, "strict_module_compilations": 13,
        "worker_modules_with_j1_only": [PurePosixPath(p).stem for p in list(SOURCES)[:2]],
        "commands": rows, "zero_exit_commands": len(rows),
        "named_audits": len(audits), "axioms": audits, "dependency_audits": gcd,
        "hosted_fresh_kernel": rows[-1],
        "limitations": [
            "Offline authentication of the original GitHub artifact against supplied official metadata.",
            "The hosted job ran leanchecker --fresh Level18Physical. This reader runs no Lean commands.",
            "The archive reports source and object digests. Source identities match independently frozen "
            "Git blobs and SHA256 values. Object bytes are absent and their hashes are checker reports.",
            "No registered submission, uniform exponent bound, or proof of the full problem is asserted.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expected", type=Path)
    parser.add_argument("archive", type=Path, nargs="?")
    args = parser.parse_args()
    try:
        result = verify(args.expected, args.archive)
        status = 0
    except Pending as exc:
        result = {"accepted": False, "status": "PENDING_HOSTED_RESULT", "reason": str(exc)}
        status = 2
    except Exception as exc:
        result = {"accepted": False, "status": "REJECTED",
                  "reason": f"{type(exc).__name__}: {exc}"}
        status = 1
    print(json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False))
    return status


if __name__ == "__main__":
    sys.exit(main())
