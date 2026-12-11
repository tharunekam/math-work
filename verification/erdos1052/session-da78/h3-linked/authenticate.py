#!/usr/bin/env python3
"""Authenticate the six original H3 linkage artifacts offline. Runs no Lean.

Execute in this directory, or pass its path as the sole argument. The reader
checks original source inputs, all ZIP and native TAR members, all 1,315
command exits, the 657 source/object bindings, and the final named audit.
"""
from pathlib import Path
import hashlib
import io
import json
import math
import re
import sys
import tarfile
import zipfile

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
HEAD = "13a052128f69d8fecda6c6e283afaea8bec66f8a"
RUN, JOB, WORKFLOW = 48462516268, 148866173542, 447850876
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
BOUNDS = [0, 68, 249, 430, 615, 653, 657]
ARTIFACTS = [
    (16362376471, 3715896, "215a71da537a011713f47db6d19fae905c4d64773e5dc65289a37f0c419d0686"),
    (16362391702, 982981, "4041e7d6cf48d8749a230857d6dd73f3545517522818dabe8321e6dad31036ea"),
    (16362556658, 949148, "a6f054f72d0fc50558be2c65924e2af83899809e8f18cd2fa2c9b99e77d9999c"),
    (16361742573, 1022760, "f53da4da56d6ab2d42a1afb5a0009c41fc240c6b196a6b4125fb83481a194b79"),
    (16362537321, 151419, "8bff7fbd501a86a6b63652a7ddd4a97e5f63ab79e734a60e0b6241ef67522701"),
    (16362182730, 30664, "9984a371dc82f3a7b53a274fb66bd8c98e7c91b4a6e2377fb95605c03991cf8e"),
]
NAMES = ["WitegClosedUnion65.ordinary_iff_784", "H3Check11621.accepted",
         "H3Check14449.accepted", "H3AfterTwo.counts", "H3Linked.ordinary",
         "H3Linked.both", "H3Linked.from_855"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = ("Lean (version 4.33.1, x86_64-unknown-linux-gnu, "
           "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)\n")
STRICT = ["lean", "-j1", "-s", "65536", "-DElab.async=false", "-DwarningAsError=true"]


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def loads(raw):
    def unique(pairs):
        d = {}
        for key, value in pairs:
            require(key not in d, "duplicate JSON key: " + key)
            d[key] = value
        return d
    return json.loads(raw, object_pairs_hook=unique)


def native_members(raw):
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        rows = archive.getmembers()
        require(len({r.name for r in rows}) == len(rows), "duplicate TAR member")
        require(all(r.isfile() and not r.name.startswith("/") and ".." not in Path(r.name).parts
                    for r in rows), "unsafe or nonregular TAR member")
        return {r.name: archive.extractfile(r).read() for r in rows}


def report_axioms(stdout):
    result = []
    for match in re.finditer(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", stdout):
        name, _, values = match.groups()
        axioms = [v.strip() for v in values.split(",")] if values else []
        require(len(set(axioms)) == len(axioms) and set(axioms) <= ALLOWED,
                "unexpected axioms: " + name)
        result.append({"name": name, "axioms": axioms})
    return result


def verify():
    run, job, listing = [loads((ROOT / (name + ".json")).read_bytes())
                         for name in ("run", "job", "artifacts")]
    for obj, identity in [(run, RUN), (job, JOB)]:
        require(obj["id"] == identity and obj["run_attempt"] == 1 and
                obj["head_sha"] == HEAD and obj["head_branch"] == BRANCH and
                obj["status"] == "completed" and obj["conclusion"] == "success",
                "run/job identity or result mismatch")
    require(run["workflow_id"] == WORKFLOW and run["event"] == "push" and
            run["path"] == ".github/workflows/erdos1052-h3-e6b4-linked.yml" and
            run["repository"]["full_name"] == "tharunekam/math-work" and
            run["head_repository"]["full_name"] == "tharunekam/math-work", "workflow binding")
    require(job["run_id"] == RUN and job["name"] == "replay", "job binding")
    require(all(s["status"] == "completed" and s["conclusion"] == "success"
                for s in job["steps"]), "failed/skipped job step")
    require(blob((ROOT / "original-workflow.yml").read_bytes()) ==
            "4a751d6fbd32b1d04f0a440249f710be42cb2184", "workflow bytes")
    require(blob((ROOT / "original-driver.py").read_bytes()) ==
            "d8dd23a62faacbcd1f25539315181fba696c5f99", "driver bytes")
    require(blob((ROOT / "H3Linked.lean").read_bytes()) ==
            "4f84e48e0ff6bed8f0cef355c0f168da9645116b", "linked source bytes")

    historical = (ROOT / "inputs/union65-native.tar.gz").read_bytes()
    require(sha(historical) == "694452576f86499b548ce0883c85a5f9ae18b9fcd305d2b405847799c0907ae8",
            "historical source archive")
    old = native_members(historical)
    manifest = old["proof-closure.json"]
    require(sha(manifest) == "7b415a1de3106934468782e944bd0fe3b1f4f5bdd389e896fadd9c1678d4565c" and
            manifest == (ROOT / "inputs/proof-closure.json").read_bytes(), "historical closure")
    rows = loads(manifest)
    require(len(rows) == 653 and rows[-1]["module"] == "StreamClosedUnion65", "historical source count")
    sources = {r["module"]: old["proof-sources/" + r["module"] + ".lean"] for r in rows}
    cell_raw = (ROOT / "inputs/two-cell-receipt.json").read_bytes()
    ext_raw = (ROOT / "inputs/extension-receipt.json").read_bytes()
    require(sha(cell_raw) == "06907d9d0e2bf36b455d92e2fadb71c43a7f9ae94608079e27ac1ffbeb49dc19" and
            sha(ext_raw) == "9788739e6bb16e251bbfc89973a0a209f91bf6d4d42332c311ab3f7e77eecd49",
            "earlier checked input receipts")
    for receipt, names in [(loads(cell_raw), ["Packed11621", "Packed14449"]),
                           (loads(ext_raw), ["H3AfterTwo"])]:
        for name in names:
            sources[name] = (ROOT / "inputs" / (name + ".lean")).read_bytes()
            rows.append({"module": name, "source_sha256": receipt["sources"][name + ".lean"]["sha256"],
                         "object_sha256": receipt["objects"][name + ".olean"]["sha256"],
                         "imports": ["PureNumericDefault"] if name.startswith("Packed") else
                         ["WitegUnion65Bridge324f", "Packed11621", "Packed14449"]})
    sources["H3Linked"] = (ROOT / "H3Linked.lean").read_bytes()
    rows.append({"module": "H3Linked", "imports": ["StreamClosedUnion65", "H3AfterTwo"],
                 "source_sha256": "6842d0d8c467bfbf8bbd21cbfe86d04dcb1a90a15e1a4b855321a31f4f57a2e8",
                 "object_sha256": None})
    seen = set()
    for row in rows:
        name = row["module"]
        require(re.fullmatch(r"[A-Za-z0-9_]+", name) and name not in seen and
                sha(sources[name]) == row["source_sha256"], "source identity " + name)
        imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", sources[name].decode(), re.M)
        require(set(imports) == set(row["imports"]) and
                all(i in seen or i == "Init" or i.startswith("Init.") for i in imports),
                "source dependency graph " + name)
        seen.add(name)
    require(len(seen) == 657, "source uniqueness/count")
    metadata = {a["id"]: a for a in listing["artifacts"]}
    require(len(metadata) == listing["total_count"] == 6 and
            set(metadata) == {a[0] for a in ARTIFACTS}, "artifact inventory")
    all_members, records, phase_summaries, axiom_reports = {}, [], [], []
    final = None
    for phase, (artifact_id, size, digest) in enumerate(ARTIFACTS):
        name = f"h3-linked-{phase}-{RUN}-1"
        meta = metadata[artifact_id]
        binding = meta["workflow_run"]
        require(meta["name"] == name and meta["size_in_bytes"] == size and
                meta["digest"] == "sha256:" + digest and binding["id"] == RUN and
                binding["head_sha"] == HEAD and binding["head_branch"] == BRANCH and
                binding["repository_id"] == binding["head_repository_id"] == 1481102258,
                "artifact provenance " + name)
        raw = (ROOT / (name + ".zip")).read_bytes()
        require(len(raw) == size and sha(raw) == digest, "original artifact bytes " + name)
        plan = rows[BOUNDS[phase]:BOUNDS[phase + 1]]
        expected = {r["module"] + ".json" for r in plan} | {"native.tar.gz", "lean-version.txt"}
        if phase == 5:
            expected |= {"Audit.lean", "audit.json", "linked.json"}
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            info = z.infolist()
            require(len(info) == len(expected) and {i.orig_filename for i in info} == expected and
                    all(not i.is_dir() and i.filename == i.orig_filename and not i.flag_bits & 1 for i in info),
                    "ZIP member inventory " + name)
            require(z.testzip() is None, "ZIP CRC " + name)
            members = {i.filename: z.read(i) for i in info}
        require(members["lean-version.txt"].decode() == VERSION, "compiler version " + name)
        native = native_members(members["native.tar.gz"])
        require(set(native) == {r["module"] + ext for r in plan for ext in [".lean", ".olean"]},
                "native source/object inventory " + name)
        for member, data in members.items():
            all_members[name + "/" + member] = {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}
        for member, data in native.items():
            all_members[name + "/native/" + member] = {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}
        for row in plan:
            module = row["module"]
            receipt = loads(members[module + ".json"])
            require(receipt["input"] == row and receipt["verified"] is True, "receipt input " + module)
            require(native[module + ".lean"] == sources[module], "actual source bytes " + module)
            actual_object = sha(native[module + ".olean"])
            require(actual_object == receipt["object"], "actual object bytes " + module)
            if row["object_sha256"] is not None:
                require(actual_object == row["object_sha256"] and receipt["historical_match"] is True,
                        "historical object mismatch " + module)
            else:
                require(module == "H3Linked" and receipt["historical_match"] is None, "new object marker")
            commands = receipt["commands"]
            require(len(commands) == 2 and commands[0]["argv"] ==
                    STRICT + ["-o", module + ".olean", module + ".lean"] and
                    commands[1]["argv"] == ["leanchecker", "-v", module], "exact commands " + module)
            for command in commands:
                require(type(command["exit"]) is int and command["exit"] == 0 and
                        isinstance(command["seconds"], (int, float)) and math.isfinite(command["seconds"]) and
                        command["seconds"] >= 0 and command["stderr"] == "" and
                        "sorryAx" not in command["stdout"] and
                        not re.search(r"\b(?:error|warning):", command["stdout"], re.I), "command result " + module)
                axiom_reports.extend(report_axioms(command["stdout"]))
            require("replaying " + module in commands[1]["stdout"].splitlines(), "kernel replay marker " + module)
            records.append({"module": module, "phase": phase, "source_sha256": sha(sources[module]),
                            "source_git_blob": blob(sources[module]), "object_sha256": actual_object,
                            "historical_object_match": receipt["historical_match"],
                            "compile_exit": commands[0]["exit"], "kernel_exit": commands[1]["exit"]})
        phase_summaries.append({"phase": phase, "artifact_id": artifact_id, "bytes": size, "sha256": digest,
                                "modules": len(plan), "zip_members": len(members), "native_members": len(native)})
        if phase == 5:
            final = members
    expected_audit = ("import H3Linked\n\n" + "".join("#print axioms " + n + "\n" for n in NAMES)).encode()
    require(final["Audit.lean"] == expected_audit, "final audit source")
    audit = loads(final["audit.json"])
    require(audit["argv"] == ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "Audit.lean"] and
            audit["exit"] == 0 and audit["stderr"] == "", "final audit invocation/exit")
    parsed = report_axioms(audit["stdout"])
    require([r["name"] for r in parsed] == NAMES and len(audit["stdout"].splitlines()) == 7,
            "final audit names/count")
    require(parsed[3]["axioms"] == [] and all(set(r["axioms"]) == ALLOWED for i, r in enumerate(parsed) if i != 3),
            "final named axiom sets")
    summary = loads(final["linked.json"])
    require(summary == {"session": "sess-20261209-2323-e6b4", "modules": 657, "commands": 1314,
                        "mismatched_objects": [], "axioms": audit["stdout"].splitlines(),
                        "remaining": [783, 72], "stock_verdict": None}, "linked summary mismatch")
    require(len(records) == 657, "complete receipt coverage")
    result = {"accepted": True, "status": "AUTHENTICATED_HOSTED_H3_LINKED_REPLAY", "run_id": RUN,
              "job_id": JOB, "head": HEAD, "phases": phase_summaries, "modules": 657,
              "strict_compiles": 657, "separate_native_kernel_replays": 657,
              "zero_exit_commands_including_final_audit": 1315, "historical_objects_rehashed_and_matched": 656,
              "source_bytes_independently_bound": 657, "all_zip_members": sum(p["zip_members"] for p in phase_summaries),
              "all_native_members": 1314, "all_printed_axiom_reports": len(axiom_reports),
              "named_final_axioms": parsed, "remaining_tests": {"ordinary": 783, "six_holes": 72},
              "stock_verdict": None, "final_source_sha256": records[-1]["source_sha256"],
              "final_object_sha256": records[-1]["object_sha256"],
              "scope": "Boolean reduction and conditional RowsClosed linkage only; no proof of the remaining tests or registered H3.",
              "limitations": ["This is an offline authentication of the original hosted kernel receipts; no new Lean run was performed.",
                              "The source is the pure numerical interface; this receipt does not certify the separate Mathlib prefix or a full stock submission."]}
    for name, value in [("all-member-hashes.json", all_members), ("module-authentication.json", records),
                        ("authentication.json", result)]:
        (ROOT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    final_dir = ROOT / "raw-final"
    final_dir.mkdir(exist_ok=True)
    for name, raw in final.items():
        if name != "native.tar.gz":
            (final_dir / name).write_bytes(raw)
    return result


if __name__ == "__main__":
    result = verify()
    print(json.dumps(result, indent=2))
