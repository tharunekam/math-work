#!/usr/bin/env python3
"""Static admission review only. This script neither runs Lean nor proves row726."""
from __future__ import annotations

import ast
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path

BUILD = Path(__file__).resolve().parents[6]
PACKET = BUILD / "packet"
VERIFY = PACKET / "verification/erdos1052/session-9a73/row726"
ROW = PACKET / "lemmas/E1052Session9a73/Row726"
NAMESPACE = "E1052Session9a73.Row726"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def binding(path: Path) -> dict:
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def readj(path: Path):
    return json.loads(path.read_text())


def require(value: bool, label: str):
    if not value:
        raise AssertionError(label)
    checks.append(label)


def uncomment(text: str) -> str:
    # Lean block comments may nest. Keep all non-comment text, including strings.
    result = []
    depth = 0
    i = 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            newline = text.find("\n", i)
            i = len(text) if newline == -1 else newline
        else:
            result.append(text[i])
            i += 1
    require(depth == 0, "all reviewed Lean block comments close")
    return "".join(result)


def contract(text: str, name: str) -> str:
    match = re.search(r"theorem " + re.escape(name) + r"\s*:\s*(.*?)\s*:=", text, re.S)
    require(match is not None, "contract exists: " + name)
    return match.group(1)


checks = []
manifest = readj(VERIFY / "source-packet.json")
identity = readj(VERIFY / "inputs/identity.json")
require(BUILD.name == "row726-9a73-build", "owned build root")
require((BUILD / "source-packet.json").read_bytes() == (VERIFY / "source-packet.json").read_bytes(),
        "build and packet manifests match byte for byte")
require(manifest["status"] == "UNCOMPILED_PROOF_CANDIDATE_DIAGNOSTIC_ONLY", "candidate status is unproved")
require(manifest["original_row_726_proved"] is False and manifest["whole_H3_proved"] is False,
        "row and whole-H3 proof claims remain false")
require(identity["claim_commit"] == manifest["claim_commit"] == "1c7d5320e58b28e03e4db80deb68a2ffb5b50080",
        "atomic claim commit preserved")
require(identity["scope"] == identity["claim_scope"] == manifest["scope"] == "h3_row726_ordinary16693_compact_9a73",
        "owned exact row scope preserved")
target = manifest["target"]
require(tuple(target[k] for k in ["packet_index", "mode", "base", "original_index", "exponent", "cut_exponent"])
        == (726, "ordinary", 16693, 518, 53, 45), "original row identity and separate search/cutoff exponents")
header_path = VERIFY / "inputs/CellOrdinary16693.lean"
header = header_path.read_text()
require(binding(header_path) == {"bytes": 1210,
        "sha256": "39caeea7050c2fb055eb770e6212bd61e5efa285929410ddf04915c4085c1056",
        "git_blob": "a3ef281d1ea60792df907bd80e79fbf09f0dfc25"}, "exact immutable original header bytes")
original_manifest = VERIFY / "inputs/manifest.json"
require(binding(original_manifest)["sha256"] == "bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04",
        "exact immutable original manifest")
cert = target["certificate"]
require(cert == identity["certificate"] and header.count(cert) == 2,
        "certificate literal exactly retained in both original contracts")
require(sha(cert.encode()) == "6161f70f77ee3f481d80ec0969a431941c07f79552ebf9ab06118993d9691520"
        and len(cert) == 312 and int(cert, 16) % 128 == 45, "certificate encoding hash length and cutoff")
word = int(cert, 16) >> 7
digits = []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
initial_code = sum(d * 9**i for i, d in enumerate(digits))
require(len(digits) == 858 and initial_code // 9**857 > 0 and initial_code // 9**858 == 0,
        "independent Python transcription of pinned expand has exactly 858 encoded actions")

trace_path = VERIFY / "diagnostics/trace-00000.stdout.jsonl"
trace = [json.loads(line) for line in trace_path.read_text().splitlines()]
require(sha(trace_path.read_bytes()) == "aa8849d636a42a3a14ae1e5a6bd041aebbcb8ff4152c66fa42338009ed7c932f",
        "raw trace bytes match measured diagnostic receipt")
require(trace[0]["untrusted_diagnostic"] is True and trace[0]["packet_index"] == 726,
        "trace explicitly labels untrusted diagnostic and exact row")
raw_points = [x for x in trace if x.get("kind") == "checkpoint"]
points = readj(VERIFY / "diagnostics/compact-paths.json")["checkpoints"]
offsets = list(range(0, 861, 32)) + [861]
require(len(raw_points) == len(points) == 28 and target["checkpoint_offsets"] == offsets,
        "28 checkpoints cover exact offsets including terminal 861")
cp_text = (ROW / "Checkpoints.lean").read_text()
for i, (raw, point, offset) in enumerate(zip(raw_points, points, offsets)):
    require(raw["consumed_actions"] == point["actions"] == offset and raw["segment"] == i,
            f"checkpoint {i:03d} exact action offset")
    require(raw["frontier_path"] == point["path"] and raw["pending_count"] == point["pending_count"],
            f"checkpoint {i:03d} compact path and full-frontier count match raw trace")
    require(int(raw["code_decimal"]) == initial_code // 9**offset,
            f"checkpoint {i:03d} complete remaining code quotient")
    require(raw["diagnostic_rebuild_equal"] is True and raw["diagnostic_code_quotient_equal"] is True,
            f"checkpoint {i:03d} diagnostic self-check flags")
    literal = "none" if point["path"] is None else "some [" + ",".join(f"({a},{b})" for a,b in point["path"]) + "]"
    require(f"def path{i:03d} : Option E1052Session9a73.Path := {literal}\n" in cp_text,
            f"checkpoint {i:03d} Lean path literal matches raw trace")
require(points[0]["path"] == [] and points[0]["pending_count"] == 1 and points[-1]["path"] is None
        and points[-1]["pending_count"] == 0 and raw_points[-1]["complete"] is True,
        "some-empty root distinguished from none empty terminal")
require(trace[-1] == {"kind": "terminal", "consumed_actions": 861, "remaining_code": 0, "proof_status": "untrusted"},
        "trace did not stop at code zero; three implicit actions complete frontier")
require(target["terminal_actions"] == 861 and target["trailing_zero_actions"] == 3 and target["segment_count"] == 27,
        "exact terminal and segment metadata")
require(f"def cell : Nat := {cert}\n" in cp_text and
        "(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)" in cp_text and
        "def codeAt (n : Nat) : Nat := initialCode / 9 ^ n" in cp_text and
        cp_text.count("WitegForest.makeConfig 16693 53 .ordinary") == 2,
        "original root filter config and full-code aliases retained")

prefix = f"import lemmas.E1052Session9a73.Row726.Checkpoints\n\nnamespace {NAMESPACE}\n\n"
suffix = f"\nend {NAMESPACE}\n"
bodies = {}
for i, entry in enumerate(manifest["original_segments"]):
    path = Path(entry["local_path"])
    text = path.read_text()
    require(entry["index"] == i and entry["segments"] == [i], f"segment {i:03d} index identity")
    require(text.startswith(prefix) and text.endswith(suffix), f"segment {i:03d} exact framing")
    bodies[i] = text[len(prefix):-len(suffix)]
    require(sha(bodies[i].encode()) == entry["body_sha256"], f"segment {i:03d} body hash")
    fuel = offsets[i+1] - offsets[i]
    expected = (f"checkCachedFrontierSegment WitegSingleExceptions.filter 16693 53 .ordinary cut {fuel} root\n"
                f"    path{i:03d} (codeAt {offsets[i]}) path{i+1:03d} (codeAt {offsets[i+1]}) = true := by decide +kernel")
    require(expected in bodies[i] and (entry["start_action"], entry["end_action"], entry["fuel"])
            == (offsets[i], offsets[i+1], fuel), f"segment {i:03d} exact checked contract and bounded fuel")
    require(f"R path{i:03d} (codeAt {offsets[i]}) = R path{i+1:03d} (codeAt {offsets[i+1]}) :=" in bodies[i]
            and f"path{i:03d} (codeAt {offsets[i]}) path{i+1:03d} (codeAt {offsets[i+1]}) checked{i:03d}" in bodies[i],
            f"segment {i:03d} exact transition contract and checked theorem used")
    require(re.findall(r"^theorem (\w+)", text, re.M) == [f"checked{i:03d}", f"transition{i:03d}"],
            f"segment {i:03d} exact declarations without additional hypotheses")
coverage = []
for entry in manifest["selected_batches"]:
    text = Path(entry["local_path"]).read_text()
    require(text == prefix + "\n".join(bodies[i] for i in entry["segments"]) + suffix,
            "batch byte-identical body concatenation: " + entry["module"])
    coverage.extend(entry["segments"])
require(len(coverage) == 27 and sorted(coverage) == list(range(27)), "batch coverage exact disjoint union including multiplicity")
require([x["segments"] for x in manifest["selected_batches"]] == [list(range(0,8)),list(range(8,16)),list(range(16,24)),[24,25,26]],
        "eight-pair batch layout with final three pairs")
final_text = (ROW / "Final.lean").read_text()
require(re.findall(r":= transition(\d{3})", final_text) == [f"{i:03d}" for i in range(27)],
        "Final chain uses all 27 transitions in order")
require("R path000 (codeAt 0) = R path027 (codeAt 861)" in final_text and
        "(codeAt 0) (codeAt 861) rfl rfl initial_code terminal_code complete_frontier" in final_text,
        "Final connects actual root and terminal with exact complete codes")
require("exact test_of_residual .ordinary 16693 cell configuration_valid base_positive\n    cutoff_gt_four denominator_positive result" in final_text,
        "all four original test guards retained")
require("unfold cut root initialCode at result" in final_text and "simpa [R" not in final_text,
        "symbolic endpoint transport only unfolds scalar aliases")
template = (BUILD.parent / "math-work/lemmas/E1052Session9a73/Row841/Final.lean").read_text()
def helper(text):
    return text[text.index("private theorem finish_frontier"):text.index("set_option maxRecDepth",text.index("private theorem finish_frontier"))]
require(helper(final_text) == helper(template), "verified symbolic helper preserved byte for byte")
audit_text = (VERIFY / "FinalAudit7269a73.lean").read_text()
for old, new in [("position","exact_original_position"),("accepted","exact_original_test"),("closed","exact_original_closure")]:
    require(contract(header, old) == contract(audit_text, new), "literal original contract copied byte for byte: " + old)
names = re.findall(r"^#print axioms (\S+)$", (VERIFY / "FullNamedAudit7269a73.lean").read_text(), re.M)
require(len(names) == len(set(names)) == 68 and names == manifest["named_audit"]["axiom_targets"],
        "all 68 exact named axiom report targets present uniquely")
require(names[:54] == [f"{NAMESPACE}.{p}{i:03d}" for i in range(27) for p in ("checked","transition")],
        "every selected checked and transition theorem included in audit")
require(names[54:] == manifest["literal_audit"]["axiom_targets"] and len(names[54:]) == 14,
        "eleven final and three literal contracts included in audit")

selected = [*manifest["foundation"], manifest["checkpoints"], *manifest["selected_batches"],
            manifest["final"], manifest["literal_audit"], manifest["named_audit"]]
require(len(selected) == 12 and manifest["selected_module_order"] == [x["module"] for x in selected],
        "twelve selected modules with exact order")
seen = set()
for entry in selected + manifest["original_segments"]:
    path = Path(entry["local_path"])
    require(binding(path) == {k:entry[k] for k in ("bytes","sha256","git_blob")}, "source binding: " + entry["module"])
    text = path.read_text()
    imports = re.findall(r"^import (.+)$", text, re.M)
    require(imports == entry["imports"], "exact imports: " + entry["module"])
    stripped = uncomment(text)
    require(re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", stripped) is None,
            "no forbidden proof shortcuts: " + entry["module"])
    if entry in selected:
        require(entry["module"] not in seen and all(x == "Init" or x.startswith("Init.") or x in seen for x in imports),
                "topological source-only closure: " + entry["module"])
        seen.add(entry["module"])
require(sum(x["bytes"] for x in selected) == manifest["selected_source_bytes"] == 404535 < 512*1024,
        "complete selected import closure under 512KiB source cap")
require(all(".Segment" not in x for x in manifest["final"]["imports"]),
        "Final imports batches only; no duplicate individual declarations")
before = readj(VERIFY / "inputs/dependency-bindings-before.json")
after = readj(VERIFY / "inputs/dependency-bindings-after.json")
for left, right, entry in zip(before, after, manifest["foundation"]):
    require(left["path"] == right["path"] == entry["local_path"] and
            left["source_sha256"] == right["source_sha256"] == entry["sha256"] and
            left["object_sha256_before_trace"] == right["object_sha256_after_trace"] ==
            sha(Path(right["object_path"]).read_bytes()) == entry["local_olean_sha256_after_trace"],
            "generic source/object unchanged by diagnostic: " + entry["module"])
receipts = []
for stem in ("compile-generator", "trace-00000"):
    receipt = readj(VERIFY / "diagnostics" / (stem + ".receipt.json"))
    require(receipt["exit_code"] == 0 and receipt["stop_reason"] is None and receipt["resource_gate_passed"] is True,
            "diagnostic command succeeded: " + stem)
    require(receipt["proof_status"] == "untrusted_diagnostic_only" and
            receipt["elapsed_seconds"] < 300 and receipt["peak_rss_kib"] <= 2200*1024 and
            "-j1" in receipt["command"] and "-M2200" in receipt["command"],
            "diagnostic respects 1-thread/300s/2200MiB post-run acceptance: " + stem)
    for stream in ("stdout","stderr"):
        owned = VERIFY / "diagnostics" / Path(receipt[stream]["path"]).name
        require(sha(owned.read_bytes()) == receipt[stream]["sha256"] and owned.stat().st_size == receipt[stream]["bytes"],
                "raw diagnostic stream preserved: " + stem + "/" + stream)
    receipts.append({"name":stem,"receipt":binding(VERIFY / "diagnostics" / (stem+".receipt.json")),
                     "elapsed_seconds":receipt["elapsed_seconds"],"peak_rss_kib":receipt["peak_rss_kib"],
                     "exit_code":0,"memory_measurement":receipt["peak_rss_measurement"]})
for path in (VERIFY / "generator").glob("*.py"):
    ast.parse(path.read_text(), filename=str(path))
require(True, "owned Python source parses; no Lean proof or native replay performed")
review = {"schema_version":"e1052.row726.candidate-static-review.v1",
          "session_id":"sess-20261214-0600-9a73","reviewer_agent":"/root/audit_prs",
          "reviewed_utc":datetime.now(timezone.utc).isoformat(),
          "decision":"PASS_STATIC_ADMISSION_PENDING_HOSTED_PROOF_GATE",
          "claim_commit":manifest["claim_commit"],"scope":manifest["scope"],
          "proof_status":"UNCOMPILED_PROOF_CANDIDATE_PENDING_HOSTED_GATE",
          "original_row_726_proved":False,"whole_H3_proved":False,
          "source_packet":binding(VERIFY / "source-packet.json"),"target":target,
          "selected_source_bytes":404535,"selected_modules":12,"axiom_targets":68,
          "symbolic_helper_sha256":sha(helper(final_text).encode()),"diagnostic_receipts":receipts,
          "checks":checks,"check_count":len(checks),
          "pending":["Fresh strict Lean4.33.1 source compile for all twelve selected modules",
                     "Independent native kernel replay for each selected module and exact import closure",
                     "Actual literal type acceptance and all68 allowed-axiom reports",
                     "Hosted exact-source/resource/provenance receipt authentication"],
          "resource_limit_interpretation":"Local diagnostic receipts use wait4 peak RSS after exit, not sampled simultaneous process-group enforcement. They are untrusted data generation only.",
          "numeric_source_dependency":manifest["foundation"][0]["repo_path"]}
(VERIFY / "candidate-review.json").write_text(json.dumps(review,indent=2,sort_keys=True)+"\n")
print(json.dumps({"decision":review["decision"],"check_count":len(checks),
                  "review":binding(VERIFY / "candidate-review.json"),
                  "manifest":review["source_packet"],"source_bytes":404535},sort_keys=True))
