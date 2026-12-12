"""Independent static contract review; never executes the gate main or Lean."""

import ast
import copy
import difflib
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path


REPO = Path(__file__).resolve().parents[6]
BASE = REPO / "verification/e107-reduced-9538/session-82f0/canonical-packet"
GATE = BASE / "group163/gate"
PINS = {
    "check.py": "157ca1b9adf40c9e521dc8e79458238f93994c868a60a6f09da7448fd2e09129",
    "request.json": "efd74bbcce5ec903ccc6ec26ede0093bbf5bf378c4be74c57eb912a2c8b0a1ff",
    "e107-packet-group163-82f0.yml": "cbccc8478a51a833fa8c829fb4f1d95b3972fc6a02a38bd0ae0c12165eb51401",
    "staging-manifest.json": "e33c0d828eb0be5caea9d8af3d014df8fb4792006300a8e592615eeeb50937c5",
}
CHECKS = []


def need(ok, label):
    if not ok:
        raise AssertionError(label)
    CHECKS.append(label)


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def helpers(source):
    nodes = [n for n in ast.walk(ast.parse(source)) if isinstance(n, ast.FunctionDef) and n.name != "main"]
    need(len(nodes) == len({n.name for n in nodes}) == 17, "Seventeen uniquely named inherited helpers")
    return {n.name: ast.get_source_segment(source, n) for n in nodes}


def main():
    for path, sha in PINS.items():
        need(hashlib.sha256((GATE / path).read_bytes()).hexdigest() == sha, "Frozen " + path)
    manifest = json.loads((GATE / "staging-manifest.json").read_bytes())
    need(len(manifest["files"]) == 16, "Exactly sixteen manifest members")
    for row in manifest["files"]:
        need(identity((REPO / row["path"]).read_bytes()) == pin(row), "Manifest " + row["path"].split("/gate/")[-1])
    review = json.loads((GATE / "adaptation-review.json").read_bytes())
    request = json.loads((GATE / "request.json").read_bytes())
    baseline = json.loads((GATE / "baseline/request.json").read_bytes())
    case255 = json.loads((GATE / "baseline/case255.request.json").read_bytes())
    repair = json.loads((BASE / "group163/source-repair/repair.json").read_bytes())
    need(review["reviewed_source_checkpoint"] == manifest["reviewed_source_checkpoint"] ==
         "212fd980a315c002ce69ff68e41ce13b5e395b74", "Native-readback source checkpoint")
    need(request["claim_commit"] == "5fb47eb2eca1a9b7b8233eb8102524291afe6e02", "Exact narrow ownership claim")
    for key in ("enabled", "session", "upstream", "runtime", "canonical", "execution", "proof_source_cap_bytes"):
        need(request[key] == baseline[key], "Unchanged control block " + key)
    need(len(request["canonical"]) == 6 and len(request["upstream"]["trusted_files"]) == 98,
         "All104 trusted inputs retained")
    need(set(k for k in request if request[k] != baseline[k]) ==
         {"schema", "claim_commit", "scope", "stages", "workflow_path", "provenance", "validation_sources", "audits", "native_seed_stock_stage"},
         "Only the nine expected top-level request fields differ")

    for name, filename, oldname in (
        ("driver", "check.py", "check.py"),
        ("workflow", "e107-packet-group163-82f0.yml", "e107-packet-group366-82f0.yml"),
    ):
        changed = (GATE / filename).read_text()
        for delta in reversed(review[name]["exact_changes"]):
            need(changed.count(delta["new"]) == delta["occurrences"], name + " inverse " + delta["label"])
            changed = changed.replace(delta["new"], delta["old"])
        need(changed.encode() == (GATE / "baseline" / oldname).read_bytes(), name + " complete byte-exact inverse")
    need(helpers((GATE / "check.py").read_text()) == helpers((GATE / "baseline/check.py").read_text()),
         "All17 helper bodies are byte-identical")
    inverse = copy.deepcopy(request)
    for delta in reversed(review["request"]["json_diff"]):
        parts = delta["path"].lstrip("/").split("/")
        parent = inverse
        for key in parts[:-1]:
            parent = parent[int(key)] if isinstance(parent, list) else parent[key]
        key = int(parts[-1]) if isinstance(parent, list) else parts[-1]
        if "added" in delta:
            assert parent[key] == delta["added"]
            del parent[key]
        else:
            assert parent[key] == delta["new"]
            parent[key] = delta["old"]
    need((json.dumps(inverse, indent=2, ensure_ascii=False) + "\n").encode() == (GATE / "baseline/request.json").read_bytes(),
         "All147 request deltas invert to the exact baseline bytes")
    pairs = [("baseline/check.py", "check.py"), ("baseline/request.json", "request.json"),
             ("baseline/e107-packet-group366-82f0.yml", "e107-packet-group163-82f0.yml")]
    actual_patch = "".join("".join(difflib.unified_diff((GATE / a).read_text().splitlines(True),
                         (GATE / b).read_text().splitlines(True), fromfile=a, tofile=b)) for a, b in pairs)
    need(actual_patch.encode() == (GATE / "adaptation.patch").read_bytes(), "Complete actual three-file patch reproduced")

    source_manifest = BASE / "case373/gate/baseline/source-manifest.reference.json"
    need(hashlib.sha256(source_manifest.read_bytes()).hexdigest() ==
         "d7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6", "Frozen full original source manifest")
    originals = {row["id"]: row for row in json.loads(source_manifest.read_bytes())["files"]}
    stages = request["stages"]
    validation = request["validation_sources"]
    need([r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf03", "leaf04", "leaf05"],
         "Six exact original stock stages")
    need([r["hypothesis_count"] for r in stages] == [4, 2, 3, 0, 0, 0], "Exact original premise inventory4/2/3/0/0/0")
    need(stages[:3] == case255["stages"][:3], "Three common accepted Case255 stages exact")
    last = copy.deepcopy(stages[5]); last["id"] = "leaf"
    need(last == case255["stages"][3], "Accepted singleton leaf05 exact except stage-id routing")
    need(request["native_seed_stock_stage"] == "leaf05", "Explicit leaf05 canonical seed")
    for stage, key in zip(stages, ("root", "reduction00", "reduction02", "leaf03", "leaf04", "leaf05")):
        original = originals[key]
        need(stage["path"] == original["path"] and stage["imports"] == original["imports"] and
             stage["hypothesis_count"] == original["hypothesis_count"] and
             stage["expected"]["target"] == original["target"] and
             stage["expected"]["theorem"] == original["theorem"], "Original public contract " + stage["id"])
        need(stage["expected"]["problem"] == original["path"].split("/", 1)[1].removesuffix(".lean"),
             "Exact official problem identifier " + stage["id"])
    for row in stages + validation:
        raw = (REPO / row["source_path"]).read_bytes()
        need(identity(raw) == pin(row), "Actual source identity " + row["id"])
        need(re.findall(r"^import (.+)$", raw.decode(), re.M) == row["imports"] and len(raw) <= 524288,
             "Actual imports and official source cap " + row["id"])
    for row, expected in zip(validation, repair["wrappers"] + [repair["closure"]]):
        need("path" not in row and row["source_path"] == expected["path"] and
             all(row[k] == expected[k] for k in ("module", "imports", "theorem", "target")),
             "Validation-only exact reviewed source contract " + row["id"])
    need(validation[-1]["hypothesis_count"] == 0 and validation[-1]["target"] == originals["reduction02"]["target"],
         "Unconditional original [163,256) group target")

    literal_types = []
    for stage in stages[:3]:
        source = (REPO / stage["source_path"]).read_text()
        match = re.findall(r"^theorem main\s*:\s*(.*?)\s*:= by", source, re.M | re.S)
        need(len(match) == 1, "Single actual reduction main declaration " + stage["id"])
        namespace = stage["expected"]["theorem"].removesuffix(".main")
        literal = re.sub(r"(?<![A-Za-z0-9_.])H([1-4])\b", lambda m: namespace + ".H" + m[1], " ".join(match[0].split()))
        literal_types.append({"type": literal, "term": namespace + ".main"})
    root_namespace = originals["root"]["theorem"].removesuffix(".main")
    original_names = [root_namespace + "." + s for s in ("main", "refuted_iff_raw", "trace_start", "trace_extend", "trace_finalize")]
    original_names += [originals["reduction00"]["theorem"], originals["reduction02"]["theorem"], "OMA.solution"]
    audits = request["audits"]
    need([a["id"] for a in audits] == ["leaf03", "leaf04", "leaf05", "combined"], "Four isolated audit environments")
    for audit, stage in zip(audits[:3], stages[3:]):
        need(audit["imports"] == [stage["module"]], "Isolated original audit import " + audit["id"])
        need(audit["examples"] == literal_types + [{"type": originals[stage["id"]]["target"], "term": "OMA.solution"}],
             "Four independently reconstructed literal type contracts " + audit["id"])
        need(audit["axiom_names"] == original_names, "Eight exact ordered original reports " + audit["id"])
    need(audits[-1]["imports"] == [repair["closure"]["module"]], "Combined audit imports only CloseGroup")
    need(audits[-1]["examples"] == [{"type": w["target"], "term": w["theorem"]} for w in repair["wrappers"] + [repair["closure"]]],
         "Exact three wrapper types plus unconditional group type")
    need(audits[-1]["axiom_names"] == [w["theorem"] for w in repair["wrappers"] + [repair["closure"]]],
         "Four ordered combined reports")
    modules = [row["module"] for row in stages + validation + audits]
    need(len(modules) == len(set(modules)) == 14, "Fourteen distinct compiler/kernel source modules")
    need(sum(len(a["examples"]) for a in audits) == 16 and sum(len(a["axiom_names"]) for a in audits) == 28,
         "Sixteen type contracts and28 ordered report names")

    tree = ast.parse((GATE / "check.py").read_text())
    pure = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in ("need", "candidate_ancestors")]
    env = {}
    exec(compile(ast.Module(body=pure, type_ignores=[]), "<bounded-ancestor-only>", "exec"), env)
    canonical = {r["module"] for r in request["canonical"]}
    ancestors = []
    for i, stage in enumerate(stages):
        got = [r["id"] for r in env["candidate_ancestors"](stage, stages[:i + 1], canonical)]
        expected = [r["id"] for r in stages[:min(i, 3)]]
        need(got == expected, "Independent actual ancestor set " + stage["id"])
        ancestors.append({"id": stage["id"], "candidate_ancestors": got})
    for key, value in baseline["provenance"].items():
        need(request["provenance"][key] == value, "Historical provenance retained " + key)
    provenance = request["provenance"]["group163"]
    need(provenance["group366_gates_must_be_authenticated_before_activation"] is True and
         provenance["group366_acceptance_claimed_by_this_request"] is False,
         "Prior Group366 acceptance remains a separate activation prerequisite")
    need(provenance["case255_acceptance"]["audit_sha256"] ==
         "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a", "Authenticated Case255 prerequisite audit")
    need(not any(provenance[k] for k in ("complete_990_scope_claimed", "registered_H2_proved", "publication_scope_claimed")),
         "Full990 and publication scope remain unclaimed")
    need(not (REPO / request["workflow_path"]).exists(), "No active Group163 workflow yet")

    result = {
        "session_id": "sess-20261211-2255-82f0", "reviewer": "root",
        "observed_utc": datetime.now(timezone.utc).isoformat(),
        "status": "PASS_STATIC_INACTIVE_GROUP163_GATE_REVIEW", "frozen_sha256": PINS,
        "source_checkpoint": "212fd980a315c002ce69ff68e41ce13b5e395b74",
        "check_count": len(CHECKS), "checks": CHECKS, "actual_candidate_ancestors": ancestors,
        "full_actual_driver_and_workflow_diff_reviewed": True,
        "complete_request_difference_reconstructed_and_contracts_checked": True,
        "inventory": {"stock": 6, "strict_compiler_fresh_kernel_pairs": 14,
                      "exact_types": 16, "named_axiom_reports": 28, "positioned_messages": 56, "commands": 34},
        "activation_requires": ["Authenticated Group366 PASS", "Independent lead review", "Immutable native gate readback"],
        "new_Lean_execution": False, "driver_main_executed": False,
        "pure_ancestor_helper_only_executed": True, "group_acceptance_claimed": False,
        "full_990_proved": False, "publication_performed": False,
    }
    output = Path(__file__).with_name("root-gate-review.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "checks": len(CHECKS), "report": identity(output.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
