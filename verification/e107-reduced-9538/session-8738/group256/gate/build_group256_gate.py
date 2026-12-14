#!/usr/bin/env python3
"""Reproduce the inactive, claimed four-leaf gate. Never run Lean, mutate Git or activate CI."""
import argparse
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[4]
PREFIX = "verification/e107-reduced-9538/session-8738/group256"
SOURCES = "lemmas/E107Session8738/PacketGroups/Group256"
SESSION = "sess-20261214-0409-8738"
CLAIM = "8f83c5658fc8c767bd6a825dbb3789d22f36cd8c"
MANIFEST_SHA256 = "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"
LINT_REVIEW_SHA256 = "8e9dbaf43c61cde4062a5e224d9c616e93b18e45dfca8f31e17bb891c5367c3a"
CURRENT_UPSTREAM = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
CURRENT_TOOLS = "56c04ca50ec38467fe6009ec6e9a04e1d56a90ae"
LIVE = ".github/workflows/e107-packet-group256-8738.yml"
BASE_PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/group163/gate"
PINS = {
    "check.py": "157ca1b9adf40c9e521dc8e79458238f93994c868a60a6f09da7448fd2e09129",
    "request.json": "efd74bbcce5ec903ccc6ec26ede0093bbf5bf378c4be74c57eb912a2c8b0a1ff",
    "e107-packet-group163-82f0.yml": "cbccc8478a51a833fa8c829fb4f1d95b3972fc6a02a38bd0ae0c12165eb51401",
    "staging-manifest.json": "e33c0d828eb0be5caea9d8af3d014df8fb4792006300a8e592615eeeb50937c5",
}
INVENTORIES = {"stock_checks": 7, "native_sources": 12, "generated_audits": 5,
               "strict_compiler_fresh_kernel_pairs": 17, "public_type_examples": 21,
               "ordered_native_axiom_reports": 37, "positioned_native_audit_messages": 74,
               "raw_commands_if_complete": 41}
SCOPE = (
    "Exact Group256 sibling completion: unchanged root and [256,512) quadrant reductions, "
    "original four-premise [256,366) intermediate reduction; isolated original leaves06/07/08/09 "
    "for [256,292), [292,312), [312,360), [360,366); namespace-only validation copies and "
    "unconditional composition of the exact quadrant.H1. Only cases256 through365 close. "
    "The other quadrant premises [366,376), [376,434), [434,512), the complete990 packet, "
    "registered H2 and publication remain outside this scope."
)


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def put(name, raw):
    path = GATE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def tree(root, ref, paths):
    output = git(root, "ls-tree", "-r", "--full-tree", ref, "--", *paths)
    result = {}
    for line in output.splitlines():
        metadata, path = line.split("\t", 1)
        mode, kind, blob = metadata.split()
        assert kind == "blob" and mode in {"100644", "100755"}, (path, metadata)
        result[path] = blob
    return result


def helpers(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "main"}


def substitute(raw, changes):
    text = raw.decode()
    trace = []
    for label, before, after in changes:
        count = text.count(before)
        assert count > 0 and after not in text, (label, count)
        trace.append({"label": label, "old": before, "new": after, "occurrences": count})
        text = text.replace(before, after)
    restored = text
    for row in reversed(trace):
        assert restored.count(row["new"]) == row["occurrences"], row["label"]
        restored = restored.replace(row["new"], row["old"])
    assert restored.encode() == raw
    return text.encode(), trace


def make_driver(raw):
    changes = [
        ("scope name", "Group163", "Group256"),
        ("scope schema and receipt keys", "group163", "group256"),
        ("owning session", "sess-20261211-2255-82f0", SESSION),
        ("owned native module suffix", "_82f0", "_8738"),
        ("owned closure module suffix", "CloseGroup82f0", "CloseGroup8738"),
        ("first original stage", "leaf03", "leaf06"),
        ("second original stage", "leaf04", "leaf07"),
        ("third original stage", "leaf05", "leaf08"),
        ("first validation identity", "wrapper03", "wrapper06"),
        ("second validation identity", "wrapper04", "wrapper07"),
        ("third validation identity", "wrapper05", "wrapper08"),
        ("first native leaf name", "Leaf03", "Leaf06"),
        ("second native leaf name", "Leaf04", "Leaf07"),
        ("third native leaf name", "Leaf05", "Leaf08"),
        ("stock stage documentation", "Six original stock stages", "Seven original stock stages"),
        ("four isolated originals", "the three isolated originals, three namespace wrappers", "the four isolated originals, four namespace wrappers"),
        ("bounded introduced source inventory", "len(by_module) == len(introduced) <= 6", "len(by_module) == len(introduced) <= 7"),
        ("fourth stock leaf", '["root", "quadrant", "intermediate", "leaf06", "leaf07", "leaf08"]', '["root", "quadrant", "intermediate", "leaf06", "leaf07", "leaf08", "leaf09"]'),
        ("fourth stock source kind", '["reduction", "reduction", "reduction", "step", "step", "step"]', '["reduction", "reduction", "reduction", "step", "step", "step", "step"]'),
        ("exact four-premise quadrant and intermediate", '[4, 2, 3, 0, 0, 0]', '[4, 4, 4, 0, 0, 0, 0]'),
        ("fourth wrapper inventory", '["wrapper06", "wrapper07", "wrapper08", "close_group"]', '["wrapper06", "wrapper07", "wrapper08", "wrapper09", "close_group"]'),
        ("fourth wrapper module", '"E107Group256ValidationLeaf08_8738", "E107Group256CloseGroup8738"', '"E107Group256ValidationLeaf08_8738", "E107Group256ValidationLeaf09_8738", "E107Group256CloseGroup8738"'),
        ("fourth wrapper theorem", '"E107Group256Leaf08_8738.OMA.solution", "E107Group256_8738.closed"', '"E107Group256Leaf08_8738.OMA.solution", "E107Group256Leaf09_8738.OMA.solution", "E107Group256_8738.closed"'),
        ("four wrapper graph prefix", 'validation_sources[:3]', 'validation_sources[:4]'),
        ("closure graph index", 'validation_sources[3]', 'validation_sources[4]'),
        ("four original audits", '["leaf06", "leaf07", "leaf08", "combined"]', '["leaf06", "leaf07", "leaf08", "leaf09", "combined"]'),
        ("original and combined named audit counts", 'count = 8 if index < 3 else 4', 'count = 8 if index < 4 else 5'),
        ("original and combined exact type counts", 'len(audit["examples"]) == 4', 'len(audit["examples"]) == (4 if index < 4 else 5)'),
        ("source module count", 'len(all_source_modules) == 10', 'len(all_source_modules) == 12'),
        ("full native inventory", 'len(expected_native_modules) == 14', 'len(expected_native_modules) == 17'),
        ("final native inventory", 'len(summary["native"]) == 14', 'len(summary["native"]) == 17'),
        ("final audit inventory", 'len(summary["generated_audits"]) == 4', 'len(summary["generated_audits"]) == 5'),
        ("final exact type inventory", 'for a in audits) == 16', 'for a in audits) == 21'),
        ("final named report inventory", 'for a in audits) == 28', 'for a in audits) == 37'),
        ("final command inventory", 'len(summary["commands"]) == 34', 'len(summary["commands"]) == 41'),
        ("stdout native inventory", '"native_modules": 14', '"native_modules": 17'),
        ("stdout exact type inventory", '"public_type_examples": 16', '"public_type_examples": 21'),
        ("stdout named audit inventory", '"public_axiom_reports": 28', '"public_axiom_reports": 37'),
        ("stdout command inventory", '"raw_commands": 34', '"raw_commands": 41'),
        ("explicit last-leaf canonical seed", 'request["native_seed_stock_stage"] == "leaf08"', 'request["native_seed_stock_stage"] == "leaf09"'),
        ("correct unconditional quadrant hypothesis", 'unconditional quadrant.H2 composition', 'unconditional quadrant.H1 composition'),
        ("exact completed interval label", 'cases163 through255', 'cases256 through365'),
    ]
    driver, trace = substitute(raw, changes)
    before, after = helpers(raw.decode()), helpers(driver.decode())
    assert set(before) == set(after) and len(before) == 17
    same = {k: v for k, v in before.items() if k != "candidate_ancestors"}
    assert all(after[k] == v for k, v in same.items())
    assert after["candidate_ancestors"] == before["candidate_ancestors"].replace(
        "len(by_module) == len(introduced) <= 6", "len(by_module) == len(introduced) <= 7")
    compile(driver, "Group256.check.py", "exec")
    return driver, trace, same, before["candidate_ancestors"], after["candidate_ancestors"]


def current_inputs(upstream, old):
    assert git(upstream, "rev-parse", "HEAD") == CURRENT_UPSTREAM
    assert git(upstream, "rev-parse", "HEAD:tools") == CURRENT_TOOLS
    tool_blobs = tree(upstream, "HEAD", ["tools"])
    assert len(tool_blobs) == 98
    data_paths = [r["path"] for r in old["upstream"]["trusted_files"] if r["path"].startswith("data/")]
    assert len(data_paths) == 5
    identities = tree(upstream, "HEAD", ["tools", *data_paths])
    assert len(identities) == 103
    rows = []
    for path in sorted(tool_blobs) + data_paths:
        raw = (upstream / path).read_bytes()
        identity = fp(raw)
        assert identity["git_blob"] == identities[path]
        rows.append({"path": path, **identity})
    canonical_blobs = tree(upstream, "HEAD", [r["path"] for r in old["canonical"]])
    assert canonical_blobs == {r["path"]: r["git_blob"] for r in old["canonical"]}
    catalog = json.loads((upstream / "data/catalog.json").read_bytes())
    assert catalog["meta"]["upstreamCommit"] == old["runtime"]["commit"]
    stock = (upstream / "tools/check.sh").read_text()
    for fragment in ['timeout 60 lean --run', 'timeout 1200 lake build', 'timeout 1800 lake env lean --json']:
        assert fragment in stock, fragment
    old_by_path = {r["path"]: r for r in old["upstream"]["trusted_files"]}
    new_by_path = {r["path"]: r for r in rows}
    changes = []
    for path in sorted(old_by_path.keys() | new_by_path.keys()):
        a, b = old_by_path.get(path), new_by_path.get(path)
        if a is None or b is None or a["git_blob"] != b["git_blob"]:
            changes.append({"path": path, "old": a, "new": b})
    report = {"baseline_commit": old["upstream"]["commit"], "current_commit": CURRENT_UPSTREAM,
              "baseline_tools_tree": old["upstream"]["tools_tree"], "current_tools_tree": CURRENT_TOOLS,
              "old_trusted_files": len(old_by_path), "current_trusted_files": len(rows),
              "six_canonical_ancestor_blobs_unchanged": canonical_blobs,
              "runtime_and_toolchain_pins_unchanged": True, "stock_60_1200_1800_second_limits_unchanged": True,
              "checker_source_modified": False, "changes": changes,
              "fresh_then_current_upstream_check_required_before_submission": True}
    return {"repository": "lefttosolve2/open-math-agents", "commit": CURRENT_UPSTREAM,
            "tools_tree": CURRENT_TOOLS, "trusted_files": rows}, report


def source_request(old, manifest, source_checkpoint):
    assert manifest["session_id"] == SESSION and manifest["claim_commit"] == CLAIM
    assert manifest["exact_interval"] == [256, 366]
    assert len(manifest["written_sources"]) == 10 and len(manifest["read_only_prerequisites"]) == 2
    written = {r["id"]: r for r in manifest["written_sources"]}
    originals = {r["owned_path"]: r for r in manifest["originals"]}
    all_pins = manifest["read_only_prerequisites"] + manifest["written_sources"]
    source_blobs = tree(REPO, source_checkpoint, [r["path"] for r in all_pins])
    assert source_blobs == {r["path"]: r["git_blob"] for r in all_pins}
    for row in all_pins:
        assert fp((REPO / row["path"]).read_bytes()) == pin(row)
    for row in manifest["written_sources"]:
        raw = (REPO / row["path"]).read_bytes()
        assert re.findall(rb"^import ([A-Za-z0-9_.]+)\s*$", raw, re.M) == [m.encode() for m in row["imports"]]
        if row["role"] == "stock-compatible-original":
            original = originals[row["path"]]
            at = row["insertion_offset"]
            assert raw[at:at+1] == b"!" and fp(raw[:at] + raw[at+1:]) == pin(original)
        elif row["role"] == "validation-only-namespaced-original":
            original = (REPO / row["original_owned_path"]).read_bytes()
            at = row["namespace_insertion_offset"]
            assert raw == original[:at] + row["inserted_prefix"].encode() + original[at:] + row["appended_suffix"].encode()
            assert len(raw) - len(original) == 64
    root = copy.deepcopy(old["stages"][0])
    assert root["source_path"] == manifest["read_only_prerequisites"][0]["path"]
    assert pin(root) == pin(manifest["read_only_prerequisites"][0])
    root_id = root["expected"]["problem"]
    root_ns = root["expected"]["theorem"].removesuffix(".main")
    quadrant_id = root_id + ".H2.R2"
    quadrant_ns = root_ns + "_H2_R2"
    intermediate_id = quadrant_id + ".H1.R1"
    intermediate_ns = quadrant_ns + "_H1_R1"
    accepted_reason = root["expected"]["reason"]

    def reduction(stage_id, original, problem, namespace, imports, target, count):
        return {"id": stage_id, "path": "reductions/" + problem + ".lean",
                "source_path": original["path"], **pin(original), "module": "OMAReductions." + namespace[4:],
                "imports": [imports], "hypothesis_count": count,
                "expected": {"type": "reduction", "problem": problem, "theorem": namespace + ".main",
                             "imports": imports, "target": target, "verdict": "accepted", "reason": accepted_reason,
                             "module": "OMAReductions." + namespace[4:]}}

    quadrant = reduction("quadrant", manifest["read_only_prerequisites"][1], quadrant_id,
                         quadrant_ns, root["module"], root_ns + ".H2", 4)
    intermediate = reduction("intermediate", written["intermediate"], intermediate_id,
                             intermediate_ns, quadrant["module"], quadrant_ns + ".H1", 4)
    stages = [root, quadrant, intermediate]
    for ordinal, number in enumerate(range(6, 10), 1):
        row = written[f"leaf{number:02}"]
        target = intermediate_ns + ".H" + str(ordinal)
        assert row["target"] == target and row["imports"] == [intermediate["module"]]
        problem = intermediate_id + ".H" + str(ordinal)
        stages.append({"id": row["id"], "path": "proofs/" + problem + ".lean", "source_path": row["path"],
                       **pin(row), "module": f"E107Group256OriginalLeaf{number:02}_8738", "imports": row["imports"],
                       "hypothesis_count": 0, "expected": {"type": "step", "problem": problem,
                           "theorem": "OMA.solution", "imports": intermediate["module"], "target": target,
                           "verdict": "accepted", "reason": accepted_reason}})
    validation = []
    for number in range(6, 10):
        row = written[f"wrapper{number:02}"]
        validation.append({"id": row["id"], "source_path": row["path"], **pin(row),
                           **{k: row[k] for k in ("module", "imports", "theorem", "target", "namespace")},
                           "original_stock_stage": f"leaf{number:02}"})
    close = written["closure"]
    assert close["target"] == intermediate["expected"]["target"]
    assert close["imports"] == [r["module"] for r in validation]
    text = (REPO / close["path"]).read_text()
    expected_term = "theorem closed : " + close["target"] + " :=\n  " + intermediate_ns + ".main\n    " + "\n    ".join(r["theorem"] for r in validation)
    assert text.count(expected_term) == 1
    validation.append({"id": "close_group", "source_path": close["path"], **pin(close),
                       **{k: close[k] for k in ("module", "imports", "theorem", "target")}, "hypothesis_count": 0})
    reduction_examples = []
    for row in stages[:3]:
        ns = row["expected"]["theorem"].removesuffix(".main")
        typ = " → ".join([ns + ".H" + str(i) for i in range(1, row["hypothesis_count"] + 1)] + [row["expected"]["target"]])
        reduction_examples.append({"type": typ, "term": row["expected"]["theorem"]})
    root_axioms = [root_ns + "." + name for name in ("main", "refuted_iff_raw", "trace_start", "trace_extend", "trace_finalize")]
    audits = []
    for row in stages[3:]:
        audits.append({"id": row["id"], "module": "E107Group256OriginalAudit" + row["id"][4:] + "_8738",
                       "imports": [row["module"]], "examples": copy.deepcopy(reduction_examples) + [
                           {"type": row["expected"]["target"], "term": "OMA.solution"}],
                       "axiom_names": root_axioms + [quadrant_ns + ".main", intermediate_ns + ".main", "OMA.solution"]})
    audits.append({"id": "combined", "module": "E107Group256CombinedAudit8738", "imports": [close["module"]],
                   "examples": [{"type": r["target"], "term": r["theorem"]} for r in validation],
                   "axiom_names": [r["theorem"] for r in validation]})
    return stages, validation, audits


def source_contracts(stages, validation):
    records = []
    for row in stages + validation:
        source = REPO / row["source_path"]
        raw = source.read_bytes(); text = raw.decode()
        assert fp(raw) == pin(row) and len(raw) <= 524288
        assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", text, re.M) == row["imports"]
        if "expected" in row and row["expected"]["type"] == "reduction":
            expected = "theorem main : " + " → ".join("H" + str(i) for i in range(1, row["hypothesis_count"] + 1)) + " → " + row["expected"]["target"] + " := by"
            candidates = re.findall(r"^theorem main : [\s\S]*? := by", text, re.M)
            assert len(candidates) == 1 and " ".join(candidates[0].split()) == expected
            declaration = candidates[0]
        elif row["id"] == "close_group":
            declaration = "theorem closed : " + row["target"] + " :="
            assert text.count(declaration) == 1
        else:
            target = row["expected"]["target"] if "expected" in row else row["target"]
            declaration = "theorem OMA.solution : " + target + " := by"
            assert text.count(declaration) == 1
        if "namespace" in row:
            assert text.count("namespace " + row["namespace"] + "\n") == 1
            assert text.endswith("\nend " + row["namespace"] + "\n")
        records.append({"id": row["id"], "path": row["source_path"], **fp(raw),
                        "imports": row["imports"], "exact_public_declaration": declaration})
    return {"status": "STATIC_EXACT_SOURCE_AND_IMPORT_CONTRACTS_ONLY", "sources": records, "source_count": 12,
            "four_original_leaf_audits_isolated": True, "combined_audit_imports_only_closure": True,
            "new_Lean_or_CI_execution": False}


def closure_tests(driver, request):
    selected = [n for n in ast.parse(driver.decode()).body if isinstance(n, ast.FunctionDef) and n.name in {"need", "candidate_ancestors"}]
    environment = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "bounded-ancestor-helper-only", "exec"), environment)
    function = environment["candidate_ancestors"]
    stages = request["stages"]; canonical = {r["module"] for r in request["canonical"]}
    cases = []
    for i, row in enumerate(stages):
        actual = function(row, stages[:i+1], canonical)
        expected = stages[:min(i, 3)]
        assert [r["id"] for r in actual] == [r["id"] for r in expected]
        cases.append({"case": "actual-" + row["id"], "ancestors": [r["id"] for r in actual], "pass": True})

    def rejected(name, row, introduced):
        try:
            function(row, introduced, canonical)
        except ValueError:
            cases.append({"case": name, "pass": True})
        else:
            raise AssertionError("Expected rejection: " + name)

    bad = copy.deepcopy(stages[-1]); bad["imports"] = ["Unknown.Unbound"]
    rejected("unknown-import", bad, stages[:-1] + [bad])
    bad = copy.deepcopy(stages[0]); bad["imports"] = [stages[1]["module"]]
    rejected("not-yet-introduced-ancestor", bad, [bad])
    loop = copy.deepcopy(stages[:3]); loop[0]["imports"] = [loop[2]["module"]]
    rejected("candidate-cycle", loop[-1], loop)
    bad = copy.deepcopy(stages[-1]); bad["imports"] = [stages[-2]["module"]]
    rejected("sibling-proof-as-ancestor", bad, stages[:-1] + [bad])
    rejected("duplicate-introduced-module", stages[-1], stages + [stages[0]])
    extra = copy.deepcopy(stages[0]); extra["module"] = "Unrelated.Reduction"
    rejected("eighth-distinct-introduced-module", stages[-1], stages + [extra])
    actual = function(stages[-1], stages[:3] + [extra, stages[-1]], canonical)
    assert [r["id"] for r in actual] == [r["id"] for r in stages[:3]]
    cases.append({"case": "unrelated-earlier-reduction-excluded", "pass": True})
    assert len(cases) == 14
    return {"status": "PASS_BOUNDED_PYTHON_IMPORT_CLOSURE_ONLY", "tests": cases, "test_count": len(cases),
            "executed_driver_main": False, "executed_Lean_or_CI": False}


def workflow(raw, old, sources):
    text = raw.decode()
    text = text.replace("Group163", "Group256").replace("group163", "group256").replace("-82f0", "-8738")
    text = text.replace("verification 82f0", "verification 8738")
    text = text.replace(BASE_PREFIX, PREFIX + "/gate")
    # Prefix was affected by the preceding display replacements; bind it exactly now.
    text = text.replace("verification/e107-reduced-9538/session-8738/canonical-packet/group256/gate", PREFIX + "/gate")
    text = text.replace(old["upstream"]["commit"], CURRENT_UPSTREAM)
    start = text.index("    paths:\n")
    end = text.index("permissions:\n", start)
    trigger_paths = [PREFIX + "/gate/check.py", PREFIX + "/gate/request.json", LIVE] + [r["source_path"] for r in sources]
    text = text[:start] + "    paths:\n" + "".join("      - '" + p + "'\n" for p in trigger_paths) + text[end:]
    start = text.index("          sparse-checkout: |\n")
    end = text.index("      - name: Preserve the actual workflow", start)
    paths = [PREFIX + "/gate/", "lemmas/E107Session82f0/Prototype/Root.lean",
             "lemmas/E107Session82f0/PacketSmoke/Case373/Quadrant.lean", SOURCES + "/", LIVE]
    text = text[:start] + "          sparse-checkout: |\n" + "".join("            /" + p + "\n" for p in paths) + text[end:]
    assert "Group163" not in text and "group163" not in text and "Case255" not in text
    assert old["upstream"]["commit"] not in text and CURRENT_UPSTREAM in text
    assert "permissions:\n  contents: read\n" in text
    assert "timeout-minutes: 335" in text and "if: always()" in text and "sudo fallocate -l 16G" in text
    assert raw.decode().count("actions/checkout@") == text.count("actions/checkout@") == 3
    assert set(re.findall(r"uses: (\S+)", raw.decode())) == set(re.findall(r"uses: (\S+)", text))
    # Only workflow scope, exact source routes and current canonical checkout may change.
    def normalize(value):
        value = re.sub(r"    paths:\n[\s\S]*?(?=permissions:\n)", "    paths: <EXACT_SOURCE_PATHS>\n", value)
        a = value.index("          sparse-checkout: |\n")
        b = value.index("      - name: Preserve the actual workflow", a)
        value = value[:a] + "          sparse-checkout: <EXACT_DRIVER_PATHS>\n" + value[b:]
        return value
    restored = text.replace("Group256", "Group163").replace("group256", "group163").replace("-8738", "-82f0")
    restored = restored.replace("verification 8738", "verification 82f0")
    restored = restored.replace("verification/e107-reduced-9538/session-82f0/group163/gate", BASE_PREFIX)
    restored = restored.replace(CURRENT_UPSTREAM, old["upstream"]["commit"])
    assert normalize(restored) == normalize(raw.decode())
    return text.encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--source-checkpoint", required=True)
    args = cli.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", args.source_checkpoint)
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    assert all(fp(raw)["sha256"] == PINS[name] for name, raw in baseline.items())
    old = json.loads(baseline["request.json"])
    manifest_raw = (REPO / PREFIX / "source-manifest.json").read_bytes()
    assert fp(manifest_raw)["sha256"] == MANIFEST_SHA256
    assert git(REPO, "rev-parse", args.source_checkpoint + ":" + PREFIX + "/source-manifest.json") == fp(manifest_raw)["git_blob"]
    manifest = json.loads(manifest_raw)
    lint_path = REPO / PREFIX / "source-review/current-lint/review.json"
    lint_raw = lint_path.read_bytes()
    assert fp(lint_raw)["sha256"] == LINT_REVIEW_SHA256
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_FAILED" and lint["upstream_pin"] == CURRENT_UPSTREAM
    assert lint["stages"][0]["verdict"]["errors"] == ["more than 300 local definitions in a reduction"]
    assert all(r["exit_code"] == 0 and r["verdict"]["errors"] == [] for r in lint["stages"][1:])
    upstream, drift = current_inputs(args.upstream.resolve(), old)
    stages, validation, audits = source_request(old, manifest, args.source_checkpoint)
    absent = tree(args.upstream.resolve(), "HEAD", [r["path"] for r in stages])
    assert not absent, ("Candidate already exists on pinned upstream", absent)
    request = copy.deepcopy(old)
    request.update(schema="e107-group256-stock-native-v1", session=SESSION, claim_commit=CLAIM,
                   scope=SCOPE, upstream=upstream, stages=stages, validation_sources=validation,
                   audits=audits, workflow_path=LIVE, native_seed_stock_stage="leaf09", enabled=False)
    request["pending_root_prerequisite"] = {
        "status": "BLOCKED_CURRENT_LINT_REJECTS_HISTORICAL_ROOT",
        "historical_root_source": {"path": stages[0]["source_path"], **pin(stages[0])},
        "error": "more than 300 local definitions in a reduction",
        "independent_current_lint_review": {"path": lint_path.relative_to(REPO).as_posix(), **fp(lint_raw)},
        "repair_owner": "sess-20261214-0409-8f15", "repair_path": "lemmas/E107Session8f15/Root.lean",
        "replacement_source_not_yet_bound": True, "activation_allowed": False,
        "restart_condition": "Independently review and verify the peer-owned replacement Root; bind its immutable source and public signature, update the source/request manifests, re-review and read back the exact gate before enabling. Preserve current checker limits."
    }
    request["provenance"]["group256"] = {
        "session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
        "source_manifest_sha256": MANIFEST_SHA256, "baseline_group163": PINS,
        "baseline_upstream_commit": old["upstream"]["commit"], "current_upstream_commit": CURRENT_UPSTREAM,
        "original_bank_checkpoint": manifest["original_bank_checkpoint"],
        "read_only_prerequisites": manifest["read_only_prerequisites"],
        "original_leaf_intervals": [[256, 292], [292, 312], [312, 360], [360, 366]],
        "closed_interval": [256, 366], "inventories": INVENTORIES,
        "source_changes": "Only one documented ! header byte per original reducer/leaf; wrappers insert only64 namespace bytes; closure applies original four-premise reducer to exactly four wrapper solutions.",
        "all_original_credits_preserved": True, "only_closed_target": stages[2]["expected"]["target"],
        "complete_990_scope_claimed": False, "registered_H2_proved": False, "publication_scope_claimed": False,
        "fresh_then_current_upstream_verification_required_before_submission": True,
    }
    for key in ["runtime", "canonical", "execution", "proof_source_cap_bytes"]:
        assert request[key] == old[key]
    for key, value in old["provenance"].items():
        assert request["provenance"][key] == value
    assert len(stages) == 7 and len(validation) == 5 and len(audits) == 5
    assert [r["hypothesis_count"] for r in stages] == [4, 4, 4, 0, 0, 0, 0]
    assert sum(len(r["examples"]) for r in audits) == 21
    assert sum(len(r["axiom_names"]) for r in audits) == 37
    assert len(stages + validation) + len(audits) == 17
    assert len(stages) + 2 * 17 == 41
    assert not (REPO / LIVE).exists(), "Do not regenerate a live workflow"
    driver, changes, identical, old_helper, new_helper = make_driver(baseline["check.py"])
    request_raw = enc(request)
    draft_workflow = workflow(baseline["e107-packet-group163-82f0.yml"], old, stages + validation)
    tests = closure_tests(driver, request)
    contracts = source_contracts(stages, validation)
    put("check.py", driver); put("request.json", request_raw)
    put("e107-packet-group256-8738.yml", draft_workflow)
    put("upstream-drift.json", enc(drift)); put("source-contract-review.json", enc(contracts))
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_raw)["sha256"])
    put("import-closure-tests.json", enc(tests))
    report = {"status": "INACTIVE_GROUP256_GATE_BLOCKED_ON_PEER_ROOT_PREREQUISITE", "session": SESSION,
              "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
              "source_manifest": {"path": PREFIX + "/source-manifest.json", **fp(manifest_raw)},
              "baseline_pins": PINS, "driver": {**fp(driver), "reversible_exact_changes": changes,
                  "inverse_restores_baseline_bytes": True, "python_ast_parsed": True,
                  "unchanged_helper_bodies": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in sorted(identical.items())},
                  "only_helper_change": {"name": "candidate_ancestors", "old": old_helper, "new": new_helper,
                      "reason": "Seven introduced sources are required by the exact four-leaf stock inventory; dependency traversal and rejection logic are unchanged."}},
              "request": {**fp(request_raw), "unchanged_blocks": ["runtime", "canonical", "execution", "proof_source_cap_bytes"],
                  "enabled": False, "existing_enabled_guard_blocks_execution": True,
                  "historical_provenance_preserved": True, "stock_checker_modified": False,
                  "current_upstream_commit": CURRENT_UPSTREAM, "trusted_files": 103, "canonical_ancestors": 6},
              "workflow": {**fp(draft_workflow), "live_path": LIVE, "live_path_absent": True,
                  "all_actions_resources_permissions_timeouts_and_always_upload_unchanged": True},
              "inventories": INVENTORIES, "hypothesis_counts": [4, 4, 4, 0, 0, 0, 0],
              "source_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"]} for r in stages + validation],
              "audit_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"],
                  "types": len(r["examples"]), "axiom_reports": len(r["axiom_names"])} for r in audits],
              "only_closed_interval": [256, 366], "only_closed_target": stages[2]["expected"]["target"],
              "pending_root_prerequisite": request["pending_root_prerequisite"],
              "all_990_proved": False, "registered_H2_proved": False, "new_Lean_execution": False,
              "new_CI_run": None, "publication_performed": False,
              "activation_prerequisites": ["Reviewed, verified and pinned peer-owned current-lint-compatible Root",
                                           "Independent source and gate review", "Exact source/gate native readback",
                                           "Coordinator review and explicit single activation",
                                           "Actual-run-bound independent artifact authentication"]}
    put("adaptation-review.json", enc(report))
    patches = []
    for name, raw in [("check.py", driver), ("request.json", request_raw), ("e107-packet-group163-82f0.yml", draft_workflow)]:
        patches.extend(difflib.unified_diff(baseline[name].decode().splitlines(True), raw.decode().splitlines(True),
                       fromfile="baseline/" + name, tofile=name.replace("group163-82f0", "group256-8738")))
    put("adaptation.patch", "".join(patches).encode())
    files = ["baseline/" + n for n in PINS] + ["check.py", "request.json", "e107-packet-group256-8738.yml",
             "upstream-drift.json", "source-contract-review.json", "import-closure-tests.json",
             "adaptation-review.json", "adaptation.patch", "build_group256_gate.py", "README.md"]
    staging = {"session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
               "status": "INACTIVE_UNCOMPILED_GROUP256_GATE_BLOCKED_ON_PEER_ROOT", "files": [
                   {"path": (GATE / n).relative_to(REPO).as_posix(), **fp((GATE / n).read_bytes())} for n in files],
               "bound_stock_sources": stages, "bound_validation_sources": validation,
               "live_workflow_included": False, "activation_owner": "coordinator and shared-branch Git steward"}
    put("staging-manifest.json", enc(staging))
    print(json.dumps({"driver": fp(driver), "request": fp(request_raw), "workflow": fp(draft_workflow),
                      "review": fp(enc(report)), "manifest": fp(enc(staging)), "files": len(files),
                      "unchanged_helpers": len(identical), "bounded_tests": len(tests["tests"]),
                      "source_contracts": len(contracts["sources"]), "inventories": INVENTORIES,
                      "new_Lean_or_CI_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
