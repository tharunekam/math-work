#!/usr/bin/env python3
"""Build only the reviewed inactive Group366 gate; no Lean, Git mutation, or CI."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[5]
SESSION = "sess-20261211-2255-82f0"
CLAIM = "00448a67ef4c0960d568ab703ffb7bebb1392232"
PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/group366"
LIVE = ".github/workflows/e107-packet-group366-82f0.yml"
BASE_CHECKPOINT = "aa6f85034df913859c436111b3e038ba0347aba7"
SOURCE_CHECKPOINT = "42f1aa05dc83583186961c6c8bf23b33f9cfd142"
PINS = {
    "check.py": "40d18071547cd1cf5dd71e2107dda8015dfd65e9f750f21d62ae901dd120003a",
    "request.json": "65309ae382eef5a95a51cda268aa56441247b023c744217fe795bea60a732795",
    "e107-packet-case373-82f0.yml": "84a72851bb8b2871153a729846e1bf68f495c1a5a3e2a6ae2ec903af0436bbc5",
    "source-bindings.json": "b4650010efd7ac2f4a3b5b36be080c07522fd95279297fdd54af128c681e0769",
    "source-repair.reference.json": "97d6a7ed4b6a3bcda30763324534d49f9e231317754dc466d993bc37fc8e7faf",
}
SCOPE = (
    "Exact Group366 sibling completion: unchanged root, [256,512) quadrant and [366,376) intermediate "
    "reductions; isolated original leaves10/11/12 for [366,371), [371,373), [373,376); separate "
    "namespace-only validation copies and unconditional composition of the exact quadrant.H2. "
    "Only cases366 through375 close. The other quadrant premises, complete990 packet, registered H2 "
    "and publication remain outside this scope."
)


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def rel(path):
    return path.relative_to(REPO).as_posix()


def put(name, raw):
    (GATE / name).write_bytes(raw)


def helper_sources(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "main"}


def changed(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        out = []
        for key in a:
            if key not in b:
                out.append({"path": path + "/" + key, "removed": a[key]})
            else:
                out.extend(changed(a[key], b[key], path + "/" + key))
        for key in b:
            if key not in a:
                out.append({"path": path + "/" + key, "added": b[key]})
        return out
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [r for i, (x, y) in enumerate(zip(a, b)) for r in changed(x, y, path + "/" + str(i))]
    return [] if a == b else [{"path": path, "old": a, "new": b}]


ANCESTOR_HELPER = '''def candidate_ancestors(row, introduced, canonical_modules):
    """Return only actual already-introduced reduction ancestors, in dependency order."""
    by_module = {r["module"]: r for r in introduced}
    need(len(by_module) == len(introduced) <= 6, "Duplicate or excessive introduced modules")
    need(row["module"] in by_module, "Current stock source was not introduced")
    result, active, done = [], {row["module"]}, set()
    pending = [(name, False) for name in reversed(row["imports"])]
    while pending:
        module, leaving = pending.pop()
        if module in canonical_modules:
            continue
        need(module in by_module, "Unknown or not-yet-introduced source ancestor: " + module)
        ancestor = by_module[module]
        need(ancestor["expected"]["type"] == "reduction", "Stock ancestor is a sibling proof: " + module)
        if leaving:
            active.remove(module)
            done.add(module)
            result.append(ancestor)
        elif module not in done:
            need(module not in active, "Candidate import cycle: " + module)
            active.add(module)
            pending.append((module, True))
            pending.extend((name, False) for name in reversed(ancestor["imports"]))
    return result


'''


def make_driver(original):
    text = original.decode()
    changes = []

    def replace(label, old, new, count=1):
        nonlocal text
        assert text.count(old) == count, (label, text.count(old), count)
        changes.append({"label": label, "old": old, "new": new, "occurrences": count})
        text = text.replace(old, new)

    def section(start, end):
        a = text.index(start)
        return text[a:text.index(end, a)]

    replace("scope description", "Check the genuine E107 root -> quadrant -> intermediate -> case373 leaf with unchanged stock tools.",
            "Check the genuine E107 Group366 sibling originals and separate exact namespace-wrapper composition.")
    replace("graph description", "The four source stages are introduced sequentially. A separate native\nlayer recompiles their exact source bytes strictly and replays their objects\nwith the official independent leanchecker. No research object cache is used.",
            "Six original stock stages use exact import-derived ancestors. A separate native\nlayer checks the three isolated originals, three namespace wrappers and exact\ngroup composition with strict compilation and fresh independent kernel replay.\nNo research object cache is used.")
    replace("scope schemas", "e107-case373-stock-native", "e107-group366-stock-native", 2)
    replace("new bounded import-ancestor helper", "def main():\n", ANCESTOR_HELPER + "def main():\n")
    replace("bounded group completion flag", '        "publication_performed": False,\n',
            '        "publication_performed": False, "group366_closed": False,\n')
    old = section('        stages = request["stages"]\n', '        checkout = Path(git(')
    new = '''        stages = request["stages"]
        validation_sources = request["validation_sources"]
        audits = request["audits"]
        need([r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf10", "leaf11", "leaf12"],
             "Wrong original stock inventory")
        need([r["expected"]["type"] for r in stages] == ["reduction", "reduction", "reduction", "step", "step", "step"],
             "Wrong original stock source kinds")
        need([r["hypothesis_count"] for r in stages] == [4, 4, 3, 0, 0, 0], "Wrong original hypothesis inventory")
        need([r["id"] for r in validation_sources] == ["wrapper10", "wrapper11", "wrapper12", "close_group"],
             "Wrong native-only validation inventory")
        need([r["module"] for r in validation_sources] == [
            "E107Group366ValidationLeaf10_82f0", "E107Group366ValidationLeaf11_82f0",
            "E107Group366ValidationLeaf12_82f0", "E107Group366CloseGroup82f0"], "Wrong validation module names")
        need([r["theorem"] for r in validation_sources] == [
            "E107Group366Leaf10_82f0.OMA.solution", "E107Group366Leaf11_82f0.OMA.solution",
            "E107Group366Leaf12_82f0.OMA.solution", "E107Group366_82f0.closed"], "Wrong validation theorem names")
        need(stages[1]["imports"] == [stages[0]["module"]]
             and stages[2]["imports"] == [stages[1]["module"]]
             and all(r["imports"] == [stages[2]["module"]] for r in stages[3:]),
             "Original sources are not the exact common-parent sibling graph")
        need(all(r["imports"] == [stages[2]["module"]] for r in validation_sources[:3])
             and validation_sources[3]["imports"] == [r["module"] for r in validation_sources[:3]],
             "Validation sources import an original leaf or the wrong wrapper graph")
        need([r["target"] for r in validation_sources[:3]] == [r["expected"]["target"] for r in stages[3:]]
             and validation_sources[3]["target"] == stages[2]["expected"]["target"],
             "Validation targets are not the original sibling and unconditional group types")
        need([r["id"] for r in audits] == ["leaf10", "leaf11", "leaf12", "combined"], "Wrong audit inventory")
        need([r["imports"] for r in audits] == [[r["module"]] for r in stages[3:]]
             + [[validation_sources[3]["module"]]], "Original and combined audits are not isolated")
        for index, audit in enumerate(audits):
            count = 8 if index < 3 else 4
            need(NAME.fullmatch(audit["module"]) and len(audit["axiom_names"]) == count
                 and len(set(audit["axiom_names"])) == count
                 and all(NAME.fullmatch(n) for n in audit["axiom_names"]), "Wrong ordered public audit inventory")
            need(len(audit["examples"]) == 4, "Wrong exact-type audit inventory")
        all_sources = stages + validation_sources
        stock_ids = {r["id"] for r in stages}
        all_source_modules = {r["module"] for r in all_sources}
        expected_native_modules = all_source_modules | {r["module"] for r in audits}
        canonical_modules = {r["module"] for r in request["canonical"]}
        need(len({r["id"] for r in all_sources}) == len(all_sources) == len(all_source_modules) == 10,
             "Duplicate source identity or wrong source count")
        need(len(expected_native_modules) == 14 and len(canonical_modules) == 6
             and canonical_modules.isdisjoint(expected_native_modules), "Native module identity overlap")
        need(request["proof_source_cap_bytes"] == 524288, "Changed source cap")
        need(request["native_seed_stock_stage"] == "leaf12", "Wrong canonical seed stock anchor")
'''
    replace("exact sibling/source/audit inventories", old, new)
    old = section('        sources = {}\n', '        runtime_pin = request["runtime"]\n')
    new = '''        sources = {}
        for row in all_sources:
            need(NAME.fullmatch(row["module"]), "Unsafe native module")
            source = checkout / relative(row["source_path"])
            need(fingerprint(source) == source_pin(row), "Candidate bytes differ: " + row["id"])
            need(row["bytes"] <= request["proof_source_cap_bytes"], "Source exceeds unchanged per-file cap")
            need(git(checkout, "rev-parse", "HEAD:" + row["source_path"]) == row["git_blob"],
                 "Candidate is not in actual driver checkout")
            need(imports_of(source) == row["imports"], "Candidate has unexpected imports")
            if row["id"] in stock_ids:
                target = upstream / relative(row["path"])
                exists = subprocess.run(
                    ["git", "-C", str(upstream), "cat-file", "-e", "HEAD:" + row["path"]],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
                need(not exists and not target.exists(), "Candidate destination already exists on pinned upstream")
                copy(source, output / "inputs/candidates" / row["path"])
            else:
                copy(source, output / "inputs/validation" / (row["module"].replace(".", "/") + ".lean"))
            sources[row["id"]] = source
        summary["candidate_sources"] = stages
        summary["validation_sources"] = validation_sources
'''
    replace("bind stock and native-only source classes separately", old, new)
    replace("actual stock import ancestry", '            expected_modules = request["canonical"] + [r for r in introduced[:-1]]\n',
            '            ancestors = candidate_ancestors(row, introduced, canonical_modules)\n'
            '            expected_modules = request["canonical"] + ancestors\n'
            '            state["ancestor_modules"] = [r["module"] for r in expected_modules]\n')
    replace("complete native source and audit namespaces", '        candidate_modules = {row["module"] for row in stages} | {request["audit"]["module"]}\n',
            '        candidate_modules = expected_native_modules\n')
    replace("explicit last-sibling canonical seed anchor", '            stock_record = summary["stock"]["leaf"]["modules"][module]\n',
            '            stock_record = summary["stock"][request["native_seed_stock_stage"]]["modules"][module]\n')
    old = section('        for row in stages:\n            source = build /', '        for row in canonical:\n            module = row["module"]\n')
    new = '''        for row in all_sources:
            source = build / (row["module"].replace(".", "/") + ".lean")
            copy(sources[row["id"]], source)
            need(fingerprint(source) == source_pin(row), "Strict source is not byte-identical")
            native(row["module"], source, row["imports"])
        summary["generated_audits"] = {}
        for audit in audits:
            lines = ["import " + name for name in audit["imports"]]
            lines.extend(["", "/-! Exact Group366 " + audit["id"] + " public type and axiom contracts. -/", ""])
            lines.extend("example : " + row["type"] + " := " + row["term"] for row in audit["examples"])
            lines.append("")
            for name in audit["axiom_names"]:
                lines.extend(["#check " + name, "#print axioms " + name])
            source = build / (audit["module"] + ".lean")
            source.write_text("\\n".join(lines) + "\\n")
            summary["generated_audits"][audit["id"]] = {"source": fingerprint(source), "contract": audit}
            save()
            native(audit["module"], source, audit["imports"], audit["axiom_names"])
        need(set(summary["native"]) == expected_native_modules and len(summary["native"]) == 14
             and all(r["complete"] for r in summary["native"].values()),
             "Incomplete strict compiler/kernel module inventory")
        need(set(summary["stock"]) == stock_ids and all(r["accepted"] for r in summary["stock"].values()),
             "Incomplete original stock inventory")
        need(len(summary["generated_audits"]) == 4
             and sum(len(a["examples"]) for a in audits) == 16
             and sum(len(summary["native"][a["module"]]["axiom_reports"]) for a in audits) == 28,
             "Incomplete public type or ordered axiom audit inventory")
        need(len(summary["commands"]) == 34, "Wrong complete raw command inventory")
'''
    replace("fresh native sibling/wrapper/composition and isolated audits", old, new)
    replace("native-only final input identities", '        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):\n            copy(formal / filename, output / "runtime-after" / filename)\n',
            '        for row in validation_sources:\n'
            '            native_source = build / (row["module"].replace(".", "/") + ".lean")\n'
            '            need(fingerprint(sources[row["id"]]) == fingerprint(native_source) == source_pin(row),\n'
            '                 "Final validation-only source identity mismatch")\n'
            '        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):\n'
            '            copy(formal / filename, output / "runtime-after" / filename)\n')
    old = section('        summary.update(complete=True, strict_native_sequence_accepted=True,\n', '    except Exception as error:\n')
    new = '''        summary.update(complete=True, strict_native_sequence_accepted=True, group366_closed=True,
                       result="Exact Group366 original leaves accepted by unchanged stock checks; separate fresh namespace wrappers and unconditional quadrant.H2 composition accepted by strict compiler, kernel, exact-type and ordered-axiom gates. Only cases366 through375 close; other quadrant premises remain open.")
        print(json.dumps({"complete": True, "stock_stages": [r["id"] for r in stages],
                          "native_modules": 14, "public_type_examples": 16, "public_axiom_reports": 28,
                          "raw_commands": 34, "group366_closed": True,
                          "root_problem_proved": False}), flush=True)
'''
    replace("precise bounded group completion", old, new)
    restored = text
    for row in reversed(changes):
        assert restored.count(row["new"]) == row["occurrences"], row["label"]
        restored = restored.replace(row["new"], row["old"])
    assert restored.encode() == original
    ast.parse(text)
    old_helpers, new_helpers = helper_sources(original.decode()), helper_sources(text)
    assert len(old_helpers) == 16 and set(new_helpers) - set(old_helpers) == {"candidate_ancestors"}
    assert all(new_helpers[name] == body for name, body in old_helpers.items())
    return text.encode(), changes, old_helpers, new_helpers["candidate_ancestors"]


def make_workflow(original):
    text = original.decode()
    rows = []

    def replace(label, old, new, count=1):
        nonlocal text
        assert text.count(old) == count, (label, text.count(old), count)
        rows.append({"label": label, "old": old, "new": new, "occurrences": count})
        text = text.replace(old, new)

    replace("owned gate/workflow/artifact/swap routing", "case373", "group366", 15)
    replace("workflow title", "E107 Case373 genuine canonical four-stage chain 82f0", "E107 Group366 exact sibling and closure verification 82f0")
    replace("verification step title", "Check the exact Case373 chain with both gates", "Check Group366 originals and exact namespace closure")
    old = "      - 'lemmas/E107Session82f0/PacketSmoke/Case373/Leaf.lean'"
    new = old + "\n" + "\n".join("      - 'lemmas/E107Session82f0/PacketGroups/Group366/" + name + "'" for name in [
        "Leaf10.lean", "Leaf11.lean", "Validation/Leaf10.lean", "Validation/Leaf11.lean", "Validation/Leaf12.lean", "Validation/CloseGroup.lean"])
    replace("exact six additional owned source triggers", old, new)
    old = "            /lemmas/E107Session82f0/PacketSmoke/Case373/"
    replace("additional owned source sparse closure", old, old + "\n            /lemmas/E107Session82f0/PacketGroups/Group366/")
    restored = text
    for row in reversed(rows):
        assert restored.count(row["new"]) == row["occurrences"]
        restored = restored.replace(row["new"], row["old"])
    assert restored.encode() == original
    return text.encode(), rows


def closure_tests(driver, request):
    tree = ast.parse(driver.decode())
    nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in {"need", "candidate_ancestors"}]
    assert len(nodes) == 2
    env = {}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), "<bounded-import-closure-only>", "exec"), env)
    function = env["candidate_ancestors"]
    stages = request["stages"]
    canonical = {r["module"] for r in request["canonical"]}
    cases, introduced = [], []
    for index, row in enumerate(stages):
        introduced.append(row)
        actual = function(row, introduced, canonical)
        expected = stages[:min(index, 3)]
        assert [r["module"] for r in actual] == [r["module"] for r in expected]
        cases.append({"case": "actual-" + row["id"], "pass": True, "ancestors": [r["module"] for r in actual]})
    def rejected(label, row, prefix):
        try:
            function(row, prefix, canonical)
        except ValueError as error:
            cases.append({"case": label, "pass": True, "rejected": str(error)})
        else:
            raise AssertionError("Unsafe import closure accepted: " + label)
    bad = copy.deepcopy(stages[-1]); bad["imports"] = ["Unknown.Unbound"]
    rejected("unknown-import", bad, stages[:-1] + [bad])
    bad = copy.deepcopy(stages[0]); bad["imports"] = [stages[1]["module"]]
    rejected("not-yet-introduced-ancestor", bad, [bad])
    loop = copy.deepcopy(stages[:3]); loop[0]["imports"] = [loop[2]["module"]]
    rejected("candidate-cycle", loop[-1], loop)
    bad = copy.deepcopy(stages[-1]); bad["imports"] = [stages[-2]["module"]]
    rejected("sibling-proof-as-ancestor", bad, stages[:-1] + [bad])
    rejected("duplicate-introduced-module", stages[-1], stages + [stages[0]])
    unrelated = copy.deepcopy(stages[0]); unrelated["module"] = "Unrelated.Reduction"
    actual = function(stages[-1], stages[:3] + [unrelated, stages[-1]], canonical)
    assert [r["module"] for r in actual] == [r["module"] for r in stages[:3]]
    cases.append({"case": "unrelated-earlier-reduction-excluded", "pass": True})
    return {"status": "PASS_PURE_PYTHON_IMPORT_CLOSURE_ONLY", "tests": cases, "test_count": len(cases),
            "executed_driver_main": False, "executed_Lean_or_CI": False}


def main():
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    for name, raw in baseline.items():
        assert fp(raw)["sha256"] == PINS[name]
    old = json.loads(baseline["request.json"])
    assert enc(old) == baseline["request.json"]
    repair = json.loads(baseline["source-repair.reference.json"])
    assert repair["claim_commit"] == CLAIM and repair["session_id"] == SESSION
    actual_repair_path = REPO / PREFIX / "source-repair/repair.json"
    assert actual_repair_path.read_bytes() == baseline["source-repair.reference.json"]
    source_rows = {r["id"]: r for r in json.loads(baseline["source-bindings.json"])["files"]}
    for row in repair["read_only_prerequisites"] + repair["written_sources"]:
        assert fp((REPO / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    stages = copy.deepcopy(old["stages"][:3])
    for row in repair["repairs"]:
        original = source_rows[row["id"]]
        raw = (REPO / row["owned_path"]).read_bytes()
        assert fp(raw) == row["owned"] and raw.count(b"/-!") == 1
        assert fp(raw.replace(b"/-!", b"/-", 1)) == row["original"]
        expected = copy.deepcopy(old["stages"][3]["expected"])
        expected.update(problem=original["path"].split("/", 1)[1][:-5], imports=original["imports"][0], target=original["target"])
        stages.append({"id": row["id"], "path": original["path"], "source_path": row["owned_path"], **row["owned"],
                       "module": "E107Group366OriginalLeaf" + row["id"][4:] + "_82f0",
                       "imports": original["imports"], "hypothesis_count": 0, "expected": expected})
    leaf12 = copy.deepcopy(old["stages"][3]); leaf12["id"] = "leaf12"; stages.append(leaf12)
    validation = []
    for row in repair["wrappers"]:
        raw = (REPO / row["path"]).read_bytes()
        original = (REPO / row["source_path"]).read_bytes()
        at = row["namespace_insertion_offset"]
        assert raw == original[:at] + row["inserted_prefix"].encode() + original[at:] + row["appended_suffix"].encode()
        assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        validation.append({"id": row["id"], "source_path": row["path"], **fp(raw),
                           "module": row["module"], "imports": row["imports"], "theorem": row["theorem"],
                           "target": row["target"], "namespace": row["namespace"],
                           "original_stock_stage": "leaf" + row["id"][7:]})
    close = repair["closure"]
    validation.append({"id": "close_group", "source_path": close["path"],
                       **{k: close[k] for k in ("bytes", "sha256", "git_blob")},
                       "module": close["module"], "imports": close["imports"], "theorem": close["theorem"],
                       "target": close["target"], "hypothesis_count": 0})
    audits = []
    for leaf in stages[3:]:
        audits.append({"id": leaf["id"], "module": "E107Group366OriginalAudit" + leaf["id"][4:] + "_82f0",
                       "imports": [leaf["module"]],
                       "examples": copy.deepcopy(old["audit"]["examples"][:3]) + [
                           {"type": leaf["expected"]["target"], "term": "OMA.solution"}],
                       "axiom_names": copy.deepcopy(old["audit"]["axiom_names"][:7]) + ["OMA.solution"]})
    audits.append({"id": "combined", "module": "E107Group366CombinedAudit82f0", "imports": [close["module"]],
                   "examples": [{"type": r["target"], "term": r["theorem"]} for r in validation],
                   "axiom_names": [r["theorem"] for r in validation]})
    request = copy.deepcopy(old)
    del request["audit"]
    request.update(schema="e107-group366-stock-native-v1", claim_commit=CLAIM, scope=SCOPE, workflow_path=LIVE,
                   stages=stages, validation_sources=validation, audits=audits,
                   native_seed_stock_stage="leaf12", proof_source_cap_bytes=524288)
    request["provenance"]["group366"] = {
        "session": SESSION, "claim_commit": CLAIM, "baseline_case373_checkpoint": BASE_CHECKPOINT,
        "reviewed_source_checkpoint": SOURCE_CHECKPOINT,
        "baseline_case373_driver_sha256": PINS["check.py"], "baseline_case373_request_sha256": PINS["request.json"],
        "baseline_case373_workflow_sha256": PINS["e107-packet-case373-82f0.yml"],
        "source_repair_manifest_sha256": PINS["source-repair.reference.json"],
        "case373_run": 48942979994, "case373_gates_must_be_authenticated_before_activation": True,
        "case373_acceptance_claimed_by_this_request": False,
        "read_only_prerequisites": repair["read_only_prerequisites"],
        "full_packet_original_owner": "sess-20261211-2304-n2xr",
        "original_source_commit": "b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
        "original_leaf_ranges": [[366, 371], [371, 373], [373, 376]], "closed_range": [366, 376],
        "original_source_changes": "Only one ! in each existing leaf10/leaf11 leading credit block; leaf12 and all common prerequisites are read-only.",
        "validation_source_changes": "Exactly64 bytes of namespace delimiters after the preserved module doc and at EOF per wrapper; original proof/data/credit bytes remain exact.",
        "closure": "The original reducer05.main receives exactly the three unique wrapper solutions; target is unconditional original quadrant.H2 only.",
        "inventories": {"stock_checks": 6, "native_sources": 10, "generated_audits": 4,
                        "strict_compiler_fresh_kernel_pairs": 14, "public_type_examples": 16,
                        "ordered_native_axiom_reports": 28, "raw_commands_if_complete": 34},
        "complete_990_scope_claimed": False, "registered_H2_proved": False, "publication_scope_claimed": False,
    }
    for key in ["enabled", "session", "upstream", "runtime", "canonical", "execution"]:
        assert request[key] == old[key]
    for key, value in old["provenance"].items():
        assert request["provenance"][key] == value
    assert stages[:3] == old["stages"][:3]
    assert {k: v for k, v in leaf12.items() if k != "id"} == {k: v for k, v in old["stages"][3].items() if k != "id"}
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf10", "leaf11", "leaf12"]
    assert [r["hypothesis_count"] for r in stages] == [4, 4, 3, 0, 0, 0]
    assert len(request["upstream"]["trusted_files"]) == 98 and len(request["canonical"]) == 6
    assert len(stages + validation) == 10 and all(r["bytes"] <= 524288 for r in stages + validation)
    assert sum(len(a["examples"]) for a in audits) == 16 and sum(len(a["axiom_names"]) for a in audits) == 28
    assert not (REPO / LIVE).exists(), "Live workflow must remain absent during draft construction"
    driver, driver_diff, old_helpers, added_helper = make_driver(baseline["check.py"])
    workflow, workflow_diff = make_workflow(baseline["e107-packet-case373-82f0.yml"])
    tests = closure_tests(driver, request)
    request_bytes = enc(request)
    put("check.py", driver); put("request.json", request_bytes); put("e107-packet-group366-82f0.yml", workflow)
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_bytes)["sha256"],
                 helper_sha256=hashlib.sha256(added_helper.encode()).hexdigest())
    put("import-closure-tests.json", enc(tests))
    report = {
        "session": SESSION, "claim_commit": CLAIM, "status": "INACTIVE_GROUP366_GATE_FOR_INDEPENDENT_REVIEW",
        "baseline_checkpoint": BASE_CHECKPOINT, "reviewed_source_checkpoint": SOURCE_CHECKPOINT,
        "baseline_files": [{"path": rel(GATE / "baseline" / n), **fp(b)} for n, b in baseline.items()],
        "driver": {"path": rel(GATE / "check.py"), **fp(driver), "exact_changes": driver_diff,
                   "inverse_restores_case373": True, "python_ast_parsed": True,
                   "all16_existing_helper_bodies_byte_identical": [
                       {"name": n, "sha256": hashlib.sha256(s.encode()).hexdigest()} for n, s in sorted(old_helpers.items())],
                   "new_helper": {"name": "candidate_ancestors", "source": added_helper,
                                  "sha256": hashlib.sha256(added_helper.encode()).hexdigest()}},
        "workflow": {"draft_path": rel(GATE / "e107-packet-group366-82f0.yml"), **fp(workflow),
                     "intended_live_path": LIVE, "live_path_absent": True, "inverse_restores_case373": True,
                     "exact_changes": workflow_diff, "resources_actions_permissions_timeouts_and_always_upload_unchanged": True},
        "request": {"path": rel(GATE / "request.json"), **fp(request_bytes), "json_diff": changed(old, request),
                    "unchanged_blocks": ["enabled", "session", "upstream", "runtime", "canonical", "execution"],
                    "four_read_only_source_bindings_unchanged": True, "historical_provenance_preserved": True},
        "source_repair_manifest": {"path": rel(actual_repair_path), **fp(actual_repair_path.read_bytes())},
        "import_closure_tests": {"path": rel(GATE / "import-closure-tests.json"), **fp((GATE / "import-closure-tests.json").read_bytes())},
        "inventories": request["provenance"]["group366"]["inventories"],
        "original_hypothesis_counts": [4, 4, 3, 0, 0, 0], "canonical_ancestors": 6, "trusted_upstream_files": 98,
        "source_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"]} for r in stages + validation],
        "audit_dag": [{"id": a["id"], "module": a["module"], "imports": a["imports"],
                       "examples": len(a["examples"]), "axiom_reports": len(a["axiom_names"])} for a in audits],
        "only_closed_scope": [366, 376], "registered_H2_proved": False, "all_990_proved": False,
        "new_Lean_execution": False, "new_CI_run": None, "publication_performed": False,
        "activation_prerequisites": ["Authenticated Case37348942979994 PASS", "Independent source/gate/reader reviews",
                                     "Coordinator immutable source/gate native readback and explicit activation"],
    }
    put("adaptation-review.json", enc(report))
    diff = []
    for old_name, new_name, raw in [("check.py", "check.py", driver), ("request.json", "request.json", request_bytes),
                                   ("e107-packet-case373-82f0.yml", "e107-packet-group366-82f0.yml", workflow)]:
        diff.extend(difflib.unified_diff(baseline[old_name].decode().splitlines(True), raw.decode().splitlines(True),
                                       fromfile="baseline/" + old_name, tofile=new_name))
    put("adaptation.patch", "".join(diff).encode())
    files = ["baseline/" + name for name in PINS] + ["check.py", "request.json", "e107-packet-group366-82f0.yml",
             "import-closure-tests.json", "adaptation-review.json", "adaptation.patch", "build_group366_gate.py", "README.md"]
    put("staging-manifest.json", enc({"session": SESSION, "claim_commit": CLAIM,
        "reviewed_source_checkpoint": SOURCE_CHECKPOINT,
        "status": "INACTIVE_UNCOMPILED_BOUNDED_GROUP366_GATE",
        "files": [{"path": rel(GATE / name), **fp((GATE / name).read_bytes())} for name in files],
        "bound_stock_sources": stages, "bound_native_only_sources": validation,
        "live_workflow_included": False, "activation_owner": "/root/lean_runtime"}))
    print(json.dumps({"driver": fp(driver), "request": fp(request_bytes), "workflow": fp(workflow),
                      "review": fp((GATE / "adaptation-review.json").read_bytes()),
                      "manifest": fp((GATE / "staging-manifest.json").read_bytes()), "file_count": len(files),
                      "existing_helpers_preserved": len(old_helpers), "bounded_closure_tests": tests["test_count"],
                      "new_Lean_or_CI_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
