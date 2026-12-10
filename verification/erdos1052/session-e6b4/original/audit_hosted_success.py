"""Independently validate the exact hosted source/receipt packet, without running Lean."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
HOSTED = ROOT / "hosted-success-48433508194"
PROV = ROOT / "hosted-success-provenance"
RUN = 48433508194
HEAD = "865ad249fae086a0d0aaf3eb2f2c7602d837f80f"
PINS = {
    "evidence": HEAD,
    "canonical": "a4e10c75eff962e92a870b2acc40b2b39c11505f",
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
NAMES = {
    "CoprimeCofactorObstructions": [
        "Uniform53.exists_seed_progression", "Level18Uniform.reciprocity_seed",
        "Uniform53.excludes_class", "Uniform53.exists_coprime_obstruction",
        "Uniform53.arbitrary_progression_gaps",
    ],
    "BinaryCofactorObstructions": [
        "BinaryCofactor53.forbidden_binary_divisor", "BinaryCofactor53.fresh_binary_divisor",
        "BinaryCofactor53.explicit_binary_divisors", "BinaryCofactor53.arbitrary_binary_gaps",
    ],
    "CofactorReciprocityQR": ["Level18Uniform.reciprocity_seed"],
}
FOUNDATIONAL = ["propext", "Classical.choice", "Quot.sound"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def headers(source):
    """Extract the full source signatures of all public declarations in these exact files."""
    namespaces, result = [], {}
    offset = 0
    for line in source.splitlines(keepends=True):
        namespace = re.fullmatch(r"namespace (\w+)\s*", line)
        end = re.fullmatch(r"end (\w+)\s*", line)
        theorem = re.match(r"(?:theorem|lemma) (\w+)\b", line)
        if namespace:
            namespaces.append(namespace.group(1))
        elif end:
            assert namespaces and namespaces.pop() == end.group(1)
        elif theorem:
            name = ".".join([*namespaces, theorem.group(1)])
            stop = source.index(":= by", offset)
            assert name not in result
            result[name] = source[offset:stop].rstrip()
        offset += len(line)
    assert not namespaces
    return result


archive = ROOT / "hosted-success-48433508194.zip"
archive_hash = sha(archive.read_bytes())
assert archive_hash == "732cd7985b81ad0dffbf4450502f588681a480255539b170e7653b74d0ee2469"
api_artifacts = load(ROOT / "hosted-success-artifacts-api.json")["artifacts"]
assert len(api_artifacts) == 1
artifact = api_artifacts[0]
assert artifact["id"] == 16352602762 and artifact["size_in_bytes"] == archive.stat().st_size == 300062
assert artifact["digest"] == "sha256:" + archive_hash
assert artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD
jobs = load(ROOT / "hosted-success-jobs-api.json")["jobs"]
assert len(jobs) == 1 and jobs[0]["id"] == 148766085766
assert jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success"
assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in jobs[0]["steps"])
members = {}
with zipfile.ZipFile(archive) as z:
    for item in z.infolist():
        name = Path(item.filename)
        assert not name.is_absolute() and ".." not in name.parts
        assert ((item.external_attr >> 16) & 0o170000) != 0o120000
        assert item.filename not in members
        data = z.read(item)
        assert data == (HOSTED / name).read_bytes()
        members[item.filename] = {"bytes": len(data), "sha256": sha(data)}
assert len(members) == 77
assert not any(".olean" in n for n in members)
assert (HOSTED / "source-commit.txt").read_text().strip() == HEAD

runner = (PROV / "replay.py").read_bytes()
baseline_runner = (PROV / "original-replay.py").read_bytes()
assert sha(runner) == "a10df245c689b23f13320e22265da6ef7064d8295680e75e061b4279374b5c25"
assert sha(baseline_runner) == "155fdc9aa8f3d8937a455eb00bc45fdca88b84d65cb787a61f6b0403b3e64657"
trees = [ast.parse(b.decode()) for b in (baseline_runner, runner)]
for function_name in ("read_axioms", "run"):
    nodes = [[n for n in ast.walk(t) if isinstance(n, ast.FunctionDef) and n.name == function_name] for t in trees]
    assert all(len(n) == 1 for n in nodes)
    assert ast.dump(nodes[0][0], include_attributes=False) == ast.dump(nodes[1][0], include_attributes=False)
workflow_hash = sha((PROV / "workflow.yml").read_bytes())
assert workflow_hash == "52a2e4a130e102630c33cce234e42aa1d1eb0da8c6015eede6565d100f11a04c"
bindings = load(PROV / "git-bindings.json")
assert bindings["commit"] == HEAD
for name, bound in bindings["files"].items():
    assert sha((PROV / name).read_bytes()) == bound["sha256"]

inputs = load(PROV / "inputs.json")
source_checks, target_types, audit_checks, command_checks, recorded_objects = {}, {}, {}, [], {}
canonical_checks = {}
expected_module_sets = {
    "originals": {"Repeated53Levels", "UnitaryOrdinaryPaths", "Unitary53OddPaths", "CoprimeCofactorObstructions", "BinaryCofactorObstructions"},
    "qr": {"CofactorReciprocityQR"},
}
for mode in ("qr", "originals"):
    directory = HOSTED / mode
    receipt = load(directory / "receipt.json")
    assert receipt["status"] == "passed" and receipt["run_id"] == str(RUN)
    assert receipt["commits"] == PINS
    assert LEAN in receipt["lean_version"] and "4.33.1" in receipt["lean_version"]
    assert (directory / "lean-version.stdout").read_text().strip() == receipt["lean_version"]
    for pin, expected in PINS.items():
        assert (directory / ("git-" + pin + ".stdout")).read_text().strip() == expected
    commands = {c["label"]: c for c in receipt["commands"]}
    assert len(commands) == len(receipt["commands"])
    expected_labels = {"git-" + p for p in PINS} | {"lean-version", "lean-path"}
    expected_labels |= {"compile-" + m for m in expected_module_sets[mode]}
    expected_labels |= {part + "-" + m for m in expected_module_sets[mode] if m in NAMES for part in ("kernel", "axioms")}
    if mode == "originals": expected_labels |= {"stage-canonical", "build-canonical"}
    assert set(commands) == expected_labels
    for label, cmd in commands.items():
        assert cmd["exit"] == 0 and cmd["seconds"] >= 0
        assert (directory / (label + ".stdout")).is_file()
        assert (directory / (label + ".stderr")).is_file()
        assert (directory / (label + ".stderr")).read_bytes() == b""
        command_checks.append({"mode": mode, **cmd})
    assert set(receipt["objects"]) == expected_module_sets[mode]
    assert set(receipt["staged_sources"]) == expected_module_sets[mode]
    assert set(receipt["axioms"]) == set(NAMES).intersection(expected_module_sets[mode])
    for relative, source_hash in receipt["sources"].items():
        module = Path(relative).stem
        assert source_hash == inputs[relative]["sha256"] == bindings["sources"][relative]["sha256"]
        immutable = ROOT / "origin-failure" / mode / (module + ".lean")
        old = immutable.read_bytes()
        assert sha(old) == source_hash
        staged = (directory / (module + ".lean")).read_bytes()
        assert sha(staged) == receipt["staged_sources"][module]
        if module == "CoprimeCofactorObstructions":
            assert (directory / "original-sources" / (module + ".lean")).read_bytes() == old
            assert old[5956:5957] == b"!" and old[:5956] + old[5957:] == staged
            assert len(old) == 11839 and len(staged) == 11838
            assert old[:5956].count(b"\n") + 1 == 140
        else:
            assert staged == old
        source_checks[module] = {"original_sha256": source_hash, "staged_sha256": sha(staged), "staged_bytes": len(staged), "matches_original_except_guarded_comment_repair": True}
        compile_command = ["lean", "-j1", *(["-DwarningAsError=true"] if module in NAMES else []), "-o", module + ".olean", module + ".lean"]
        assert commands["compile-" + module]["command"] == compile_command
        assert (directory / ("compile-" + module + ".stdout")).read_bytes() == b""
        obj = receipt["objects"][module]
        assert re.fullmatch(r"[0-9a-f]{64}", obj)
        recorded_objects[module] = {"receipt_sha256": obj, "payload_archived": False, "digest_independently_recomputed": False}
        if module not in NAMES: continue
        original_headers, staged_headers = headers(old.decode()), headers(staged.decode())
        assert original_headers == staged_headers and set(staged_headers) == set(NAMES[module])
        for name, signature in staged_headers.items():
            target_types[mode + ":" + name] = {"module": module, "signature": signature, "signature_sha256": sha(signature.encode()), "unchanged_from_original": True}
        assert commands["kernel-" + module]["command"] == ["leanchecker", "--verbose", module]
        assert (directory / ("kernel-" + module + ".stdout")).read_text().strip() == "replaying " + module
        assert commands["axioms-" + module]["command"] == ["lean", "-j1", "-DwarningAsError=true", "Audit" + module + ".lean"]
        audit_source = (directory / ("Audit" + module + ".lean")).read_text()
        assert audit_source == "import " + module + "\n\n/-! Axiom audit. -/\n\n" + "".join("#print axioms " + n + "\n" for n in NAMES[module])
        output = (directory / ("axioms-" + module + ".stdout")).read_text()
        parsed = {}
        for line in output.splitlines():
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            assert match and match.group(1) not in parsed
            parsed[match.group(1)] = [a.strip() for a in match.group(2).split(",")]
        assert set(parsed) == set(NAMES[module]) and parsed == receipt["axioms"][module]
        assert all(v == FOUNDATIONAL for v in parsed.values())
        audit_checks[mode + ":" + module] = {"targets": parsed, "strict_compile_seconds": commands["compile-" + module]["seconds"], "kernel_seconds": commands["kernel-" + module]["seconds"], "axiom_seconds": commands["axioms-" + module]["seconds"]}
    if mode == "originals":
        local_frozen = load(ROOT / "results/originals/receipt.json")["canonical_sources"]
        remote_frozen = {n.replace("\\", "/"): h for n, h in receipt["canonical_sources"].items()}
        assert remote_frozen == local_frozen and len(remote_frozen) == 9
        actual_files = {str(p.relative_to(directory / "canonical-sources")): p for p in (directory / "canonical-sources").rglob("*.lean")}
        assert set(actual_files) == set(remote_frozen)
        for relative, expected in remote_frozen.items():
            data = actual_files[relative].read_bytes()
            assert sha(data) == expected
            assert data == (ROOT / "results/originals/canonical-sources" / relative).read_bytes()
            canonical_checks[relative] = {"sha256": expected, "bytes": len(data), "matches_prebuild_local_frozen_source": True}
        build_log = (directory / "build-canonical.stdout").read_text()
        assert "Build completed successfully (8996 jobs)." in build_log

assert len(source_checks) == 6 and len(target_types) == 10 and len(command_checks) == 26
joblog = (ROOT / "hosted-success-job-148766085766.log").read_text()
assert archive_hash in joblog and HEAD in joblog and LEAN in joblog
assert "replay.py qr" in joblog and "replay.py originals" in joblog
report = {
    "status": "passed", "audited_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "scope": "Exact hosted replay of both original cofactor files plus the standalone reciprocity source; unchanged mathematical declarations and proof tokens.",
    "run_id": RUN, "job_id": 148766085766, "artifact_id": artifact["id"], "archive_sha256": archive_hash,
    "pins": PINS, "lean_commit": LEAN, "runner_sha256": sha(runner), "workflow_sha256": workflow_hash,
    "command_count": len(command_checks), "all_commands_exit_zero": True,
    "source_checks": source_checks, "canonical_sources": canonical_checks,
    "target_types": target_types, "named_axiom_audits": audit_checks,
    "original_target_count": 9, "standalone_qr_target_count": 1,
    "allowed_axioms": FOUNDATIONAL, "recorded_object_hashes": recorded_objects,
    "commands": command_checks, "artifact_members": members,
    "limitations": [
        "This audit checks the exact hosted raw kernel/compile/axiom receipts; it is not a second local Lean replay.",
        "The hosted packet contains six recorded .olean digests, not native object payloads or facet-presence data; those object digests cannot be recomputed from this ZIP.",
        "No complete Linux original cofactor replay is claimed: local attempt 2 ended with compiler exit 137 before the original targets.",
        "These cofactor lemmas do not close H3, RowsClosed, or any broader full-classification theorem.",
    ],
}
(ROOT / "hosted-success-audit.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: report[k] for k in ("status", "run_id", "artifact_id", "archive_sha256", "command_count", "original_target_count", "standalone_qr_target_count")}, indent=2))
