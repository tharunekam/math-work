#!/usr/bin/env python3
"""Prepare E601 expectations from existing immutable Git objects, without Lean/network."""
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REPO = ROOT / "work601-pr"
SELECTION = ROOT / "audit2330/e601-selection"
INTEGRATION = ROOT / "audit2330/e601-b239/integration"
SOURCE = "research/lefttosolve/erdos-601/ordinal-quotients-and-intervals"
BASE = "5ccabd17786ad904144c19c607da8bed003b0b14"
CANDIDATE = "df01ae97c719bb50a537574cd864fbdf64811937"
TREE = "04db2202fc267924efa23550cf9a5fc0b875f865"
WORKFLOW = ".github/workflows/erdos601-ordinal-quotients-and-intervals.yml"
spec = importlib.util.spec_from_file_location("receipt_authenticator", HERE / "authenticate-hosted-e601.py")
auth = importlib.util.module_from_spec(spec)
spec.loader.exec_module(auth)


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(REPO), *args],
                                   env={**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"})


def source(commit, path):
    raw = git("show", commit + ":" + path)
    blob = git("rev-parse", commit + ":" + path).decode().strip()
    auth.require(auth.git_hash("blob", raw) == blob, "native source object mismatch: " + path)
    return raw


def binding(raw, **extra):
    return {"git_blob": auth.git_hash("blob", raw), "sha256": auth.sha256(raw), "bytes": len(raw), **extra}


def main():
    output = HERE / "expected.json"
    auth.require(not output.exists(), "expected.json already exists; do not overwrite its run bindings")
    commits = {CANDIDATE, BASE, "281be261ec496f71e689f062e69a2961deef9ca5",
               "5bfa86972206d6a3ac46e065ae04dbdabf09b300", "12e4992bdd671bbcabd7e56ae7d11708edd78d48"}
    commit_bindings = {}
    for commit in sorted(commits):
        raw = git("cat-file", "commit", commit)
        auth.require(auth.git_hash("commit", raw) == commit, "native commit object mismatch")
        commit_bindings[commit] = {"commit_object_sha256": auth.sha256(raw)}
    candidate = git("cat-file", "commit", CANDIDATE)
    header = candidate.split(b"\n\n", 1)[0]
    auth.require(re.findall(rb"(?m)^tree ([0-9a-f]{40})$", header) == [TREE.encode()], "wrong candidate tree")
    auth.require(re.findall(rb"(?m)^parent ([0-9a-f]{40})$", header) == [BASE.encode()], "wrong candidate parent")

    changed_modules = {"BoundedForestUniversality", "PackingSmallBlocks", "CardinalForestUniversality",
                       "ShortComponentReduction", "CountablePointPartitions"}
    changed_paths = {SOURCE + "/" + n + ".lean" for n in changed_modules} | {SOURCE + "/sources.sha256", WORKFLOW}
    diff = set(git("diff-tree", "--no-commit-id", "--name-only", "-r", BASE, CANDIDATE).decode().splitlines())
    auth.require(diff == changed_paths, "candidate changes more or fewer than the reviewed seven files")
    for name in changed_modules:
        path = SOURCE + "/" + name + ".lean"
        before, after = source(BASE, path), source(CANDIDATE, path)
        if name in {"ShortComponentReduction", "CountablePointPartitions"}:
            lines = before.splitlines(keepends=True)
            minimal = b"".join(lines[:2] + [b"import LocallyCountableOrdinals\n"] + lines[2:])
        else:
            old = b":= InvImage.wf key wellFounded_lt"
            auth.require(before.count(old) == 1, "constructor repair is not unique")
            minimal = before.replace(old, ":= ⟨InvImage.wf key wellFounded_lt⟩".encode())
        auth.require(after == minimal, "candidate repair is not the exact reviewed minimal change: " + name)

    checker = source(CANDIDATE, SOURCE + "/check.py")
    auth.require(checker == source(BASE, SOURCE + "/check.py") == (SELECTION / "check.py").read_bytes(), "checker changed")
    auth.require(auth.sha256(checker) == "ef5bbf10d80944c0fbdf52650cf9ac39577d6e62c23d03fc2779e9c06d5475d8", "wrong original checker")
    original_workflow = source(BASE, WORKFLOW)
    source_workflow = source(CANDIDATE, WORKFLOW)
    old_copy = b"IndexedMapColoring.lean,SingularFreeReservoir.lean"
    new_copy = b"IndexedMapColoring.lean,FinitelyEnumeratedColoring.lean,SingularFreeReservoir.lean"
    auth.require(original_workflow.count(old_copy) == 1 and source_workflow == original_workflow.replace(old_copy, new_copy), "source workflow differs beyond the missing copy entry")
    auth.require(source_workflow == (INTEGRATION / "workflow-candidate.yml").read_bytes(), "integration source workflow differs")
    hosted_data = json.loads((INTEGRATION / "hosted-candidate.json").read_text())
    auth.require(hosted_data["candidate"] == {"head": CANDIDATE, "tree": TREE, "parent": BASE,
                  "branch": "verification/erdos601-pr406-sess-20261209-2331-b239"}, "hosted source candidate differs")
    hosted = hosted_data["workflow"].encode()
    source_jobs = source_workflow.decode().split("jobs:\n", 1)[1]
    hosted_jobs = hosted.decode().split("jobs:\n", 1)[1]
    preserve = '''          # Preserve the exact inputs as evidence; the original checker remains unchanged.
          mkdir -p result/sources
          cp stage/*.lean result/sources/
          cp evidence/"$SOURCE"/check.py result/original-check.py
          cp evidence/"$SOURCE"/sources.sha256 result/sources.sha256
          cp evidence/.github/workflows/erdos601-ordinal-quotients-and-intervals.yml result/source-workflow.yml
          cp canonical/proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean result/CanonicalEHM.lean
          git -C evidence cat-file commit "$PROOF_SHA" >result/source-commit-object.txt
          git -C evidence rev-parse "$PROOF_SHA:$SOURCE/check.py" >result/checker-blob.txt
          echo "ef5bbf10d80944c0fbdf52650cf9ac39577d6e62c23d03fc2779e9c06d5475d8  result/original-check.py" | sha256sum --check
'''
    expected_jobs = source_jobs.replace("PROOF_SHA: ${{ github.event.pull_request.head.sha }}", "PROOF_SHA: " + CANDIDATE)
    expected_jobs = expected_jobs.replace("            /research/lefttosolve/oeis-a271648/checker/elan-init.sh\n",
                                        "            /research/lefttosolve/oeis-a271648/checker/elan-init.sh\n            /.github/workflows/erdos601-ordinal-quotients-and-intervals.yml\n")
    expected_jobs = expected_jobs.replace("          # check.py scans every staged source", preserve + "          # check.py scans every staged source")
    expected_jobs = expected_jobs.replace("name: erdos601-quotients-${{ github.run_id }}-${{ github.run_attempt }}", "name: erdos601-b239-${{ github.run_id }}-${{ github.run_attempt }}")
    auth.require(hosted_jobs == expected_jobs, "hosted harness changes a job beyond exact candidate selection and evidence preservation")

    mapping = {}
    main_paths = git("ls-tree", "-r", "--name-only", CANDIDATE, SOURCE + "/").decode().splitlines()
    for path in main_paths:
        if path.endswith(".lean"):
            auth.require(path.count("/") == SOURCE.count("/") + 1, "nested source would not be staged by the original wildcard")
            mapping[Path(path).stem] = (CANDIDATE, path)
    for name in ["Ray", "HomogeneousPairs"]:
        mapping[name] = (CANDIDATE, "research/lefttosolve/erdos-601/verified-ordinal-families/" + name + ".lean")
    groups = [
        ("281be261ec496f71e689f062e69a2961deef9ca5", "research/lefttosolve/erdos-601/point-partitions", ["FiberwiseLex", "ConstantOrderCopy", "HomogeneousOrdinalProducts"]),
        ("5bfa86972206d6a3ac46e065ae04dbdabf09b300", "research/lefttosolve/erdos-601/ordinal-sums-and-set-mappings", ["BoundedFreeReservoir", "BoundedFreeUnion", "BoundedMapFreeSet", "CountableForwardHull", "CountableMapColoring", "CountableMapFreeSet", "HajnalBoundedFreeSet", "IndexedMapColoring", "FinitelyEnumeratedColoring", "SingularFreeReservoir", "SingularFreeRows", "SingularMappingCardinals"]),
        ("12e4992bdd671bbcabd7e56ae7d11708edd78d48", "research/math-fleet/workers/w852/ranked", ["IndexedMapPresentation", "SingularMappingBounds", "SingularMappingDiagonal", "SingularMappingTransport", "WellFoundedColoring"])]
    for commit, prefix, names in groups:
        for name in names:
            auth.require(name not in mapping, "duplicate staged module")
            mapping[name] = (commit, prefix + "/" + name + ".lean")
    auth.require(len(mapping) == 195, "source mapping does not contain 195 modules")
    source_rows = []
    for name, (commit, path) in sorted(mapping.items()):
        raw = source(commit, path)
        code = auth.source_code(raw.decode())
        auth.require(auth.FORBIDDEN.search(code) is None, "forbidden token in candidate " + name)
        audits = auth.AUDITS.findall(code)
        auth.require(len(audits) == len(set(audits)), "duplicate source audit declaration")
        row = binding(raw, module=name, origin={"repository": "tharunekam/math-work", "commit": commit, "path": path},
                      imports=auth.IMPORTS.findall(code), expected_audits=audits)
        old_result = SELECTION / "artifact" / (name + ".json")
        if old_result.exists():
            before = source(BASE, path) if commit == CANDIDATE else raw
            auth.require(json.loads(old_result.read_text())["source_sha256"] == auth.sha256(before), "original source does not match authenticated historical artifact: " + name)
        else:
            auth.require(name == "FinitelyEnumeratedColoring" and row["git_blob"] == "e0c6bc71a41cedc332538340da39082a24eeb91d", "unexpected newly staged prerequisite")
        source_rows.append(row)
    manifest = source(CANDIDATE, SOURCE + "/sources.sha256")
    auth.require(auth.parsed_manifest(manifest) == {r["module"] + ".lean": r["sha256"] for r in source_rows}, "candidate manifest differs from native source objects")
    invocation = [line.strip() for line in source_workflow.decode().splitlines() if line.strip().startswith("python3 -I -u ")]
    auth.require(len(invocation) == 1, "ambiguous checker invocation")
    roots = invocation[0].split("/check.py ", 1)[1].split()
    auth.require(len(roots) == 45 and len(set(roots)) == 45, "wrong root count")
    by_name = {r["module"]: r for r in source_rows}
    seen, visiting = set(), set()
    def visit(name):
        auth.require(name not in visiting, "cyclic expected source graph")
        if name in seen:
            return
        visiting.add(name)
        for dep in by_name[name]["imports"]:
            if dep in by_name:
                visit(dep)
        visiting.remove(name); seen.add(name)
    for root in roots:
        auth.require(by_name[root]["expected_audits"], "requested root has no audit")
        visit(root)
    auth.require(seen == set(mapping), "45 roots do not reach all195 sources")

    donor = (SELECTION / "CanonicalEHM.lean").read_bytes()
    auth.require(auth.sha256(donor) == "e8deff443595e3d23dc152b2392bfc0adcd11ea39ecbf42e931457ce908c3865", "wrong canonical donor")
    installer_path = "research/lefttosolve/oeis-a271648/checker/elan-init.sh"
    installer = source(CANDIDATE, installer_path)
    auth.require(auth.sha256(installer) == "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53", "installer pin changed")
    expected = {
        "status": "PENDING_HOSTED_RESULT", "session": "sess-20261209-2331-b239", "repository": "tharunekam/math-work",
        "candidate_commit": CANDIDATE, "candidate_tree": TREE, "candidate_parent": BASE,
        "harness_commit": None, "harness_branch": "swarm/problem-Erdos601.erdos_601",
        "run_id": None, "run_attempt": None, "job_id": None, "artifact_id": None, "artifact_sha256": None, "artifact_bytes": None,
        "metadata_observations": {"run": None, "jobs": None, "artifact": None},
        "binding_preparation": {"at_utc": datetime.now(timezone.utc).isoformat(), "method": "Read-only native Git commit/tree/blob authentication, exact minimal seven-file diff review, independent manifest/source/graph reconstruction; no Lean execution.", "repository_checkout": str(REPO), "commit_objects": commit_bindings},
        "checker": binding(checker, repository_path=SOURCE + "/check.py"),
        "source_workflow": binding(source_workflow, repository_path=WORKFLOW),
        "source_manifest": binding(manifest, repository_path=SOURCE + "/sources.sha256"),
        "hosted_workflow": binding(hosted, repository_path=".github/workflows/erdos601-b239-exact.yml"),
        "canonical_donor": binding(donor, repository="lefttosolve2/open-math-agents", commit="52009956837f8ded82f9617c63135d1970e70f92", repository_path="proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean", runtime_path="canonical/proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean"),
        "installer": binding(installer, repository_path=installer_path),
        "pins": {"formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53", "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "canonical": "52009956837f8ded82f9617c63135d1970e70f92", "point_prerequisites": "281be261ec496f71e689f062e69a2961deef9ca5", "hajnal_prerequisites": "5bfa86972206d6a3ac46e065ae04dbdabf09b300", "ranked_prerequisites": "12e4992bdd671bbcabd7e56ae7d11708edd78d48", "lean_toolchain": "leanprover/lean4:v4.33.1", "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"},
        "lean_version": (SELECTION / "artifact/lean-version.txt").read_text().strip(),
        "lean_executable": (SELECTION / "artifact/lean-exe.txt").read_text().strip(),
        "lean_path_sha256": auth.sha256((SELECTION / "artifact/lean-path.txt").read_bytes()),
        "stage_path": "/home/runner/work/math-work/math-work/stage", "strict_flags": ["-j1", "-DElab.async=false", "-DwarningAsError=true"],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "roots": roots, "sources": source_rows,
        "required_successful_steps": re.findall(r"^      - name: (.+)$", hosted.decode(), re.M),
        "coverage_note": "No separate leanchecker/kernel replay; objects are compiler-reported hashes only. Raw source inputs are archived and independently compared with this native Git binding inventory.",
        "credits": json.loads((ROOT / "audit2330/e601-b239/lean-repairs/manifest.json").read_text())["credits"]
    }
    output.write_text(json.dumps(expected, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"output": str(output), "status": expected["status"], "sources": len(source_rows), "roots": len(roots),
                      "declaration_audits": sum(len(r["expected_audits"]) for r in source_rows), "sha256": auth.sha256(output.read_bytes())}))


if __name__ == "__main__":
    main()
