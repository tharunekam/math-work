#!/usr/bin/env python3
"""Assemble the reviewed local evidence checkpoint; perform no remote action."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
from urllib.parse import parse_qsl, urlsplit

R = Path(__file__).resolve().parent.parent
P = R / "a267861_publication"
OWNER = "tharunekam/open-math-agents"
WORKER = "research/math-fleet/workers/w08/"
RUN = WORKER + "runs/20261130T0851Z/"
PREFIX = RUN + "a267861/"
W3 = "95cd0a5e3a8840e811aaa9efec960f58e4f335ab"
S = "5da563a78bda37670a3f61af7d41efb95687aa82"
PROOF_SHA = "ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd"
REQUEST_SHA = "84796a85c4d13e96ccc71954ed46100ced7ffb7ba03103e643b8d5e3b4881e87"
DRIVER_SHA = "776a479bf58b235f2a89d1c0c6e057d0fa473b6875bfd05456f881f79b01b45b"
WORKFLOW_SHA = "ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90"
CORE = {
    WORKER + "finite-verifier/verify_request.py": "same_blob_as_W3",
    WORKER + "finite-verifier/request.json": "same_blob_as_W3",
    WORKER + "STATE.json": "authorized_state_update",
}
COMPLETION_INPUTS = {
    "a343411_completion_publish/CONTENT_ENTRIES.json": "d2c0b426b41eafbd4992ed838dbf0f4251b7d34d9fb6a3121c572add726ef89d",
    "a352632_completion_publish/CONTENT_ENTRIES.json": "deb0ce396ad64ed6adff3c7aa9030664c80db0620963b677bdce1bac52b48b9a",
}
COMPLETION_PREFIXES = (
    RUN + "a343411/accepted-pr124/",
    RUN + "a352632/accepted-pr125/",
    RUN + "common-pr-auditor/",
)
SAFE_BASE64_PATHS = {
    COMPLETION_PREFIXES[0] + "artifact.zip.base64",
    COMPLETION_PREFIXES[1] + "artifact.zip.base64",
}
SECRET = re.compile(
    r"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|"
    r"Bearer\s+[A-Za-z0-9._~-]{20,}|AKIA[A-Z0-9]{16}|"
    r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----)"
)
URL = re.compile(r"https?://[^\s<>\"'`]+")


def raw(local):
    return (R / local).read_bytes()


def sha(value):
    return hashlib.sha256(value).hexdigest()


def obj(local):
    return json.loads(raw(local))


def write_json(name, value):
    data = (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    (P / name).write_bytes(data)


def main():
    binding = obj("a267861_review/REQUEST_BINDING.json")
    review = obj("a267861_review/REVIEW.json")
    adapter_review = obj("a267861_verification_review/ADAPTER_REVIEW.json")
    assert binding["verdict"] == "PASS_NARROW_SOURCE_REQUEST_BINDING"
    assert review["verdict"] == "PASS_EXACT_FINITE_SOURCE_ARITHMETIC_GUARD_AND_STATIC_LINT_EVIDENCE"
    assert adapter_review["verdict"] == "pass"
    assert not binding["material_findings"] and not adapter_review["material_findings"]
    assert sha(raw("a267861_finite/proof.lean")) == PROOF_SHA == binding["proof_sha256"]
    assert sha(raw("a267861_publication/request.json")) == REQUEST_SHA == binding["request_sha256"]
    assert sha(raw("a267861_verification/verify_request.py")) == DRIVER_SHA == binding["adapter_sha256"]
    assert binding["proof_source_commit_S"] == S
    assert binding["source_review_sha256"] == sha(raw("a267861_review/REVIEW.json"))
    assert binding["source_identity_record_sha256"] == sha(raw("a267861_publication/PROOF_SOURCE_IDENTITY.json"))
    assert adapter_review["adapter_bindings_sha256"] == sha(raw("a267861_verification/ADAPTER_BINDINGS.json"))
    assert adapter_review["patch_sha256"] == sha(raw("a267861_verification/EXACT_DELTA.patch"))
    assert sha(raw("w08_finite_verification/math-fleet-w08-finite-verify.yml")) == WORKFLOW_SHA
    state = obj("a267861_publication/STATE.requested.json")
    assert state["active_target"] == "oeis-a267861.R1.H1"
    assert state["evidence"]["independent_request_binding"] == "passed"
    assert state["evidence"]["actual_lean_verdict"] == state["evidence"]["official_checker_verdict"] == "pending"
    assert state["verification_request"]["workflow_commit_W"] == W3
    assert state["verification_request"]["actual_run"]["run_id"] == 46409554062

    entries = []
    sources = {}

    def add(local, remote):
        content = raw(local).decode("utf-8")
        entries.append({"path": remote, "mode": "100644", "type": "blob", "content": content})
        sources[remote] = local

    add("a267861_verification/verify_request.py", WORKER + "finite-verifier/verify_request.py")
    add("a267861_publication/request.json", WORKER + "finite-verifier/request.json")
    add("a267861_publication/STATE.requested.json", WORKER + "STATE.json")
    groups = [
        ("a267861_finite", "proof/", ["proof.lean", "witnesses.json", "generate.py", "GENERATION.json", "literal_guard.lean.txt", "pinned_reduction.lean", "pinned_statement.lean", "SOURCE_IDENTITY.json", "ORDINARY_PROOF.md", "LINT.json", "LINT_BINDING.json", "run_static_lint.py"]),
        ("a267861_review", "review/", ["REVIEW.md", "REVIEW.json", "verify_candidate.py", "independent_enumeration.py", "INDEPENDENT_ENUMERATION.json", "CANDIDATE_CHECK.json", "REQUEST_BINDING.md", "REQUEST_BINDING.json"]),
        ("a267861_reconciliation", "admission/", ["ADMISSION.md", "ADMISSION.json", "REDUCTION.lean", "STATEMENT.lean", "FINDINGS.md", "FINDINGS.json", "LOCAL_TREE_EVIDENCE.json", "FRESH_FINDINGS.md", "FRESH_RETRIEVAL_BINDINGS.json", "RESUMED_RETRIEVAL_BINDINGS.json", "SHA256SUMS.json", "CLAIM_BOUNDARY_REFRESH.json", "CLAIM_BOUNDARY_REFRESH_2.json"]),
        ("a267861_verification", "verification/", ["verify_request.py", "verify_artifact.py", "verify_pr_artifact.py", "prepare_variants.py", "EXACT_DELTA.patch", "ADAPTER_BINDINGS.json"]),
        ("a267861_verification_review", "verification/review/", ["ADAPTER_REVIEW.md", "ADAPTER_REVIEW.json"]),
        ("a267861_publication", "", ["PROOF_SOURCE_IDENTITY.json", "REQUEST_SCHEMA_VALIDATION.json", "SOURCE_BASE_REFRESH.json", "request.json", "prepare_request.py", "STATE_BINDING_UPDATE.json", "README.md", "package_request.py"]),
    ]
    for local_dir, suffix, names in groups:
        for name in names:
            add(local_dir + "/" + name, PREFIX + suffix + name)

    completion_count = 0
    for local, expected_sha in COMPLETION_INPUTS.items():
        assert sha(raw(local)) == expected_sha
        supplied = obj(local)
        for entry in supplied:
            assert entry["path"].startswith(COMPLETION_PREFIXES)
            entries.append(entry)
            sources[entry["path"]] = local
        completion_count += len(supplied)
    assert completion_count == 36

    bindings = {
        "schema_version": 1, "repository": OWNER,
        "operation": "append_evidence_after_existing_request_W3_with_worker_state_update",
        "expected_worker_parent_commit": W3,
        "previous_full_evidence_commit": "a5e8ab4fb43a4656de75b26a383d31e4f24c4f3c",
        "proof_source_commit_S": S, "request_producing_commit_W3": W3,
        "actual_run": state["verification_request"]["actual_run"],
        "actual_lean_acceptance": "pending", "parent_conjecture_closed": False,
        "driver_sha256": DRIVER_SHA, "request_sha256": REQUEST_SHA,
        "workflow_sha256": WORKFLOW_SHA, "workflow_mutation_included": False,
        "stable_driver_request_identical_to_W3": True,
        "archive_prefix_absence_binding": "Controller verified all four archive prefixes absent at E and preserved absent by the small W3 push.",
        "completion_entry_count": completion_count,
        "completion_entries_preserved_unchanged": True,
        "completion_input_sha256": COMPLETION_INPUTS,
        "request_binding_review_sha256": sha(raw("a267861_review/REQUEST_BINDING.json")),
        "adapter_review_sha256": sha(raw("a267861_verification_review/ADAPTER_REVIEW.json")),
        "state_update_binding_sha256": sha(raw("a267861_publication/STATE_BINDING_UPDATE.json")),
        "remote_actions_performed_by_packager": False,
    }
    write_json("PACKAGE_BINDINGS.json", bindings)
    add("a267861_publication/PACKAGE_BINDINGS.json", PREFIX + "PACKAGE_BINDINGS.json")

    seen = set()
    records = []
    for entry in entries:
        path, content = entry["path"], entry["content"]
        assert set(entry) == {"path", "mode", "type", "content"}
        assert entry["mode"] == "100644" and entry["type"] == "blob"
        assert isinstance(content, str) and "\x00" not in content
        assert path not in seen and not PurePosixPath(path).is_absolute() and ".." not in PurePosixPath(path).parts
        seen.add(path)
        assert path in CORE or path.startswith((PREFIX,) + COMPLETION_PREFIXES)
        assert not path.endswith(".zip")
        if path.endswith(".zip.base64"):
            assert path in SAFE_BASE64_PATHS
        assert not SECRET.search(content), "Secret-like token in " + path
        for url in URL.findall(content):
            keys = {key.lower() for key, value in parse_qsl(urlsplit(url.rstrip(").,;")).query)}
            assert not keys.intersection({"sig", "signature", "x-amz-signature", "x-goog-signature", "access_token", "token", "jwt"}), "Temporary/token URL in " + path
            assert not ("oaiusercontent.com" in url or "blob.core.windows.net" in url and "?" in url), "Temporary download URL in " + path
        data = content.encode("utf-8")
        records.append({"path": path, "local_source": sources[path], "mode": "100644", "bytes": len(data), "sha256": sha(data), "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(), "disposition": CORE.get(path, "append_only")})
    allow = {
        "schema_version": 1, "repository": OWNER,
        "expected_worker_parent_commit": W3,
        "request_producing_commit_W3": W3,
        "files": records, "self_excluded": True,
        "self_path": PREFIX + "PUBLICATION_ALLOWLIST.json",
        "duplicate_paths": 0, "secret_or_temporary_url_findings": [],
        "safe_base64_archive_paths": sorted(SAFE_BASE64_PATHS),
        "workflow_mutation_included": False,
    }
    write_json("PUBLICATION_ALLOWLIST.json", allow)
    add("a267861_publication/PUBLICATION_ALLOWLIST.json", PREFIX + "PUBLICATION_ALLOWLIST.json")
    assert len({entry["path"] for entry in entries}) == len(entries)
    write_json("CONTENT_ENTRIES.json", entries)
    print(json.dumps({"entries": len(entries), "completion_entries": completion_count, "expected_worker_parent_commit": W3, "content_entries_bytes": len(raw("a267861_publication/CONTENT_ENTRIES.json")), "content_entries_sha256": sha(raw("a267861_publication/CONTENT_ENTRIES.json")), "allowlist_sha256": sha(raw("a267861_publication/PUBLICATION_ALLOWLIST.json")), "remote_actions": False}, indent=2))


if __name__ == "__main__":
    main()
