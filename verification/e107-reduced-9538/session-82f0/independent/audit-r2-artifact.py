#!/usr/bin/env python3
"""Authenticate the original E107 semantic R2 stock artifact; execute no Lean."""
import argparse
import concurrent.futures
import datetime
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import time
import urllib.error
import urllib.request
import zipfile

ARCHIVE_SHA = "483eb436a6a512381d8c72e4f057a7323d3b98835655738d571d57c5a54c1ed6"
SOURCE_SHA = "0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39"
SOURCE_BLOB = "a886cd9b3bd214dbc45461a2d125921943bc177d"
BASE = "e835e266fc82ada5bcbdbb93bc94d1196a792aba"
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
HYPOTHESES = [
    "∀ i : Nat, i < 256 → E107Copy91.Refuted i",
    "∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i",
    "∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i",
    "∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i",
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fingerprint(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}


def fetch(url, limit):
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=45) as response:
                return response.read(limit + 1)
        except urllib.error.HTTPError as error:
            if error.code not in (429, 502, 503) or attempt == 3:
                raise
            time.sleep(min(2 ** (attempt + 1), 8))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--url-file", type=Path,
                        help="Scratch file containing a fresh artifact download URL; never archive it.")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--canonical-repo", type=Path,
                        help="Native Git checkout containing the immutable base; avoids repeated HTTP reads.")
    args = parser.parse_args()
    assert bool(args.archive) != bool(args.url_file)
    data = args.archive.read_bytes() if args.archive else fetch(args.url_file.read_text().strip(), 1043892)
    assert len(data) == 1043892 and sha(data) == ARCHIVE_SHA
    archive = zipfile.ZipFile(io.BytesIO(data))
    assert archive.testzip() is None
    infos = archive.infolist()
    assert len({entry.filename for entry in infos}) == len(infos)
    assert all(not entry.is_dir() for entry in infos)
    files = {entry.filename: archive.read(entry) for entry in infos}
    assert len(files) == 54
    read_json = lambda path: json.loads(files[path])
    pre = read_json("stock/preflight.json")
    post = read_json("stock/final-source-integrity.json")
    config = read_json("stock/config.json")
    assert pre["upstream_base"] == config["upstream_base"] == BASE
    assert pre["bindings"] == post["bindings"]
    for path, binding in pre["bindings"].items():
        assert fingerprint(files["stock/inputs/" + path]) == binding, path
    assert len(pre["bindings"]) == 18
    prefix = "stock/01-semantic-r2/"
    result = read_json(prefix + "result.json")
    verdict = read_json(prefix + "verdict.json")
    assert result["verdict"] == verdict
    assert result["exit_code"] == 0 and files[prefix + "check.exit"] == b"0\n"
    for name, binding in result["raw_artifacts"].items():
        assert fingerprint(files[prefix + name]) == binding, name
    assert len(result["raw_artifacts"]) == 6
    assert verdict["verdict"] == "accepted" and verdict["ok"] is True and not verdict["errors"]
    expected = config["checks"][0]
    assert verdict["target"] == TARGET
    for key in ("type", "target", "theorem", "imports"):
        assert verdict[key] == expected[key], key
    assert verdict["file"] == expected["path"]
    assert verdict["hypotheses"] == HYPOTHESES
    source = files["setup/candidate-inputs/source.lean"]
    assert source == files["stock/inputs/" + verdict["file"]]
    assert len(source) == 322946 and sha(source) == SOURCE_SHA and blob(source) == SOURCE_BLOB
    commit = files["setup/candidate-inputs/commit.raw"]
    commit_sha = hashlib.sha1(b"commit " + str(len(commit)).encode() + b"\0" + commit).hexdigest()
    assert commit_sha == pre["candidate"] == "06d821a4eba14617fc97c0a4ff99a91e55c11420"
    messages = [json.loads(line) for line in files[prefix + "lean-messages.jsonl"].splitlines() if line]
    assert len(messages) == 14
    assert not [entry for entry in messages if entry["severity"] == "error"]
    assert len([entry for entry in messages if entry["severity"] == "warning"]) == 11
    info = [entry["data"] for entry in messages if entry["severity"] == "information"]
    assert len(info) == 3 and "OMA guard: ok" in info
    nonces = [entry for entry in info if re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}", entry)]
    assert len(nonces) == 1 and nonces[0] == result["diagnostic_audit"]["nonce"]
    reports = [entry for entry in info if entry.startswith("'" + expected["theorem"] + "' depends on axioms:")]
    assert len(reports) == 1
    axioms = [entry.strip() for entry in re.search(r"\[([^\]]*)\]", reports[0]).group(1).split(",")]
    assert axioms == ["propext", "Classical.choice", "Quot.sound"]
    assert all(entry in verdict["log"] for entry in info)

    def canonical_binding(item):
        path, expected_binding = item
        raw = fetch("https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + BASE + "/" + path,
                    expected_binding["bytes"])
        observed = fingerprint(raw)
        assert observed == expected_binding, path
        return path, observed

    if args.canonical_repo:
        entries = subprocess.check_output(
            ["git", "ls-tree", "-r", "-z", BASE, "--", *config["trusted_inputs"]],
            cwd=args.canonical_repo)
        observed_blobs = {}
        for entry in entries.split(b"\0"):
            if not entry:
                continue
            metadata, path = entry.split(b"\t", 1)
            mode, kind, object_sha = metadata.decode().split()
            assert mode in ("100644", "100755") and kind == "blob"
            observed_blobs[path.decode()] = object_sha
        assert set(observed_blobs) == set(config["trusted_inputs"])
        for path, binding in config["trusted_inputs"].items():
            assert observed_blobs[path] == binding["git_blob"], path
            assert fingerprint(files["stock/inputs/" + path]) == binding, path
        canonical = config["trusted_inputs"]
        canonical_method = "Actual native Git base-tree blobs matched to rehashed archived bytes"
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            canonical = dict(pool.map(canonical_binding, config["trusted_inputs"].items()))
        canonical_method = "Direct immutable canonical raw-file bytes rehashed"
    assert len(canonical) == 17
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    raw_out = out / "r2-raw"
    raw_out.mkdir(exist_ok=True)
    for name in result["raw_artifacts"]:
        (raw_out / name).write_bytes(files[prefix + name])
    report = {
        "session": "sess-20261211-2255-82f0",
        "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "PASS",
        "verification_kind": "Original hosted stock artifact authentication; no Lean execution",
        "run_id": 48880790579,
        "job_id": 150321477925,
        "artifact_id": 16572577576,
        "archive": {"sha256": sha(data), "bytes": len(data), "member_count": len(files)},
        "source": fingerprint(source),
        "candidate": pre["candidate"],
        "candidate_tree": pre["tree"],
        "upstream_base": BASE,
        "stock_seconds": result["elapsed_seconds"],
        "verdict": verdict,
        "raw_artifacts": result["raw_artifacts"],
        "named_axioms": axioms,
        "warnings": 11,
        "errors": 0,
        "guard_and_nonce_checked": True,
        "canonical_bindings": canonical,
        "canonical_binding_method": canonical_method,
        "pre_post_source_bindings": pre["bindings"],
        "compiler": read_json("setup/compiler.json"),
        "dependencies": read_json("stock/dependencies.json"),
        "archive_members": {name: fingerprint(raw) for name, raw in files.items()},
        "limitations": [
            "This is the earlier exact stock acceptance, not a new Lean check.",
            "All four finite range premises remain explicit; no unconditional H2 is inferred.",
            "Current ownership and filing priority must be refreshed before publication.",
            "No source, workflow, submission branch, or upstream PR is changed by this audit."
        ]
    }
    encoded = json.dumps(report, sort_keys=True, indent=2, ensure_ascii=False).encode() + b"\n"
    (out / "r2-independent-review.json").write_bytes(encoded)
    print(json.dumps({"status": "PASS", "report_sha256": sha(encoded), "report_bytes": len(encoded),
                      "canonical_bindings": len(canonical), "archive_members": len(files),
                      "stock_verdict": verdict["verdict"], "source_sha256": sha(source)}))


if __name__ == "__main__":
    main()
