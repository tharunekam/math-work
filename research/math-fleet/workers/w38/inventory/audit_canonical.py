#!/usr/bin/env python3
"""Read public Git metadata; never execute code from the audited repositories."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import gzip
import json
import os
import platform
import subprocess

BASE = Path(os.environ["GITHUB_WORKSPACE"])
OUT = BASE / "inventory-results"
OUT.mkdir(exist_ok=True)
SOURCE = Path(os.environ["RUNNER_TEMP"]) / "w38-canonical-upstream"
COMMANDS = []

def run(argv, cwd=None):
    proc = subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=180)
    COMMANDS.append({"argv": argv, "cwd": str(cwd) if cwd else None,
                     "exit_status": proc.returncode,
                     "stdout_sha256": hashlib.sha256(proc.stdout.encode()).hexdigest(),
                     "stderr": proc.stderr})
    if proc.returncode:
        raise RuntimeError(f"Command failed with exit {proc.returncode}: {argv!r}")
    return proc.stdout

def write(name, data):
    text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    (OUT / name).write_text(text)
    return hashlib.sha256(text.encode()).hexdigest()

try:
    run(["git", "-c", "credential.helper=", "clone", "--filter=blob:none",
         "--no-checkout", "--depth=1", "--single-branch", "--branch", "main",
         "https://github.com/lefttosolve2/open-math-agents.git", str(SOURCE)])
    commit = run(["git", "rev-parse", "HEAD"], SOURCE).strip()
    proof_tree = run(["git", "rev-parse", "HEAD:proofs"], SOURCE).strip()
    tree_text = run(["git", "ls-tree", "-r", "-z", "HEAD:proofs"], SOURCE)
    entries = []
    for record in tree_text.split("\0"):
        if not record:
            continue
        metadata, path = record.split("\t", 1)
        mode, kind, sha = metadata.split(" ")
        entries.append({"path": path, "mode": mode, "type": kind, "sha": sha})
    ids = sorted(e["path"][:-5] for e in entries
                 if e["type"] == "blob" and e["path"].endswith(".lean"))
    id_set = set(ids)
    assert len(ids) == len(id_set)
    statement_tree_text = run(["git", "ls-tree", "-r", "-z", "HEAD:statements"], SOURCE)
    statement_entries = []
    for record in statement_tree_text.split("\0"):
        if not record:
            continue
        metadata, path = record.split("\t", 1)
        mode, kind, sha = metadata.split(" ")
        statement_entries.append({"path": path, "mode": mode, "type": kind, "sha": sha})
    statement_id_set = {e["path"][:-5] for e in statement_entries
                        if e["type"] == "blob" and e["path"].endswith(".lean")}
    statements_raw = run(["git", "show", "HEAD:data/statements.json"], SOURCE)
    statements = json.loads(statements_raw)
    missing = {key: value for key, value in statements.items() if key not in id_set}
    fork_heads_text = run(["git", "ls-remote", "--heads",
                          "https://github.com/tharunekam/open-math-agents.git"])
    fork_heads = [{"sha": row.split("\t")[0], "ref": row.split("\t")[1]}
                  for row in fork_heads_text.splitlines() if row]
    hashes = {}
    hashes["canonical_proofs.json"] = write("canonical_proofs.json", entries)
    hashes["canonical_ids.json"] = write("canonical_ids.json", ids)
    hashes["unproved_contributed_statements.json"] = write(
        "unproved_contributed_statements.json", missing)
    hashes["submission_fork_heads.json"] = write("submission_fork_heads.json", fork_heads)
    # Catalog metadata is data only. Never import or execute audited repository code.
    catalog_records = []
    catalog_blobs = {}
    for catalog_path in ["data/catalog.json", "data/extra.json", "data/extra2.json",
                         "data/extra3.json.gz"]:
        cp = subprocess.run(["git", "show", "HEAD:" + catalog_path], cwd=SOURCE,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
        COMMANDS.append({"argv": ["git", "show", "HEAD:" + catalog_path],
                         "cwd": str(SOURCE), "exit_status": cp.returncode,
                         "stdout_sha256": hashlib.sha256(cp.stdout).hexdigest(),
                         "stderr": cp.stderr.decode(errors="replace")})
        if cp.returncode:
            raise RuntimeError("Could not read " + catalog_path)
        data_bytes = gzip.decompress(cp.stdout) if catalog_path.endswith(".gz") else cp.stdout
        data = json.loads(data_bytes)
        if isinstance(data, list):
            records = data
        elif isinstance(data, dict) and isinstance(data.get("problems"), list):
            records = data["problems"]
        elif isinstance(data, dict) and isinstance(data.get("rows"), list):
            sources = data.get("sources", [])
            records = []
            for row in data["rows"]:
                if catalog_path == "data/extra3.json.gz":
                    if not isinstance(row, list) or len(row) != 10:
                        raise RuntimeError("Unexpected MathOverflow row")
                    qid, title, fields, tags, score, views, answers, created, author, body = row
                    records.append({"id": "mo-" + str(qid), "title": title,
                                    "source": "MathOverflow (not formalized)",
                                    "kind": "unformalized", "fields": fields, "tags": tags,
                                    "statement": body, "ref": "https://mathoverflow.net/questions/" + str(qid),
                                    "authors": [author] if author else [], "forumPosts": answers,
                                    "score": score, "views": views, "asked": created,
                                    "catalog_path": catalog_path,
                                    "license": "Question text by its MathOverflow author (CC BY-SA); see ref"})
                    continue
                if isinstance(row, dict) and isinstance(row.get("id"), str):
                    records.append(row)
                    continue
                if not isinstance(row, list) or len(row) < 6 or not isinstance(row[0], str):
                    raise RuntimeError("Unexpected packed catalog row: " + catalog_path + " type=" + type(row).__name__ + " sample=" + repr(row)[:500])
                source_label = sources[row[2]] if isinstance(row[2], int) and 0 <= row[2] < len(sources) else None
                records.append({"id": row[0], "title": row[1], "source": source_label,
                                "fields": row[3], "statement": row[4], "ref": row[5],
                                "packed_row": row, "catalog_path": catalog_path})
        elif isinstance(data, dict):
            records = [dict(value, id=key) if isinstance(value, dict)
                       else {"id": key, "value": value} for key, value in data.items()]
        else:
            raise RuntimeError("Unexpected catalog shape: " + catalog_path)
        for record in records:
            if not isinstance(record, dict) or not isinstance(record.get("id"), str):
                raise RuntimeError("Catalog record without a string ID: " + catalog_path)
        catalog_records.extend(records)
        catalog_blobs[catalog_path] = {
            "git_blob": run(["git", "rev-parse", "HEAD:" + catalog_path], SOURCE).strip(),
            "stored_sha256": hashlib.sha256(cp.stdout).hexdigest(), "records": len(records)}
    by_id = {}
    for record in catalog_records:
        by_id.setdefault(record["id"], record)
    noncanonical_catalog = {key: value for key, value in by_id.items() if key not in id_set}
    uncontributed_catalog = {key: value for key, value in noncanonical_catalog.items()
                             if key not in statement_id_set}
    hashes["statement_tree.json"] = write("statement_tree.json", statement_entries)
    hashes["statement_ids.json"] = write("statement_ids.json", sorted(statement_id_set))
    hashes["noncanonical_catalog.json"] = write("noncanonical_catalog.json", noncanonical_catalog)
    hashes["noncanonical_uncontributed_catalog.json"] = write(
        "noncanonical_uncontributed_catalog.json", uncontributed_catalog)
    write("CATALOG_RECEIPT.json", {
        "status": "CATALOG_COMPLETE", "recorded_at": datetime.now(timezone.utc).isoformat(),
        "source_workflow_commit": os.environ["GITHUB_SHA"], "upstream_commit": commit,
        "upstream_proofs_tree": proof_tree, "catalog_blobs": catalog_blobs,
        "canonical_proof_count": len(ids), "actual_statement_file_count": len(statement_id_set), "catalog_records": len(by_id),
        "noncanonical_uncontributed": len(uncontributed_catalog), "output_sha256": dict(hashes),
        "scope": "Candidate filter only. Live status, claims and PR overlap still require review."})
    # The generated metadata cache omits many real statement files. Use Git-tree IDs.
    actual_sources = {e["path"][:-5]: {"file": "statements/" + e["path"], "git_blob": e["sha"]}
                      for e in statement_entries if e["type"] == "blob"
                      and e["path"].endswith(".lean") and e["path"][:-5] in by_id
                      and e["path"][:-5] not in id_set}
    stated_catalog = {key: by_id[key] for key in actual_sources}
    hashes["noncanonical_stated_catalog.json"] = write("noncanonical_stated_catalog.json", stated_catalog)
    # Materialize exact catalog-root files, not unrelated reduction descendants.
    patterns = []
    for value in actual_sources.values():
        relative = Path(value["file"])
        if relative.is_absolute() or ".." in relative.parts or relative.parts[0] != "statements":
            raise RuntimeError("Unsafe statement path in metadata")
        patterns.append("/" + relative.as_posix())
    run(["git", "sparse-checkout", "init", "--no-cone"], SOURCE)
    sparse = SOURCE / ".git" / "info" / "sparse-checkout"
    sparse.write_text("\n".join(sorted(set(patterns))) + "\n")
    run(["git", "-c", "core.hooksPath=/dev/null", "checkout", "--detach", "--force", "HEAD"], SOURCE)
    statement_sources = {}
    for key, value in actual_sources.items():
        relative = Path(value["file"])
        if relative.is_absolute() or ".." in relative.parts or relative.parts[0] != "statements":
            raise RuntimeError("Unsafe statement path in metadata")
        raw = (SOURCE / relative).read_bytes()
        statement_sources[key] = {"path": str(relative), "git_blob": value["git_blob"],
                                  "sha256": hashlib.sha256(raw).hexdigest(),
                                  "content": raw.decode("utf-8")}
    hashes["noncanonical_statement_sources.json"] = write(
        "noncanonical_statement_sources.json", statement_sources)
    overrides = json.loads(run(["git", "show", "HEAD:data/status_overrides.json"], SOURCE))
    hashes["status_overrides.json"] = write("status_overrides.json", overrides)
    summary = {"schema_version": 1,
               "recorded_at": datetime.now(timezone.utc).isoformat(),
               "source_workflow_commit": os.environ["GITHUB_SHA"],
               "upstream_repository": "lefttosolve2/open-math-agents",
               "upstream_commit": commit, "upstream_proofs_tree": proof_tree,
               "statement_blob": run(["git", "rev-parse",
                                      "HEAD:data/statements.json"], SOURCE).strip(),
               "canonical_proof_count": len(ids),
               "catalog_blobs": catalog_blobs,
               "unique_catalog_ids": len(by_id),
               "noncanonical_catalog_ids": len(noncanonical_catalog),
               "noncanonical_uncontributed_catalog_ids": len(uncontributed_catalog),
               "statement_source_count": len(statement_sources),
               "contributed_statement_count": len(statements),
               "actual_statement_file_count": len(statement_id_set),
               "contributed_statements_without_canonical_proof": len(missing),
               "submission_fork_head_count": len(fork_heads),
               "output_sha256": hashes,
               "scope": "Read-only canonical inventory at one exact upstream commit. Missing canonical proof is only a candidate filter, not evidence of no open PR or claim. Uncontributed catalog targets are also filtered against every canonical proof filename. Status overrides are preserved separately for review.",
               "python": platform.python_version(), "status": "PASS"}
    write("INVENTORY_RECEIPT.json", summary)
    print(json.dumps(summary, indent=2))
finally:
    write("COMMANDS.json", COMMANDS)
