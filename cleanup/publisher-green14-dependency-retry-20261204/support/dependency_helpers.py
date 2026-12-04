def load_dependency_recovery(math_work, main):
    """Load the individually bound children of the original Green14 signed submission."""
    manifest_path = "verification/oma-publication/dependency-retries.json"
    if not tree(math_work, main, [manifest_path]):
        return None
    plan = repo_json(math_work, main, manifest_path)
    keys = {"schema_version", "submission", "source_batch", "archive_root", "files"}
    archive_root = f"{RECOVERY}/followup/green14"
    if (not isinstance(plan, dict) or set(plan) != keys
            or type(plan["schema_version"]) is not int or plan["schema_version"] != 1
            or plan["submission"] != "7719e93de7a058b756cf5aac" or plan["archive_root"] != archive_root
            or not isinstance(plan["files"], list) or len(plan["files"]) != 73):
        raise ValueError("invalid Green14 dependency recovery manifest")

    batch = plan["source_batch"]
    if (not isinstance(batch, dict) or set(batch) != {"branch", "head", "base", "files"}
            or batch["branch"] != "oma/batch-20261203-041200-c20e"
            or batch["head"] != "3068e3a67b9dc1d8f3383aa8c026fce1603d7a2f"
            or batch["base"] != "f6ec3c6df0c893033ce2e71a42890c0e9ee359bd"
            or not isinstance(batch["files"], dict) or len(batch["files"]) != 76):
        raise ValueError("invalid source batch for Green14 recovery")
    # Bind the complete original inventory, including the three files outside the retry list.
    inventory = json.dumps(batch["files"], sort_keys=True, separators=(",", ":")).encode()
    if sha256(inventory) != "db93a664db32aa062d0fdb31ce5c9d366bff122c78d9a4dd09ab8993fff242af":
        raise ValueError("the original Green14 batch inventory changed")

    text_fields = {"path", "git_blob", "sha256", "source", "receipt", "receipt_sha256", "target", "reason"}
    rows, paths, sequences = [], set(), set()
    for row in plan["files"]:
        if (not isinstance(row, dict) or set(row) != text_fields | {"seq", "prerequisite"}
                or any(not isinstance(row[key], str) for key in text_fields)
                or type(row["seq"]) is not int or row["seq"] < 1):
            raise ValueError("invalid dependency retry entry")
        path = row["path"]
        parent = row["prerequisite"]
        if (path in paths or row["seq"] in sequences or not SOURCE_PATH.fullmatch(path)
                or batch["files"].get(path) != row["git_blob"] or not DIGEST.fullmatch(row["sha256"])
                or not DIGEST.fullmatch(row["receipt_sha256"]) or row["source"] != f"{archive_root}/{path}"
                or not row["receipt"].startswith(f"{archive_root}/receipts/")
                or not isinstance(parent, dict) or set(parent) != {"path", "git_blob"}):
            raise ValueError(f"invalid dependency retry bindings for {path}")
        stem = Path(path).stem
        if path.startswith("reductions/"):
            target, _, revision = stem.rpartition(".")
            if not re.fullmatch(r"R[1-9][0-9]*", revision):
                raise ValueError(f"invalid reduction revision for {path}")
            reason = f"lint: unknown reduction target {target}"
        elif path.startswith("proofs/"):
            target = stem
            reason = None
        else:
            raise ValueError(f"only proofs and reductions may enter dependency recovery: {path}")
        parent_id, _, hypothesis = target.rpartition(".")
        if (not re.fullmatch(r"H[1-9][0-9]*", hypothesis)
                or not re.fullmatch(r"Green14\.W_3_15(?:\.R[1-9][0-9]*\.H[1-9][0-9]*)*\.R[1-9][0-9]*",
                                    parent_id)):
            raise ValueError(f"unrecognized Green14 hypothesis in {path}")
        parent_path = f"reductions/{parent_id}.lean"
        if reason is None:
            reason = f"lint: a step needs its reduction merged first: wait for {parent_path} on main before filing {path}"
        if (row["target"] != target or row["reason"] != reason or parent["path"] != parent_path
                or parent_path not in batch["files"] or parent["git_blob"] != batch["files"][parent_path]):
            raise ValueError(f"incorrect rejected target or canonical prerequisite for {path}")

        candidate = archive_candidate(math_work, main, archive_root, path, row["source"], row["sha256"],
                                      row["receipt"], row["receipt_sha256"])
        raw = candidate["source"]
        expected_blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        verdict = accepted_receipt(git_blob(math_work, main, row["receipt"]), path)
        if expected_blob != row["git_blob"] or verdict.get("prerequisite") != parent_path:
            raise ValueError(f"archived checker inputs disagree with the dependency retry for {path}")
        rows.append({**row, **candidate})
        paths.add(path)
        sequences.add(row["seq"])
    return {**plan, "files": rows}


def dependency_receipt_matches(record, row, plan):
    """Confirm one exact terminal outcome in the live signed submission returned by the site."""
    if (not isinstance(record, dict) or record.get("state") != "live"
            or record.get("id") != plan["submission"] or record.get("handle") != OWNER
            or not isinstance(record.get("manifest"), str) or not isinstance(record.get("signature"), str)
            or not isinstance(record.get("receipts"), list)):
        return False
    signature = record["signature"].strip().splitlines()
    if (len(signature) < 3 or signature[0] != "-----BEGIN SSH SIGNATURE-----"
            or signature[-1] != "-----END SSH SIGNATURE-----"):
        return False
    lines = record["manifest"].splitlines()
    file_prefix = f"file {row['path']} "
    file_line = f"{file_prefix}{row['git_blob']} {row['sha256']}"
    if (lines[:2] != ["lefttosolve submission v1", f"handle {OWNER}"]
            or [line for line in lines if line.startswith(file_prefix)] != [file_line]):
        return False
    matches = []
    for receipt in record["receipts"]:
        if not isinstance(receipt, dict):
            return False
        if receipt.get("seq") == row["seq"] or receipt.get("path") == row["path"]:
            matches.append(receipt)
    if len(matches) != 1:
        return False
    expected = {"seq": row["seq"], "path": row["path"], "gitBlob": row["git_blob"],
                "sha256": row["sha256"], "handle": OWNER, "submission": plan["submission"],
                "state": "rejected", "reason": row["reason"]}
    return type(matches[0].get("seq")) is int and all(matches[0].get(key) == value for key, value in expected.items())


def dependency_parent_current(row, upstream):
    """Check the exact parent and the child's vacancy against the canonical snapshot."""
    child = row["path"]
    parent = row["prerequisite"]
    paths = (parent["path"], child)
    return (not upstream.get("checker_changes") and upstream_paths_known(upstream, paths)
            and not set(paths).intersection(upstream.get("changed_files", ()))
            and upstream["files"].get(parent["path"]) == parent["git_blob"]
            and child not in upstream["files"])
