"""Read back the eight subsequent historical upstream proof landings."""

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import zipfile


HERE = Path(__file__).resolve().parent
PRS = {175984, 175991, 175992, 175994, 176076, 176280, 176311, 176383}
UPSTREAM = "lefttosolve2/open-math-agents"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_id(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def commit(row, field, expected):
    raw = base64.b64decode(row["commit_objects_base64"][field], validate=True)
    check(git_id("commit", raw) == expected, f"{field} Git commit hash")
    header, message = raw.decode().split("\n\n", 1)
    pairs = [line.split(" ", 1) for line in header.splitlines() if not line.startswith(" ")]
    return pairs, message.splitlines()[0]


def person(headers, key):
    value, = [value for field, value in headers if field == key]
    name, suffix = value.rsplit(" <", 1)
    stamp = datetime.fromtimestamp(int(suffix.rsplit(" ", 2)[1]), timezone.utc)
    return name, stamp


def verify_row(r):
    n, head, merge = r["number"], r["submitted_head"], r["canonical_merge"]
    path, target, p, i, a = r["proof_path"], r["target_id"], r["pull"], r["issue"], r["checker"]
    check(path == f"proofs/{target}.lean" and "/" not in target, "proof path")
    check(r["pr_url"] == f"https://github.com/{UPSTREAM}/pull/{n}", "PR URL")
    check(i["url"] == f"https://api.github.com/repos/{UPSTREAM}/issues/{n}" and i["id"] > 0, "issue URL or ID")
    check(p["state"] == i["state"] == "closed" and p["merged"] is True, "observed PR and issue states")
    check(p["closed_at"] == i["closed_at"] and p["merged_at"] and p["reported_merge_sha"] == merge, "GitHub merge")
    check(p["changed_files"] == 1 and r["submitted_by"] == "tharunekam" and r["source_repository"] == "tharunekam/open-math-agents", "filing metadata")
    head_info, _ = commit(r, "head", head)
    merge_info, subject = commit(r, "merge", merge)
    check(person(head_info, "author")[0] == r["git_author"], "submitted Git author")
    name, when = person(merge_info, "committer")
    check(name == r["merge_committer"] and when == datetime.fromisoformat(r["canonical_commit_time"]), "merge committer or timestamp")
    check([v for k, v in merge_info if k == "parent"] == [r["first_parent"], head], "merge parents")
    check(subject == f"{target} (#{n})", "merge subject")

    blob = r["proof_blob"]
    check(blob["submitted_head"] == blob["canonical_merge"] == blob["main_snapshot"], "recorded blob equality")
    check(re.fullmatch(r"[0-9a-f]{40}", blob["main_snapshot"]) and blob["pre_merge_first_parent"] is None, "added file")
    check(re.fullmatch(r"[0-9a-f]{64}", blob["sha256"]) and blob["bytes"] > 0, "recorded proof digest")
    check(r["first_parent_distance_from_snapshot"] >= 0, "first-parent distance")

    raw_zip = base64.b64decode(a["zip_base64"], validate=True)
    check(a["url"] == f"https://api.github.com/repos/{UPSTREAM}/actions/artifacts/{a['artifact_id']}" and a["workflow_head"] == head, "artifact provenance")
    check(len(raw_zip) == a["archive_size"] and sha256(raw_zip) == a["archive_sha256"], "published checker ZIP digest")
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as archive:
        check(sorted(archive.namelist()) == ["pr.txt", "verdict.json"] and a["verdict_path"] == "verdict.json", "checker ZIP members")
        check(archive.read("pr.txt").decode().strip() == str(n), "checker archive PR number")
        raw_verdict = archive.read(a["verdict_path"])
    check(sha256(raw_verdict) == a["verdict_sha256"], "verdict digest")
    v = json.loads(raw_verdict)
    check(v["ok"] is True and v["verdict"] == "accepted" and v["errors"] == [], "accepted kernel verdict")
    check(v["file"] == path and v["problem"] == target and v["theorem"] == a["theorem"] == "OMA.solution", "theorem and path")
    check(v["type"] == a["submission_type"] and v["target"] == a["target"], "filing type and exact target")
    traces = re.findall(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\]$", v["log"], re.MULTILINE)
    check(traces and all({v.strip() for v in t.split(",")} == STANDARD_AXIOMS for t in traces), "kernel axiom trace")


def verify(report, previous):
    check(report["schema"] == 1 and report["repository"] == UPSTREAM and report["base_branch"] == "main", "archive scope")
    check(sha256(previous) == report["previous_pr_metadata_sha256"], "original archive digest")
    prior = [r["pr"] for r in json.loads(previous)]
    rows = report["records"]
    check(len(prior) == len(set(prior)) == 72 and not set(prior) & PRS, "original archive or overlap")
    check(len(rows) == 8 and {r["number"] for r in rows} == PRS, "eight PRs")
    for key in ["submitted_head", "canonical_merge", "proof_path"]:
        check(len({r[key] for r in rows}) == len(rows), f"distinct {key}")
    for key in ["run_id", "artifact_id", "archive_sha256"]:
        check(len({r["checker"][key] for r in rows}) == len(rows), f"distinct {key}")
    for row in rows:
        try:
            verify_row(row)
        except (KeyError, ValueError, OSError) as exc:
            raise ValueError(f"#{row['number']}: {exc}") from exc
    print("8 original checker ZIPs accepted, 8 canonical merges, 8 GitHub merges, 80 distinct archived PRs.")


def verify_checkout(report, checkout):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(checkout), *args])

    rows, snapshot = report["records"], report["main_snapshot"]
    count = 1 + max(r["first_parent_distance_from_snapshot"] for r in rows)
    history = git("rev-list", "--first-parent", f"--max-count={count}", snapshot).decode().splitlines()
    for r in rows:
        n, path, merge = r["number"], r["proof_path"], r["canonical_merge"]
        check(history[r["first_parent_distance_from_snapshot"]] == merge, f"#{n} canonical ancestry")
        delta = git("diff-tree", "-r", "--no-commit-id", "--no-renames", "--name-status", r["first_parent"], merge)
        check(delta.decode().splitlines() == [f"A\t{path}"], f"#{n} exact single-file addition")
        blob = r["proof_blob"]
        for revision, key in [(r["submitted_head"], "submitted_head"), (merge, "canonical_merge"), (snapshot, "main_snapshot")]:
            check(git("rev-parse", f"{revision}:{path}").decode().strip() == blob[key], f"#{n} path at {revision}")
        data = git("cat-file", "blob", blob["submitted_head"])
        check(git_id("blob", data) == blob["submitted_head"] and len(data) == blob["bytes"] and sha256(data) == blob["sha256"], f"#{n} exact proof bytes")
    print(f"8 canonical first-parent merges, single-file additions and exact proof blobs verified against {snapshot}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-dir", type=Path, help="optional upstream clone containing the archived objects")
    args = parser.parse_args()
    report = json.loads((HERE / "additional-eight-landings.json").read_bytes())
    verify(report, (HERE / "prior-merged-pr-metadata.json").read_bytes())
    if args.git_dir:
        verify_checkout(report, args.git_dir)
