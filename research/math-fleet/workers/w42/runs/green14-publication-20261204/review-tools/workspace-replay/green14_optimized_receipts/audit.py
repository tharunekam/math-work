"""Audit an exact hosted Green14 optimized-proof receipt against its independent local packet."""
import argparse
import hashlib
import json
import re
import stat
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

RUNS = {
    "h2": (47424608382, 145361716637, "ec312e259483bd4babd13f1cf1c650cb0a9e177b",
           "c52c314e84d8184e2d7982e3eed20b409975c3652c0ee536cd00cfc6064dc22b"),
    "h3": (47427315584, 145371118604, "e2a6d19c9fd8c7ed934f83a01329c4cda5b45a50",
           "eef06202c6cb6e70509f0969daee37bfbf9e51c9d9e6972c33b6f2d704fd358b"),
    "h4": (47425273504, 145364017559, "c81e64c657beb72571c2ac8610032bcc5aa2d6ae",
           "15acac84771bb75407ad883b31999075590e5cc3ea917e860bbb382d9c87e3c2"),
}
ROOT = Path(__file__).resolve().parents[1]
CANONICAL = "7d709da61b9f54d236127fe217cfd46d6ebdb04f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def audit_nonce(log, theorem):
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    check(bool(markers), "missing audit nonce")
    suffix = log[markers[-1].end():].strip()
    name = re.escape("'" + theorem + "'")
    match = re.fullmatch(name + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", suffix)
    check(match is not None, "no unique, complete final axiom report for the submitted theorem")
    axioms = {v.strip() for v in (match.group(1) or "").split(",") if v.strip()}
    check(axioms <= ALLOWED, "forbidden axiom")
    return markers[-1].group(), sorted(axioms)


def extract_zip(archive, folder):
    with zipfile.ZipFile(archive) as z:
        written = set()
        for member in z.infolist():
            p = PurePosixPath(member.filename)
            check(not p.is_absolute() and ".." not in p.parts and "\\" not in member.filename
                  and not stat.S_ISLNK(member.external_attr >> 16), "unsafe archive member")
            check(member.filename not in written, "duplicate archive member")
            written.add(member.filename)
            z.extract(member, folder)
    inventory = {}
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        d, name = line.split("  ", 1)
        p = PurePosixPath(name)
        check(not p.is_absolute() and ".." not in p.parts and p.as_posix() not in inventory, "invalid manifest path")
        check(re.fullmatch("[a-f0-9]{64}", d) and d == sha(folder / p), "manifest digest differs: " + name)
        inventory[p.as_posix()] = d
    files = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()}
    check(files == set(inventory) | {"SHA256SUMS"}, "manifest inventory differs")
    return inventory


def audit(label):
    run_id, job_id, expected_head, expected_sha = RUNS[label]
    local = Path(__file__).resolve().parent / label
    run, job = read(local / "run.json"), read(local / "job.json")
    check(run["id"] == job["run_id"] == run_id and job["id"] == job_id, "wrong hosted run or job")
    head = run["head_sha"]
    attempt = run["run_attempt"]
    check(head == job["head_sha"] and head == expected_head, "unexpected trigger commit")
    check(run["head_branch"] == "research/math-fleet/w42" and run["event"] == "push", "wrong workflow trigger")
    artifact_list = read(local / "artifacts.json")["artifacts"]
    name = f"green14-{label}-optimized-official-check-{head}-{attempt}"
    matches = [row for row in artifact_list if row["name"] == name]
    check(len(matches) == 1, "missing unique identified run artifact")
    art = matches[0]
    archive = local / "artifact.zip"
    check(archive.stat().st_size == art["size_in_bytes"] and art["digest"] == "sha256:" + sha(archive), "ZIP mismatch")
    check(art["workflow_run"]["id"] == run_id and art["workflow_run"]["head_sha"] == head, "wrong artifact run")
    folder = local / "artifact"
    inventory = extract_zip(archive, folder)
    external = ROOT / f"w42_green14_{label}_optimized_check"
    packet = next(external.rglob("request.json")).parent
    req = read(packet / "request.json")
    for file, source in {"request.json": packet / "request.json", "check.py": packet / "check.py",
                         "workflow.yml": next(external.rglob("*.yml"))}.items():
        check((folder / file).read_bytes() == source.read_bytes(), "driver/workflow/request differs: " + file)
    row, = req["files"]
    expected = row["expected_lint"]
    sub = read(folder / "submission.json")
    summary = read(folder / "summary.json")
    check(sub == {"head": req["clean_head"], "tree": req["clean_tree"], "parent": CANONICAL,
                  "changes": ["A\t" + row["path"]]}, "unclean submission")
    check(summary["evidence_commit"] == head and int(summary["run"]) == run_id and int(summary["attempt"]) == attempt
          and summary["checker_commit"] == req["checker_commit"] == CANONICAL
          and summary["clean_head"] == req["clean_head"] and summary["formal_commit"] == req["formal_commit"],
          "run summary binding differs")
    unit = folder / label
    source = unit / "source.lean"
    raw = source.read_bytes()
    expected_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    check(raw == (packet / "submission.lean").read_bytes() and sha(source) == row["sha256"] == expected_sha
          and len(raw) == row["bytes"] and expected_blob == row["git_blob"], "proof bytes differ")
    repo = ROOT / "w42_green14_wave1_prep/canonical.git"
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])
    inputs = read(folder / "canonical-inputs-before.json")
    check(inputs == read(folder / "canonical-inputs-after.json"), "canonical inputs changed")
    baseline = ROOT / "green14_h2_failed_47415147622/artifact"
    check(inputs == read(baseline / "canonical-inputs-before.json"), "unexpected canonical input inventory or bytes")
    check(read(folder / "canonical-trees.json") == read(baseline / "canonical-trees.json"),
          "canonical tree inventory differs")
    for item in inputs:
        target = item["path"]
        check(git("rev-parse", CANONICAL + ":" + target).decode().strip() == item["git_blob"], target)
    check((folder / "canonical-check.sh").read_bytes() == git("show", CANONICAL + ":tools/check.sh"),
          "changed official checker")
    check(sha(folder / "canonical-parent.lean") == req["parent"]["sha256"], "wrong parent")
    runtime = read(folder / "runtime-before.json")
    check(runtime == read(folder / "runtime-after.json")
          == {"formal_commit": req["formal_commit"], "lake_manifest_sha256": req["runtime"]["lake_manifest_sha256"],
              "packages": req["runtime"]["packages"]}, "different runtime")
    check(req["runtime"]["lean_compiler_commit"] in read(folder / "compiler.json")["version"], "compiler mismatch")
    policy = read(unit / "checker-policy.json")
    check(policy["OMA_variables"] == {"OMA_FC": f"/home/runner/work/math-work/math-work/formal-{label}"}
          and policy["outer_process_watchdog_seconds"] == 3150
          and policy["canonical_check_sh_sha256"] == sha(folder / "canonical-check.sh"), "checker policy differs")
    verdict, lint = read(unit / "verdict.json"), read(unit / "lint.stdout.log")
    inv = read(unit / "official-check.invocation.json")
    lint_inv = read(unit / "lint.invocation.json")
    check(all(lint[k] == v and verdict[k] == v for k, v in expected.items()) and lint["ok"] and not lint["errors"],
          "target/linter mismatch")
    check(lint_inv["exit_code"] == 0 and not lint_inv["timed_out"] and lint_inv["argv"]
          == ["python3", "-I", "tools/lint.py", row["path"], "data/catalog.json"], "lint invocation mismatch")
    check(inv["argv"] == ["bash", "tools/check.sh", row["path"],
                          f"/home/runner/work/math-work/math-work/results/{label}/verdict.json"]
          and inv["cwd"] == lint_inv["cwd"] == "/home/runner/work/math-work/math-work/checker"
          and not inv["timed_out"], "official invocation mismatch or outer watchdog")
    status = verdict["verdict"]
    item = read(unit / "summary.json")
    check(summary["files"] == [item] and item["path"] == row["path"] and item["sha256"] == expected_sha
          and item["verdict"] == status and item["verdict_sha256"] == sha(unit / "verdict.json")
          and item["official_check_exit"] == inv["exit_code"], "driver summary mismatch")
    nonce, axioms = None, None
    if status == "accepted":
        check(inv["exit_code"] == 0 and summary["official_checked"] and item["accepted"]
              and verdict["polarity"] == "proof" and verdict["kind"] == "known" and verdict["reason"]
              == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "acceptance mismatch")
        nonce, axioms = audit_nonce(verdict["log"], expected["theorem"])
        check(axioms == item["axioms"] and runtime == read(unit / "runtime-after.json"), "accepted audit mismatch")
    else:
        check(status in {"rejected", "fault"} and inv["exit_code"] != 0
              and not item["accepted"] and not summary["official_checked"], "nonacceptance mismatch")
    result = {"run": run_id, "job": job_id, "attempt": attempt, "artifact": art["id"], "archive_sha256": sha(archive),
              "verified_manifest_entries": len(inventory), "evidence_commit": head, "canonical": CANONICAL,
              "clean_commit": req["clean_head"], "clean_tree": req["clean_tree"], "target": expected["target"],
              "source_sha256": expected_sha, "git_blob": expected_blob, "official_verdict": status,
              "reason": verdict["reason"], "verdict_sha256": sha(unit / "verdict.json"), "audit_nonce": nonce,
              "axioms": axioms, "invocation": inv, "policy": policy, "canonical_inputs": len(inputs)}
    (local / "audited-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=RUNS)
    audit(parser.parse_args().label)
