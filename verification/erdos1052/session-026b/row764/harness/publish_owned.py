#!/usr/bin/env python3
"""Publish only session-owned row764 sources/evidence; never edit peer files or claim success."""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, tarfile
from pathlib import Path

SESSION = "sess-20261214-0607-026b"
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
PACKET = "verification/erdos1052/session-026b/row764"
PROOF = "lemmas/E1052Session026b/Row764"
CLAIM = "h3_ordinary14653_row764_segmented_026b"
GENERATOR_CONTROL_SHA = 'a3af1f011e88c03d53b69361f0d4cac40bea3b2d1761747f2ef101cf3e9a91cd'
CLAIM_COMMIT = '733a8feb231069906739533002955426888c8450'

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(repo, argv, check=True):
    result = subprocess.run(argv, cwd=repo, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.stdout:
        print(result.stdout, end="", flush=True)
    if result.stderr:
        print(result.stderr, end="", flush=True)
    if check:
        require(result.returncode == 0, "Command failed: " + repr(argv))
    return result

def git_text(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()

def assert_current_claim(repo):
    ledger = (repo / "SWARM_STATE.md").read_text()
    target = re.compile(r"(?i)(?:row[ _-]?764(?![0-9])|packet[ _-]?764(?![0-9])|(?<![0-9])14653(?![0-9])|" + re.escape(CLAIM) + r")")
    closed = r"(?:OPEN|PROVED_RELEASED|PROVED|RELEASED|DEAD_END|SUBMITTED|MERGED|READY_FOR_PUBLISH)"
    explicit = re.compile(r"\b(?:CLAIMED\s*\(|" + closed + r"\b)")
    plain = re.compile(r"(?i)^\s*(?:[-*]\s*)?(?:row|packet)[ _-]?764\b\s*(?:[:=|—-]\s*)?(?:CLAIMED\s*\(|" + closed + r"\b)")
    records = []
    for line in ledger.splitlines():
        identifiers = re.findall(r"\bh3_[A-Za-z0-9_]+\b", line)
        if identifiers:
            # An explicit other-row task ID takes precedence over incidental notes.
            if not target.search(identifiers[0]):
                continue
            cells = line.strip().split("|") if line.lstrip().startswith("|") else []
            status_first = re.match(r"^\s*(?:[-*]\s*)?(?:CLAIMED\s*\(|" + closed + r"\b)", line)
            primary = re.search(r"\bh3_[A-Za-z0-9_]+\b", line)
            task_first = re.match(r"\s*`?\s*(?:[:=|—-]\s*)?(?:CLAIMED\s*\(|" + closed + r"\b)",
                                  line[primary.end():])
            table_status = any(re.match(r"^\s*`?(?:CLAIMED\s*\(|" + closed + r"\b)", cell)
                               for cell in cells)
            if explicit.search(line) and (status_first or task_first or table_status):
                records.append(line)
        elif plain.search(line):
            records.append(line)
    require(records, "No explicit current ownership record for exact packet764")
    current = records[-1]
    owners = re.findall(r"\bCLAIMED\s*\(\s*([^,\s()]+)\s*,\s*([^)]*)\)", current)
    identifiers = re.findall(r"\bh3_[A-Za-z0-9_]+\b", current)
    require(identifiers and identifiers[0] == CLAIM and len(owners) == 1 and owners[0][0] == SESSION and owners[0][1].strip(),
            "Latest explicit row764 ownership is not this active exact session claim")
    require(not re.search(r"\b" + closed + r"\b", current),
            "Exact row764 scope has been closed, released or transferred")

def owned_target(repo, relative):
    rel = Path(relative)
    require(not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts,
            "Invalid relative publication path")
    require(relative.startswith(PROOF + "/") or relative.startswith(PACKET + "/"),
            "Unowned publication path")
    target = repo / rel
    require(target.resolve().is_relative_to(repo), "Publication path escapes checkout")
    current = target
    while current != repo:
        require(not current.is_symlink(), "Symlink in publication target ancestry")
        current = current.parent
    return target

def prepare(repo):
    require(not git_text(repo, "status", "--porcelain"), "Publication checkout is not clean")
    require(git_text(repo, "branch", "--show-current") == BRANCH, "Wrong publication branch")
    run(repo, ["git", "config", "user.name", "math-work swarm"])
    run(repo, ["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"])
    run(repo, ["git", "config", "core.hooksPath", "/dev/null"])
    run(repo, ["git", "pull", "--rebase", "origin", BRANCH])
    assert_current_claim(repo)
    run(repo, ["git", "merge-base", "--is-ancestor", CLAIM_COMMIT, "HEAD"])

def copy_new(source, target, repo):
    owned_target(repo, str(target.relative_to(repo)))
    require(source.is_file() and not source.is_symlink(), "Missing or unsafe source: " + str(source))
    if target.exists():
        require(target.is_file() and target.read_bytes() == source.read_bytes(),
                "Refusing to overwrite different existing session file: " + str(target))
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(source.read_bytes())

def publish(repo, paths, message):
    require(paths and len(paths) == len(set(paths)), "Missing or duplicate publication paths")
    for path in paths:
        owned_target(repo, path)
    run(repo, ["git", "add", "--", *paths])
    staged = git_text(repo, "diff", "--cached", "--name-only").splitlines()
    require(set(staged).issubset(set(paths)), "Unexpected staged files")
    if not staged:
        return git_text(repo, "rev-parse", "HEAD")
    run(repo, ["git", "commit", "-m", message])
    for attempt in range(10):
        run(repo, ["git", "pull", "--rebase", "origin", BRANCH])
        assert_current_claim(repo)
        commit = git_text(repo, "rev-parse", "HEAD")
        pushed = run(repo, ["git", "push", "origin", "HEAD:refs/heads/" + BRANCH], check=False)
        if pushed.returncode == 0:
            run(repo, ["git", "fetch", "origin", BRANCH])
            run(repo, ["git", "merge-base", "--is-ancestor", commit, "FETCH_HEAD"])
            return commit
        run(repo, ["git", "fetch", "origin", BRANCH])
        if run(repo, ["git", "merge-base", "--is-ancestor", commit, "FETCH_HEAD"], check=False).returncode == 0:
            return commit
        print("Concurrent branch update; rebasing this isolated publication", attempt + 1, flush=True)
    raise RuntimeError("Ten non-forced publication attempts failed; no force push attempted")

def output(name, value):
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(name + "=" + value + "\n")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--work-root", type=Path, required=True)
    parser.add_argument("--runtime-setup", type=Path, required=True)
    parser.add_argument("--mode", choices=["candidate", "evidence"], required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--attempt", required=True)
    args = parser.parse_args()
    require(re.fullmatch(r"[0-9]+", args.run_id) and re.fullmatch(r"[0-9]+", args.attempt), "Invalid run identity")
    repo, work = args.repository.resolve(), args.work_root.resolve()
    prepare(repo)
    paths = []
    if args.mode == "candidate":
        control_path = Path(__file__).resolve().with_name("generate.py")
        require(sha(control_path) == GENERATOR_CONTROL_SHA, "Reviewed generator control differs")
        spec = importlib.util.spec_from_file_location("row764_publication_cursor_control", control_path)
        require(spec is not None and spec.loader is not None, "Cannot load cursor validator")
        control = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(control)
        trace = control.cursor_data((work / "generation/row764-cursors.json").read_bytes())
        segments = trace["segments"]
        expected = ["Cursors.lean"] + ["Segment%02d.lean" % i for i in range(segments)] + ["Final.lean"]
        emitted = control.unique_json((work / "generation/row764-generated-manifest.json").read_bytes())
        require(emitted["session_id"] == SESSION and emitted["original_manifest_index"] == 764 and
                emitted["segments"] == segments and emitted["segment_fuel"] == 32 and
                emitted["pending_counts"] == [len(c[0]) for c in trace["cursors"]],
                "Generated manifest differs from the full observed cursor trace")
        require([r["path"] for r in emitted["files"]] == ["source/" + PROOF + "/" + n for n in expected],
                "Generated manifest does not list the exact contiguous observed chain")
        for row in emitted["files"]:
            require(sha(work / row["path"]) == row["sha256"], "Generated source digest differs")
        directory = work / "source" / PROOF
        require(sorted(p.name for p in directory.iterdir()) == sorted(expected), "Generated row source inventory differs")
        for name in expected:
            rel = PROOF + "/" + name
            copy_new(directory / name, repo / rel, repo)
            paths.append(rel)
        for name in ["row764-cursors.json", "row764-generated-manifest.json"]:
            rel = PACKET + "/generation/" + name
            copy_new(work / "generation" / name, repo / rel, repo)
            paths.append(rel)
        commit = publish(repo, paths, "[problem-Erdos1052.erdos_1052][" + SESSION +
            "] checkpoint: exact original row764 segmented sources | remaining sorrys: 0; native gate pending")
        record = {"session_id": SESSION, "claim_commit": CLAIM_COMMIT, "source_commit": commit,
                  "workflow_source_commit": os.environ.get("GITHUB_SHA"), "run_id": int(args.run_id),
                  "attempt": int(args.attempt), "status": "CANDIDATE_NATIVE_GATE_PENDING",
                  "files": [{"path": p, "bytes": (repo/p).stat().st_size, "sha256": sha(repo/p)} for p in paths]}
        (work / "candidate-publication.json").write_text(json.dumps(record, indent=2) + "\n")
        output("source_commit", commit)
    else:
        run_path = PACKET + "/runs/" + args.run_id + "-" + args.attempt
        destination = owned_target(repo, run_path)
        require(not destination.exists(), "Refusing to replace an existing evidence run")
        destination.mkdir(parents=True)
        evidence = work / "evidence"
        if evidence.exists():
            for name in ["result.json", "commands.json", "source-manifest.json", "runtime-manifest.json", "SHA256SUMS"]:
                if (evidence / name).is_file():
                    copy_new(evidence / name, destination / name, repo)
        for name in ["candidate-publication.json", "source-manifest.json", "source-origins.json", "manifest-build.json"]:
            if (work / name).is_file():
                copy_new(work / name, destination / ("work-" + name), repo)
        setup = args.runtime_setup.resolve()
        archive = destination / "row764-complete.tar.gz"
        with tarfile.open(archive, "w:gz", compresslevel=6) as out:
            for name in ["evidence", "generation-evidence", "source", "generation"]:
                path = work / name
                if path.exists():
                    out.add(path, arcname=name)
            for name in ["candidate-publication.json", "source-manifest.json", "source-origins.json", "manifest-build.json"]:
                if (work / name).is_file():
                    out.add(work / name, arcname=name)
            for name in ["runtime-setup.json", "setup-commands.json", "logs", "runtime/runtime-manifest.json"]:
                if (setup / name).exists():
                    out.add(setup / name, arcname="runtime-setup/" + name)
        require(archive.stat().st_size < 50 * 1024 * 1024, "Evidence archive exceeds scoped size bound")
        proof_result = json.loads((evidence / "result.json").read_text()) if (evidence / "result.json").is_file() else None
        record = {"session_id": SESSION, "claim_commit": CLAIM_COMMIT, "run_id": int(args.run_id),
                  "attempt": int(args.attempt), "workflow_source_commit": os.environ.get("GITHUB_SHA"),
                  "candidate": json.loads((work/"candidate-publication.json").read_text()) if (work/"candidate-publication.json").exists() else None,
                  "native_status": proof_result.get("status") if proof_result else "NOT_REACHED",
                  "status": "NATIVE_EVIDENCE_PENDING_INDEPENDENT_REVIEW", "root_proved": False,
                  "archive": {"path": archive.name, "bytes": archive.stat().st_size, "sha256": sha(archive)}}
        (destination / "publication-binding.json").write_text(json.dumps(record, indent=2) + "\n")
        paths = [str(p.relative_to(repo)) for p in sorted(destination.rglob("*")) if p.is_file()]
        commit = publish(repo, paths, "[problem-Erdos1052.erdos_1052][" + SESSION +
            "] checkpoint: preserve actual row764 native evidence | remaining sorrys: 0; review pending")
        output("evidence_commit", commit)
    print("ROW764_PUBLICATION " + json.dumps({"mode": args.mode, "commit": commit, "record": record}), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
