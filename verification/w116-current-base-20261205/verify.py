"""Check immutable git inputs, run the unchanged stock checker, and retain its complete output."""
import argparse
import hashlib
import json
import os
import re
import selectors
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent

def check(condition, message):
    if not condition:
        raise ValueError(message)

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, obj):
    Path(path).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, args)])

def oid(repo, name):
    return git(repo, "rev-parse", "--verify", name).decode().strip()

def tree(repo, revision, paths):
    found = {}
    for line in git(repo, "ls-tree", "-z", revision, "--", *paths).split(b"\0"):
        if line:
            meta, path = line.split(b"\t", 1)
            mode, typ, obj = meta.decode().split()
            check(typ == "blob" and mode in {"100644", "100755"}, f"Unexpected file mode for {path!r}")
            found[path.decode()] = (mode, obj)
    return found

def inputs(repo, out, spec, binding):
    base, head = binding["base"], binding["head"]
    rows = spec["items"]
    check(set(rows) == {"reduction", "H1", "H2", "H3", "H4"}, "Need all five checked sources")
    check(oid(repo, "HEAD") == base and oid(repo, "HEAD^{tree}") == binding["base_tree"], "Wrong official base")
    bundle = HERE / "w116-five-files.bundle"
    raw = bundle.read_bytes()
    check(len(raw) == binding["bundle_bytes"] and digest(raw) == binding["bundle_sha256"], "Bundle mismatch")
    listed = git(repo, "bundle", "list-heads", bundle).decode().splitlines()
    check(listed == [head + " " + binding["ref"]], "Unexpected advertised bundle refs")
    # All three pack REF_DELTA bases must be materialized before indexing the thin bundle.
    for obj in (base + "^{tree}", base + ":proofs", base + ":reductions"):
        git(repo, "cat-file", "-p", obj)
    verify = subprocess.run(["git", "-C", str(repo), "bundle", "verify", str(bundle)],
                            capture_output=True, check=False)
    (out / "bundle-verify.log").write_bytes(verify.stdout + verify.stderr)
    check(verify.returncode == 0, "Git rejected the bundle/prerequisite pair")
    imported = git(repo, "bundle", "unbundle", bundle).decode().splitlines()
    check(imported == listed and oid(repo, head + "^{commit}") == head, "Imported the wrong bundle head")
    check(git(repo, "show", "-s", "--format=%P", head).decode().split() == [base], "Not a direct single-parent commit")
    diff = git(repo, "diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", base, head)
    (out / "fork-diff.tsv").write_bytes(diff)
    expected = sorted("A\t" + row["path"] for row in rows.values())
    check(diff.decode().splitlines() == expected, "Submission differs from exactly five additions")
    check(not tree(repo, base, binding["expected_absent"]), "A monitored exact/ancestor target already exists on the base")
    fingerprints = binding["prerequisites"] | binding["checker_inputs"]
    actual = tree(repo, base, list(fingerprints))
    for path, expected_oid in fingerprints.items():
        check(actual.get(path, (None, None))[1] == expected_oid, f"Refresh changed upstream input {path}")
    git(repo, "checkout", "--quiet", "--detach", head)
    check(oid(repo, "HEAD") == head, "Candidate checkout failed")
    candidate_tree = tree(repo, head, [row["path"] for row in rows.values()])
    for row in rows.values():
        path = row["path"]
        data = (repo / path).read_bytes()
        check(candidate_tree.get(path) == ("100644", row["blob"]), f"Changed candidate Git mode/blob {path}")
        check(len(data) == row["bytes"] and digest(data) == row["sha256"], f"Changed materialized source {path}")
    for path in binding["prerequisites"]:
        check((repo / path).is_file(), f"Missing standard-mode prerequisite {path}")
    check(read(repo / "data/catalog.json")["meta"]["upstreamCommit"] == spec["formal_conjectures"],
          "Catalog's Formal Conjectures pin changed; refresh toolchain receipt before checking")
    check(not git(repo, "status", "--porcelain", "--untracked-files=all"), "Submission worktree is not clean")
    write(out / "inputs.json", {"binding": binding, "manifest": spec, "head_tree": oid(repo, "HEAD^{tree}")})

def audit(verdict, row, check_log=b""):
    for key in ("target", "theorem", "type", "imports", "prerequisite", "needsReduction"):
        check(verdict.get(key) == row[key], f"Wrong stock {key}: {verdict.get(key)!r}")
    check(verdict.get("file") == row["path"] and verdict.get("polarity") == "proof", "Wrong item/polarity")
    check(verdict.get("ok") is True and verdict.get("verdict") == "accepted" and not verdict["errors"],
          "Stock checker did not accept")
    check(verdict.get("kind") == "open" and verdict.get("problem") == Path(row["path"]).stem,
          "Stock problem identity mismatch")
    text = verdict["log"]
    check(isinstance(text, str) and len(text) < 6000 and len(text.encode()) != 6000,
          "Stock log reaches its truncation boundary; completeness is unverified")
    diagnostic_text = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", check_log.decode() + "\n" + text)
    check(not re.search(r"(?im)\b(?:warning|error|fatal)(?:\([^()\n]*\)|\[[^\]\n]*\])?:"
                        r"|\bsorryAx\b|failed to create thread", diagnostic_text), "Stock/Lean diagnostics present")
    check(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
          "Unexpected stock acceptance reason")
    marker = re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", text)
    check(len(marker) == 1, "Missing or ambiguous stock axiom-audit nonce")
    report = text[text.index(marker[0]) + len(marker[0]):].strip()
    expected = re.escape("'" + row["theorem"] + "'")
    matches = re.fullmatch(expected + r" depends on axioms:\s*\[([^\]]*)\]", report)
    if matches:
        axioms = sorted(a.strip() for a in matches.group(1).split(",") if a.strip())
    else:
        check(re.fullmatch(expected + " does not depend on any axioms", report), "Unrecognized axiom report")
        axioms = []
    check(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms {axioms}")
    return {"theorem": row["theorem"], "target": row["target"], "reported_axioms": axioms,
            "stock_audit_marker": marker[0], "report": report}

def stock_environment(formal):
    env = {k: v for k, v in os.environ.items() if not k.startswith("OMA_") and k not in {"BASH_ENV", "ENV", "BASH_XTRACEFD", "SHELLOPTS"}}
    env["OMA_FC"] = str(formal)
    return env

def capture(cmd, repo, env, out):
    with (out / "stdout.log").open("wb") as stdout, (out / "stderr.log").open("wb") as stderr, (out / "check.log").open("wb") as combined:
        proc = subprocess.Popen(cmd, cwd=repo, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        with selectors.DefaultSelector() as streams:
            streams.register(proc.stdout, selectors.EVENT_READ, stdout)
            streams.register(proc.stderr, selectors.EVENT_READ, stderr)
            while streams.get_map():
                for key, _ in streams.select():
                    data = os.read(key.fileobj.fileno(), 65536)
                    if data:
                        key.data.write(data)
                        combined.write(data)
                    else:
                        streams.unregister(key.fileobj)
                        key.fileobj.close()
        rc = proc.wait()
    (out / "exit-code.txt").write_text(str(rc) + "\n")
    return rc

# Derived from the pinned W390 supplemental observer. No shell tracing or environment dump.
REPLAY_HOOK = """unset BASH_ENV
w116_diagnostic_dir=$W116_DIAGNOSTIC_DIR
unset W116_DIAGNOSTIC_DIR
w116_capture() {
    local original_status=$1
    trap - EXIT
    if [[ -v MSGS ]]; then printf '%s\\n' "$MSGS" > "$w116_diagnostic_dir/lean-messages.jsonl" || :; fi
    if [[ -v LOG ]]; then printf '%s\\n' "$LOG" > "$w116_diagnostic_dir/lean-diagnostics.log" || :; fi
    if [[ -v RC ]]; then printf '%s\\n' "$RC" > "$w116_diagnostic_dir/lean-exit-code.txt" || :; fi
    if [[ -v AX ]]; then printf '%s\\n' "$AX" > "$w116_diagnostic_dir/axiom-status.txt" || :; fi
    exit "$original_status"
}
trap 'w116_capture "$?"' EXIT
"""

def supplement(repo, formal, out, row, binding):
    check(oid(repo, "HEAD") == binding["head"], "Wrong supplemental candidate")
    check(digest((repo / row["path"]).read_bytes()) == row["sha256"], "Changed supplemental candidate")
    hook = out / "observer.bash"
    hook.write_text(REPLAY_HOOK)
    env = stock_environment(formal)
    env.update(BASH_ENV=str(hook), W116_DIAGNOSTIC_DIR=str(out))
    cmd = ["bash", "tools/check.sh", row["path"], str(out / "verdict.json")]
    rc = capture(cmd, repo, env, out)
    write(out / "diagnostic-replay.json", {"purpose": "supplementary diagnostics only", "command": cmd,
                                          "submission_commit": binding["head"], "source_sha256": row["sha256"],
                                          "stock_replay_exit_code": rc, "observer_sha256": digest(hook.read_bytes())})

def run(repo, formal, out, row, spec, binding):
    input_record = read(out.parent / "inputs.json")
    check(input_record["binding"] == binding and input_record["manifest"] == spec, "Stale input fingerprints")
    check(oid(repo, "HEAD") == binding["head"] and oid(formal, "HEAD") == spec["formal_conjectures"], "Unbound checkout")
    check(oid(formal / ".lake/packages/mathlib", "HEAD") == spec["mathlib"], "Mathlib pin mismatch")
    check((formal / "lean-toolchain").read_text().strip() == spec["lean"], "Toolchain pin mismatch")
    check(digest((formal / "lake-manifest.json").read_bytes()) == spec["formal_manifest_sha256"], "Lake manifest mismatch")
    lean = (out.parent / "lean-version.txt").read_text().strip()
    check(spec["lean_commit"] in lean, "Wrong Lean binary")
    path = row["path"]
    shutil.copyfile(repo / path, out / "candidate.lean")
    check(digest((out / "candidate.lean").read_bytes()) == row["sha256"], "Candidate no longer matches the packet")
    lint = subprocess.run(["python3", "-I", "tools/lint.py", path, "data/catalog.json"],
                          cwd=repo, capture_output=True, check=False)
    (out / "lint.json").write_bytes(lint.stdout)
    (out / "lint-stderr.log").write_bytes(lint.stderr)
    (out / "lint-exit-code.txt").write_text(str(lint.returncode) + "\n")
    env = stock_environment(formal)
    cmd = ["bash", "tools/check.sh", path, str(out / "verdict.json")]
    rc = capture(cmd, repo, env, out)
    record = {"command": cmd, "working_directory": "checker", "mode": "stock filesystem dependency staging",
              "workflow_commit": os.getenv("GITHUB_SHA"), "workflow_run": os.getenv("GITHUB_RUN_ID"),
              "run_attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "submission_commit": binding["head"],
              "base_commit": binding["base"], "source": row, "lean": lean, "formal_conjectures": spec["formal_conjectures"],
              "mathlib": spec["mathlib"], "exit_code": rc,
              "verdict": None, "audit_validation_exit": 1}
    try:
        verdict = read(out / "verdict.json")
        record["verdict"] = verdict
        check(lint.returncode == 0, "Stock static gate failed")
        check(rc == 0, f"Stock checker exited {rc}")
        record["audit"] = audit(verdict, row, (out / "check.log").read_bytes())
        record["audit_validation_exit"] = 0
    except (OSError, ValueError, KeyError, TypeError) as exc:
        record["audit_error"] = str(exc)
        raise
    finally:
        (out / "audit-exit-code.txt").write_text(str(record["audit_validation_exit"]) + "\n")
        record["raw_sha256"] = {p.name: digest(p.read_bytes()) for p in out.iterdir()
                               if p.is_file() and p.name != "receipt.json"}
        write(out / "receipt.json", record)
    print(f"Stock accepted {path} against {binding['base']} with audited target {row['target']}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["inputs", "run", "supplement"])
    parser.add_argument("label", nargs="?", choices=["reduction", "H1", "H2", "H3", "H4"])
    args = parser.parse_args()
    spec, binding = read(HERE / "manifest.json"), read(HERE / "binding.json")
    repo, formal, out = [Path(name).resolve() for name in ("checker", "formal", "results")]
    out.mkdir(exist_ok=True)
    if args.command == "inputs":
        inputs(repo, out, spec, binding)
    else:
        check(args.label, "Supply a stock item label")
        if args.command == "run":
            per = out / args.label
            per.mkdir(exist_ok=True)
            run(repo, formal, per, spec["items"][args.label], spec, binding)
        else:
            per = Path("supplementary-results").resolve() / args.label
            per.mkdir(parents=True, exist_ok=True)
            supplement(repo, formal, per, spec["items"][args.label], binding)
