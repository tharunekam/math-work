"""Local adversarial checks of the draft's Git binding; no Lean/checker execution."""
from __future__ import annotations
import ast
import hashlib
import json
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
DRIVER = HERE / "check-publication-replay-draft.py"
parsed = ast.parse(DRIVER.read_text())
keep = []
for node in parsed.body:
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        keep.append(node)
    elif isinstance(node, ast.FunctionDef) and node.name in {"digest", "git_text", "submission_snapshot"}:
        keep.append(node)
    elif isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id in {"replay_keys", "submission_replay"} for t in node.targets):
        keep.append(node)
    elif isinstance(node, ast.If) and isinstance(node.test, ast.Name) and node.test.id == "submission_replay" and node.lineno < 50:
        keep.append(node)
binding = compile(ast.Module(body=keep, type_ignores=[]), str(DRIVER), "exec")

def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, stderr=subprocess.PIPE, text=True).strip()

def bind_head(manifest, repo, result):
    manifest["submission_commit"] = git(repo, "rev-parse", "HEAD")
    manifest["expected_clean_tree"] = git(repo, "rev-parse", "HEAD^{tree}")
    for name, ref in (("tested-commit", "HEAD"), ("tested-tree", "HEAD^{tree}"), ("proof-blob", "HEAD:proofs/Toy.lean")):
        (result / name).write_text(git(repo, "rev-parse", ref) + "\n")

def run_case(name, modify=None, should_fail=False):
    with tempfile.TemporaryDirectory(prefix="publication-binding-", dir=HERE) as directory:
        root = pathlib.Path(directory)
        repo, evidence, result = root / "checker", root / "evidence", root / "results"
        for p in (repo, evidence, result):
            p.mkdir()
        git(repo, "init", "-q", "--initial-branch=main")
        git(repo, "config", "user.name", "Binding fixture")
        git(repo, "config", "user.email", "fixture@example.invalid")
        (repo / "tools").mkdir()
        (repo / "data").mkdir()
        (repo / "tools/check.sh").write_text("# canonical binding fixture; never executed\n")
        (repo / "tools/extra.py").write_text("# another canonical tracked tool\n")
        (repo / "data/catalog.json").write_text("{}\n")
        git(repo, "add", ".")
        git(repo, "commit", "-qm", "canonical fixture")
        base = git(repo, "rev-parse", "HEAD")
        proof = b"import Init\nexample : True := True.intro\n"
        (repo / "proofs").mkdir()
        (repo / "proofs/Toy.lean").write_bytes(proof)
        (evidence / "candidate.lean").write_bytes(proof)
        (result / "submission.lean").write_bytes(proof)
        git(repo, "add", "proofs/Toy.lean")
        git(repo, "commit", "-qm", "one proof fixture")
        manifest = {"submission_repository": "tharunekam/open-math-agents", "upstream_base": base,
                    "candidate_path": "candidate.lean", "candidate_bytes": len(proof),
                    "candidate_sha256": hashlib.sha256(proof).hexdigest(),
                    "candidate_git_blob": git(repo, "rev-parse", "HEAD:proofs/Toy.lean")}
        bind_head(manifest, repo, result)
        if modify:
            modify(manifest, repo, evidence, result)
        ns = {"manifest": manifest, "checker": repo, "evidence": evidence, "result": result, "target": "proofs/Toy.lean"}
        error = None
        try:
            exec(binding, ns)
            before = ns["submission_snapshot"]("before")
            after = ns["submission_snapshot"]("after")
            assert before == after
        except (AssertionError, subprocess.CalledProcessError) as exc:
            error = type(exc).__name__ + ": " + str(exc)
        assert bool(error) == should_fail, (name, should_fail, error)
        return {"name": name, "expected": "reject" if should_fail else "accept", "passed": True, "rejection": error}

def extra_committed_file(m, repo, evidence, result):
    (repo / "extra.txt").write_text("unexpected extra change\n")
    git(repo, "add", "extra.txt")
    git(repo, "commit", "--amend", "-qm", "extra change fixture")
    bind_head(m, repo, result)

def merge_parent(m, repo, evidence, result):
    other = git(repo, "commit-tree", git(repo, "rev-parse", m["upstream_base"] + "^{tree}"), "-m", "other fixture parent")
    merge = git(repo, "commit-tree", git(repo, "rev-parse", "HEAD^{tree}"), "-p", m["upstream_base"], "-p", other, "-m", "two parents fixture")
    git(repo, "reset", "--hard", merge)
    bind_head(m, repo, result)

def shallow_sparse_checkout(m, repo, evidence, result):
    original = repo.with_name("original-repository")
    repo.rename(original)
    subprocess.run(["git", "clone", "--quiet", "--depth=2", "--no-local", original.as_uri(), str(repo)], check=True)
    git(repo, "sparse-checkout", "set", "tools", "data")
    assert git(repo, "rev-parse", "--is-shallow-repository") == "true"
    assert not (repo / "proofs/Toy.lean").exists()
    proof = subprocess.check_output(["git", "show", "HEAD:proofs/Toy.lean"], cwd=repo)
    (repo / "proofs").mkdir()
    (repo / "proofs/Toy.lean").write_bytes(proof)

cases = [run_case("valid one-file clean commit"),
         run_case("depth-two sparse checkout and proof materialization", shallow_sparse_checkout),
         run_case("extra committed file with self-consistent head/tree", extra_committed_file, True),
         run_case("two parents with self-consistent head/tree", merge_parent, True),
         run_case("dirty canonical tool", lambda m,r,e,o: (r/"tools/extra.py").write_text("changed\n"), True),
         run_case("dirty proof", lambda m,r,e,o: (r/"proofs/Toy.lean").write_text("changed\n"), True),
         run_case("stale recorded tested commit", lambda m,r,e,o: (o/"tested-commit").write_text(m["upstream_base"]), True),
         run_case("wrong expected tree", lambda m,r,e,o: m.update(expected_clean_tree="0"*40), True),
         run_case("wrong expected proof blob", lambda m,r,e,o: m.update(candidate_git_blob="0"*40), True),
         run_case("wrong expected source SHA", lambda m,r,e,o: m.update(candidate_sha256="0"*64), True),
         run_case("wrong repository", lambda m,r,e,o: m.update(submission_repository="other/repository"), True),
         run_case("partial replay fields", lambda m,r,e,o: m.pop("expected_clean_tree"), True)]
ns = {"manifest": {}, "checker": None, "evidence": None, "result": None, "target": None}
exec(binding, ns)
assert ns["submission_snapshot"]("initial") is None
cases.append({"name": "initial mode bypasses replay binding", "expected": "no extra Git access", "passed": True})
receipt = {"scope": "Git/source/receipt binding only; no Lean compilation or proof acceptance", "driver_sha256": hashlib.sha256(DRIVER.read_bytes()).hexdigest(), "cases": cases}
(HERE / "publication-binding-test-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"passed": len(cases), "failed": 0, "driver_sha256": receipt["driver_sha256"]}))
