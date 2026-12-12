from __future__ import annotations
import datetime, hashlib, json, os, pathlib, subprocess, sys, time
root = pathlib.Path(__file__).resolve().parents[5]
evidence = root
manifest = json.loads((root / "verification/erdos1052/session-n2xr/outer61-subset/candidate-manifest.json").read_text())
work = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
checker, formal, result = work / "checker", work / "formal", work / "results"
result.mkdir(exist_ok=True)
records = []
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(name, argv, cwd, env=None, timeout=None):
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    before = time.monotonic()
    out, err = result / (name + ".stdout"), result / (name + ".stderr")
    with out.open("wb") as stdout, err.open("wb") as stderr:
        try:
            code = subprocess.run(argv, cwd=cwd, env=env, stdout=stdout, stderr=stderr, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            code = 124
    rec = {"name":name, "command":argv, "cwd":str(cwd), "started_utc":started,
           "seconds":time.monotonic()-before, "exit_code":code,
           "stdout_sha256":digest(out), "stderr_sha256":digest(err)}
    records.append(rec)
    (result / "commands.json").write_text(json.dumps(records,indent=2)+"\n")
    print(json.dumps(rec), flush=True)
    return code
trusted_paths = ["tools/check.sh", "tools/lint.py", "tools/proof_checkout.py", "tools/oma_guard.lean", "tools/oma_stage.lean", "data/catalog.json"]

# Optional clean-fork replay. Absent fields retain the initial verification path.
replay_keys = {"submission_repository", "submission_commit", "expected_clean_tree"}
submission_replay = bool(replay_keys.intersection(manifest))
if submission_replay:
    import re
    assert replay_keys.issubset(manifest), "submission replay fields must be supplied together"
    assert manifest["submission_repository"] == "tharunekam/open-math-agents"
    for key in ("upstream_base", "submission_commit", "expected_clean_tree", "candidate_git_blob"):
        assert re.fullmatch("[a-f0-9]{40}", manifest[key]), key

def git_text(*args):
    return subprocess.check_output(["git", *args], cwd=checker, text=True).strip()

def submission_snapshot(stage):
    if not submission_replay:
        return None
    head = git_text("rev-parse", "HEAD")
    tree = git_text("rev-parse", "HEAD^{tree}")
    parents = git_text("show", "-s", "--format=%P", "HEAD").split()
    assert head == manifest["submission_commit"], (stage, "submission commit", head)
    assert parents == [manifest["upstream_base"]], (stage, "sole canonical parent", parents)
    assert tree == manifest["expected_clean_tree"], (stage, "clean tree", tree)
    assert not git_text("ls-tree", manifest["upstream_base"], "--", target)
    diff = git_text("diff-tree", "--no-commit-id", "--name-status", "--no-renames", "-r", manifest["upstream_base"], head)
    assert diff == "A\t" + target, (stage, "one-file addition", diff)
    proof_blob = git_text("rev-parse", "HEAD:" + target)
    assert proof_blob == manifest["candidate_git_blob"], (stage, "proof blob", proof_blob)
    assert git_text("ls-tree", "HEAD", "--", target) == "100644 blob " + proof_blob + "\t" + target
    proof = subprocess.check_output(["git", "show", "HEAD:" + target], cwd=checker)
    assert proof == (checker / target).read_bytes(), (stage, "worktree proof differs from commit")
    assert proof == (evidence / manifest["candidate_path"]).read_bytes(), (stage, "evidence proof differs from commit")
    assert hashlib.sha256(proof).hexdigest() == manifest["candidate_sha256"]
    assert len(proof) == manifest["candidate_bytes"] and len(proof) <= 524288
    for name, expected in (("tested-commit", head), ("tested-tree", tree), ("proof-blob", proof_blob)):
        assert (result / name).read_text().strip() == expected, (stage, "recorded " + name)
    assert (result / "submission.lean").read_bytes() == proof, (stage, "archived proof")
    canonical_objects = {}
    for rel in ("tools", "data/catalog.json"):
        expected = git_text("rev-parse", manifest["upstream_base"] + ":" + rel)
        assert git_text("rev-parse", "HEAD:" + rel) == expected, (stage, rel)
        canonical_objects[rel] = expected
    subprocess.run(["git", "diff", "--exit-code", "--quiet", "--no-ext-diff", "--no-textconv",
                    manifest["upstream_base"], "--", "tools", "data/catalog.json"], cwd=checker, check=True)
    bound = {"mode": "submission_replay", "repository": manifest["submission_repository"],
             "tested_commit": head, "tested_tree": tree, "parents": parents,
             "diff": diff, "proof_blob": proof_blob, "proof_sha256": hashlib.sha256(proof).hexdigest(),
             "proof_bytes": len(proof), "canonical_objects": canonical_objects}
    (result / (stage + "-submission-binding.json")).write_text(json.dumps(bound, indent=2) + "\n")
    return bound
def trusted_snapshot(stage):
    bound = {}
    for rel in trusted_paths:
        reference = manifest["upstream_base"] if submission_replay else "HEAD"
        expected = subprocess.check_output(["git", "rev-parse", reference + ":" + rel], cwd=checker, text=True).strip()
        actual = subprocess.check_output(["git", "hash-object", rel], cwd=checker, text=True).strip()
        assert actual == expected, (stage, rel, expected, actual)
        bound[rel] = {"git_blob": actual, "sha256": digest(checker / rel)}
    assert digest(checker / target) == manifest["candidate_sha256"]
    for directory, expected in [(formal, manifest["formal_commit"]), (formal / ".lake/packages/mathlib", manifest["mathlib_commit"])]:
        assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip() == expected
    (result / (stage + "-trusted-inputs.json")).write_text(json.dumps(bound, indent=2) + "\n")
    return bound

env = os.environ.copy()
env["OMA_FC"] = str(formal)
env["OMA_CHECK_GIT_SOURCE"] = "1"
target = "proofs/" + manifest["target"] + ".lean"
assert run("lean-version", ["lean","--version"], formal, env) == 0
version = (result / "lean-version.stdout").read_text()
assert "Lean (version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
submission_before = submission_snapshot("before")
inputs_before = trusted_snapshot("before")
assert run("formal-pin", ["git","rev-parse","HEAD"], formal, env) == 0
assert (result / "formal-pin.stdout").read_text().strip() == manifest["formal_commit"]
source = checker / target
assert digest(source) == manifest["candidate_sha256"]
assert source.stat().st_size <= 524288
assert run("lint", ["python3","-I","tools/lint.py",target,"data/catalog.json"],checker,env) == 0
lint = json.loads((result / "lint.stdout").read_text())
assert lint["ok"] and lint["target"] == manifest["expected_target"]
verdict = result / "verdict.json"
code = run("stock-check", ["bash","-x","tools/check.sh",target,str(verdict)],checker,env)
if code == 2 and verdict.exists():
    v = json.loads(verdict.read_text())
    if v.get("verdict") == "fault" and v.get("reason","").startswith("could not build imported module "):
        (result / "initial-verdict.json").write_bytes(verdict.read_bytes())
        build = run("canonical-prebuild", ["timeout","3600","lake","build",lint["imports"]],formal,env)
        if build == 0:
            code = run("stock-check-after-prebuild",["bash","-x","tools/check.sh",target,str(verdict)],checker,env)
submission_after = submission_snapshot("after")
assert submission_before == submission_after
inputs_after = trusted_snapshot("after")
assert inputs_before == inputs_after
v = json.loads(verdict.read_text()) if verdict.exists() else {"verdict":"missing","reason":"checker produced no verdict"}
receipt = {"session_id":manifest["session_id"],"target":manifest["target"],
           "source_sha256":digest(source),"source_bytes":source.stat().st_size,
           "base_commit":manifest["upstream_base"],"formal_commit":manifest["formal_commit"],
           "mathlib_commit":manifest["mathlib_commit"],"lean_version":(result/"lean-version.stdout").read_text(),
           "worker_head":os.environ["GITHUB_SHA"],"tested_commit":(result/"tested-commit").read_text().strip(),
           "tested_tree":(result/"tested-tree").read_text().strip(),
           "proof_blob":(result/"proof-blob").read_text().strip(),"exit_code":code,
           "verdict":v,"commands":records,"trusted_inputs":inputs_after}
if submission_replay:
    receipt.update({"verification_mode": "submission_replay",
                    "submission_repository": manifest["submission_repository"],
                    "submission_commit": manifest["submission_commit"],
                    "expected_clean_tree": manifest["expected_clean_tree"],
                    "tested_commit": submission_after["tested_commit"],
                    "tested_tree": submission_after["tested_tree"],
                    "submission_binding": submission_after})
(result/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("BEGIN_E1052_N2XR_STOCK_RECEIPT",flush=True)
print(json.dumps(receipt,indent=2),flush=True)
print("END_E1052_N2XR_STOCK_RECEIPT",flush=True)
assert code == 0, ("stock checker exit",code,v)
assert v.get("ok") and v.get("verdict") == "accepted" and v.get("polarity") == "proof",v
assert v.get("target") == manifest["expected_target"] and v.get("file") == target,v

