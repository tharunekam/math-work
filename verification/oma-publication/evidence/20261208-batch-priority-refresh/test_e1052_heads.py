"""A removed path is a changed path, but cannot be an incoming Lean source."""
import importlib.util
from pathlib import Path
import sys
import tempfile

path = Path(__file__).with_name("e1052_heads.py")
spec = importlib.util.spec_from_file_location("incoming", path)
incoming = importlib.util.module_from_spec(spec)
spec.loader.exec_module(incoming)
audit = incoming.continuation.load_audit(sys.argv[1])
with tempfile.TemporaryDirectory() as name:
    repo = Path(name)
    def git(*args):
        return audit.git(repo, list(args)).decode().strip()
    git("init", "-q")
    git("config", "user.name", "Local test")
    git("config", "user.email", "example@example.invalid")
    targets = {"proofs/Test.lean", "reductions/Test.R1.lean"}
    (repo / "proofs").mkdir()
    (repo / "proofs/Test.lean").write_text("theorem test : True := trivial\n")
    (repo / "proofs/Other.lean").write_text("theorem other : True := trivial\n")
    git("add", "proofs")
    git("commit", "-qm", "Root proof")
    original = git("rev-parse", "HEAD")
    assert set(incoming.existing_paths(audit, repo, original, targets)) == {"proofs/Test.lean"}
    git("rm", "proofs/Test.lean")
    git("commit", "-qm", "Remove root proof")
    removed = git("rev-parse", "HEAD")
    assert "proofs/Test.lean" in git("diff", "--name-only", original, removed)
    assert incoming.existing_paths(audit, repo, removed, targets) == {}
    (repo / "reductions").mkdir()
    (repo / "reductions/Test.R1.lean").write_text("theorem child : True := trivial\n")
    git("add", "reductions")
    git("commit", "-qm", "Add actual incoming reduction")
    head = git("rev-parse", "HEAD")
    present = incoming.existing_paths(audit, repo, head, targets)
    assert set(present) == {"reductions/Test.R1.lean"}
    assert present["reductions/Test.R1.lean"]["object"] == git("rev-parse", "HEAD:reductions/Test.R1.lean")

    class EmptyCache:
        def get(self, pr):
            return None

    class ExpiredBudget:
        def check(self):
            raise audit.Paused("time budget reached")

    retained = {original: incoming.existing_paths(audit, repo, original, targets)}
    rows = {n: {"number": n, "baseRefOid": original, "headRefOid": oid}
            for n, oid in enumerate([original, head], 1)}
    partial = incoming.check(audit, repo, targets, rows, EmptyCache(), retained, ExpiredBudget())
    assert partial[1]["method"] == "incoming-source-at-immutable-head"
    assert set(partial[1]["present"]) == {"proofs/Test.lean"}
    assert partial[2]["method"] == "unresolved" and partial[2]["error"] == "time budget reached"
    emitted = incoming.emit(audit, repo, "expiry", {"complete": True}, partial, targets)
    assert not emitted["clear"] and emitted["gaps"] == [2]
    assert [r["pr"] for r in emitted["possible_incoming"]] == [1]

print("E1052 checked additions, deletions, and partial results after budget expiry")
