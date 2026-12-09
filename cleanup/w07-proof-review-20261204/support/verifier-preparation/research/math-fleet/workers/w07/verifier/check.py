"""Reproduce one exact w07 proof using the event's immutable source request."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

UPSTREAM = "9992fa76063be6acf2ee77cab39b362f7ec1d787"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
COMPILER_ARCHIVE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
WORKER = "research/math-fleet/workers/w07"
BASE = Path.cwd()
EVIDENCE, CHECKER, FC, RESULTS = (BASE / p for p in ("evidence", "checker", "formal", "results"))
RECEIPT = RESULTS / "receipt.json"


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def record(**fields):
    data = json.loads(RECEIPT.read_text()) if RECEIPT.is_file() else {}
    RESULTS.mkdir(exist_ok=True)
    RECEIPT.write_text(json.dumps(dict(data, **fields), indent=2) + "\n")


def require(condition, why):
    if not condition:
        raise ValueError(why)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args]).strip()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def request():
    raw = git(EVIDENCE, "show", f"HEAD:{WORKER}/verifier/request.json")
    require(len(raw) <= 4000, "oversize request")
    obj = json.loads(raw)
    fields = {"source_commit", "source_path", "target", "sha256"}
    require(isinstance(obj, dict) and set(obj) == fields, "invalid request fields")
    require(all(isinstance(v, str) and v.isascii() for v in obj.values()), "invalid field type")
    require(re.fullmatch("[0-9a-f]{40}", obj["source_commit"]), "invalid source commit")
    require(re.fullmatch("[0-9a-f]{64}", obj["sha256"]), "invalid proof hash")
    require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.'-]{0,190}", obj["target"]), "invalid target")
    pieces = obj["source_path"].split("/")
    require(pieces[:5] == (WORKER + "/runs").split("/") and
            len(pieces) >= 7 and len(obj["source_path"]) <= 650 and
            all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.'-]*", piece) for piece in pieces[5:]) and
            pieces[-1].endswith(".lean"), "invalid w07 run source path")
    return obj


def prepare():
    req = request()
    event = git(EVIDENCE, "rev-parse", "HEAD").decode()
    require(event == os.environ["GITHUB_SHA"], "wrong event commit")
    require(git(CHECKER, "rev-parse", "HEAD").decode() == UPSTREAM, "wrong checker")
    require(git(FC, "rev-parse", "HEAD").decode() == FORMAL, "wrong Formal Conjectures revision")
    require(json.loads((CHECKER / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == FORMAL,
            "catalog pin mismatch")
    require((FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "toolchain mismatch")
    packages = json.loads((FC / "lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "Mathlib pin mismatch")
    path = f"proofs/{req['target']}.lean"
    record(started_at=now(), request=req, event_commit=event, checker_revision=UPSTREAM,
           formal_conjectures=FORMAL, mathlib=MATHLIB, compiler_archive_sha256=COMPILER_ARCHIVE,
           run_id=os.environ["GITHUB_RUN_ID"], run_attempt=os.environ["GITHUB_RUN_ATTEMPT"], file=path)
    rev = req["source_commit"]
    git(EVIDENCE, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", rev)
    entry = git(EVIDENCE, "ls-tree", rev, "--", req["source_path"]).decode().split("\t")
    require(len(entry) == 2 and entry[1] == req["source_path"], "source missing")
    mode, kind, oid = entry[0].split()
    require((mode, kind) == ("100644", "blob"), "source must be a regular nonexecutable Git file")
    require(0 < int(git(EVIDENCE, "cat-file", "-s", oid)) <= 524288, "invalid proof size")
    raw = subprocess.check_output(["git", "-C", str(EVIDENCE), "cat-file", "blob", oid])
    require(digest(raw) == req["sha256"], "proof bytes differ from request")
    dest = CHECKER / path
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(raw)
    require(git(CHECKER, "hash-object", "-w", path).decode() == oid, "Git blob mismatch")
    git(CHECKER, "update-index", "--add", "--cacheinfo", f"100644,{oid},{path}")
    tree = git(CHECKER, "write-tree").decode()
    # commit-tree avoids hooks, dirty worktrees, and any push. The parent and timestamp are reproducible.
    stamp = git(EVIDENCE, "show", "-s", "--format=%cI", rev).decode()
    env = dict(os.environ, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp,
               GIT_AUTHOR_NAME="w07 verifier", GIT_COMMITTER_NAME="w07 verifier",
               GIT_AUTHOR_EMAIL="w07@localhost", GIT_COMMITTER_EMAIL="w07@localhost")
    head = subprocess.check_output(["git", "-C", str(CHECKER), "commit-tree", tree, "-p", UPSTREAM,
                                    "-m", f"Check {req['target']}"], env=env).decode().strip()
    changes = git(CHECKER, "diff-tree", "--no-commit-id", "--name-only", "-r", head).decode().splitlines()
    require(changes in ([path], []) and git(CHECKER, "rev-parse", f"{head}:{path}").decode() == oid,
            "unexpected candidate tree")
    # The sparse checkout deliberately omits unrelated proof files. Move HEAD to the verified tree.
    git(CHECKER, "update-ref", "--no-deref", "HEAD", head, UPSTREAM)
    require(git(CHECKER, "rev-parse", "HEAD").decode() == head, "candidate head readback failed")
    record(candidate_head=head, candidate_parent=UPSTREAM, candidate_changed_paths=changes, source_git_blob=oid,
           bytes=len(raw), proof_sha256=digest(raw), check_sh_sha256=digest((CHECKER / "tools/check.sh").read_bytes()),
           lint_py_sha256=digest((CHECKER / "tools/lint.py").read_bytes()))
    with (RESULTS / "lint.json").open("wb") as log:
        lint = subprocess.run(["python3", "-I", "tools/lint.py", path, "data/catalog.json"],
                              cwd=CHECKER, stdout=log)
    record(lint_exit=lint.returncode, lint_completed_at=now())
    if lint.returncode:
        # check.sh emits its official lint rejection before consulting the Lean runtime.
        official = subprocess.run(["bash", "tools/check.sh", path, str(RESULTS / "verdict.json")], cwd=CHECKER)
        record(check_exit=official.returncode, check_completed_at=now())
        raise SystemExit(1)


def check():
    receipt = json.loads(RECEIPT.read_text())
    proof = receipt["file"]
    require(receipt["proof_sha256"] == digest((CHECKER / proof).read_bytes()), "source changed after lint")
    require(git(CHECKER, "rev-parse", "HEAD").decode() == receipt["candidate_head"], "candidate changed")
    require(git(FC / ".lake/packages/mathlib", "rev-parse", "HEAD").decode() == MATHLIB, "Mathlib changed")
    compiler = Path(os.environ["RUNNER_TEMP"]) / "lean-4.33.1-linux"
    output = RESULTS / "verdict.json"
    output.touch(exist_ok=False)
    # Only the disposable Lean project and the one pre-created verdict file are writable.
    # The Lean process has neither network access nor access to any runner or Actions environment.
    command = ["sudo", "-n", "bwrap", "--unshare-net", "--unshare-pid", "--unshare-ipc", "--unshare-uts",
               "--die-with-parent", "--new-session", "--clearenv",
               "--cap-add", "CAP_SETUID", "--cap-add", "CAP_SETGID", "--cap-add", "CAP_SETPCAP"]
    for item in ("/usr", "/bin", "/lib", "/lib64", "/etc/alternatives"):
        command += ["--ro-bind", item, item]
    command += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--ro-bind", str(CHECKER), str(CHECKER),
                "--ro-bind", str(compiler), str(compiler), "--bind", str(FC), str(FC),
                "--bind", str(output), str(output), "--setenv", "PATH", f"{compiler}/bin:/usr/bin:/bin",
                "--setenv", "XDG_CACHE_HOME", str(FC / ".cache"), "--setenv", "LANG", "C.UTF-8",
                "--setenv", "OMA_FC", str(FC),
                "--chdir", str(CHECKER), "--", "setpriv", "--reuid", str(os.getuid()), "--regid", str(os.getgid()),
                "--clear-groups", "--no-new-privs", "--bounding-set=-all", "--inh-caps=-all",
                "--ambient-caps=-all", "--", "bash", "tools/check.sh", proof, str(output)]
    record(check_started_at=now(), checker_command=["bash", "tools/check.sh", proof, "verdict.json"])
    with (RESULTS / "check.log").open("wb") as log:
        verdict = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
    record(check_exit=verdict.returncode, check_completed_at=now(), verdict_sha256=digest(output.read_bytes()))
    require(verdict.returncode == 0, "official checker or its sandbox exited unsuccessfully")
    result = json.loads(output.read_bytes())
    allowed = ["propext", "Classical.choice", "Quot.sound"]
    require(result.get("file") == proof and result.get("type") == "proof" and
            result.get("verdict") == "accepted" and
            result.get("reason") == "kernel accepted; axioms within " + ", ".join(allowed),
            "official proof or axiom-audit verdict mismatch")
    record(official_axiom_allowlist=allowed)


def report():
    previous = os.environ["PRIOR_STATUS"]
    record(finished_at=now(), prior_job_status=previous)
    data = json.loads(RECEIPT.read_text())
    verdict = RESULTS / "verdict.json"
    if verdict.is_file() and verdict.stat().st_size:
        data["official_verdict"] = json.loads(verdict.read_bytes())
    # A single escaped JSON line can be recovered through the workflow job logs.
    print("W07_CHECK_RECEIPT " + json.dumps(data, ensure_ascii=True))


if __name__ == "__main__":
    {"prepare": prepare, "check": check, "report": report}[sys.argv[1]]()
