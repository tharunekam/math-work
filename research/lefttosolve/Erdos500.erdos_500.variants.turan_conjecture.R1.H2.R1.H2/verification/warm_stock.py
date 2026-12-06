"""Run the unchanged H2 stock checker from a pinned native Lean checkout.

The worker supplies the registered source. Upstream supplies the checker and
prerequisites. The formal-conjectures worktree and its build outputs are private
to this run; only the previously downloaded package dependencies are shared.
"""
import argparse
import hashlib
import json
import os
import importlib.util
import shutil
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
BASE = "57007abd6621ae8eddf9e04ab1a387d3f6420bc1"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PINS = {
    "tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/oma_audit.lean": "9015b86e89b0de2725b18088f46a3bdc330b3a7b",
    "tools/proof_checkout.py": "a13369755aaf056681e56e446673c55d7fbd145d",
    "data/placeholders.json": "c7e3a90b0b2fa2534c58799709dbd2416c98ab3a",
    "reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.lean": "ede40253cb2f972756e56689348b271482ae927d",
    "reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.lean": "150353c688c29e9b982a757a21896730c6c98c3d",
    "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a"
}


def run(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf-8").strip()


def windows_support():
    path = Path(__file__).resolve().with_name("stock_platform.py")
    if hashlib.sha256(path.read_bytes()).hexdigest() != "4e0faab09dc91536d0344bd4ebff7868582fc2932d1582d014e372ba188f2171":
        raise ValueError("wrong Windows stock support source")
    spec = importlib.util.spec_from_file_location("w390_win_stock_platform", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    if os.name == "nt":
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
        sys.stderr.reconfigure(encoding="utf-8", newline="\n")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("formal", type=Path)
    parser.add_argument("revision")
    parser.add_argument("output", type=Path)
    parser.add_argument("--fork-stage", type=Path, help="Check the published one-file fork revision.")
    args = parser.parse_args()
    source, warm, out = args.source.resolve(), args.formal.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    binding = json.loads((source / "candidate-binding.json").read_bytes())
    version = run(["lean", "--version"])
    if run(["git", "rev-parse", "HEAD"], source) != args.revision:
        raise ValueError("worker revision mismatch")
    if run(["git", "rev-parse", "HEAD"], warm) != FORMAL or LEAN not in version:
        raise ValueError("formal-conjectures or Lean revision mismatch")
    if run(["git", "rev-parse", "HEAD"], warm / ".lake/packages/mathlib") != MATHLIB:
        raise ValueError("Mathlib revision mismatch")
    package_pins = json.loads((warm / "lake-manifest.json").read_bytes())["packages"]
    for package in package_pins:
        path = warm / ".lake/packages" / package["name"]
        if run(["git", "rev-parse", "HEAD"], path) != package["rev"]:
            raise ValueError("package revision mismatch: " + package["name"])

    fork = json.loads(args.fork_stage.read_bytes()) if args.fork_stage else None
    checkout_url = "https://github.com/tharunekam/open-math-agents.git" if fork else UPSTREAM
    checkout_ref = fork["head"] if fork else BASE
    parent = fork["base"] if fork else BASE
    if fork and (fork["branch"] != "batch/w390-erdos500-induced-removal"
                 or fork["proof_sha256"] != binding["sha256"]):
        raise ValueError("unexpected fork branch or proof digest")

    windows = windows_support() if os.name == "nt" else None
    if windows:
        windows.same_drive(source, warm, out)
    with tempfile.TemporaryDirectory(prefix="w390-stock-", dir=out.parent if windows else None) as scratch:
        scratch = Path(scratch)
        checker, project = scratch / "checker", scratch / "formal"
        run(["git", "init", "--quiet", str(checker)])
        if windows:
            run(["git", "config", "--local", "core.autocrlf", "false"], checker)
            run(["git", "config", "--local", "core.longpaths", "true"], checker)
        run(["git", "remote", "add", "origin", checkout_url], checker)
        run(["git", "config", "remote.origin.promisor", "true"], checker)
        run(["git", "config", "remote.origin.partialclonefilter", "blob:none"], checker)
        run(["git", "-c", "protocol.version=2", "fetch", "--quiet", "--filter=blob:none",
             "--no-tags", "--depth=2", "origin", checkout_ref], checker)
        run(["git", "sparse-checkout", "set", "--no-cone", "/tools/", "/data/catalog.json",
             "/data/placeholders.json", "/data/extra.json", "/data/extra2.json",
             "/data/extra3.json.gz", "/" + binding["proof"], *["/" + p for p in PINS if p.startswith("reductions/")]], checker)
        run(["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"], checker)
        if run(["git", "rev-parse", "HEAD"], checker) != checkout_ref:
            raise ValueError("upstream base mismatch")
        for path, blob in PINS.items():
            if run(["git", "hash-object", path], checker) != blob:
                raise ValueError("unexpected upstream source: " + path)
        if json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] != FORMAL:
            raise ValueError("upstream catalog formal-conjectures mismatch")
        assembly_dir = scratch / "assembly" if fork else checker
        assembled = run([sys.executable, "-I", str(source / "assemble.py"), "--source", str(source),
                         "--destination", str(assembly_dir)])
        if json.loads(assembled) != binding:
            raise ValueError("registration binding mismatch")
        proof = checker / binding["proof"]
        data = proof.read_bytes()
        if hashlib.sha256(data).hexdigest() != binding["sha256"] or len(data) != binding["bytes"]:
            raise ValueError("assembled submission bytes do not match binding")
        if fork:
            tip = run(["git", "ls-remote", "--exit-code", checkout_url, "refs/heads/" + fork["branch"]])
            if tip.split() != [checkout_ref, "refs/heads/" + fork["branch"]]:
                raise ValueError("published branch moved")
            if run(["git", "show", "-s", "--format=%P", "HEAD"], checker) != parent:
                raise ValueError("unexpected fork parent")
            if run(["git", "rev-parse", "HEAD^{tree}"], checker) != fork["tree"]:
                raise ValueError("unexpected fork tree")
            diff = run(["git", "diff", "--no-renames", "--name-status", parent, checkout_ref, "--"], checker)
            if diff != "A\t" + binding["proof"]:
                raise ValueError("unexpected fork diff: " + diff)
            run(["git", "diff", "--check", parent, checkout_ref, "--"], checker)
            if (assembly_dir / binding["proof"]).read_bytes() != data:
                raise ValueError("fork proof differs from independent assembly")
            if run(["git", "hash-object", str(proof)]) != fork["blob"]:
                raise ValueError("fork proof blob mismatch")
            if run(["git", "status", "--porcelain"], checker):
                raise ValueError("fork checkout is dirty")
            checked_commit = checkout_ref
        else:
            run(["git", "add", "--sparse", "--", binding["proof"]], checker)
            staged = run(["git", "diff", "--cached", "--name-status"], checker)
            if staged != "A\t" + binding["proof"]:
                raise ValueError("unexpected submission diff: " + staged)
            run(["git", "-c", "user.name=W390 verification", "-c", "user.email=w390@users.noreply.github.com",
                 "commit", "--quiet", "-m", "Verify registered H2 proof"], checker)
            checked_commit = run(["git", "rev-parse", "HEAD"], checker)
            if run(["git", "rev-parse", "HEAD^"], checker) != parent:
                raise ValueError("unexpected submission parent")
        gitopts = windows.GIT_OPTIONS if windows else []
        run(["git", *gitopts, "worktree", "add", "--quiet", "--detach", str(project), FORMAL], warm)
        linked = False
        try:
            private_lake = project / ".lake"
            private_lake.mkdir(exist_ok=True)
            if windows:
                windows.link_packages(warm / ".lake/packages", private_lake / "packages")
                linked = True
            else:
                (private_lake / "packages").symlink_to(warm / ".lake/packages", target_is_directory=True)
            build = warm / ".lake/build"
            if build.exists() and not any(build.rglob("W390*.olean")) and not any(build.rglob("OMA*.olean")):
                if windows:
                    shutil.copytree(build, private_lake / "build")
                else:
                    run(["cp", "-a", "--reflink=auto", str(build), str(private_lake / "build")])
            env = dict(os.environ)
            for name in ("LEAN_PATH", "LEAN_SRC_PATH", "BASH_ENV", "OMA_FC_TEMPLATE",
                         "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE"):
                env.pop(name, None)
            env.update(OMA_FC=str(project), LEAN_NUM_THREADS="2")
            command = ["bash", "tools/check.sh", binding["proof"], str(out / "verdict.json")]
            if windows:
                capture, platform_record = windows.windows_stock(
                    checker, project, Path(__file__).resolve().parent, out, binding["proof"], env)
                command = capture.args
            else:
                capture = subprocess.run(command, cwd=checker, env=env, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, encoding="utf-8", timeout=3300)
            if windows:
                (out / "stdout.log").write_bytes(capture.stdout.encode("utf-8"))
                (out / "stderr.log").write_bytes(capture.stderr.encode("utf-8"))
            else:
                (out / "stdout.log").write_text(capture.stdout, encoding="utf-8")
                (out / "stderr.log").write_text(capture.stderr, encoding="utf-8")
            verdict = json.loads((out / "verdict.json").read_bytes())
            record = dict(worker_commit=args.revision, checked_commit=checked_commit, canonical_base=parent,
                          proof_path=binding["proof"], proof_sha256=binding["sha256"], proof_bytes=len(data),
                          proof_git_blob=run(["git", "hash-object", str(proof)]), checker_blob=PINS["tools/check.sh"],
                          formal_conjectures=FORMAL, mathlib=MATHLIB, lean=version, platform=platform.platform(),
                          command=command, exit_code=capture.returncode, stdout=capture.stdout, stderr=capture.stderr,
                          verdict=verdict, run="https://github.com/" + os.environ["GITHUB_REPOSITORY"]
                          + "/actions/runs/" + os.environ["GITHUB_RUN_ID"])
            if windows:
                record["windows_stock_platform"] = platform_record
            if fork:
                if run(["git", "status", "--porcelain"], checker):
                    raise ValueError("stock checker changed the fork checkout")
                record.update(mode="clean_fork", submission_commit=checked_commit,
                              fork_tree=fork["tree"], fork_branch=fork["branch"])
            (out / "stock-receipt.json").write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n",
                                                   encoding="utf-8")
            print("BEGIN W390 WARM STOCK RECEIPT", flush=True)
            print(json.dumps(record, ensure_ascii=False), flush=True)
            print("END W390 WARM STOCK RECEIPT", flush=True)
        finally:
            if linked:
                windows.unlink_packages(private_lake / "packages", warm / ".lake/packages")
            run(["git", *gitopts, "worktree", "remove", "--force", str(project)], warm)


if __name__ == "__main__":
    main()
