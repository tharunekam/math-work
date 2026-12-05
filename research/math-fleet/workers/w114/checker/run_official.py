"""Run the authentic upstream checker on the assigned 43-case finite witness endpoint."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

WORKER = Path("research/math-fleet/workers/w114")
REQUEST = WORKER / "checker/official-request.json"
TARGET = "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.lean"
SOURCE = WORKER / "runs/20261205-erdos1052-43-certificate" / TARGET
REDUCTION = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean"
REDUCTION_BLOB = "bd7372a47655ec889d6718a5e4da5d66dc341ad2"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CHECKER_SHA = "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf"
CHECKER_BLOB = "86418813a1ec40ac6f59c89920c7201c5788af1a"
MANIFEST_SHA = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args]).decode().strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n")

def check(condition, description):
    if not condition:
        raise RuntimeError(description)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("phase", choices=["resolve", "lint", "check"])
    ap.add_argument("workspace", type=Path)
    ap.add_argument("verdict", type=Path, nargs="?")
    args = ap.parse_args()
    workspace = args.workspace.resolve()
    evidence = workspace / "evidence"
    req = json.loads((evidence / REQUEST).read_text())
    checked = req["checkout"]
    base = req["upstream_base"]
    mode = req["mode"]
    check(mode in {"candidate", "clean_fork"}, "invalid mode")
    check(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in [base, checked, req["proof_git_blob"]]), "bad commit/blob")
    check(re.fullmatch(r"[0-9a-f]{64}", req["proof_sha256"]) is not None, "bad proof digest")
    check(req["target"] == TARGET and git(evidence, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "wrong request or worker commit")
    data = (evidence / SOURCE).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()
    check(blob == req["proof_git_blob"] and digest(data) == req["proof_sha256"], "worker source mismatch")
    repository = "lefttosolve2/open-math-agents" if mode == "candidate" else "tharunekam/open-math-agents"
    if mode == "candidate":
        check(checked == base, "candidate checkout must be canonical base")
    if args.phase == "resolve":
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(f"repository={repository}\nrevision={checked}\n")
        return
    repo, formal, results = workspace / "submission", workspace / "formal", workspace / "results"
    results.mkdir(exist_ok=True)
    if args.phase == "lint":
        check(git(repo,"rev-parse","HEAD")==checked, "wrong static-check checkout")
        check(git(repo,"rev-parse",f"{base}:{REDUCTION}")==REDUCTION_BLOB, "wrong registered prerequisite")
        if mode == "clean_fork":
            check(git(repo,"rev-parse",f"{checked}:{TARGET}")==blob, "fork proof changed")
        submitted=repo/TARGET
        submitted.parent.mkdir(parents=True,exist_ok=True)
        submitted.write_bytes(data)
        expression=("import runpy,sys; api=runpy.run_path('tools/proof_checkout.py'); "
                    "api['restore'](api['lint_prerequisites'](sys.argv[1]),sys.argv[2])")
        subprocess.run(["python3","-I","-c",expression,TARGET,base],cwd=repo,check=True)
        argv=["python3","-I","tools/lint.py",TARGET,"data/catalog.json"]
        result=subprocess.run(argv,cwd=repo,capture_output=True)
        (results/"lint.stdout").write_bytes(result.stdout)
        (results/"lint.stderr").write_bytes(result.stderr)
        verdict=json.loads(result.stdout)
        info={"phase":"official_static_lint","canonical_base":base,"checkout":checked,"source_git_blob":blob,
              "lint_git_blob":git(repo,"rev-parse",f"{base}:tools/lint.py"),"command":argv,
              "exit_code":result.returncode,"verdict":verdict}
        save(results/"lint-receipt.json",info)
        print(json.dumps(info))
        return 0 if result.returncode==0 and verdict.get("ok") and verdict.get("errors")==[] else 1
    target = repo / TARGET
    check(git(repo, "rev-parse", "HEAD") == checked, "wrong checkout")
    check(git(formal, "rev-parse", "HEAD") == FC, "wrong FormalConjectures pin")
    check(digest((formal/"lake-manifest.json").read_bytes()) == MANIFEST_SHA, "wrong lake manifest")
    check(git(repo, "rev-parse", f"{base}:tools/check.sh") == CHECKER_BLOB, "official checker changed")
    check(digest((repo/"tools/check.sh").read_bytes()) == CHECKER_SHA, "wrong checked-out checker bytes")
    check(git(repo, "rev-parse", f"{base}:{REDUCTION}") == REDUCTION_BLOB, "wrong parent reduction")
    if mode == "candidate":
        check(subprocess.run(["git", "cat-file", "-e", f"{base}:{TARGET}"], cwd=repo, capture_output=True).returncode != 0, "official path already exists")
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
        git(repo, "add", "--sparse", "--", TARGET)
        git(repo, "-c", "user.name=Math Fleet Verifier", "-c", "user.email=math-fleet@users.noreply.github.com", "commit", "-m", "Verify exact isolated 43-case finite witness proof")
    else:
        git(repo, "restore", "--ignore-skip-worktree-bits", "--source=HEAD", "--worktree", "--", TARGET)
    proof_head = git(repo, "rev-parse", "HEAD")
    check(git(repo, "rev-list", "--parents", "-1", proof_head).split()[1:] == [base], "proof commit does not have the requested parent")
    check(git(repo, "diff", "--name-status", base, proof_head) == "A\t" + TARGET, "submission must add exactly the assigned proof")
    check(git(repo, "rev-parse", f"{proof_head}:{TARGET}") == blob and target.read_bytes() == data, "clean proof differs from archived candidate")
    subprocess.run(["python3", "-I", "tools/proof_checkout.py", TARGET], cwd=repo, check=True)
    catalog = json.loads((repo/"data/catalog.json").read_text())
    check(catalog["meta"]["upstreamCommit"] == FC, "catalog FormalConjectures pin")
    env = dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1")
    verdict = results / "verdict.json"
    argv = ["tools/check.sh", TARGET, str(verdict)]
    start = time.monotonic()
    shutil.copyfile(evidence / REQUEST, results / "request.json")
    (results / "submitted.lean").write_bytes(data)
    with open(results/"checker.stdout", "wb") as stdout, open(results/"checker.stderr", "wb") as stderr:
        p = subprocess.run(argv, cwd=repo, env=env, stdout=stdout, stderr=stderr, check=False)
    v = json.loads(verdict.read_text()) if verdict.is_file() else None
    rc = p.returncode
    accepted = bool(rc == 0 and v and v.get("verdict") == "accepted" and v.get("theorem") == "OMA.solution" and v.get("file") == TARGET)
    expected_type = "OMA.R_" + TARGET.removeprefix("proofs/").removesuffix(".H2.lean").replace(".", "_") + ".H2"
    diagnostics = re.findall(r"(?m)^.*:\d+:\d+: (?:warning|error):.*$", (v or {}).get("log", ""))
    clean = bool(accepted and v.get("ok") is True and v.get("errors") == []
                 and v.get("target") == expected_type and v.get("prerequisite") == REDUCTION and not diagnostics)
    meta = {
        "reserved_leaf": "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2", "checker": "canonical tools/check.sh",
        "mode": mode, "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "submission_repository": repository,
        "canonical_base": base, "proof_commit": proof_head, "proof_tree": git(repo, "rev-parse", "HEAD^{tree}"),
        "proof_path": TARGET, "proof_sha256": digest(data), "proof_git_blob": blob, "bytes": len(data),
        "canonical_checker_blob": CHECKER_BLOB, "canonical_checker_sha256": CHECKER_SHA,
        "catalog_git_blob": git(repo, "rev-parse", f"{base}:data/catalog.json"),
        "reduction_git_blob": REDUCTION_BLOB, "formal_conjectures": FC,
        "toolchain": (formal/"lean-toolchain").read_text().strip(), "lean_version": subprocess.check_output(["lean","--version"], text=True).strip(),
        "mathlib": next(x["rev"] for x in json.loads((formal/"lake-manifest.json").read_text())["packages"] if x["name"]=="mathlib"),
        "command": argv, "cwd": str(repo), "environment": {"OMA_FC":str(formal),"OMA_CHECK_GIT_SOURCE":"1"},
        "elapsed_seconds": round(time.monotonic()-start,3), "exit_code": rc,
        "verdict": v, "official_checked": accepted, "warning_free_exact_target": clean, "diagnostics": diagnostics,
        "stdout_sha256": digest((results/"checker.stdout").read_bytes()), "stderr_sha256": digest((results/"checker.stderr").read_bytes()),
    }
    save(results/"official-receipt.json", meta)
    if rc and v and v.get("reason") == "does not compile":
        # The canonical verdict intentionally keeps only the last 6,000 log characters.
        # Capture primary errors from the same already-built project, after preserving the real verdict.
        diag_source = formal / "W114RejectedDiagnostic.lean"
        diag_source.write_bytes(data)
        cmd = ["lake", "env", "lean", "--json", "-DmaxErrors=10", str(diag_source)]
        began = time.monotonic()
        out_path, err_path = results/"diagnostic.jsonl", results/"diagnostic.stderr"
        with out_path.open("wb") as out, err_path.open("wb") as err:
            diag = subprocess.run(["timeout", "--kill-after=5", "120", *cmd], cwd=formal,
                                  stdout=out, stderr=err, check=False)
        save(results/"diagnostic-receipt.json", {
            "official_verdict": False, "command":cmd, "timeout_s":120, "exit":diag.returncode,
            "source_sha256":digest(data), "cwd":str(formal), "elapsed_s":round(time.monotonic()-began,3),
            "stdout_sha256":digest(out_path.read_bytes()), "stderr_sha256":digest(err_path.read_bytes()),
        })
    print(json.dumps({"exit_code": rc, "verdict": v and v.get("verdict"), "reason": v and v.get("reason")}, ensure_ascii=False))
    return 0 if clean else 1

if __name__ == "__main__":
    raise SystemExit(main())
