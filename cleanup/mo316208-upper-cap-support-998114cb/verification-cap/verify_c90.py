"""Verify the fixed, reviewed, Std-only C90 finite-support lemma on its isolated Actions branch."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

BRANCH = "refs/heads/verification/mo316208-c90-exact-tile-e88d2515-20261204"
PACKET = "cleanup/mo316208-upper-cap-support-998114cb"
PROOF = f"{PACKET}/cap-review/ExactTileC90.lean"
REQUEST = f"{PACKET}/verification-cap/request.json"
WORKFLOW = ".github/workflows/mo316208-c90-exact-tile.yml"
DRIVER = f"{PACKET}/verification-cap/verify_c90.py"
NAME = "ExactTileC90.noDegreeCover"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RELEASE = "lean-4.33.1-linux"
RELEASE_URL = f"https://github.com/leanprover/lean4/releases/download/v4.33.1/{RELEASE}.tar.zst"
AUDIT = """import ExactTileC90

example : ∀ chosen : _root_.ExactTileC90.Tile → Prop,
    ¬ _root_.ExactTileC90.DegreeCover chosen := @_root_.ExactTileC90.noDegreeCover

#print axioms _root_.ExactTileC90.noDegreeCover
"""


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_hash(path):
    with path.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()


def git_value(*args):
    return subprocess.check_output(["git", *args])


def json_messages(path):
    return [json.loads(line) for line in path.read_bytes().splitlines() if line.strip()]


def read_axioms(messages):
    reports = []
    line_number = AUDIT.splitlines().index("#print axioms _root_.ExactTileC90.noDegreeCover") + 1
    for msg in messages:
        if msg.get("severity") != "information" or not isinstance(msg.get("data"), str):
            continue
        pos = msg.get("pos", {})
        if (Path(msg.get("fileName","")).name != "Audit.lean" or msg.get("caption")
                or pos.get("line") != line_number or pos.get("column") != 0):
            continue
        data = msg["data"].strip()
        if data == f"'{NAME}' does not depend on any axioms":
            reports.append([])
            continue
        match = re.fullmatch(r"'" + re.escape(NAME) + r"' depends on axioms:\s*\[([^\]]+)\]", data)
        if match:
            # A zero-axiom theorem uses Lean's separate "does not depend" message.
            reports.append([atom.strip() for atom in match[1].split(",")])
    require(len(reports) == 1, "expected exactly one complete #print axioms result for the audited theorem")
    got = reports[0]
    require(set(got) <= ALLOWED and len(got) == len(set(got)), f"unapproved or repeated axiom atom: {got}")
    return got


def main():
    workspace = Path.cwd()
    out = Path(os.environ["RUNNER_TEMP"]) / "c90-evidence"
    out.mkdir(exist_ok=True)
    receipt = dict(kind="finite_degree_cover_research_lemma", theorem=NAME, status="verification_failed",
                   research_lemma_checked=False, canonical_mo316208_checked=False, publication_ready=False,
                   event_sha=os.environ.get("GITHUB_SHA"), ref=os.environ.get("GITHUB_REF"),
                   run_id=os.environ.get("GITHUB_RUN_ID"), attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                   expected_proof_sha256=os.environ.get("C90_PROOF_SHA256"),
                   expected_driver_sha256=os.environ.get("C90_DRIVER_SHA256"), steps={})
    stage = "input"

    def execute(label, argv, timeout, cwd, env):
        start = monotonic()
        log = out / f"{label}.stdout"
        err = out / f"{label}.stderr"
        record = {"timeout_seconds": timeout}
        receipt["steps"][label] = record
        with log.open("wb") as stdout, err.open("wb") as stderr:
            try:
                res = subprocess.run(argv, cwd=cwd, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
                                     stdout=stdout, stderr=stderr, check=False)
                record["exit"] = res.returncode
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                raise
            finally:
                record["elapsed_seconds"] = round(monotonic() - start, 3)
        require(res.returncode == 0, f"{label} exited {res.returncode}")
        return log

    try:
        require(receipt["ref"] == BRANCH and os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work",
                "wrong repository or branch")
        head = receipt["event_sha"]
        require(re.fullmatch("[0-9a-f]{40}", head or "") and git_value("rev-parse","HEAD").decode().strip() == head,
                "checkout identity differs from the immutable push")
        for name in ("expected_proof_sha256","expected_driver_sha256"):
            require(re.fullmatch("[0-9a-f]{64}",receipt[name] or ""), f"unfrozen {name}")
        for label, path in [("driver",DRIVER),("workflow",WORKFLOW),("request",REQUEST),("proof",PROOF)]:
            data = git_value("show", f"{head}:{path}")
            require((workspace/path).is_file() and not (workspace/path).is_symlink()
                    and (workspace/path).read_bytes() == data, f"checkout differs for {label}")
            record = {"path":path,"bytes":len(data),"sha256":sha(data),
                      "git_blob":git_value("rev-parse", f"{head}:{path}").decode().strip()}
            receipt[label] = record
            if label in ("request","proof"):
                (out / ("request.json" if label=="request" else "ExactTileC90.lean")).write_bytes(data)
        require(receipt["proof"]["sha256"] == receipt["expected_proof_sha256"], "proof SHA-256 mismatch")
        require(receipt["driver"]["sha256"] == receipt["expected_driver_sha256"], "driver SHA-256 mismatch")
        request = json.loads((out/"request.json").read_bytes())
        require(isinstance(request, dict) and type(request.get("schema")) is int and request == {"schema":1,"verify":NAME,"proof_sha256":receipt["expected_proof_sha256"]},
                "request differs from the reviewed finite theorem and exact proof")
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
            work = Path(tmp)
            home = work / "home"
            home.mkdir()
            env = {"HOME":str(home),"LANG":"C.UTF-8","PATH":"/usr/bin:/bin"}
            stage = "bootstrap"
            archive = work / f"{RELEASE}.tar.zst"
            execute("download",["curl","--fail","--silent","--show-error","--location","--retry","2",
                                "--max-time","420","--output",str(archive),RELEASE_URL],480,work,env)
            receipt["lean_release_url"] = RELEASE_URL
            receipt["lean_release_bytes"] = archive.stat().st_size
            require(receipt["lean_release_bytes"] == 570405234, "Lean release length mismatch")
            receipt["lean_release_sha256"] = file_hash(archive)
            require(receipt["lean_release_sha256"] == RELEASE_SHA,"Lean release digest mismatch")
            execute("extract",["tar","--zstd","-xf",str(archive)],180,work,env)
            archive.unlink()
            lean = work / RELEASE / "bin" / "lean"
            env["PATH"] = str(lean.parent)+":"+env["PATH"]
            version = execute("version",[str(lean),"--version"],30,work,env).read_text().strip()
            require("version 4.33.1" in version and LEAN_COMMIT in version,"wrong compiler version or revision")
            receipt["lean_version"] = version
            build = work / "proof"
            build.mkdir()
            env["LEAN_PATH"] = str(build)
            source = build / "ExactTileC90.lean"
            shutil.copyfile(out/"ExactTileC90.lean",source)
            require(file_hash(source) == receipt["expected_proof_sha256"],"compiler input changed")
            stage = "compile"
            log = execute("compile",[str(lean),"--json","-o","ExactTileC90.olean","ExactTileC90.lean"],
                          1200,build,env)
            messages = json_messages(log)
            require(not any(m.get("severity")=="error" for m in messages),"compiler reported a Lean error")
            compiled = build / "ExactTileC90.olean"
            require(compiled.is_file() and compiled.stat().st_size > 0,"fresh .olean missing")
            receipt["olean_sha256"] = file_hash(compiled)
            stage = "audit"
            (out/"Audit.lean").write_bytes(AUDIT.encode())
            (build/"Audit.lean").write_bytes(AUDIT.encode())
            audit_log = execute("audit",[str(lean),"--json","Audit.lean"],120,build,env)
            audit_messages = json_messages(audit_log)
            require(not any(m.get("severity")=="error" for m in audit_messages),"type or axiom audit failed")
            receipt["axioms"] = read_axioms(audit_messages)
            receipt["audit_sha256"] = sha(AUDIT.encode())
            require(file_hash(source) == receipt["expected_proof_sha256"],"proof changed during verification")
            receipt.update(status="research_lemma_verified", research_lemma_checked=True)
    except Exception as error:
        receipt.update(failure_stage=stage,error=f"{type(error).__name__}: {error}")
    finally:
        data = json.dumps(receipt,sort_keys=True,indent=2).encode()+b"\n"
        (out/"research-verdict.json").write_bytes(data)
        sums = [f"{file_hash(p)}  {p.name}" for p in sorted(out.iterdir()) if p.is_file() and p.name!="SHA256SUMS"]
        (out/"SHA256SUMS").write_text("\n".join(sums)+"\n")
        print(data.decode(),end="")
    return 0 if receipt["research_lemma_checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
