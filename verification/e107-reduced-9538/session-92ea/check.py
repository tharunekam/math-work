"""Check the frozen four-range Erdős 107 packet with the canonical checker."""
from datetime import datetime, timezone
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import time

BASE = "c6e778012e2186c25834ce22e746123c19c5e7f2"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
PREFIX = "verification/e107-reduced-9538/session-92ea"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKER = {
    "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a",
    "tools/check.sh": "84414348e06261a37e47ac0973cc387e8e8ec182",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/oma_audit.lean": "9015b86e89b0de2725b18088f46a3bdc330b3a7b",
    "tools/oma_guard.lean": "b706f59bb5a3532a0bbff16dc0ca4003d4095aa2",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/proof_checkout.py": "a76434322d636a059bee6892d474ebcd23d03242",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def git(repo, *args):
    return output(["git", *args], repo)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def record(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def command(args, cwd, folder, name, environment=None, timeout=3900):
    start = time.monotonic()
    utc = datetime.now(timezone.utc).isoformat()
    log = folder / (name + ".log")
    code = 124
    with log.open("wb") as stream:
        try:
            run = subprocess.run(args, cwd=cwd, env=environment, stdout=stream,
                                 stderr=subprocess.STDOUT, timeout=timeout)
            code = run.returncode
        finally:
            result = {"argv": args, "cwd": str(cwd), "utc": utc,
                      "seconds": round(time.monotonic() - start, 3), "exit": code,
                      "log_sha256": digest(log)}
            record(folder / (name + ".json"), result)
            print(json.dumps(result), flush=True)
    if code:
        print(log.read_text(errors="replace")[-10000:], flush=True)
    require(code == 0, name + " failed")
    return log


def stage(root):
    canonical, formal = root / "canonical", root / "formal"
    packet = root / "harness" / PREFIX
    result = root / "results"
    result.mkdir(exist_ok=True)
    require(git(canonical, "rev-parse", "HEAD") == BASE, "Canonical revision differs")
    require(not git(canonical, "status", "--porcelain"), "Canonical checkout has local changes")
    require(git(formal, "rev-parse", "HEAD") == FORMAL, "Formal Conjectures revision differs")
    for path, blob in CHECKER.items():
        require(git(canonical, "hash-object", path) == blob, "Checker bytes differ for " + path)
    pins = json.loads((packet / "delivery.json").read_text())
    archive = packet / "packet.tar.gz"
    require(digest(archive) == pins["archive_sha256"], "Packet archive differs")
    expected = dict(pins["files"])
    source_inputs = dict(expected)
    require(len(expected) == 5, "Expected a reducer and four range proofs")
    old_header = (b"open private OMA.E107CompactProof.E107Window "
                  b"OMA.E107CompactProof.e107DispatchCase "
                  b"OMA.E107CompactProof.e107WindowJoin from ")
    new_header = b"open private E107Window e107DispatchCase e107WindowJoin from "
    with tarfile.open(archive) as bundle:
        files = [item for item in bundle if item.isfile()]
        require({item.name for item in files} == set(expected), "Archive entries differ")
        for item in files:
            require(re.fullmatch(r"(?:reductions|proofs)/[A-Za-z0-9_.-]+\.lean", item.name), "Unsafe packet path")
            data = bundle.extractfile(item).read()
            require(sha256(data).hexdigest() == source_inputs[item.name], "Input source bytes differ")
            if item.name.startswith("proofs/"):
                require(data.count(old_header) == 1, "Expected one frozen private-alias header")
                data = data.replace(old_header, new_header)
            expected[item.name] = sha256(data).hexdigest()
            require(not git(canonical, "ls-tree", "HEAD", "--", item.name), "Canonical target already exists")
            path = canonical / item.name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
            evidence = result / "sources" / item.name
            evidence.parent.mkdir(parents=True, exist_ok=True)
            evidence.write_bytes(data)
    # Static validation runs on the exact repaired bytes before committing them.
    preflight = {}
    for relative in sorted(expected):
        lint = subprocess.run(["python3", "-I", "tools/lint.py", relative, "data/catalog.json"],
                              cwd=canonical, capture_output=True, text=True, timeout=120)
        preflight[relative] = {"exit": lint.returncode, "stdout": lint.stdout, "stderr": lint.stderr}
        record(result / "static-preflight.json", preflight)
        require(lint.returncode == 0 and json.loads(lint.stdout).get("ok") is True,
                "Canonical static lint rejected " + relative)
    git(canonical, "add", "--sparse", "--", *sorted(expected))
    git(canonical, "-c", "user.name=Math proof verification", "-c",
        "user.email=math-agent@users.noreply.github.com", "-c", "commit.gpgsign=false",
        "commit", "-m", "Verify the frozen Erdős 107 four-range packet")
    changed = git(canonical, "diff", "--name-only", BASE, "HEAD").splitlines()
    require(changed == sorted(expected), "Candidate includes unrelated files")
    require(not git(canonical, "status", "--porcelain"), "Candidate is not clean")
    record(result / "inputs.json", {"base": BASE, "candidate": git(canonical, "rev-parse", "HEAD"),
           "tree": git(canonical, "rev-parse", "HEAD^{tree}"), "formal": FORMAL,
           "harness": git(root / "harness", "rev-parse", "HEAD"), "checker": CHECKER,
           "archive_sha256": pins["archive_sha256"], "archive_files": source_inputs,
           "source_repair": "short-private-aliases-v2; four header replacements only",
           "files": expected})


def check(root, group):
    canonical, formal = root / "canonical", root / "formal"
    folder = root / "results"
    require(git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB,
            "Mathlib revision differs")
    version = output(["lean", "--version"], formal)
    require("4.33.1" in version and LEAN in version, "Lean revision differs")
    relative = ("reductions/" + TARGET + ".R1.lean" if group == 0 else
                "proofs/" + TARGET + f".R1.H{group}.lean")
    inputs = json.loads((folder / "inputs.json").read_text())
    require(digest(canonical / relative) == inputs["files"][relative], "Candidate changed")
    environment = dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1", LEAN_NUM_THREADS="1")
    command(["bash", "tools/check.sh", relative, str(folder / "verdict.json")],
            canonical, folder, "stock", environment)
    verdict = json.loads((folder / "verdict.json").read_text())
    require(verdict.get("verdict") == "accepted", "Official checker did not accept")
    require(verdict.get("file") == relative, "Verdict describes another source")
    parent = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
    child = "OMA.R_" + (TARGET + ".R1").replace(".", "_") + f".H{group}"
    require(verdict.get("target") == (parent if group == 0 else child), "Registered target differs")
    theorem = verdict["theorem"]
    reports = re.findall("'" + re.escape(theorem) +
                         r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                         verdict.get("log", ""))
    require(len(reports) == 1, "Missing unique final-theorem axiom report")
    axioms = sorted(x.strip() for x in reports[0][1].split(",") if x.strip())
    require(set(axioms) <= ALLOWED, "Unexpected axioms")
    print(json.dumps({"event": "stock-accepted", "group": group, "source": relative,
                      "source_sha256": digest(canonical / relative),
                      "target": verdict["target"], "theorem": theorem, "axioms": axioms}),
          flush=True)
    # A second process replays the produced module with the stock standalone kernel.
    module = "E107Session92eaRange" + str(group)
    source = formal / (module + ".lean")
    source.write_bytes((canonical / relative).read_bytes())
    options = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if group == 0 else []
    command(["lake", "env", "lean", "-j1", "-s", "65536", *options,
             "-o", module + ".olean", module + ".lean"], formal, folder, "native", environment)
    search_path = output(["lake", "env", "printenv", "LEAN_PATH"], formal)
    kernel_environment = dict(environment, LEAN_PATH=search_path + os.pathsep + str(formal))
    command(["leanchecker", "-v", module], formal, folder, "kernel", kernel_environment)
    record(folder / "accepted.json", {"result": "accepted", "group": group, "source": relative,
           "source_sha256": digest(source), "object_sha256": digest(formal / (module + ".olean")),
           "version": version, "axioms": axioms, "official": verdict, "inputs": inputs})
    print(json.dumps({"event": "independent-kernel-accepted", "group": group,
                      "source": relative, "source_sha256": digest(source),
                      "object_sha256": digest(formal / (module + ".olean")),
                      "version": version, "axioms": axioms,
                      "target": verdict["target"], "theorem": theorem,
                      "canonical_base": BASE, "formal": FORMAL, "mathlib": MATHLIB,
                      "checker": CHECKER, "candidate_tree": inputs["tree"]}),
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["stage", "check"])
    parser.add_argument("--group", type=int, choices=range(5), default=0)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    if args.phase == "stage":
        stage(root)
    else:
        check(root, args.group)
