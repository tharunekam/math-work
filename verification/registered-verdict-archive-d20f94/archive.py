"""Authenticate registered stock verdicts and archive only the verified evidence."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

REPO = "tharunekam/math-work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parent
CASES = json.loads((ROOT / "targets.json").read_bytes())
sha = lambda data: hashlib.sha256(data).hexdigest()

def api(path):
    return subprocess.check_output(["gh", "api", f"/repos/{REPO}/{path}"])

def git(*args):
    return subprocess.check_output(["git", "-C", "ledger", *args], text=True).strip()

def require(test, message):
    if not test:
        raise ValueError(message)

def read(archive, name, limit=2_000_000):
    same = [entry for entry in archive.infolist() if entry.filename == name]
    require(len(same) == 1 and same[0].file_size <= limit, f"Missing, repeated or oversized {name}")
    return archive.read(same[0])

def audit(artifact, case, group, spec):
    raw = api(f"actions/artifacts/{artifact['id']}/zip")
    require("sha256:" + sha(raw) == artifact["digest"], "GitHub archive digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        scalar = group == "r11"
        source = read(z, "submitted.lean" if scalar else "source.lean")
        require(sha(source) == case["sha256"], "Unexpected source SHA-256")
        blob = hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
        require(blob == case["blob"], "Unexpected Lean Git blob")
        if scalar:
            binding = json.loads(read(z, "bindings.json"))
            for key, expected in [("research_commit", spec["worker"]), ("candidate", spec["candidate"]),
                                  ("canonical", spec["base"]), ("parent_blob", case["parent_blob"]),
                                  ("source_blob", blob), ("proof", case["path"])]:
                require(binding[key] == expected, f"Unexpected {key}")
        else:
            commit_bytes = read(z, "fork-commit.txt")
            commit_id = hashlib.sha1(f"commit {len(commit_bytes)}\0".encode() + commit_bytes).hexdigest()
            require(commit_id == spec["candidate"], "Unexpected source commit")
            commit = commit_bytes.decode()
            require("parent " + spec["base"] + "\n" in commit, "Unexpected canonical parent")
            binding = json.loads(read(z, "checked-inputs.json"))
            require(binding[case["path"]]["git_blob"] == blob, "Incorrect proof binding")
            if "input_blobs" in spec:
                for path, expected in spec["input_blobs"].items():
                    require(binding[path]["git_blob"] == expected, f"Unexpected input blob for {path}")
                require(read(z, "tree-delta.txt") == f"A\t{case['path']}\n".encode(), "Unexpected fork delta")
                require(int(read(z, "prerequisite-exit-code.txt")) == 0, "Registered prerequisite did not build")
        code = int(read(z, "check.exit" if scalar else "stock-exit-code.txt").strip())
        raw_verdict = read(z, "verdict.json")
        v = json.loads(raw_verdict)
        require(v["file"] == case["path"], "Wrong registered proof path")
        verdict = v["verdict"]
        expected_target = "OMA.R_" + Path(case["path"]).stem.rsplit(".", 1)[0].replace(".", "_") + ".H1"
        axes = []
        if verdict == "accepted":
            require(code == 0 and v.get("ok") is True and v.get("errors") == [], "Inconsistent acceptance")
            require(v["theorem"] == "OMA.solution" and v["target"] == expected_target, "Wrong theorem")
            require(v["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                    "Unexpected kernel decision")
            reports = re.findall(r"'?OMA\.solution'? depends on axioms: \[([^\]]*)\]", v["log"])
            if reports:
                axes = [a.strip() for a in reports[-1].split(",") if a.strip()]
                require(set(axes) <= ALLOWED, "Unexpected axiom")
            else:
                require("does not depend on any axioms" in v["log"], "Missing axiom report")
        else:
            require(code != 0, "Inconsistent nonacceptance")
        receipt = dict(run=spec["run"], case=case["key"], worker=spec["worker"], fork=spec["candidate"],
                       path=case["path"], source_blob=blob, source_sha256=sha(source),
                       artifact_id=artifact["id"], archive_sha256=sha(raw), verdict_sha256=sha(raw_verdict),
                       verdict=verdict, checker_exit=code, printed_axioms=axes)
        if "job" in spec:
            receipt.update(job=spec["job"], run_attempt=spec["attempt"])
        return receipt, raw_verdict

def main():
    group = sys.argv[1]
    spec = CASES[group]
    run = json.loads(api(f"actions/runs/{spec['run']}"))
    require(run["head_sha"] == spec["worker"] and run["repository"]["full_name"] == REPO, "Unexpected run")
    if "job" in spec:
        require(run.get("run_attempt") == spec["attempt"] and run.get("event") == "push", "Unexpected run attempt or event")
        job = json.loads(api(f"actions/jobs/{spec['job']}"))
        require((job["id"], job["run_id"], job["run_attempt"], job["head_sha"]) ==
                (spec["job"], spec["run"], spec["attempt"], spec["worker"]), "Wrong hosted job")
        require(job["name"] == "stock" and job["labels"] == ["ubuntu-24.04"] and
                job["status"] == "completed", "Hosted stock job has not completed on its pinned runner")
    arts = json.loads(api(f"actions/runs/{spec['run']}/artifacts?per_page=100"))["artifacts"]
    inspect = sys.argv[2:] == ["--inspect"]
    rows = []
    incomplete = []
    for case in spec["cases"]:
        prefix = "registered11-d20f94-" + case["key"] if group == "r11" else spec.get("artifact_prefix", "a239207-h1-lexical")
        name = spec.get("artifact_name", f"{prefix}-{spec['run']}-{run['run_attempt']}")
        matches = [a for a in arts if a["name"] == name and not a["expired"]]
        if not matches:
            print(f"{case['key']}: verdict artifact unavailable", flush=True)
            continue
        require(len(matches) == 1, "Ambiguous artifact")
        try:
            receipt, raw_verdict = audit(matches[0], case, group, spec)
        except (ValueError, KeyError, zipfile.BadZipFile) as exc:
            incomplete.append(case["key"])
            print(f"{case['key']}: artifact could not authenticate a full verdict ({exc})", flush=True)
            continue
        if group == "regression":
            require(receipt["verdict"] == "rejected" and receipt["verdict_sha256"] == spec["expected_verdict"], "Incorrect historical regression")
            print(json.dumps(receipt), flush=True)
            return
        if inspect:
            print(json.dumps(receipt), flush=True)
            rows.append(receipt)
            continue
        # A fixed destination is used, independently of file names in the archive.
        directory = Path("ledger/verification/registered-receipts-d20f94") / str(spec["run"]) / case["key"]
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "verdict.json").write_bytes(raw_verdict)
        (directory / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(receipt), flush=True)
        rows.append(receipt)
    if inspect:
        require(rows and not incomplete, "No authenticated receipts available for this check")
        return
    if not rows:
        print("No stock verdicts to archive", flush=True)
        require(not incomplete, "Verdict extraction failed for " + str(incomplete))
        require(group != "regression", "Historical reference artifact missing")
        return
    # Reapply the additive receipt change if a concurrent session appends to the ledger.
    branch = spec["branch"]
    directory = Path("ledger/verification/registered-receipts-d20f94") / str(spec["run"])
    payload = {}
    for row in rows:
        for name in ("receipt.json", "verdict.json"):
            path = directory / row["case"] / name
            payload[path] = path.read_bytes()
    section = ["", f"### Stock checker receipts for run {spec['run']}", ""]
    for row in rows:
        key = row["case"]
        dest = f"verification/registered-receipts-d20f94/{spec['run']}/{key}/receipt.json"
        section.append(f"- [{key}]({dest}) returned {row['verdict']} on fork {spec['candidate']}.")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    problem = branch.removeprefix("swarm/problem-")
    for attempt in range(5):
        # Only this disposable Actions checkout is reset. No shared ref is reset.
        git("fetch", "--no-tags", "origin", branch)
        git("reset", "--hard", "FETCH_HEAD")
        git("pull", "--rebase", "origin", branch)
        for path, content in payload.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        git("add", "--sparse", "verification/registered-receipts-d20f94")
        if not git("diff", "--cached", "--name-only"):
            require(not incomplete, "Other artifacts need inspection: " + str(incomplete))
            return
        with Path("ledger/SWARM_STATE.md").open("a", encoding="utf-8") as ledger:
            ledger.write("\n".join(section) + "\n")
        git("add", "--sparse", "SWARM_STATE.md")
        git("commit", "-m", f"[problem-{problem}][sess-20261208-2247-d20f94] checkpoint: archive registered stock verdicts | remaining sorrys: 0 in candidates")
        pull = subprocess.run(["git", "-C", "ledger", "pull", "--rebase", "origin", branch])
        if pull.returncode:
            subprocess.run(["git", "-C", "ledger", "rebase", "--abort"])
            continue
        pushed = subprocess.run(["git", "-C", "ledger", "push", "origin", "HEAD:" + branch])
        if pushed.returncode == 0:
            git("fetch", "--no-tags", "origin", branch)
            git("merge-base", "--is-ancestor", "HEAD", "FETCH_HEAD")
            require(not incomplete, "Other artifacts need inspection: " + str(incomplete))
            return
    raise RuntimeError("Shared ref kept moving through five pull/rebase attempts")

if __name__ == "__main__":
    main()
