import base64
import hashlib
import json
import os
import pathlib
import shlex
import subprocess
import sys
import time
from datetime import datetime, timezone

workspace = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
canonical = workspace / "canonical"
results = workspace / "results"
endpoint = int(os.environ["ENDPOINT"])
worker = os.environ["WORKER"]
target_id = (
    "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H"
    + str(endpoint)
    + ".R1.H3.R1"
)
targets = ["reductions/" + target_id + ".lean"]
targets += ["proofs/" + target_id + ".H" + str(part) + ".lean" for part in ((2, 1, 3, 4) if endpoint == 4 else (1, 2, 3, 4))]
if os.environ.get("W844_PROOFS_ONLY") == "1":
    # Both telescoping reductions have already been accepted and enrolled in the shared publisher.
    targets = [target for target in targets if target.startswith("proofs/")]
interval_order = os.environ.get("W844_INTERVAL_ORDER")
if interval_order:
    parts = [int(value) for value in interval_order.split()]
    if len(parts) != len(set(parts)) or any(part not in (1, 2, 3, 4) for part in parts):
        raise ValueError("Interval selection must contain distinct registered child numbers")
    targets = [f"proofs/{target_id}.H{part}.lean" for part in parts]
selected_target = os.environ.get("W844_SINGLE_TARGET")
if selected_target:
    if selected_target not in targets:
        raise ValueError("Selected file is outside this endpoint's registered targets")
    targets = [selected_target]
clean_fork = os.environ.get("W844_VERIFIED_FORK") == "1"
if clean_fork:
    manifest = json.loads((workspace / "work" / worker / "publication/twenty-endpoint-fork.json").read_bytes())
    if manifest["head"] != os.environ["FORK_HEAD"]:
        raise ValueError("Registered clean fork head differs from the checked-out source")
    targets = [item["path"] for item in manifest["files"]]

environment = dict(os.environ)
environment.setdefault("OMA_FC", (workspace / "formal").as_posix())
checker_shell = environment.get("WORKER_BASH", "bash")
summary = []

def save_record(record, path):
    body = (json.dumps(record, indent=2) + "\n").encode()
    request = {
        "branch": "research/math-fleet/w844",
        "message": "A247824 H4 record exact middle component " + pathlib.Path(path).stem,
        "content": base64.b64encode(body).decode(),
    }
    endpoint_url = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/" + path
    expected = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
    for attempt in range(4):
        response = subprocess.run(
            ["gh", "api", "--method", "PUT", endpoint_url, "--input", "-"],
            input=json.dumps(request), text=True, capture_output=True,
        )
        if response.returncode == 0:
            return True
        current = subprocess.run(
            ["gh", "api", endpoint_url + "?ref=research/math-fleet/w844"],
            text=True, capture_output=True,
        )
        if current.returncode == 0 and json.loads(current.stdout)["sha"] == expected:
            return True
        if attempt < 3:
            time.sleep(2 ** attempt)
    print(response.stderr, file=sys.stderr)
    return False

for index, target in enumerate(targets):
    directory = results / str(index)
    directory.mkdir(parents=True, exist_ok=True)
    source = (canonical / target).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    (directory / "proof-blob.txt").write_text(blob + "\n")
    (directory / "proof.sha256").write_text(hashlib.sha256(source).hexdigest() + "  " + target + "\n")
    for filename in ("lean-version.txt", "clean-commit.txt", "clean.commit", "prewarm.json"):
        (directory / filename).write_bytes((results / filename).read_bytes())
    with (directory / "lint.json").open("w") as output, (directory / "lint.stderr").open("w") as error:
        lint = subprocess.run(
            [sys.executable, "-X", "utf8", "-I", "tools/lint.py", target, "data/catalog.json"],
            cwd=canonical, stdout=output, stderr=error,
        )
    verdict_argument = pathlib.Path(os.path.relpath(directory / "verdict.json", canonical)).as_posix()
    check_arguments = ["tools/check.sh", target, verdict_argument]
    if os.name == "nt":
        # Windows normalizes environment key case in the Python subprocess mapping.
        # Define Git Bash's exported functions here so their names remain lowercase.
        stock_environment = (
            'export PATH="/usr/bin:$PATH"\n'
            'python3() { command python3 -X utf8 "$@"; }\n'
            'pwd() { builtin pwd -W "$@"; }\n'
            'export -f python3 pwd\n'
            'exec bash "$@"'
        )
        command = [checker_shell, "-c", stock_environment, "w844-stock", *check_arguments]
    else:
        command = [checker_shell, *check_arguments]
    command_text = "OMA_FC=" + shlex.quote(environment["OMA_FC"]) + " " + shlex.join(command)
    (directory / "check-command.txt").write_text(command_text + "\n")
    print("Checking " + target, flush=True)
    if lint.returncode == 0:
        with (directory / "check.stdout").open("w") as output, (directory / "check.stderr").open("w") as error:
            check = subprocess.run(command, cwd=canonical, env=environment, stdout=output, stderr=error)
        exit_status = check.returncode
    else:
        exit_status = lint.returncode
    (directory / "check.exit").write_text(str(exit_status) + "\n")
    verdict_file = directory / "verdict.json"
    verdict = json.loads(verdict_file.read_text()) if verdict_file.exists() else {"verdict": "missing"}
    accepted = lint.returncode == 0 and exit_status == 0 and verdict["verdict"] == "accepted"
    record = {
        "at": datetime.now(timezone.utc).isoformat(),
        "worker": os.environ["GITHUB_SHA"],
        "base": os.environ["BASE"],
        "formal_conjectures": os.environ["FCPIN"],
        "mathlib": os.environ["MATHPIN"],
        "target": target,
        "source_path": os.environ.get("W844_SOURCE_PATH", worker + "/" + target),
        "workflow_run": os.environ["GITHUB_RUN_ID"],
        "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "accepted": accepted,
        "files": {path.name: path.read_text() for path in directory.iterdir() if path.is_file()},
    }
    if clean_fork:
        record["source_repository"] = "tharunekam/open-math-agents"
        record["source_commit"] = os.environ["FORK_HEAD"]
        record["source_path"] = target
    receipt_directory = "/publication/clean-fork/receipts/" if clean_fork else "/verification/"
    receipt = (
        worker + receipt_directory + pathlib.Path(target).stem
        + "-" + os.environ["GITHUB_RUN_ID"] + "-"
        + os.environ["GITHUB_RUN_ATTEMPT"] + ".json"
    )
    saved = save_record(record, receipt)
    summary.append({"target": target, "accepted": accepted, "receipt": receipt, "saved": saved})
    (results / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary[-1]), flush=True)
    if index == 0 and not accepted:
        break

sys.exit(0 if len(summary) == len(targets) and all(item["accepted"] and item["saved"] for item in summary) else 1)
