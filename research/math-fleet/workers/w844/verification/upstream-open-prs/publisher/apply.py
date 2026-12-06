"""Apply the two verified PR metadata edits with an authenticated GitHub CLI."""
import argparse
import json
from pathlib import Path
import subprocess
from urllib.parse import quote


UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
PACKET = Path(__file__).with_name("ready.json")


def api(path, payload=None, allow_missing=False):
    args = ["gh", "api", path]
    if payload is not None:
        args.extend(["--method", "PATCH", "--input", "-"])
    run = subprocess.run(args, input=json.dumps(payload) if payload else None,
                         capture_output=True, text=True, timeout=90)
    if run.returncode:
        if allow_missing and "(HTTP 404)" in run.stderr:
            return None
        raise RuntimeError(run.stderr.strip() or run.stdout.strip())
    return json.loads(run.stdout)


def content(path, ref, allow_missing=False):
    return api(f"repos/{UPSTREAM}/contents/{quote(path)}?ref={ref}",
               allow_missing=allow_missing)


def process(entry, checker_files, apply):
    number = entry["number"]
    if number not in {121408, 124842}:
        raise ValueError("Unexpected pull request number")
    path = f"repos/{UPSTREAM}/pulls/{number}"
    pr = api(path)
    if (pr["user"]["login"] != "tharunekam" or pr["base"]["ref"] != "main"
            or pr["base"]["repo"]["full_name"] != UPSTREAM):
        raise ValueError("The author or target changed")
    main = api(f"repos/{UPSTREAM}/git/ref/heads/main")["object"]["sha"]
    present = content(entry["file"], main, allow_missing=True)
    if present:
        if present["sha"] == entry["blob"]:
            return {"state": "LANDED", "main": main, "blob": present["sha"],
                    "pr_merged_at": pr.get("merged_at")}
        raise ValueError("Another proof already occupies the upstream path")
    if (pr["state"] != "open" or pr["draft"] or pr["head"]["sha"] != entry["head"]
            or pr["head"]["repo"]["full_name"] != FORK or pr["head"]["ref"] != entry["branch"]):
        raise ValueError("The original open PR or its checked head changed")
    replacement = {"title": entry["title"], "body": entry["body"]}
    if all(pr[k] == v for k, v in replacement.items()):
        return {"state": "SUBMITTED", "head": pr["head"]["sha"], "main": main}
    if pr["title"] != entry["oldTitle"] or pr["body"] != entry["oldBody"]:
        raise ValueError("Another author edit needs reconciliation")
    files = api(path + "/files?per_page=100")
    if (pr["changed_files"] != 1 or len(files) != 1 or files[0]["status"] != "added"
            or files[0]["filename"] != entry["file"] or files[0]["sha"] != entry["blob"]):
        raise ValueError("The one-file proof diff changed")
    checked = dict(checker_files)
    checked[entry["prerequisite"]] = entry["prerequisite_blob"]
    for name, expected in checked.items():
        if content(name, main)["sha"] != expected:
            raise ValueError(f"Recheck on current main required for {name}")
    if not apply:
        return {"state": "READY_FOR_PUBLISH", "head": entry["head"], "main": main}
    try:
        api(path, replacement)
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        message = str(error)
    else:
        message = "edit was acknowledged"
    current = api(path)
    if (current["head"]["sha"] != entry["head"]
            or any(current[k] != v for k, v in replacement.items())):
        raise RuntimeError(f"Fresh PR readback did not confirm the edit: {message}")
    return {"state": "SUBMITTED", "head": current["head"]["sha"], "main": main}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    packet = json.loads(PACKET.read_text())
    failed = False
    for entry in packet["entries"]:
        try:
            result = process(entry, packet["checker_files"], args.apply)
        except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as error:
            result = {"state": "PENDING", "reason": str(error)}
            failed = True
        print(json.dumps({"pr": entry["number"], **result}, sort_keys=True))
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
