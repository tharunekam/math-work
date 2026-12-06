"""Append an immutable, content-verified kernel archive to the current W843 worker branch."""
import base64
from hashlib import sha1
import json
import subprocess
import time

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w843"


def gh(route, payload=None):
    cmd = ["gh", "api", f"repos/{REPO}/" + route]
    if payload is None:
        return json.loads(subprocess.check_output(cmd))
    return json.loads(subprocess.check_output(
        [*cmd, "--method", "POST", "--input", "-"], input=json.dumps(payload).encode()
    ))


def preserve(packet, artifact, path, message):
    expected = sha1(b"blob " + str(len(packet)).encode() + b"\0" + packet).hexdigest()
    created = gh("git/blobs", {"content": base64.b64encode(packet).decode(), "encoding": "base64"})["sha"]
    if created != expected:
        raise ValueError("archived Git blob differs")
    print(json.dumps({"verified_archive_blob": expected, "path": path, "original": artifact}, sort_keys=True), flush=True)
    for attempt in range(4):
        head = gh("git/ref/heads/" + BRANCH)["object"]["sha"]
        old = subprocess.run(
            ["gh", "api", f"repos/{REPO}/contents/{path}?ref={head}"], capture_output=True
        )
        if old.returncode == 0:
            if json.loads(old.stdout)["sha"] != expected:
                raise ValueError("an existing archive has different bytes")
            return {"original": artifact, "git_blob": expected, "head": head, "status": "already archived"}
        if "404" not in old.stderr.decode():
            raise RuntimeError("cannot establish that the archive path is unused")
        tree = gh("git/commits/" + head)["tree"]["sha"]
        tree = gh("git/trees", {
            "base_tree": tree, "tree": [{"path": path, "type": "blob", "mode": "100644", "sha": expected}]
        })["sha"]
        new = gh("git/commits", {"parents": [head], "tree": tree, "message": message})["sha"]
        update = subprocess.run(
            ["gh", "api", "--method", "PATCH", f"repos/{REPO}/git/refs/heads/{BRANCH}", "--input", "-"],
            input=json.dumps({"sha": new, "force": False}).encode(), capture_output=True
        )
        if update.returncode:
            if gh("git/ref/heads/" + BRANCH)["object"]["sha"] != head:
                continue
            reason = update.stderr.decode("utf-8", "replace").strip()
            if attempt < 3 and any(code in reason.lower() for code in ("502", "503", "504", "timeout", "timed out")):
                time.sleep(2 ** attempt)
                continue
            raise RuntimeError("guarded non-force update failed for verified blob " + expected + ": " + reason)
        visible = gh("git/ref/heads/" + BRANCH)["object"]["sha"]
        if gh("contents/" + path + "?ref=" + visible)["sha"] != expected:
            raise ValueError("archive readback differs")
        return {"original": artifact, "git_blob": expected, "head": visible, "commit": new, "status": "archived"}
    raise RuntimeError("concurrent writes prevented the exact archive append")
