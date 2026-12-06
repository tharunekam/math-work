"""Archive the original inputs and receipts for both complete proofs on the W402 worker ref."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w402"
PREFIX = "research/math-fleet/workers/w402/"
OUTPUT = PREFIX + "publication/whole-theorems/"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def api(endpoint, *, method="GET", body=None):
    command = ["gh", "api", "--method", method, "repos/" + REPO + "/" + endpoint]
    if body is not None:
        command.extend(["--input", "-"])
    raw = subprocess.check_output(command, input=None if body is None else json.dumps(body).encode(), timeout=180)
    return json.loads(raw)


def git(*args):
    return subprocess.check_output(["git", *args])


def download(row, cache):
    destination = cache / (str(row["id"]) + ".zip")
    with destination.open("wb") as output:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{row['id']}/zip"], stdout=output,
                       check=True, timeout=240)
    raw = destination.read_bytes()
    if len(raw) != row["bytes"] or digest(raw) != row["sha256"]:
        raise ValueError("original ZIP differs: " + str(row["id"]))
    with zipfile.ZipFile(destination) as archive:
        if archive.testzip() is not None:
            raise ValueError("original archive CRC failed: " + str(row["id"]))
        members = archive.namelist()
        if len(members) != len(set(members)):
            raise ValueError("ambiguous original member")
    return raw


def original_final(archive, expected):
    matches = []
    with zipfile.ZipFile(archive) as source:
        for member in source.namelist():
            if not member.endswith(".json"):
                continue
            record = json.loads(source.read(member))
            for row in record if isinstance(record, list) else [record]:
                if isinstance(row, dict) and expected["declaration"] in row.get("axioms", {}):
                    matches.append(row)
    key = expected["declaration"]
    for row in matches:
        olean = row.get("olean_sha256") or next(iter(row.get("objects", {}).values()), None)
        if (row.get("accepted") is True and row.get("exit") == 0 and row.get("command", {}).get("exit") == 0
                and olean == expected["olean"] and row.get("source_sha256") == expected["source_sha256"]
                and set(row["axioms"][key]) == {"propext", "Classical.choice", "Quot.sound"}):
            return row
    raise ValueError("original final archive does not contain the expected checked theorem")


def publish(raw_files):
    entries = []
    for relative, raw in raw_files.items():
        encoded = base64.b64encode(raw).decode()
        reply = api("git/blobs", method="POST", body={"content": encoded, "encoding": "base64"})
        if reply["sha"] != git_blob(raw):
            raise ValueError("remote blob differs: " + relative)
        entries.append({"path": OUTPUT + relative, "mode": "100644", "type": "blob", "sha": reply["sha"]})
    for _ in range(5):
        head = api("git/ref/heads/" + BRANCH)["object"]["sha"]
        parent = api("git/commits/" + head)
        # Compare a small dedicated directory first. A pre-existing path with different bytes is a conflict.
        root = api("git/trees/" + parent["tree"]["sha"])
        own = None
        for part in OUTPUT.strip("/").split("/"):
            matching = next((item for item in root["tree"] if item["path"] == part), None)
            if matching is None:
                break
            if matching["type"] != "tree":
                raise ValueError("existing output ancestor is not a directory")
            own = api("git/trees/" + matching["sha"])
            root = own
        else:
            for item in own["tree"]:
                match = next((row for row in entries if row["path"] == OUTPUT + item["path"]), None)
                if match is not None and match["sha"] != item["sha"]:
                    raise ValueError("conflicting original custody bytes: " + item["path"])
        tree = api("git/trees", method="POST", body={"base_tree": parent["tree"]["sha"], "tree": entries})
        if tree["sha"] == parent["tree"]["sha"]:
            return head
        new = api("git/commits", method="POST", body={"message": "W402 archive both complete kernel proofs and the original graph certificates", "tree": tree["sha"], "parents": [head]})
        try:
            # A non-fast-forward update fails if a concurrent worker added a commit.
            result = api("git/refs/heads/" + BRANCH, method="PATCH", body={"sha": new["sha"], "force": False})
        except subprocess.CalledProcessError:
            if api("git/ref/heads/" + BRANCH)["object"]["sha"] == head:
                raise
            continue
        if result["object"]["sha"] != new["sha"]:
            raise ValueError("unexpected ref result")
        return new["sha"]
    raise RuntimeError("worker advanced repeatedly; verified archive remains with this job")


def main():
    if os.environ["GITHUB_REPOSITORY"] != REPO or os.environ["GITHUB_REF_NAME"] != BRANCH:
        raise ValueError("unexpected worker")
    plan = json.loads(Path(PREFIX + "publication/two-complete-proofs.json").read_bytes())
    if len(plan["archives"]) != 17 or len(plan["proofs"]) != 2:
        raise ValueError("incomplete proof package")
    cache = Path("whole-proof-custody")
    cache.mkdir(exist_ok=True)
    stage = {}
    for row in plan["archives"]:
        meta = api("actions/artifacts/" + str(row["id"]))
        if (meta["workflow_run"]["id"] != row["run"] or meta["workflow_run"]["head_sha"] != row["head"]
                or meta["name"] != row["name"] or meta["digest"] != "sha256:" + row["sha256"]):
            raise ValueError("archive provenance changed")
        stage[str(row["id"]) + ".zip"] = download(row, cache)
    primary = cache / (str(plan["original_unrestricted_input"]) + ".zip")
    with zipfile.ZipFile(primary) as source:
        status = json.loads(source.read("status.json"))
        if status["complete"] is not True or status["rows"] != 121348 or status["bound"] != 21:
            raise ValueError("incomplete unrestricted census")
    sources = []
    for theorem in plan["proofs"]:
        raw = git("show", theorem["worker"] + ":" + theorem["source"])
        required = ("theorem bounded_two_defects :\n" + plan["canonical"]["statement"] + " := by\n").encode()
        if raw.count(required) != 1 or digest(raw) != theorem["source_sha256"]:
            raise ValueError("nonidentical theorem type or source")
        result = original_final(cache / (str(theorem["final_artifact"]) + ".zip"), theorem)
        sources.append({"declaration": theorem["declaration"], "type_sha256": digest(plan["canonical"]["statement"].encode()),
                        "worker": theorem["worker"], "source_blob": git_blob(raw), "original_final": result})
    index = {"proofs": sources, "files": {name: {"bytes": len(raw), "sha256": digest(raw), "blob": git_blob(raw)} for name, raw in stage.items()}}
    raw_index = (json.dumps(index, indent=2, sort_keys=True) + "\n").encode()
    stage["custody.json"] = raw_index
    (cache / "custody.json").write_bytes(raw_index)
    print("W402_COMPLETE_THEOREM_CUSTODY " + json.dumps({"worker": publish(stage), "proofs": len(sources),
          "original_archives": len(stage) - 1, "bytes": sum(len(raw) for raw in stage.values()),
          "index_sha256": digest(raw_index)}), flush=True)


if __name__ == "__main__":
    main()
