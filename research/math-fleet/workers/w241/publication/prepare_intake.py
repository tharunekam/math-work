"""Prepare atomic W241 publisher archive files from an immutable, twice-checked worker commit."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess

WORKER = "research/math-fleet/workers/w241"
ARCHIVE = "verification/oma-publication"
BRANCH = "research/math-fleet/w241"


def git(repo, *args):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", repo, *args])


def content(repo, ref, path):
    return git(repo, "show", ref + ":" + path)


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def render(data):
    return (json.dumps(data, indent=2, ensure_ascii=False) + "\n").encode()


def verify_stage(repo, worker, group, stage, path, meta):
    prefix = f"{WORKER}/receipts/{stage}/group{group}"
    rec = json.loads(content(repo, worker, prefix+".json"))
    raw = content(repo, worker, prefix+"-verdict.json")
    verdict = json.loads(raw)
    prerequisite = meta["prerequisite"] if group == 0 else next(iter(meta["files"]))
    if not (rec["file"] == path and rec["accepted"] and rec["exit_code"] == 0
            and rec["source_sha256"] == meta["files"][path]["sha256"]
            and rec["command"] == "bash /repo/tools/check.sh " + path + " /out/verdict.json"
            and rec["verdict_sha256"] == sha256(raw).hexdigest() and rec["verdict"] == verdict
            and verdict["file"] == path and verdict["ok"] is True and verdict["errors"] == []
            and verdict["verdict"] == "accepted" and verdict["prerequisite"] == prerequisite
            and "axioms within propext, Classical.choice, Quot.sound" in verdict["reason"]):
        raise ValueError("inconsistent " + stage + " proof receipt for " + path)
    if stage == "clean" and (rec["clean_commit"], rec["clean_tree"], rec["canonical_base"]) != (
            meta["head"], meta["tree"], meta["base"]):
        raise ValueError("different clean submission revision")
    return verdict["theorem"], raw


def prepare(repo, main, worker):
    ready = ARCHIVE + "/ready.json"
    old = content(repo,main,ready)
    manifest = json.loads(old)
    if manifest["version"] != 1 or render(manifest) != old:
        raise ValueError("unexpected publisher manifest format")
    if b"submission_groups" not in content(repo,main,"tools/oma_publish.py"):
        raise ValueError("atomic submission_groups are unavailable on this revision")
    meta = json.loads(content(repo,worker,WORKER+"/publication/release/clean.json"))
    paths = list(meta["files"])
    if len(paths) != 5 or not paths[0].startswith("reductions/") or not all(
            p.startswith("proofs/") for p in paths[1:]):
        raise ValueError("expected the H2 reduction followed by all four leaf proofs")
    updates = {}
    for i,path in enumerate(paths):
        row = meta["files"][path]
        src = WORKER + "/split/ready/" + path
        raw = content(repo,worker,src)
        if len(raw) != row["bytes"] or blob(raw) != row["blob"] or sha256(raw).hexdigest() != row["sha256"]:
            raise ValueError("different source bytes for " + path)
        first,_ = verify_stage(repo,worker,i,"primary",path,meta)
        final,verdict = verify_stage(repo,worker,i,"clean",path,meta)
        if first != final:
            raise ValueError("different theorem throughout the recertification")
        dst = ARCHIVE + "/" + path
        receipt = ARCHIVE + "/receipts/" + Path(path).stem + ".json"
        entry = {"blob":row["blob"], "checked_against":meta["base"],
                 "kind":"new reduction" if i==0 else "new exact proof", "path":path,
                 "receipt":receipt, "receipt_sha256":sha256(verdict).hexdigest(),
                 "sha256":row["sha256"], "source":dst, "source_branch":BRANCH,
                 "source_commit":worker, "source_path":src}
        current = [v for v in manifest["files"] if v["path"] == path]
        keys = ("blob","checked_against","receipt","receipt_sha256","sha256","source")
        if current:
            if len(current) != 1 or any(current[0].get(k) != entry[k] for k in keys):
                raise ValueError("occupied intake row for " + path)
        else:
            manifest["files"].append(entry)
        for name,data in [(dst,raw),(receipt,verdict)]:
            if git(repo,"ls-tree",main,"--",name):
                if content(repo,main,name) != data:
                    raise ValueError("different archived bytes at " + name)
            else:
                updates[name] = data
    members = set(paths)
    if any(members.intersection(g) for g in manifest["paired_submissions"]):
        raise ValueError("overlap with an existing pair")
    groups = manifest.setdefault("submission_groups", [])
    same = [g for g in groups if members.intersection(g)]
    if same and same != [paths]:
        raise ValueError("overlap with an incompatible atomic group")
    if not same:
        groups.append(paths)
    encoded = render(manifest)
    if old != encoded:
        updates[ready] = encoded
    return updates, paths


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("math_work", type=Path)
    parser.add_argument("main_commit")
    parser.add_argument("worker_commit")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    updates, paths = prepare(args.math_work,args.main_commit,args.worker_commit)
    for name,data in updates.items():
        location=args.destination/name
        location.parent.mkdir(parents=True,exist_ok=True)
        location.write_bytes(data)
    print(json.dumps({"main":args.main_commit,"worker":args.worker_commit,"submission_group":paths,
                      "files":{name:blob(raw) for name,raw in updates.items()}},indent=2))
