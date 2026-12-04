#!/usr/bin/env python3
"""Re-pin the reviewed read-only w35 adapter to a newly committed forest candidate."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT / "official-forest-v1"
WORKER = "research/math-fleet/workers/w35/"



def hash256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def render(folder, source, claimed_sha256, claimed_blob, candidate_commit, remote_path, version, base_audit):
    template = json.loads((ORIGINAL / "manifest.json").read_bytes())
    old = template["candidate"]
    proof = source.read_bytes()
    require(version >= 2, "V1 is frozen")
    require(folder.name == f"official-forest-v{version}", "wrong packet folder")
    require(not folder.exists(), "destination already exists; retain it for exact replay")
    require(source.name == Path(old["path"]).name, "different target")
    require(re.fullmatch(r"[0-9a-f]{40}", candidate_commit), "invalid immutable candidate commit")
    require(0 < len(proof) <= 524288 and hash256(proof) == claimed_sha256 and git_blob(proof) == claimed_blob,
            "candidate identity differs from independently supplied hashes")
    require(remote_path.startswith(WORKER + "runs/") and remote_path.endswith("/" + old["path"])
            and re.fullmatch(r"[a-zA-Z0-9._/-]+", remote_path) and ".." not in Path(remote_path).parts,
            "unexpected immutable worker path")
    current = json.loads(base_audit.read_bytes())
    entries = json.loads((ORIGINAL / "canonical-cache.json").read_bytes())["entries"]
    base = current["head"]
    require(re.fullmatch(r"[0-9a-f]{40}", base) and current["all_match"], "unconfirmed upstream base")
    audited = {row["path"]:row for row in current["audit"]}
    require(all(audited[row["path"]]["matches"] and audited[row["path"]]["observed"] == row["git_blob"]
                for row in entries), "deep canonical ancestry mismatch")
    require(all(audited[path]["matches"] and audited[path]["observed"] == blob for path,blob in template["pinned_checker_tools"].items()),
            "unpinned checker tools at chosen base")
    require(current.get("formal_commit") == template["formal_commit"], "catalog runtime pin differs")
    require(old["path"] in audited and audited[old["path"]]["expected"] is None
            and audited[old["path"]]["matches"], "target already present or not checked")
    new = dict(old, bytes=len(proof), sha256=claimed_sha256, git_blob=claimed_blob)
    stem, prior = f"official-forest-v{version}", "official-forest-v1"
    manifest = dict(template, base=base, candidate=new, candidate_commit=candidate_commit, candidate_source=remote_path)
    folder.mkdir()
    for name in ("canonical-cache.tar.gz", "primary-source-license.json"):
        shutil.copyfile(ORIGINAL / name, folder / name)
    cache_path = ORIGINAL / "canonical-cache.json"
    cache = json.loads(cache_path.read_bytes())
    cache["checker_commit"] = base
    write(folder / "canonical-cache.json", cache)
    warmup = (ORIGINAL / "warmup.py").read_text()
    warmup = warmup.replace(template["base"], base).replace(hash256(cache_path.read_bytes()), hash256((folder / "canonical-cache.json").read_bytes()))
    (folder / "warmup.py").write_text(warmup)
    for filename in ("workflow.yml", "run.py", "README.md"):
        text = (ORIGINAL / filename).read_text()
        if filename == "workflow.yml":
            old_dir = str(Path(template["candidate_source"]).parent) + "/"
            new_dir = str(Path(remote_path).parent) + "/"
            require(text.count(template["candidate_commit"]) == 1 and text.count(old_dir) == 1, "wrong original checkout template")
            text = text.replace(old_dir, new_dir)
        text = text.replace(template["base"],base).replace(prior,stem).replace(template["candidate_commit"],candidate_commit)
        text = text.replace(old["sha256"],claimed_sha256).replace(old["git_blob"],claimed_blob)
        text = text.replace(f"{old['bytes']:,}",f"{len(proof):,}")
        (folder / filename).write_text(text)
    write(folder / "manifest.json", manifest)
    shutil.copyfile(base_audit, folder / "confirmed-upstream-base.json")
    files = sorted(f for f in folder.iterdir() if f.is_file())
    push = {str(f.relative_to(ROOT.parent)): (f".github/workflows/math-fleet-w35-{stem}.yml" if f.name=="workflow.yml"
                                              else WORKER+stem+"/"+f.name) for f in files}
    write(folder / "push-map.json", push)
    return {"candidate":new,"candidate_commit":candidate_commit,"canonical_inputs":len(entries),
            "source_path":remote_path,"actual_checker_executed":False,
            "files":{f.name:hash256(f.read_bytes()) for f in files}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("source","sha256","git-blob","candidate-commit","remote-path","base-audit"):
        parser.add_argument("--"+arg, required=True)
    parser.add_argument("--version",type=int,required=True)
    args=parser.parse_args()
    receipt=render(ROOT/f"official-forest-v{args.version}",Path(args.source),args.sha256,args.git_blob,
                   args.candidate_commit,args.remote_path,args.version,Path(args.base_audit))
    print(json.dumps(receipt,indent=2))
