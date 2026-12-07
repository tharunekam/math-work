"""Pinned, resumable two-native-host census for three D112=1637 maximal-pivot candidates."""
import base64
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import zlib

BRANCH = "research/math-fleet/w102"
SOURCE = "587f28e42ed6d9a7bd8e6fb630c264ab94f3479d"
DIRECTORY = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/translated-singletons/physical-class-singletons/D112-global/ambient-hosts"
PILOT = [308, 311, 912]
INPUTS = ["screen-coupled-maximal-native.cpp", "screen-maximal-short-native.cpp",
          "enumerate-host-domain.cpp", "host-domains-arc.hpp", "D112-cap-master.json",
          "D112-signed.txt", "D112-compulsory-host.txt"]
DOMAIN = "1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055"
CARRIERS = "e0222fa8611cdb94efc0d60aab66564ad9915cb428dced6ec0b853f94986cf2b"
MASK = "44fc74ebae28925564546403cdf6ae1924d2a9d0036f8b45a8d0eeb6481de7be"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(*args, check=True, data=None, env=None):
    return subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=check, env=env)

def sync():
    git("fetch", "--quiet", "--no-tags", "origin", f"refs/heads/{BRANCH}")
    return git("rev-parse", "FETCH_HEAD").stdout.decode().strip()

def destination(pivot):
    return f"{DIRECTORY}/coupled-maximal-native/{SOURCE[:12]}/pivot-{pivot}"

def existing(tip, pivot):
    dest = destination(pivot)
    record = git("show", f"{tip}:{dest}/receipt.json", check=False)
    if record.returncode:
        if git("cat-file", "-e", f"{tip}:{dest}", check=False).returncode == 0:
            raise ValueError(f"incomplete pre-existing result at {dest}")
        return False
    r = json.loads(record.stdout)
    if r["source_commit"] != SOURCE or r["pivot"] != pivot:
        raise ValueError(f"conflicting receipt at {dest}")
    for name in ("groups.tsv", "marks.tsv.gz"):
        content = git("show", f"{tip}:{dest}/{name}").stdout
        if sha(content) != r["sha256"][name]:
            raise ValueError(f"stored digest mismatch at {dest}/{name}")
    return True

def publish(pivot, files, work):
    dest = destination(pivot)
    for attempt in range(12):
        tip = sync()
        if existing(tip, pivot):
            return
        index = work / "commit.index"
        if index.exists():
            index.unlink()
        env = os.environ.copy()
        env.update(GIT_INDEX_FILE=str(index), GIT_AUTHOR_NAME="W102 construction census",
                   GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
                   GIT_COMMITTER_NAME="W102 construction census",
                   GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
        git("read-tree", tip, env=env)
        for name, data in files.items():
            blob = git("hash-object", "-w", "--stdin", data=data).stdout.decode().strip()
            git("update-index", "--add", "--cacheinfo", f"100644,{blob},{dest}/{name}", env=env)
        tree = git("write-tree", env=env).stdout.decode().strip()
        message = f"mo-460505 W102: record coupled native pencil census for maximal pivot {pivot}"
        commit = git("commit-tree", tree, "-p", tip, "-m", message, env=env).stdout.decode().strip()
        pushed = git("push", "--porcelain", "origin", f"{commit}:refs/heads/{BRANCH}", check=False)
        if pushed.returncode == 0:
            print(f"published pivot {pivot} at {commit}", flush=True)
            return
        if sync() == tip:
            raise RuntimeError(pushed.stderr.decode())
        time.sleep(min(4, attempt+1))
    raise RuntimeError("CAS retries exhausted")

def process(work, pivot, hashes, compiler):
    prefix = work / f"pilot-{pivot}"
    cmd = [str(work / "census"), "prior-cap.bin", "D112-signed.txt", "domain.u16", "carriers.u16",
           "D112-compulsory-host.txt", "--joint-hosts", str(pivot), str(prefix)]
    checked = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=480)
    if checked.returncode:
        raise RuntimeError(checked.stdout + checked.stderr)
    if sha((work/"domain.u16").read_bytes()) != DOMAIN or sha((work/"carriers.u16").read_bytes()) != CARRIERS:
        raise ValueError("frozen domain or signed carrier universe mismatch")
    groups = (work/f"pilot-{pivot}-groups.tsv").read_bytes()
    marks = (work/f"pilot-{pivot}-marks.tsv").read_bytes()
    rows = list(csv.DictReader(groups.decode().splitlines(), delimiter="\t"))
    if len(rows) != 37 or len({r["group"] for r in rows}) != 37:
        raise ValueError("incomplete group grid")
    totals = {}
    for key in ("geometries", "first_kept", "pair_witness", "pair_unknown", "pair_rejected"):
        totals[key] = sum(int(r[key]) for r in rows)
    for r in rows:
        if int(r["geometries"]) != sum(int(r[k]) for k in ("pair_witness","pair_unknown","pair_rejected")):
            raise ValueError("group domain mismatch")
        if int(r["pair_witness"])+int(r["pair_unknown"]) > int(r["first_kept"]):
            raise ValueError("two-host relaxation expanded domain")
    data = {"groups.tsv": groups, "marks.tsv.gz": gzip.compress(marks,mtime=0)}
    record = dict(pivot=pivot, source_commit=SOURCE, condition="original sample 323; D112=1637; proposed weight 12",
                  pinned_input_sha256=hashes, compiler=compiler, command=cmd[1:-1]+["OUTPUT_PREFIX"],
                  exit_status=0, frozen_census=json.loads(checked.stdout), totals=totals,
                  native_groups=37, independent_base_group=rows[0]["base_group"],
                  excluded_as_maximal=any(int(r["pair_witness"])+int(r["pair_unknown"]) == 0 for r in rows),
                  uncompressed_mark_table_sha256=sha(marks), sha256={k:sha(v) for k,v in data.items()},
                  run_url=os.environ["RUN_URL"])
    print(json.dumps(record,sort_keys=True),flush=True)
    data["receipt.json"] = (json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
    publish(pivot,data,work)

def main():
    request = json.loads(Path(sys.argv[1]).read_text())
    if os.environ["GITHUB_REPOSITORY"] != "tharunekam/math-work" or os.environ["GITHUB_REF"] != f"refs/heads/{BRANCH}":
        raise ValueError("unexpected repository or branch")
    if request != {"scope":"original sample 323, unbranched D112=1637 maximal pivot",
                   "source_commit":SOURCE, "pivots":PILOT, "pair_nodes_per_mark":5000}:
        raise ValueError("unexpected pilot request")
    if git("cat-file", "-e", SOURCE+"^{commit}",check=False).returncode:
        git("fetch","--quiet","--no-tags","origin",SOURCE)
    tip=sync()
    todo=[pivot for pivot in PILOT if not existing(tip,pivot)]
    if not todo:
        print("all immutable pilot results present")
        return
    with tempfile.TemporaryDirectory() as path:
        work=Path(path)
        hashes={}
        for name in INPUTS:
            data=git("show",f"{SOURCE}:{DIRECTORY}/{name}").stdout
            (work/name).write_bytes(data)
            hashes[name]=sha(data)
        encoded=json.loads((work/"D112-cap-master.json").read_text())
        raw=zlib.decompress(base64.b64decode(encoded["bitmask_zlib_base64"],validate=True))
        if sha(raw) != MASK or encoded["bitmask_sha256"] != MASK:
            raise ValueError("wrong prior cap mask")
        (work/"prior-cap.bin").write_bytes(raw)
        compiler=subprocess.run(["g++","--version"],capture_output=True,text=True,check=True).stdout.splitlines()[0]
        subprocess.run(["g++","-std=c++17","-O2","screen-coupled-maximal-native.cpp","-o","census"],
                       cwd=work,check=True,timeout=180)
        for pivot in todo:
            process(work,pivot,hashes,compiler)

if __name__ == "__main__":
    main()
