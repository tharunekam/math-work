"""Inspect every distinct proof/reduction directory in the existing complete PR census."""
from hashlib import sha1, sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import gzip
import json
import os
import re
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path("research/math-fleet/workers/w840/priority")
OUT = Path("direct-filing-evidence")
OUT.mkdir(exist_ok=True)
ORIGIN = "https://github.com/lefttosolve2/open-math-agents.git"
ROSTER = "0ae8e9f75eda3e10dec667ff837048cfaf8481909165e2dd4fa43686668ac318"
GROUPS = 8


def artifact(number, fingerprint, filename):
    path = Path(filename)
    if not path.is_file():
        with path.open("wb") as output:
            subprocess.run(["gh", "api", "repos/tharunekam/math-work/actions/artifacts/"+str(number)+"/zip"],
                           stdout=output, check=True, timeout=120)
    assert sha256(path.read_bytes()).hexdigest() == fingerprint, number
    return path


def main():
    spec = spec_from_file_location("native_git", ROOT / "erdos601-upstream.py")
    native = module_from_spec(spec)
    spec.loader.exec_module(native)
    meta = json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/actions/runs/47567904337/artifacts?per_page=100"]))
    archives = {row["name"]: row for row in meta["artifacts"]}
    replacement = json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/actions/runs/47577315017/artifacts?per_page=20"]))
    tail = {row["name"]:row for row in replacement["artifacts"]}
    pinned = artifact(15953295293, "3250c8535f3c53dae9807b2633709a63c574a487a2ee3ce75705cd634cb4adf0", "roster.zip")
    with ZipFile(pinned) as z:
        raw = gzip.decompress(z.read("roster.jsonl.gz"))
    assert sha256(raw).hexdigest() == ROSTER
    rows = [json.loads(line) for line in raw.splitlines()]
    assert len(rows) == 51754
    roots, commits = {}, {}
    for i in range(GROUPS):
        if i == 7:
            data = tail["prize-601-final-exact-root-7"]
            run_id = 47577315017
            assert data["id"] == 15957997738 and data["digest"] == "sha256:61beb59e0eb388f42a56a933fd89b81342ac1747262e9becb2f71339a9176676"
            assert data["workflow_run"]["head_sha"] == "5066b0b06e2f340e8391c85ec8c64ca6e8443c96"
        else:
            data = archives["prize-601-exact-root-"+str(i)]
            run_id = 47567904337
        assert data["workflow_run"]["id"] == run_id and not data["expired"]
        filename = artifact(data["id"], data["digest"].removeprefix("sha256:"), "shard-"+str(i)+".zip")
        with ZipFile(filename) as z:
            report = json.loads(z.read("result.json"))
            mapping = json.loads(gzip.decompress(z.read("commits.json.gz")))
            trees = json.loads(gzip.decompress(z.read("roots.json.gz")))
        assert report["roster_sha256"] == ROSTER and report["shard"] == i
        assert not report["missing_heads"] and not report["missing_roots"]
        wanted = {row["headRefOid"] for row in rows if int(row["headRefOid"][:8],16) % GROUPS == i}
        assert set(mapping) == wanted and set(mapping.values()) == set(trees)
        commits.update(mapping)
        for root, folders in trees.items():
            if root in roots:
                assert roots[root] == folders
            roots[root] = folders
    assert set(commits) == {row["headRefOid"] for row in rows}
    routes = {}
    for row in rows:
        root = commits[row["headRefOid"]]
        for folder, (mode, oid) in roots[root].items():
            if folder not in {"proofs", "reductions"}:
                continue
            assert mode in {"40000", "040000"}
            routes.setdefault(oid, []).append((row["number"], folder, row["headRefOid"], root))
    definitions = json.loads((ROOT/"finite-current-targets.json").read_bytes())
    exact, prefixes = {}, {}
    for key, item in definitions.items():
        for path in item["exact"]:
            exact.setdefault(path, set()).add(key)
        if item["alternatives"]:
            for folder in ("proofs", "reductions"):
                prefixes.setdefault(folder+"/"+item["alternatives"]+".R", set()).add(key)
    exact_names = {k.split("/",1)[1].encode() for k in exact}
    prefixes_names = {k.split("/",1)[1].encode() for k in prefixes}
    patterns = [re.escape(k)+b"\0" for k in exact_names] + [re.escape(k)+rb"[1-9][0-9]*(?:\.[RH][1-9][0-9]*)*(?:\.disproof)?\.lean\x00" for k in prefixes_names]
    quick = re.compile(b" (?:"+b"|".join(patterns)+b")")
    by_name = re.compile(b"(?:"+b"|".join([re.escape(n) for n in exact_names] + [re.escape(n)+rb"[1-9][0-9]*(?:\.[RH][1-9][0-9]*)*(?:\.disproof)?\.lean" for n in prefixes_names])+b")")
    def select(data):
        if not quick.search(data):
            return []
        return [(name.decode(), mode.decode(), blob) for mode, name, blob in native.entries(data)
                if by_name.fullmatch(name)]
    def read_dirs(kind, ids, db):
        assert kind == "filing-directories"
        commands = native.GIT + ["fetch", "-q", "--depth=1", "--no-tags", "--no-write-fetch-head",
                                 "--no-auto-maintenance", "--filter=tree:0", "--stdin", ORIGIN]
        try:
            subprocess.run(commands, cwd=db, env=native.ENV, input=("\n".join(ids)+"\n").encode(),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
        except subprocess.TimeoutExpired:
            # The batch scanner retries unresolved objects with successively smaller requests.
            print("Retry split for a timed-out Git pack of", len(ids), "directory trees", flush=True)
            return {}
        result = {}
        with subprocess.Popen(native.GIT+["cat-file", "--batch"], cwd=db, env=native.ENV,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for oid in ids:
                proc.stdin.write((oid+"\n").encode())
                proc.stdin.flush()
                header = proc.stdout.readline().split()
                if header == [oid.encode(), b"missing"]:
                    continue
                assert len(header) == 3 and header[:2] == [oid.encode(), b"tree"]
                content = proc.stdout.read(int(header[2]))
                assert len(content) == int(header[2]) and proc.stdout.read(1) == b"\n"
                assert sha1(b"tree "+header[2]+b"\0"+content).hexdigest() == oid
                result[oid] = select(content)
            proc.stdin.close()
        return result
    native.read_group = read_dirs
    native.OUT = OUT
    shard = int(os.environ["SHARD"])
    subset = [oid for oid in routes if int(oid[:8],16) % GROUPS == shard]
    previous = artifact(15958773534, "cad12094f7a7546e8a220fa1bc3dffb8b44bf6492f6c1ff7e98f98d3ee18dd63", "partial-four.zip")
    with ZipFile(previous) as z:
        done = json.loads(gzip.decompress(z.read("filing-directories.json.gz")))
    assert len(done) == 2176 and set(done) <= set(subset)
    missing = sorted(set(subset) - done.keys())
    print("REPLAY authenticated",len(done),"remaining",len(missing),flush=True)
    extra, gaps = native.scan("filing-directories", missing, 48)
    evidence = {**done, **extra}
    assert len(evidence) + len(gaps) == len(subset)
    if gaps:
        (OUT/"gaps.json").write_text(json.dumps(gaps))
        raise RuntimeError("Incomplete directory coverage")
    result = {key: [] for key in definitions}
    for oid, present in evidence.items():
        for name, mode, blob in present:
            for number, folder, head, root in routes[oid]:
                path = folder+"/"+name
                keys = set(exact.get(path, set()))
                for prefix, use in prefixes.items():
                    if path.startswith(prefix):
                        keys.update(use)
                for key in keys:
                    result[key].append({"number": number, "head": head, "root": root, "directory": oid,
                                        "path": path, "mode": mode, "blob": blob})
    packed = {"roster_sha256": ROSTER, "roster_count": len(rows), "shard": shard,
              "globally_distinct_directories": len(routes), "verified_directories": len(evidence),
              "gaps": gaps, "physical_hits": result, "finished": native.now(),
              "scope": "Physical presence at pinned PR heads. A positive result requires merge-base and current filing review."}
    (OUT/"files.json.gz").write_bytes(gzip.compress(json.dumps(packed, separators=(",",":")).encode(), mtime=0))
    print("FINITE_DIRECTORY_COVERAGE", json.dumps({k:v for k,v in packed.items() if k!="physical_hits"} |
          {"physical_hits": {key:len(values) for key,values in result.items()}}), flush=True)

if __name__ == "__main__":
    main()
