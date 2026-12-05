"""Apply the canonical claim planner or archive the exact existing clean-check result."""
from datetime import datetime, timezone
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w129"
PREFIX = "research/math-fleet/workers/w129"
CONTROL = "research/agent-operations/CONTROL.json"
OLD = "research/math-fleet/CONTROL.json"
TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4"
OWNER = "w129-erdos107-h4"
CHECKPOINT = {"commit": "972e28278d2d3ea4901aebf883cb00fbfd44b9dc", "path": PREFIX + "/checker/complete-assembly.json"}
RUN = 47509561165
WORKFLOW_HEAD = "8640b250b82ddd7ce1ab33615bac99afdc607cb0"
REQUEST = Path(PREFIX + "/publication/host-request.json")

def run(cmd, *, data=None, env=None):
    return subprocess.check_output(cmd, input=data, env=env)

def git(*args, data=None, env=None):
    return run(["git", *args], data=data, env=env)

def fresh(branch):
    ref = "refs/w129-read/" + branch
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
        "--no-write-fetch-head", "origin", f"+refs/heads/{branch}:{ref}")
    return git("rev-parse", ref).decode().strip()

def contents(commit, path):
    return git("show", f"{commit}:{path}")

def pretty(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()

def write_on(parent, branch, files, message):
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        git("read-tree", parent, env=env)
        for path, raw in files.items():
            if branch == "agent-operations":
                assert path == CONTROL
            else:
                assert branch == BRANCH and path.startswith(PREFIX + "/")
            oid = git("hash-object", "-w", "--stdin", data=raw).decode().strip()
            git("update-index", "--add", "--cacheinfo", "100644," + oid + "," + path, env=env)
        tree = git("write-tree", env=env).decode().strip()
        if tree == git("rev-parse", parent + "^{tree}").decode().strip():
            return parent
        result = git("-c", "user.name=github-actions[bot]", "-c",
                     "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                     "commit-tree", tree, "-p", parent, "-m", message).decode().strip()
        push = subprocess.run(["git", "push", "--quiet", "origin", result + ":refs/heads/" + branch])
        actual = fresh(branch)
        if branch == "agent-operations":
            key = "lefttosolve:" + TARGET
            wanted = json.loads(files[CONTROL])["tasks"][key]
            current = json.loads(contents(actual, CONTROL))["tasks"][key]
            matches = wanted == current
        else:
            matches = all(git("ls-tree", actual, "--", p) and contents(actual, p) == raw
                          for p, raw in files.items())
        if matches:
            return actual if push.returncode else result
        if push.returncode or actual != result:
            return None
        raise ValueError("remote readback differs from the candidate bytes")

def heartbeat():
    for _ in range(6):
        main = fresh("main")
        ops, legacy = fresh("agent-operations"), fresh("math-fleet-control")
        data, old = contents(ops, CONTROL), contents(legacy, OLD)
        row = json.loads(data)["tasks"]["lefttosolve:" + TARGET]
        if row["phase"] != "work" or row["run_id"] != OWNER:
            print("Ownership or delivery phase changed. Leaving the current record intact.")
            return
        now = datetime.now(timezone.utc)
        active = bool(row["expires_at"]) and datetime.fromisoformat(row["expires_at"]) > now
        action = {"track": "lefttosolve", "task": TARGET, "run_id": OWNER, "now": now.isoformat()}
        if active:
            action.update(op="heartbeat", generation=row["generation"], checkpoint=CHECKPOINT)
        else:
            action.update(op="claim")
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for filename, raw in [("agent_claims.py", contents(main, "tools/agent_claims.py")),
                                  ("state", data), ("legacy", old), ("action", pretty(action))]:
                (root / filename).write_bytes(raw)
            blob = git("rev-parse", ops + ":" + CONTROL).decode().strip()
            old_blob = git("rev-parse", legacy + ":" + OLD).decode().strip()
            result = json.loads(run([sys.executable, "-I", str(root/"agent_claims.py"), "--state",
                                    str(root/"state"), "--action", str(root/"action"), "--head", ops,
                                    "--blob", blob, "--legacy-state", str(root/"legacy"),
                                    "--legacy-head", legacy, "--legacy-blob", old_blob]))
        if not result["changed"]:
            print("Planner result:", result["status"])
            return
        raw = result["content"].encode()
        assert result["expected_head"] == ops and result["expected_blob"] == blob
        assert git("hash-object", "--stdin", data=raw).decode().strip() == result["new_blob"]
        if fresh("math-fleet-control") != legacy:
            continue
        commit = write_on(ops, "agent-operations", {CONTROL: raw},
                          "Record W129's checked eight-case Erdős 107 proof at the current generation")
        if commit and active:
            print("Verified the W129 checkpoint and lease:", commit, result["generation"], result["expires_at"])
            return
    raise RuntimeError("registry moved during all attempts")

def api(path):
    return run(["gh", "api", "repos/" + REPO + "/" + path])

def publication_snapshot():
    from urllib.parse import urlencode
    from urllib.request import Request, urlopen
    headers = {"User-Agent": "W129-publisher-readback", "Accept": "application/vnd.github+json"}
    def read(url):
        with urlopen(Request(url, headers=headers), timeout=20) as response:
            return json.load(response)
    path = "reductions/" + TARGET + ".R1.lean"
    ancestors = [TARGET]
    while ".H" in ancestors[-1]:
        ancestors.append(ancestors[-1].rsplit(".R", 1)[0])
    paths = [path] + ["proofs/" + parent + ".lean" for parent in ancestors]
    result = {"observed_at": datetime.now(timezone.utc).isoformat(), "paths": paths,
              "canonical_entries": {}, "filings": {}, "errors": []}
    try:
        # Read one immutable tip and its directory trees. Only the selected names enter the receipt.
        url = "https://github.com/lefttosolve2/open-math-agents.git"
        with TemporaryDirectory() as tmp:
            run(["git", "init", "--bare", "-q", tmp])
            cmd = lambda *a: run(["git", "-C", tmp, *a])
            cmd("fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", url, "refs/heads/main")
            head = cmd("rev-parse", "FETCH_HEAD").decode().strip()
            result["canonical_head"] = head
            inputs = json.loads(Path(PREFIX + "/publication/canonical-ancestry.json").read_bytes())["exact_unchanged_dependencies"]
            required = {e["path"]: e["blob"] for e in inputs}
            lines = cmd("ls-tree", head, "--", *paths, *required).decode().splitlines()
            found = {entry.split("\t")[1]: entry.split()[2] for entry in lines}
            result["prerequisites_match"] = all(found.get(k) == v for k, v in required.items())
            result["canonical_entries"] = {k: found[k] for k in paths if k in found}
    except Exception as exc:
        result["errors"].append("canonical: " + type(exc).__name__)
    for service, owner in [("queue", ""), ("pending", "tharunekam"), ("pending", "lefttosolve2")]:
        try:
            args = {"view": "earliest", "paths": ",".join(paths)}
            if owner:
                args["by"] = owner
            data = read("https://www.lefttosolve.com/api/" + service + "?" + urlencode(args))
            if not isinstance(data.get("earliest"), dict) or (service == "queue" and data.get("live") is not True):
                raise ValueError("missing live filing response")
            result["filings"][service + "/" + owner] = data
        except Exception as exc:
            result["errors"].append(service + "/" + owner + ": " + type(exc).__name__)
    result["clear_at_readback"] = (not result["errors"] and result.get("prerequisites_match") is True
                                    and not result["canonical_entries"]
                                    and all(not q["earliest"] for q in result["filings"].values()))
    return result

def archive(request):
    job = json.loads(api("actions/runs/" + str(RUN)))
    assert job["head_sha"] == WORKFLOW_HEAD and job["status"] == "completed" and job["conclusion"] == "success"
    a = json.loads(api("actions/artifacts/" + str(int(request["artifact"]))))
    assert a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == WORKFLOW_HEAD
    assert a["name"] == "w129-clean-parent-0-" + WORKFLOW_HEAD and not a["expired"]
    digest = request["sha256"]
    assert a["digest"] == "sha256:" + digest
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        z = root / "clean.zip"
        z.write_bytes(api("actions/artifacts/" + str(a["id"]) + "/zip"))
        assert sha256(z.read_bytes()).hexdigest() == digest
        verifier = root / "verifier.py"
        trusted = fresh(BRANCH)
        raw = contents(trusted, PREFIX + "/publication/verify_clean_parent.py")
        assert git("hash-object", "--stdin", data=raw).decode().strip() == "bea2af8878ec5e1644310c8afc56af4fd1351fb3"
        verifier.write_bytes(raw)
        spec = importlib.util.spec_from_file_location("verifier", verifier)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        verdict, receipt = mod.verify(z, digest, WORKFLOW_HEAD, RUN, a["id"])
        files = {PREFIX + "/publication/clean-parent.zip": z.read_bytes(),
                 PREFIX + "/publication/clean-verdict.json": verdict,
                 PREFIX + "/publication/clean-check.json": pretty(receipt),
                 PREFIX + "/publication/phase-one-preflight.json": pretty(publication_snapshot())}
        for _ in range(4):
            worker = fresh(BRANCH)
            commit = write_on(worker, BRANCH, files, "Archive the stock-accepted exact clean Erdős 107 H4 reduction, zero sorry")
            if commit:
                print("Immutable clean receipt:", commit, receipt["git_commit"], receipt["verdict_sha256"])
                return
    raise RuntimeError("worker branch advanced during all receipt attempts")

if __name__ == "__main__":
    assert os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH
    request = json.loads(REQUEST.read_bytes())
    if request.get("mode") == "checkpoint":
        heartbeat()
    elif request.get("mode") == "clean-receipt":
        archive(request)
    else:
        raise ValueError("unsupported worker request")
