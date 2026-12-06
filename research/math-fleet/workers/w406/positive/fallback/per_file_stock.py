"""Run the four registered W406 stock checks and publish each original verdict as it arrives."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from check_fallback import FILES, git, stage

EXPECTED = {
    "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean": "a85f570615805b4f734d39b1c2969d3d8f81d114",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean": "049dd83f2080dd07546aec48ba77b7259a2de43b",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean": "bb6e3f84d4eed5d40d76adc8046c7027f6a8ed78",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean": "66a841f3abaedd6563aa8b94884cfcca37f4f9aa"
}
SHORT = {name: "short/" + name for name in FILES if name.endswith((".H3.lean", ".H4.lean"))}
BRANCH = "research/math-fleet/w406"


def publish(relative, payload):
    raw = (json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/contents/{relative}"
    request = {"branch": BRANCH, "message": "Erdos1052 prime-43: record exact "
               + payload["verdict"].get("verdict", "fault") + " stock verdict for "
               + payload["file"].split("/")[-1] + " (0 sorry)",
               "content": base64.b64encode(raw).decode("ascii")}
    for attempt in range(5):
        result = subprocess.run(["gh", "api", "--method", "PUT", endpoint, "--input", "-"],
                                input=json.dumps(request), text=True, capture_output=True)
        if result.returncode == 0:
            return
        lookup = subprocess.run(["gh", "api", endpoint + "?ref=" + BRANCH],
                                text=True, capture_output=True)
        if lookup.returncode == 0:
            existing = json.loads(lookup.stdout)
            if existing["sha"] == hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest():
                return
            raise RuntimeError("conflicting receipt already exists at " + relative)
        if attempt == 4:
            raise RuntimeError(result.stderr)
        time.sleep(2 ** attempt)


def plan():
    root = FILES[0]
    if os.environ.get("REFLECTED_61") == "yes" or os.environ.get("DIRECT_61") == "yes" or os.environ.get("ADAPTIVE_61") == "yes":
        leaf = FILES[-1]
        if not leaf.endswith(".H2.lean"):
            raise ValueError("unexpected registered prime-61 child")
        if os.environ.get("REFLECTED_61") == "yes":
            return [root, leaf], [leaf], {leaf: "cohorts/" + leaf}, {**EXPECTED, leaf: "c5d6b540cdccc9581d4be3b5bd2abab44d3acd8c"}
        if os.environ.get("DIRECT_61") == "yes":
            return [root, leaf], [leaf], {leaf: "direct-rows/" + leaf}, {**EXPECTED, leaf: "4812a4a9e6e62116143fc08e93591d6bb7fef673"}
        return [root, leaf], [leaf], {leaf: "adaptive/" + leaf}, {**EXPECTED, leaf: "3d039fc60c11da539a1f3023a3dcd73528c9ee16"}
    if os.environ.get("VERIFIED_PARENT") == "yes":
        return FILES, FILES[1:], SHORT, EXPECTED
    if os.environ.get("WARM_FULL") == "yes":
        sources = {**SHORT, root: "canonical-rule/" + root}
        expected = {**EXPECTED, root: "03028ad6c242307fcda2187f1d7daf46ef80f05f"}
        return FILES, FILES, sources, expected
    if os.environ.get("MERGED_RULE") == "yes":
        return [root], [root], {root: "canonical-rule/" + root}, {root: "03028ad6c242307fcda2187f1d7daf46ef80f05f"}
    if os.environ.get("SHORT_SIBLINGS") == "yes":
        return [root, *SHORT], list(SHORT), SHORT, EXPECTED
    return FILES, FILES, SHORT, EXPECTED


def isolate_adaptive_child(workspace, names):
    """Put the signed prerequisite in the parent of the one-file candidate commit."""
    canonical = workspace / "canonical"
    base = os.environ["BASE"]
    signed, leaf = names
    before = git(canonical, "rev-parse", "HEAD")
    if git(canonical, "rev-parse", "HEAD:" + signed) != EXPECTED[signed]:
        raise ValueError("signed prerequisite bytes differ from receipt 50488")
    with tempfile.TemporaryDirectory() as directory:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(directory) / "index"))
        def index(*args):
            return subprocess.check_output(["git", *args], cwd=canonical, env=env, text=True).strip()
        index("read-tree", base)
        index("update-index", "--add", "--cacheinfo", "100644," + EXPECTED[signed] + "," + signed)
        parent_tree = index("write-tree")
    parent = git(canonical, "commit-tree", parent_tree, "-p", base, "-m", "Stage signed finite-43 reduction 50488")
    candidate = git(canonical, "commit-tree", git(canonical, "rev-parse", "HEAD^{tree}"),
                    "-p", parent, "-m", "Prove the registered outer prime-61 child")
    if git(canonical, "diff", "--name-status", base, parent) != "A\t" + signed:
        raise ValueError("unexpected prerequisite commit")
    if git(canonical, "diff", "--name-status", parent, candidate) != "A\t" + leaf:
        raise ValueError("unexpected child candidate commit")
    git(canonical, "update-ref", "HEAD", candidate, before)
    result = {"base": base, "parent": parent, "signed_file": signed, "signed_blob": EXPECTED[signed],
              "candidate": candidate, "file": leaf, "blob": git(canonical, "rev-parse", "HEAD:" + leaf)}
    (workspace / "results/adaptive-candidate.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

def check(workspace):
    results = workspace / "results"
    canonical = workspace / "canonical"
    source = workspace / "work"
    worker = os.environ["WORKER"]
    env = dict(os.environ, OMA_FC=(workspace / "formal").as_posix())
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    outcomes = []
    staged, selected, sources, blobs = plan()
    for index, name in enumerate(FILES):
        if name not in selected:
            continue
        pinned_blob = blobs[name]
        if git(source, "rev-parse", "HEAD:" + worker + "/" + sources.get(name, name)) != pinned_blob:
            raise ValueError("worker source changed for " + name)
        if git(canonical, "rev-parse", "HEAD:" + name) != pinned_blob:
            raise ValueError("staged source changed for " + name)
        verdict_path = results / ("verdict-" + str(index) + ".json")
        args = ["bash", "tools/check.sh", name, verdict_path.as_posix()]
        if os.name == "nt":
            # Pass the path and locale bridge through Git Bash on native Windows.
            bridge = ('pwd() { builtin pwd -W "$@"; }; '
                      'python3() { command python3 -X utf8 "$@"; }; '
                      'export -f pwd python3; exec "$BASH" tools/check.sh "$@"')
            args = [os.environ["GIT_BASH"], "-c", bridge, "w406-stock", name, verdict_path.as_posix()]
        proc = subprocess.run(args, cwd=canonical, env=env, capture_output=True)
        stdout = proc.stdout.decode("utf-8", errors="backslashreplace")
        stderr = proc.stderr.decode("utf-8", errors="backslashreplace")
        verdict = json.loads(verdict_path.read_text(encoding="utf-8")) if verdict_path.is_file() else {
            "verdict": "fault", "reason": "stock checker produced no verdict"}
        # Keep the original compiler output independently of the envelope.
        (results / f"stock-{index}.stdout").write_bytes(proc.stdout)
        (results / f"stock-{index}.stderr").write_bytes(proc.stderr)
        (results / f"stock-{index}.exit").write_text(str(proc.returncode) + "\n", encoding="ascii")
        payload = {"file": name, "source_blob": pinned_blob, "argv": args,
                   "base": os.environ["BASE"], "formal_conjectures": os.environ["FCPIN"],
                   "mathlib": os.environ["MATHPIN"], "worker_commit": os.environ["GITHUB_SHA"],
                   "clean_commit": git(canonical, "rev-parse", "HEAD"),
                   "clean_tree": git(canonical, "rev-parse", "HEAD^{tree}"),
                   "clean_diff": git(canonical, "diff", "--name-status", "HEAD^", "HEAD"),
                   "ancestors": (results / "ancestor-blobs.txt").read_text().splitlines(),
                   "candidate_files": {n: blobs[n] for n in staged}, "run_id": int(os.environ["GITHUB_RUN_ID"]),
                   "job": os.environ["GITHUB_JOB"], "runner_os": os.environ["RUNNER_OS"],
                   "compiler": (results / "lean-version.txt").read_text(encoding="utf-8-sig").strip(),
                   "lean_archive_sha256": ((results / "lean-archive.sha256").read_text(encoding="utf-8-sig").strip()
                                           if (results / "lean-archive.sha256").is_file() else None),
                   "exit_code": proc.returncode, "verdict": verdict, "stdout": stdout, "stderr": stderr,
                   "stdout_sha256": hashlib.sha256(proc.stdout).hexdigest(),
                   "stderr_sha256": hashlib.sha256(proc.stderr).hexdigest()}
        filename = f"{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}-{index}.json"
        (results / filename).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        publish(worker + "/verification/" + filename, payload)
        print(name, proc.returncode, verdict, flush=True)
        accepted = proc.returncode == 0 and verdict.get("verdict") == "accepted"
        outcomes.append(accepted)
        if index == 0 and not accepted:
            break
    return 0 if len(outcomes) == len(selected) and all(outcomes) else 1


if __name__ == "__main__":
    root = Path(sys.argv[2]).resolve()
    if sys.argv[1] == "stage":
        staged, _, sources, _ = plan()
        stage(root, sources, staged)
        if os.environ.get("REFLECTED_61") == "yes" or os.environ.get("DIRECT_61") == "yes" or os.environ.get("ADAPTIVE_61") == "yes":
            isolate_adaptive_child(root, staged)
    elif sys.argv[1] == "check":
        sys.exit(check(root))
    else:
        raise ValueError(sys.argv[1])
