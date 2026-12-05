"""Verify and persist the completed ordinary-kernel proof for historical IDs 1997–2042."""
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/aux-w117-frontier6"
RUN = 47539643747
ARTIFACT = 15951098231
HEAD = "c68e6454865b55ee495c627557c7bda7ed44746e"
DIGEST = "1c8ccf5c28549ff834a43438216b81fa57ec5123f596baad66dfb1033b6edec5"
DEST = Path("research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/historical-six/shared-25-prefix/signed-ap-kernel/physical")

def sha(b):
    return hashlib.sha256(b).hexdigest()

def command(*args, cwd=None, check=True):
    return subprocess.run(args, cwd=cwd, check=check, capture_output=True)

def main():
    working = Path(sys.argv[1]).resolve()
    prefix = f"repos/{REPO}/actions/artifacts/{ARTIFACT}"
    official = json.loads(command("gh", "api", prefix).stdout)
    assert official["digest"] == "sha256:"+DIGEST
    assert official["workflow_run"]["id"] == RUN
    assert official["workflow_run"]["head_sha"] == HEAD
    data = command("gh", "api", prefix+"/zip").stdout
    assert len(data) == official["size_in_bytes"] == 30077816 and sha(data) == DIGEST
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        receipt = json.loads(z.read("verified.json"))
        assert receipt["head"] == HEAD
        assert receipt["canonical_guard_ids"] == list(range(1997, 2043))
        assert receipt["whole_H4_proved"] is False
        assert receipt["native"]["ordinals"] == 1336506
        assert receipt["native"]["raw_sha256"] == "cb20c8862c4c5a287618de87fba1f2a048ff5bd2bdfd4df02e6fc168d1696406"
        ap = gzip.decompress(z.read("prefix18-original-ap.u16.gz"))
        assert len(ap) == 2*1336506 and sha(ap) == receipt["native"]["raw_sha256"]
        records = [json.loads(line) for line in z.read("steps.jsonl").splitlines()]
        assert [r["module"] for r in records] == receipt["modules"] and len(records) == 736
        for r in records:
            assert r["exit"] == 0 and r["time"].split()[-1] == "0"
            assert not re.search(r"warning:|error:|sorryAx|Lean\.ofReduceBool", r["stdout"])
        log = z.read("Prefix18Original.log").decode()
        assert log == receipt["axiom_log"]
        axs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
        assert [v for v, _ in axs] == ["GreenHitting.F6Prefix18.signedOriginal", "GreenHitting.F6Prefix18.allFortySix"]
        assert all(set(x.strip() for x in ls.split(',')) <= {"propext", "Classical.choice", "Quot.sound"} for _, ls in axs)
        sources = z.read("source-objects.tgz")
        assert sha(sources) == receipt["object_archive_sha256"]
        observed = {}
        with tarfile.open(fileobj=io.BytesIO(sources), mode="r:gz") as t:
            for obj in t.getmembers():
                if obj.isfile():
                    observed[obj.name] = sha(t.extractfile(obj).read())
        expected = {f"{m}.{e}" for m in receipt["modules"] for e in ("lean", "olean")}
        assert set(observed) == expected and observed == receipt["source_object_sha256"]
        summary = {"github_run": RUN, "original_head": HEAD, "artifact": ARTIFACT,
                   "archive_sha256": DIGEST, "bytes": len(data), "files": len(z.namelist()),
                   "lean": receipt["lean"], "formal": receipt["formal"], "mathlib": receipt["mathlib"],
                   "commands_checked": len(records), "source_objects_checked": len(observed),
                   "exact_axiom_output": log, "final_lean_sha256": observed["Prefix18Original.lean"],
                   "final_olean_sha256": observed["Prefix18Original.olean"],
                   "numeric_cut_count": receipt["partition"]["chunk_count"],
                   "complete_Green_H4": False}
    files = {"kernel-official.zip": data, "verified-members.json": (json.dumps(summary, indent=2)+"\n").encode()}
    for _ in range(6):
        command("git", "fetch", "origin", "refs/heads/"+BRANCH, cwd=working)
        command("git", "switch", "--detach", "FETCH_HEAD", cwd=working)
        path = working / DEST
        path.mkdir(parents=True, exist_ok=True)
        for n, b in files.items():
            target = path/n
            if target.exists() and target.read_bytes() != b:
                raise ValueError("conflicting existing physical receipt "+n)
            target.write_bytes(b)
        command("git", "add", "--sparse", "--", str(DEST), cwd=working)
        if command("git", "diff", "--cached", "--quiet", cwd=working, check=False).returncode == 0:
            print(json.dumps(summary), flush=True)
            return
        command("git", "-c", "user.name=W117 proof archive", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                "commit", "-m", "W117 preserve and hash every original 46-guard kernel source and object, zero sorry", cwd=working)
        pushed = command("git", "push", "origin", "HEAD:refs/heads/"+BRANCH, cwd=working, check=False)
        if pushed.returncode == 0:
            print(command("git", "rev-parse", "HEAD", cwd=working).stdout.decode().strip(), flush=True)
            print(json.dumps(summary), flush=True)
            return
        if b"non-fast-forward" not in pushed.stderr and b"fetch first" not in pushed.stderr and b"stale info" not in pushed.stderr:
            raise RuntimeError(pushed.stderr.decode())
        time.sleep(5)
    raise RuntimeError("continuous branch advancement prevented recording the verified physical archive")

if __name__ == "__main__":
    main()
