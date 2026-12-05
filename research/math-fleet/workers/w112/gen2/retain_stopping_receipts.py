"""Retain exact W112-only warm-check receipts while the local compiler host is offline."""
import hashlib
import io
import json
import os
import re
import subprocess
import time
import zipfile
from pathlib import Path

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w112"
CHECK = ".github/workflows/w112-arm-warm-second-weight.yml"
RUNS = {
    47514557364: "2e6672e921ec94ac2008c2c5deb2337dbe255764",
    47515891005: "36faa60e016fed7fe4922c91fa96a15a95618d88",
    47516122640: "6d3268ebba4bce75862a6784c3d79c1687cf3596",
    47516395842: "af7af9eade55ab4793f982641e43a300125c2010",
    47516943760: "d618cfb437579a3dc96069b437a7123856859790",
    47517244502: "1e8a299339e07f80b973eaf472604b30d5d1b7dd",
    47517954663: "0a19e24ef590fae9afca76550053d68997a0a277",
    47518565976: "9a0f3aace78eee764064e13e2abb822a27ec77a7",
    47518722874: "2ca902f3cdf06bb93af4148a8d05c22b4bdf6656",
}
BASE = "research/math-fleet/workers/w112/warm-cover-receipts"
CANONICAL = {
    "OMAStatements.S_mo_364725": "ee1683863e1a50d8a1f70997d2345c129b2f994c19f32f8b0bdcd6c3dc82fd8c",
    "OMAReductions.R_mo_364725_R2": "f04d09ab6fce885f36121911e92c78148aa7b074cbe660397aef5e276dae8258",
}
STD = ["propext", "Classical.choice", "Quot.sound"]
seen = set()


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{path}"]))


def persist(dest, payload, slug):
    for attempt in range(12):
        git("fetch", "-q", "--depth", "1", "--no-tags", "origin", f"refs/heads/{BRANCH}")
        git("reset", "--hard", "-q", "FETCH_HEAD")
        dest.mkdir(parents=True, exist_ok=True)
        updated = False
        for name, data in payload.items():
            file = dest / name
            if file.exists():
                assert file.read_bytes() == data, f"immutable mismatch {name}"
            else:
                file.write_bytes(data)
                updated = True
        if not updated:
            return
        git("add", "-f", "--", str(dest))
        git("commit", "-qm", f"MO364725: retain source-matched Lean checker output {slug} (0 sorry)")
        if subprocess.run(["git", "push", "-q", "origin", f"HEAD:refs/heads/{BRANCH}"]).returncode == 0:
            return
        time.sleep(min(2 + attempt, 10))
    raise RuntimeError("repeated concurrent W112 ref updates")


def archive(run, item):
    name = item["name"]
    match = re.fullmatch(rf"w112-warm-{run}-(\d+)-r([1-3])-([a-f0-9]{{40}})", name)
    assert match and not item["expired"]
    attempt, number = map(int, match.group(1, 2))
    sha = match.group(3)
    info = item["workflow_run"]
    assert (info["id"], info["head_sha"], info["head_branch"]) == (run, RUNS[run], BRANCH)
    assert 0 < item["size_in_bytes"] < 32_000_000
    blob = subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/artifacts/{item['id']}/zip"])
    assert len(blob) == item["size_in_bytes"]
    assert item["digest"] == "sha256:" + hashlib.sha256(blob).hexdigest()
    git("fetch", "-q", "--no-tags", "--depth", "1", "--filter=blob:none", "origin", sha)
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) and sum(x.file_size for x in z.infolist()) < 100_000_000
        receipt_bytes = z.read("receipt.json")
        receipt = json.loads(receipt_bytes)
        assert (receipt["source_commit"], receipt["workflow_commit"], receipt["run_id"], receipt["round"]) == (sha, RUNS[run], str(run), number)
        assert receipt["observed_worker_ref"] == f"refs/heads/{BRANCH}"
        assert receipt["canonical_commit"] == "cad8c3f8ec2d63e4ec3afcaf9b23ff2daf129462"
        assert receipt["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        assert receipt["mathlib_revision"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert receipt["runner_arch"] == "aarch64"
        version = z.read("lean-version.txt").decode()
        assert "aarch64" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        allow = {"receipt.json", "cache.log", "lean-version.txt"}
        for module, s in receipt["sources"].items():
            assert re.fullmatch(r"[A-Za-z0-9_.]+", module) and s["origin"] in {"worker","canonical"}
            entry = f"sources/{s['origin']}/{module}.lean"
            assert s["snapshot"] == entry
            data = z.read(entry)
            assert hashlib.sha256(data).hexdigest() == s["sha256"]
            assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == s["blob"]
            if s["origin"] == "worker":
                assert s["commit"] == sha and s["path"].startswith("research/math-fleet/workers/w112/")
                assert git("rev-parse", sha+":"+s["path"]) == s["blob"]
            else:
                assert s["commit"] == receipt["canonical_commit"] and s["sha256"] == CANONICAL[module]
            allow.add(entry)
        failures, axioms = [], {}
        for c in receipt["commands"]:
            label = c["label"]
            assert re.fullmatch(r"[A-Za-z0-9_.-]+", label)
            logs = []
            for stream in ("stdout", "stderr"):
                entry = f"{label}.{stream}.log"
                allow.add(entry)
                logs.append(z.read(entry).decode())
            if c["exit_code"]:
                failures.append({"command": label, "exit_code": c["exit_code"], "stdout": logs[0], "stderr": logs[1]})
            if label.endswith("-axioms"):
                pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
                for decl, items in re.findall(pattern, logs[0]):
                    assert decl not in axioms
                    axioms[decl] = [a.strip() for a in items.split(",") if a.strip()]
        assert set(names)-{"sources/","sources/worker/","sources/canonical/"} == allow
        for entry in allow:
            assert not re.search(rb"gh[pousr]_[A-Za-z0-9_]{26,}|github_pat_[A-Za-z0-9_]{22,}|-----BEGIN (?:[A-Z0-9]+ )?PRIVATE KEY-----", z.read(entry))
        if receipt["accepted"]:
            assert not failures and set(axioms) == set(receipt["declarations"])
            assert all(set(a) <= set(STD) for a in axioms.values())
    metadata = dict(id=item["id"],run=run,attempt=attempt,round=number,source=sha,workflow=RUNS[run],bytes=len(blob),digest=item["digest"])
    summary = dict(source_commit=sha,accepted=receipt["accepted"],commands=len(receipt["commands"]),
        sources=len(receipt["sources"]),declared=len(receipt["declarations"]),audited=len(axioms),
        checked=receipt["checked"],failed_commands=failures,axioms=axioms)
    fmt = lambda obj: (json.dumps(obj,indent=2)+"\n").encode()
    dest = Path(BASE, f"{run}-{attempt}", f"r{number}-{sha}")
    persist(dest, {"checker.zip":blob,"receipt.json":receipt_bytes,"artifact.json":fmt(metadata),"audit.json":fmt(summary)}, f"{run}-{attempt}-r{number}")
    print(f"Archived {dest}: accepted={receipt['accepted']}, {len(axioms)} axiom reports",flush=True)


assert os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == f"refs/heads/{BRANCH}"
git("config", "user.name", "github-actions[bot]")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
deadline = time.monotonic()+115*60
terminal = set()
while True:
    for run, pin in RUNS.items():
        if run in terminal:
            continue
        info = api(f"runs/{run}")
        assert (info["head_sha"], info["head_branch"], info["path"]) == (pin,BRANCH,CHECK)
        if info["status"] == "queued":
            continue
        items = api(f"runs/{run}/artifacts")["artifacts"]
        for item in items:
            if item["id"] not in seen:
                archive(run,item)
                seen.add(item["id"])
        if info["status"] == "completed":
            assert items or info["conclusion"] != "success"
            terminal.add(run)
    if len(terminal) == len(RUNS):
        break
    if time.monotonic() > deadline:
        raise RuntimeError(f"source runs still pending after bounded collection: {set(RUNS)-set(terminal)}")
    time.sleep(55)
