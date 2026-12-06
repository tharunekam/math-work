"""Archive accepted W388 judge artifacts without building or changing research sources."""
import base64
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

REPO = "tharunekam/math-work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGET = Path("research/math-fleet/workers/w388/verification")
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
branch = "research/math-fleet/w388"

def api(endpoint, raw=False):
    data = subprocess.check_output(["gh", "api", f"repos/{REPO}/{endpoint}"])
    return data if raw else json.loads(data)

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, path
    else:
        path.write_bytes(data)

def git(*args, check=True):
    return subprocess.run(["git", "-C", "worker", *args], check=check)

def core_only(row, raw, entries):
    """Verify the standalone core Lean run using its own native receipt format."""
    def txt(name):
        return entries[name].decode().strip()
    assert txt("commit.txt") == row["source_commit"]
    assert "version 4.33.1," in txt("lean-version.txt") and LEAN in txt("lean-version.txt")
    assert txt("exit.txt") == "0"
    command = txt("command.txt").split()
    module, spec = next(iter(row["modules"].items()))
    assert list(row["modules"]) == ["ThirtyProfile"]
    assert command == ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                       "--json", "-o", module + ".olean", module + ".lean"]
    source = entries[module + ".lean"]
    blob = hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
    assert blob == spec["blob"]
    inputs = dict(reversed(line.split(maxsplit=1)) for line in txt("inputs.sha256").splitlines())
    for filename in (module + ".lean", "verify.py", "certificate.json"):
        assert hashlib.sha256(entries[filename]).hexdigest() == inputs[filename]
    outputs = dict(reversed(line.split(maxsplit=1)) for line in txt("outputs.sha256").splitlines())
    assert re.fullmatch(r"[0-9a-f]{64}", outputs[module + ".olean"])
    proofs = {}
    for line in txt("lean.jsonl").splitlines():
        diag = json.loads(line)
        assert diag["severity"] == "information" and diag["fileName"] == module + ".lean"
        m = re.fullmatch(r"'(.+)' depends on axioms: \[([^]]*)\]", diag["data"])
        if m:
            key, axs = m.groups()
            axioms = [v.strip() for v in axs.split(",") if v.strip()]
        else:
            m = re.fullmatch(r"'(.+)' does not depend on any axioms", diag["data"])
            assert m, diag
            key, axioms = m.group(1), []
        assert key not in proofs and set(axioms) <= ALLOWED
        proofs[key] = axioms
    assert set(proofs) == set(spec["declarations"])
    return raw, dict(run=row["run"], job=row["job"], artifact=row["artifact"],
                     source_commit=row["source_commit"], source_blob=blob,
                     source_sha256=inputs[module + ".lean"], archive_sha256=row["sha256"],
                     archive_git_blob=hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest(),
                     archive_members=sorted(entries), bytes=len(raw), lean=txt("lean-version.txt"),
                     command=" ".join(command), exit_code=0, olean_sha256=outputs[module + ".olean"],
                     proofs=proofs, verdict="ACCEPTED")

def authenticated_result(row):
    rid, jid, aid = row["run"], row["job"], row["artifact"]
    run = api(f"actions/runs/{rid}")
    assert run["conclusion"] == "success" and run["head_sha"] == row["source_commit"]
    assert any(j["id"] == jid and j["conclusion"] == "success"
               for j in api(f"actions/runs/{rid}/jobs")["jobs"])
    art = api(f"actions/artifacts/{aid}")
    assert art["workflow_run"]["id"] == rid and art["workflow_run"]["head_sha"] == row["source_commit"]
    assert art["digest"] == "sha256:" + row["sha256"]
    raw = api(f"actions/artifacts/{aid}/zip", raw=True)
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    assert len(raw) == row["bytes"] == art["size_in_bytes"]
    with ZipFile(io.BytesIO(raw)) as z:
        names = [i.filename for i in z.infolist() if not i.is_dir()]
        assert len(names) == len(set(names))
        entries = {name: z.read(name) for name in names}
    if row["kind"] == "thirty-profile":
        return core_only(row, raw, entries)
    def txt(name):
        return entries[name].decode().strip()
    assert txt("source-commit.txt") == row["source_commit"]
    assert txt("formal-commit.txt") == FORMAL
    assert ["mathlib", MATHLIB] in [s.split() for s in txt("package-pins.tsv").splitlines()]
    assert "version 4.33.1," in txt("lean-version.txt") and LEAN in txt("lean-version.txt")
    source_hashes = dict(reversed(l.split(maxsplit=1)) for l in txt("sources.sha256").splitlines())
    if row.get("canonical_source_digest"):
        assert source_hashes["FormalConjectures/ErdosProblems/687.lean"] == row["canonical_source_digest"]
    outputs = {Path(name).name: sha for sha, name in
               [line.split(maxsplit=1) for line in txt("outputs.sha256").splitlines()]}
    audits = {}
    for m, spec in row["modules"].items():
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m)
        assert txt(m + ".exit") == "0" and re.fullmatch("[0-9a-f]{64}", outputs[m+".olean"])
        cmd = txt(m + ".command").split()
        assert cmd[:4] == ["lake", "env", "lean", "-j1"] and "-DwarningAsError=true" in cmd
        assert "--json" in cmd and "-o" in cmd and cmd[-1] == m+".lean"
        obj = api("git/blobs/" + spec["blob"])
        source = base64.b64decode(obj["content"])
        assert obj["sha"] == hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest() == spec["blob"]
        assert hashlib.sha256(source).hexdigest() == source_hashes[m + ".lean"]
        proofs = {}
        for line in txt(m + ".log").splitlines():
            diag = json.loads(line)
            assert diag["severity"] == "information" and diag["fileName"] == m+".lean"
            match = re.fullmatch(r"'(.+)' depends on axioms: \[([^]]*)\]", diag["data"])
            if match:
                theorem, axs = match.groups()
                axes = [a.strip() for a in axs.split(",") if a.strip()]
            else:
                match = re.fullmatch(r"'(.+)' does not depend on any axioms", diag["data"])
                assert match, diag
                theorem, axes = match.group(1), []
            assert theorem not in proofs and set(axes) <= ALLOWED
            proofs[theorem] = axes
        assert set(proofs) == set(spec["declarations"])
        audits[m] = dict(command=txt(m+".command"), exit_code=0, proofs=proofs,
                         source_sha256=source_hashes[m+".lean"], source_blob=spec["blob"],
                         olean_sha256=outputs[m+".olean"])
    return raw, dict(run=rid, job=jid, artifact=aid, source_commit=row["source_commit"],
                     source_sha256=row["sha256"], bytes=len(raw), modules=audits,
                     archive_git_blob=hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest(),
                     archive_members=sorted(names), formal_conjectures=FORMAL, mathlib=MATHLIB,
                     lean=txt("lean-version.txt"), verdict="ACCEPTED")

config = json.loads(Path(sys.argv[1]).read_text())
paths = []
for row in config["rows"]:
    assert row["kind"] in {"canonical-symmetric", "centered-window", "finite-prime-marks", "thirty-profile", "increment-closure", "periodic-increments", "reflected-subsets"}
    out = TARGET / row["kind"] / str(int(row["run"]))
    raw, summary = authenticated_result(row)
    items = {out / "original.zip": raw,
             out / "verified-archive.json": (json.dumps(summary, indent=2) + "\n").encode()}
    for path, data in items.items():
        put(Path("worker") / path, data)
        paths.append(str(path))
    print("Verified", row["run"], row["artifact"], row["sha256"], summary["archive_git_blob"], flush=True)
git("config", "user.name", "math-work verification")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
git("add", "--sparse", "--", *paths)
if git("diff", "--cached", "--quiet", check=False).returncode:
    staged = subprocess.check_output(["git", "-C", "worker", "diff", "--cached", "--name-only"]).decode().splitlines()
    assert set(staged) <= set(paths)
    git("commit", "-m", "W388 retain authenticated original Lean result archives and module fingerprints")
    for _ in range(5):
        git("fetch", "--no-tags", "origin", branch)
        git("rebase", "FETCH_HEAD")
        if git("push", "origin", "HEAD:refs/heads/" + branch, check=False).returncode == 0:
            break
    else:
        raise RuntimeError("worker ref changed during each non-force publication attempt")
