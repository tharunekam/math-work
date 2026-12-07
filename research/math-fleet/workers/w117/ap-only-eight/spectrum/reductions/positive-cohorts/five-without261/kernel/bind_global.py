"""Link the two independently verified color branches to the unconditional original five-red theorem."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
RUNS = [
    (47746672471, "ff5a9163346cf55bfa720e645a768135261a3d0c", "six1932", 5, "verified-six.json", "GlobalSix1932"),
    (47758844503, "7230a755b5143ee2679846796e3f7a76833120f4", "bluefive1932", 9, "verified-blue-five.json", "BlueBound1932"),
]
PLAN = json.loads((HERE / "kernel-inputs.json").read_text())
SOURCE = json.loads((HERE.parent / "original-global-five.json").read_text())
REPO = "repos/tharunekam/math-work/"
WORK = Path("work").resolve()
PACK = Path("receipts").resolve()
WORK.mkdir(exist_ok=True)
PACK.mkdir(exist_ok=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def metadata(path):
    return json.loads(subprocess.check_output(["gh", "api", REPO + path]))


def download(artifact, path):
    assert not artifact["expired"], artifact["id"]
    with path.open("wb") as output:
        subprocess.run(["gh", "api", REPO + "actions/artifacts/" + str(artifact["id"]) + "/zip"], stdout=output, check=True)
    with path.open("rb") as data:
        actual = hashlib.file_digest(data, "sha256").hexdigest()
    assert path.stat().st_size == artifact["size_in_bytes"] and artifact["digest"] == "sha256:" + actual
    return actual


def only_member(z, filename):
    (name,) = [n for n in z.namelist() if n.rsplit("/", 1)[-1] == filename]
    return z.read(name)


def verify_target():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    formal = Path("formal").resolve()
    for repo, commit in [(formal, PLAN["upstream_FormalConjectures"]), (formal / ".lake/packages/mathlib", PLAN["mathlib"])]:
        assert subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip() == commit
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
    return version, dict(os.environ, LEAN_PATH=str(WORK) + ":" + paths)


def restore_original(path):
    base = PLAN["base_artifact"]
    data = path.read_bytes()
    assert len(data) == base["bytes"] and digest(data) == base["sha256"]
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        receipt = json.loads(only_member(z, "verified.json"))
        capsule = only_member(z, "sources-and-objects.tgz")
    assert receipt["archive_sha256"] == digest(capsule)
    assert receipt["formal"] == PLAN["upstream_FormalConjectures"] and receipt["mathlib"] == PLAN["mathlib"]
    with tarfile.open(fileobj=io.BytesIO(capsule), mode="r:gz") as archive:
        for module in ["PureCut", "OriginalBridge", "SignedOfCut", "HistoricalCover", "CaseTree", "ResidualCases", "KernelBridge"]:
            for ext in ["lean", "olean"]:
                name = module + "." + ext
                data = archive.extractfile(name).read()
                assert digest(data) == receipt["source_object_sha256"][name]
                (WORK / name).write_bytes(data)


def original_inputs(prefix):
    records = SOURCE["red261_source"]["components"] if prefix == "six1932" else SOURCE["blue261_components"]
    return {i: (row["sha256"], row["words"], row["guard"]) for i, row in enumerate(records, 1)}


def restore_run(run, head, prefix, groups, receipt_name, module):
    state = metadata("actions/runs/" + str(run))
    assert (state["id"], state["head_sha"], state["status"], state["conclusion"]) == (run, head, "completed", "success"), state["status"]
    artifacts = metadata("actions/runs/" + str(run) + "/artifacts?per_page=100")["artifacts"]
    expected = original_inputs(prefix)
    seen = set()
    receipts = []
    names = ["w117-" + prefix + "-numeric-" + str(j) for j in range(groups)] + ["w117-" + prefix + "-original-theorem"]
    for index, name in enumerate(names):
        (a,) = [item for item in artifacts if item["name"] == name and not item["expired"]]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "checked.zip"
            sha = download(a, path)
            with zipfile.ZipFile(path) as z:
                receipt = json.loads(only_member(z, receipt_name))
                capsule = only_member(z, "objects.tgz")
            assert receipt["source_root_git"] == head and receipt["bundle_sha256"] == digest(capsule)
            assert (receipt["formal"], receipt["mathlib"]) == (PLAN["upstream_FormalConjectures"], PLAN["mathlib"])
            assert receipt["base"]["original_artifact_sha256"] == PLAN["base_artifact"]["sha256"]
            numeric = index < groups
            if numeric:
                assert receipt["scope"] == "original numeric cofactors"
                for component in receipt["details"]:
                    k = component["index"]
                    assert k not in seen
                    assert (component["raw_sha256"], component["words"], component["signed_original_guard"]) == expected[k]
                    seen.add(k)
            else:
                assert set(receipt["source_object_hashes"]) == {module + ".lean", module + ".olean"}
                assert receipt["details"]["oracle_free_kernel"]["exit"] == 0
            with tarfile.open(fileobj=io.BytesIO(capsule), mode="r:gz") as archive:
                for filename, content_sha in receipt["source_object_hashes"].items():
                    if numeric:
                        assert re.fullmatch(r"CanonicalCase1932Choice[0-9A-Za-z]+\.(?:lean|olean)", filename)
                    data = archive.extractfile(filename).read()
                    assert digest(data) == content_sha
                    destination = WORK / filename
                    if destination.exists():
                        assert digest(destination.read_bytes()) == content_sha
                    elif filename.endswith(".olean") or not numeric:
                        destination.write_bytes(data)
            receipts.append({"id": a["id"], "name": name, "sha256": sha, "bundle_sha256": receipt["bundle_sha256"]})
    assert seen == set(expected)
    return {"id": run, "head": head, "artifacts": receipts, "components": len(seen)}


def main():
    version, env = verify_target()
    restore_original(Path(sys.argv[1]))
    prior = [restore_run(*spec) for spec in RUNS]
    name = "GlobalFive1932"
    shutil.copyfile(HERE / (name + ".lean"), WORK / (name + ".lean"))
    command = ["lean", "-Dexponentiation.threshold=512", "-j1", "-s", "65536", "-o", name + ".olean", name + ".lean"]
    result = subprocess.run(command, cwd=WORK, env=env, capture_output=True, text=True)
    output = result.stdout + result.stderr
    (PACK / "checker.log").write_text(output)
    assert result.returncode == 0 and not re.search(r"warning:|error:|sorryAx|ofReduceBool", output), output[-3000:]
    [(theorem, axioms)] = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", output)
    assert theorem == "W117GlobalFive1932.original" and set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
    hashes = {}
    for ext in ["lean", "olean"]:
        path = WORK / (name + "." + ext)
        hashes[path.name] = digest(path.read_bytes())
        shutil.copyfile(path, PACK / path.name)
    receipt = {"lean": version, "formal": PLAN["upstream_FormalConjectures"], "mathlib": PLAN["mathlib"],
               "genuine_source": SOURCE["original_dimacs_clause"], "source_words": SOURCE["total_original_words"],
               "direct_checked_originals": prior, "canonical_input_artifact": PLAN["base_artifact"], "command": command,
               "exit": result.returncode, "stdout": output, "axioms": axioms.split(", "), "source_and_object": hashes,
               "source_head": os.environ["GITHUB_SHA"], "entire_H4": False}
    (PACK / "global-five.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Genuine unconditional original five:", theorem, receipt["genuine_source"], hashes, flush=True)


if __name__ == "__main__":
    main()
