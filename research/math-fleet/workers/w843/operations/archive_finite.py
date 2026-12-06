"""Check each original cutoff-61 and cutoff-71 compiler archive before preserving its exact bytes."""
import base64
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from runpy import run_path
import subprocess
from zipfile import ZipFile

SHARED = run_path(str(Path(__file__).with_name("archive_worker_receipt.py")))
API = SHARED["gh"]
BASE = "research/math-fleet/workers/w843/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def source_at(source, path):
    return base64.b64decode(API("contents/" + BASE + path + "?ref=" + source)["content"])


def validate_axioms(reports, expected):
    if set(reports) != set(expected):
        raise ValueError("theorem coverage differs")
    for name, values in reports.items():
        if set(values) != set(expected[name]) or set(values) - ALLOWED:
            raise ValueError("unexpected axiom in " + name)


def validate_61(archive, source, expected):
    if archive.read("exit").strip() != b"0":
        raise ValueError("cutoff-61 compiler exit differs")
    audit = json.loads(archive.read("theorem-audit.json"))
    validate_axioms(audit, expected)
    sources = archive.read("source-sha256.txt").decode().splitlines()
    objects = archive.read("olean-sha256.txt").decode().splitlines()
    commands = archive.read("commands.txt").decode().splitlines()
    if len(sources) != 66 or len(objects) != 66 or len(commands) != 66:
        raise ValueError("incomplete cutoff-61 compiler receipt")
    leaf_names = set()
    for row in sources:
        checksum, path = row.split(maxsplit=1)
        file = Path(path).name
        name = Path(file).stem
        if name.startswith("Leaves61_") or name == "Cases61":
            data = archive.read("generated-sources/" + file)
        else:
            data = source_at(source, "exact61/" + file)
        if sha256(data).hexdigest() != checksum:
            raise ValueError("cutoff-61 source differs for " + name)
        log = archive.read(name + ".log").decode()
        if "sorryAx" in log or "error:" in log:
            raise ValueError("invalid cutoff-61 compiler log for " + name)
        if name.startswith("Leaves61_"):
            leaf_names.add(name)
    if len(leaf_names) != 59:
        raise ValueError("incomplete cutoff-61 leaf coverage")
    return {"modules": len(sources), "leaf_modules": len(leaf_names), "axiom_reports": len(audit)}


def validate_71(archive, source, expected):
    rows = json.loads(archive.read("commands.json"))
    success = json.loads(archive.read("success.json"))
    if len(rows) != 40 or success["modules"] != 40 or success["exit"] != 0:
        raise ValueError("incomplete cutoff-71 finite certificate")
    reports = {}
    modules = [r["module"] for r in rows]
    if len(set(modules)) != 40 or modules[-1] != "Exact71":
        raise ValueError("cutoff-71 finite module order differs")
    for row in rows:
        data = archive.read("sources/" + row["module"] + ".lean")
        if row["exit"] or row["source_sha256"] != sha256(data).hexdigest():
            raise ValueError("cutoff-71 compiled source differs for " + row["module"])
        reports.update(row["axioms"])
    if success["theorems"] != len(reports):
        raise ValueError("cutoff-71 theorem count differs")
    for name in ("SharpGap71", "TailMatching", "ProgressionTail", "LocalGap"):
        row = json.loads(archive.read("progressions/" + name + ".json"))
        data = source_at(source, "late-primes/" + name + ".lean")
        if row["exit"] or row["stderr"] or sha256(data).hexdigest() != row["source"]:
            raise ValueError("progression source differs for " + name)
        if sha256(archive.read("progressions/" + name + ".olean")).hexdigest() != row["olean"]:
            raise ValueError("progression object differs for " + name)
        reports.update(row["axioms"])
    validate_axioms(reports, expected)
    return {"finite_modules": len(rows), "progression_modules": 4, "axiom_reports": len(reports)}


def main():
    archives = [
        (61, 47554758448, "canonical-61-original.zip"),
        (71, 47561594915, "canonical-71-original.zip"),
        (61, 47595344083, "canonical-61-strict-47595344083.zip"),
    ]
    for cutoff, run, filename in archives:
        file = Path(__file__).resolve().parents[1] / "verification" / f"exact{cutoff}-{run}.json"
        receipt = json.loads(file.read_bytes())
        archived = receipt["artifact"]
        artifact, source, digest = archived["id"], receipt["source_commit"], archived["sha256"]
        meta = API("actions/artifacts/" + str(artifact))
        if (meta["digest"], meta["workflow_run"]["id"], meta["workflow_run"]["head_sha"]) != (
                "sha256:" + digest, run, source):
            raise ValueError("original archive metadata differs")
        packet = subprocess.check_output([
            "gh", "api", "repos/" + SHARED["REPO"] + "/actions/artifacts/" + str(artifact) + "/zip"
        ])
        if len(packet) != archived["bytes"] or sha256(packet).hexdigest() != digest:
            raise ValueError("original archive bytes differ")
        expected = {row["name"]: row["axioms"] for row in receipt["axiom_reports"]}
        with ZipFile(BytesIO(packet)) as archive:
            if archive.testzip() is not None or archive.read("evidence-commit.txt").decode().strip() != source:
                raise ValueError("invalid ZIP or source provenance")
            if archive.read("formal-commit.txt").decode().strip() != FORMAL:
                raise ValueError("incorrect canonical definitions")
            if KERNEL not in archive.read("lean-version.txt").decode():
                raise ValueError("incorrect Lean kernel")
            checker = validate_61 if cutoff == 61 else validate_71
            verification = checker(archive, source, expected)
            if run == 47595344083:
                commands = archive.read("commands.txt").decode().splitlines()
                if any("-DwarningAsError=true" not in cmd for cmd in commands):
                    raise ValueError("strict command flag missing")
                for row in archive.read("source-sha256.txt").decode().splitlines():
                    module = Path(row.split(maxsplit=1)[1]).stem
                    if "warning:" in archive.read(module + ".log").decode():
                        raise ValueError("strict module contains a warning: " + module)
        result = SHARED["preserve"](
            packet, artifact, BASE + "verification/" + filename,
            f"Archive original finite cutoff-{cutoff} kernel acceptance and source evidence; 0 sorry"
        )
        print(json.dumps({"cutoff": cutoff, **verification, **result}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
