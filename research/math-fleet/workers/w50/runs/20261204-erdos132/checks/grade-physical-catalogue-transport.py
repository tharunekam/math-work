"""Compile the canonical catalogue transport and its exact local dependency closure."""

from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from field_axiom_reports import field_axiom_reports

FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
INPUT_COMMIT = "648ea2fa24b6698c7dce37d6836fa01964368dc8"
CANONICAL_MODULE = "OMAStatements.S_erdos_132"
MODULES = [
    {
        "name": "OMAStatements.S_erdos_132",
        "path": "certificates/rotation-divisibility/prime-power-grade/inputs/OMAStatements.S_erdos_132.lean",
        "dependencies": [],
        "blob": "dbd51d6176978b2a6a89be618e5deb0843295f57",
        "reports": 0
    },
    {
        "name": "PlanarGram",
        "path": "finite/PlanarGram.lean",
        "dependencies": [],
        "blob": "c325bd25c4885c1a89353f405b9630ff71045c8f",
        "reports": 3
    },
    {
        "name": "MixedGram",
        "path": "finite/MixedGram.lean",
        "dependencies": [
            "PlanarGram"
        ],
        "blob": "114d5edce97496d3e89776ae52796f31b77c3ae4",
        "reports": 3
    },
    {
        "name": "PatternSoundness",
        "path": "finite/PatternSoundness.lean",
        "dependencies": [
            "MixedGram"
        ],
        "blob": "6517f828cc30445a337da841d90d8853a0870be7",
        "reports": 5
    },
    {
        "name": "PatternRestriction",
        "path": "finite/PatternRestriction.lean",
        "dependencies": [
            "PatternSoundness"
        ],
        "blob": "d6694676f429410b374bea40809198f63d64875c",
        "reports": 4
    },
    {
        "name": "PatternMultiplicity",
        "path": "finite/PatternMultiplicity.lean",
        "dependencies": [
            "PatternRestriction",
            "OMAStatements.S_erdos_132"
        ],
        "blob": "453a0d713dc865c4254fba75b2e6de2dd26a595a",
        "reports": 3
    },
    {
        "name": "PaletteEncoding",
        "path": "finite/PaletteEncoding.lean",
        "dependencies": [
            "PatternMultiplicity"
        ],
        "blob": "0a4a6b2b6f8f383fc46bcb00fe4298dd4f05fa84",
        "reports": 1
    },
    {
        "name": "PhysicalCatalogueTransport",
        "path": "geometry/nineteen-nine/PhysicalCatalogueTransport.lean",
        "dependencies": [
            "PaletteEncoding",
            "PatternRestriction"
        ],
        "blob": "81526c8214b537e96cecd8debc215be035c8f294",
        "reports": 5
    },
    {
        "name": "ReflectedSparseCore",
        "path": "finite/ReflectedSparseCore.lean",
        "dependencies": [],
        "blob": "78f6eafded4913a09515bd309c43e5085f991756",
        "reports": 0
    },
    {
        "name": "ReflectedSparseSoundness",
        "path": "finite/ReflectedSparseSoundness.lean",
        "dependencies": [
            "ReflectedSparseCore"
        ],
        "blob": "4cdb00be67a0b25f04055c0cefe530fd1ec74ae7",
        "reports": 1
    },
    {
        "name": "ReflectedGramCore",
        "path": "finite/ReflectedGramCore.lean",
        "dependencies": [
            "ReflectedSparseCore"
        ],
        "blob": "eaedfcd5045d582dc34d86c345b96c0f9df775c2",
        "reports": 0
    },
    {
        "name": "ReflectedGramSoundness",
        "path": "finite/ReflectedGramSoundness.lean",
        "dependencies": [
            "ReflectedSparseSoundness",
            "ReflectedGramCore",
            "PatternSoundness"
        ],
        "blob": "ea5e23be330d50428208d4dc300e7437aa1c4ab3",
        "reports": 1
    },
    {
        "name": "ObserverGramCertificates",
        "path": "geometry/nineteen-nine/ObserverGramCertificates.lean",
        "dependencies": [
            "ReflectedGramSoundness",
            "PatternRestriction"
        ],
        "blob": "c81aea1a4199f2e24f84bc69f0201acc8a830605",
        "reports": 32
    }
]

arguments = sys.argv[1:]
include_observers = bool(arguments and arguments[-1] == "--include-observers")
if include_observers:
    arguments.pop()
packet, formal, work, output = [Path(argument).resolve() for argument in arguments]
selected_modules = MODULES if include_observers else MODULES[:8]
work.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)


def git_head(directory):
    return subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True
    ).strip()


def digest(data):
    return sha256(data).hexdigest()


def git_blob(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return sha1(header + data).hexdigest()


def write_receipt():
    (output / "receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
    )


manifest_bytes = (formal / "lake-manifest.json").read_bytes()
assert digest(manifest_bytes) == MANIFEST_SHA256
assert git_head(formal) == FORMAL_COMMIT
pins = {
    package["name"]: package["rev"]
    for package in json.loads(manifest_bytes)["packages"]
}
for name, revision in pins.items():
    assert git_head(formal / ".lake" / "packages" / name) == revision
assert pins["mathlib"] == MATHLIB_COMMIT

version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and LEAN_COMMIT in version
helper = Path(__file__).with_name("field_axiom_reports.py").read_bytes()
assert git_blob(helper) == "557b2975bf9ae18a7f11b41ba9ad0fbe4079417a"

search_paths = [work, formal / ".lake" / "build" / "lib" / "lean"]
search_paths.extend(sorted((formal / ".lake" / "packages").glob("*/.lake/build/lib/lean")))
environment = os.environ.copy()
environment["LEAN_PATH"] = os.pathsep.join(str(path) for path in search_paths)
environment["LEAN_NUM_THREADS"] = "1"

receipt = {
    "started_at_utc": datetime.now(timezone.utc).isoformat(),
    "worker_commit": git_head(packet),
    "input_commit": INPUT_COMMIT,
    "formal_commit": FORMAL_COMMIT,
    "mathlib_commit": MATHLIB_COMMIT,
    "manifest_sha256": MANIFEST_SHA256,
    "package_commits": pins,
    "lean_version": version,
    "lean_path": environment["LEAN_PATH"],
    "run_id": os.environ.get("GITHUB_RUN_ID"),
    "canonical_statement": {
        "module": CANONICAL_MODULE,
        "upstream_repository": "lefttosolve2/open-math-agents",
        "upstream_commit": "343f598fbdd29bab46a02deb55740e35c09056dc",
        "upstream_path": "statements/erdos-132.lean",
        "git_blob": "dbd51d6176978b2a6a89be618e5deb0843295f57",
        "role": "Unmodified registered statement prerequisite",
    },
    "reused_pipeline": {
        "driver": "checks/six-distance-facets/grade-uncapped-eleven-frequency.py",
        "driver_git_blob": "2c18b7e5be28688b5ae2ca490658a3c4ffbfa8f4",
        "accepted_canonical_run": 47659420763,
        "accepted_canonical_job": 146113288579,
        "axiom_reader_git_blob": "557b2975bf9ae18a7f11b41ba9ad0fbe4079417a",
    },
    "stage": "transport-and-observers" if include_observers else "transport",
    "modules": {},
}
write_receipt()

for module in selected_modules:
    name = module["name"]
    source = packet / module["path"]
    raw = source.read_bytes()
    assert git_blob(raw) == module["blob"], module["path"]
    text = raw.decode("utf-8")
    canonical = name == CANONICAL_MODULE
    if not canonical:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", text), name

    relative = Path(*name.split("."))
    lean_file = relative.with_suffix(".lean")
    object_file = relative.with_suffix(".olean")
    local = work / lean_file
    local.parent.mkdir(parents=True, exist_ok=True)
    local.write_bytes(raw)
    retained_source = output / "sources" / lean_file
    retained_source.parent.mkdir(parents=True, exist_ok=True)
    retained_source.write_bytes(raw)

    info = {
        "source": module["path"],
        "source_git_blob": module["blob"],
        "source_sha256": digest(raw),
        "expected_axiom_reports": module["reports"],
        "accepted": False,
    }
    receipt["modules"][name] = info
    blocked = [
        dependency for dependency in module["dependencies"]
        if not receipt["modules"][dependency]["accepted"]
    ]
    if blocked:
        info["blocked_by"] = blocked
        write_receipt()
        continue

    for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
        (work / relative.with_suffix(suffix)).unlink(missing_ok=True)
    command = ["lean", "-j1", "-s65536", "-M5600"]
    if not canonical:
        command.append("-DwarningAsError=true")
    command.extend(["-o", str(object_file), str(lean_file)])
    info["command"] = command
    info["started_at_utc"] = datetime.now(timezone.utc).isoformat()
    write_receipt()
    print("+", *command, flush=True)
    check = subprocess.run(
        command, cwd=work, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    diagnostics = check.stdout.decode("utf-8", errors="replace")
    (output / (name + ".log")).write_bytes(check.stdout)
    print(diagnostics, flush=True)
    print("EXIT", check.returncode, name, flush=True)
    info.update(
        exit_status=check.returncode,
        stdout=diagnostics,
        stdout_sha256=digest(check.stdout),
        completed_at_utc=datetime.now(timezone.utc).isoformat(),
    )
    audit_error = None
    report_count = 0
    if not canonical:
        try:
            report_count = field_axiom_reports(text, diagnostics)
            if report_count != module["reports"]:
                raise ValueError("Unexpected axiom-report count")
        except ValueError as error:
            audit_error = str(error)
    info["axiom_reports"] = report_count
    info["axiom_audit_error"] = audit_error
    clean = canonical or not any(
        flag in diagnostics for flag in ("sorryAx", "error:", "warning:")
    )
    accepted = (
        check.returncode == 0
        and (work / object_file).is_file()
        and audit_error is None
        and clean
    )
    info["accepted"] = accepted
    if accepted:
        info["object_sha256"] = digest((work / object_file).read_bytes())
        products = {}
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
            product = work / relative.with_suffix(suffix)
            if product.is_file():
                destination = output / "objects" / relative.with_suffix(suffix)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(product, destination)
                products[destination.relative_to(output).as_posix()] = digest(product.read_bytes())
        info["products"] = products
    write_receipt()

receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
receipt["accepted_modules"] = sum(item["accepted"] for item in receipt["modules"].values())
receipt["accepted"] = receipt["accepted_modules"] == len(selected_modules)
write_receipt()
sys.exit(0 if receipt["accepted"] else 1)
