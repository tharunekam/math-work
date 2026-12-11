#!/usr/bin/env python3
"""Read-only authentication of the three native bridge packets and joint receipt.

This checks identities and recorded verdicts; it does not run Lean or reconstruct
missing objects. It accepts archived objects when the ignored build trees have
been removed. A native run must separately restore and use those objects.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
BRIDGES = HERE.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_SOURCES = {
    "lemmas/EndpointGapInvolution3727.lean": "0f48e553e4c1a00df87992baa2d13d3cf232cd2769f83ab2105f0e2429e87c7c",
    "lemmas/DecreasingPairWeight7759.lean": "8a1b792590690a565545048ae5b2c1a4dd3367675829d26760943b8ba1dda573",
    "lemmas/EndpointWeightCore7759.lean": "610c4c5511cef0c0b5b7b84c4cc8656624fd4545872b98934b4a2c9db266cae8",
    "lemmas/EndpointMassLower7759.lean": "e843067699934af47acf05a6b0626f6ab189f2a79695911cb68468ae1cb67e5c",
    "lemmas/EndpointMassUpper7759.lean": "fcd77adbe4cbdbaebd0d3812122ec388d89ee47fff2d98589bbc79a8d474bf47",
    "lemmas/DyadicShellIdentity7759.lean": "f2dfae58cdc9171bd3ae6766e64e5438c44caf5098cfe68f3ebe394d685499a3",
    "lemmas/FiniteSquareTelescoping7759.lean": "95823316366e007a80bdcd190cdb3d8d35cfad7f8ea17aa7170eb301001c3a2d",
    "lemmas/DyadicSquareBridge7759.lean": "834cc1002a8f78b0894a863fde8de6b82865f94eb9cb42baed590025a5bd2c00",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def identity(path: Path, data: bytes | None = None):
    if data is None:
        data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}


def check_bytes(data, expected, label):
    require(hashlib.sha256(data).hexdigest() == expected["sha256"],
            "SHA-256 mismatch: " + label)
    if "bytes" in expected:
        require(len(data) == expected["bytes"], "size mismatch: " + label)


def axiom_reports(text):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        require(name not in found, "duplicate axiom report: " + name)
        found[name] = [x.strip() for x in body.split(",") if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        require(name not in found, "duplicate empty axiom report: " + name)
        found[name] = []
    for name, axioms in found.items():
        require(set(axioms) <= ALLOWED, "nonstandard axiom: " + name)
    return found


def authenticate_components(require_builds=False):
    bindings = {}
    archived = {}
    counts = {"commands": 0, "raw_streams": 0, "named_axiom_reports": 0,
              "archive_members": 0}
    details = {}

    def bind(path, expected=None, data=None):
        if data is None:
            data = path.read_bytes()
        if expected is not None:
            check_bytes(data, expected, str(path))
        rec = identity(path, data)
        old = bindings.get(rec["path"])
        require(old is None or old == rec, "inconsistent duplicate binding")
        bindings[rec["path"]] = rec
        return data

    for rel, sha in EXPECTED_SOURCES.items():
        bind(ROOT / rel, {"sha256": sha})

    for label in ("lower", "upper", "dyadic-square"):
        packet = BRIDGES / label
        receipt = json.loads(bind(packet / "receipt.json"))
        manifest = json.loads(bind(packet / "objects.json"))
        archive = packet / manifest["archive"]
        bind(archive, {"bytes": manifest.get("archive_bytes", manifest.get("bytes")),
                       "sha256": manifest.get("archive_sha256", manifest.get("sha256"))})
        members = manifest.get("objects", manifest.get("members"))
        with zipfile.ZipFile(archive) as z:
            names = [m.get("path", m.get("member")) for m in members]
            require(sorted(z.namelist()) == sorted(names), "archive member set mismatch: " + label)
            for item, name in zip(members, names):
                data = z.read(name)
                check_bytes(data, item, str(archive) + ":" + name)
                p = packet / "build" / name
                rec = identity(p, data)
                archived[rec["path"]] = rec
                bindings[rec["path"]] = rec
                if p.exists():
                    bind(p, item)
                else:
                    require(not require_builds, "required native object missing: " + str(p))
                counts["archive_members"] += 1

        if label == "lower":
            require(receipt["result"] == "EXACT_LOWER_BRIDGE_STRICT_AND_KERNEL_ACCEPTED", "lower verdict")
            sources = receipt["sources"]
            objects = receipt["objects"]
            commands = receipt["commands"]
            expected_axioms = receipt["axiom_reports"]
            require(set(expected_axioms) == set(receipt["owned_public_theorems"]), "lower theorem coverage")
            audit_text = (packet / "audit.stdout.log").read_text()
            bind(packet / receipt["audit_source"]["path"], receipt["audit_source"])
        elif label == "upper":
            require(receipt["status"] == "passed", "upper verdict")
            sources = [dict(v, path=k) for k, v in receipt["sources"].items()]
            objects = [dict(v, path="build/" + k) for k, v in receipt["objects"].items()]
            commands = receipt["commands"]
            expected_axioms = receipt["axioms"]
            require(set(expected_axioms) == set(receipt["public_theorems"]), "upper theorem coverage")
            audit_text = (packet / "axioms.stdout").read_text()
            bind(packet / "AuditUpper.lean")
        else:
            require(receipt["success"] is True, "dyadic verdict")
            sources = [dict(path=x["source"], bytes=x["bytes"], sha256=x["source_sha256"])
                       for x in receipt["sources"]]
            objects = [dict(path="build/" + x["module"] + ".olean", sha256=x["object_sha256"])
                       for x in receipt["sources"]]
            commands = receipt["compile_commands"] + [receipt["separate_kernel_replay"]]
            expected_axioms = {"DyadicSquareBridge7759." + k: v for k, v in receipt["named_axioms"].items()}
            diagnostics = [json.loads(line) for line in (packet / "native-DyadicSquareBridge7759.stdout").read_text().splitlines()]
            require(all(x["severity"] == "information" for x in diagnostics), "dyadic diagnostics")
            audit_text = "\n".join(x["data"] for x in diagnostics)

        for src in sources:
            require(EXPECTED_SOURCES[src["path"]] == src["sha256"], "changed recorded source: " + src["path"])
            bind(ROOT / src["path"], src)
            candidates = [packet / "inputs" / src["path"]]
            if label == "dyadic-square":
                candidates.append(packet / "build" / Path(src["path"]).name)
            for copied in candidates:
                # Source-copy identities can be reconstructed from the exact
                # tracked source if disposable build/input trees were removed.
                if copied.exists():
                    bind(copied, src)
                else:
                    bind(copied, src, (ROOT / src["path"]).read_bytes())
        for obj in objects:
            path = str((packet / obj["path"]).relative_to(ROOT))
            require(path in archived, "object missing from archive: " + path)
            require(archived[path]["sha256"] == obj["sha256"], "receipt/archive object mismatch: " + path)
            if "bytes" in obj:
                require(archived[path]["bytes"] == obj["bytes"], "receipt/archive object size mismatch")

        for command in commands:
            require(command["exit_code"] == 0, "recorded command failure: " + label)
            argv = command.get("argv", command.get("command"))
            if "--version" not in argv and Path(argv[0]).name == "lean":
                for flag in ("-j1", "-DElab.async=false", "-DwarningAsError=true"):
                    require(flag in argv, "missing strict flag: " + label)
            for stream in ("stdout", "stderr"):
                rec = command.get(stream)
                if isinstance(rec, dict):
                    name, expected = rec["path"], rec
                else:
                    name = rec or command[stream + "_file"]
                    expected = {"sha256": command[stream + "_sha256"]}
                data = bind(packet / name, expected)
                if stream == "stderr":
                    require(data == b"", "nonempty recorded stderr: " + label)
                counts["raw_streams"] += 1
            counts["commands"] += 1

        actual_axioms = axiom_reports(audit_text)
        require(set(actual_axioms) == set(expected_axioms), "axiom report coverage: " + label)
        for name, axioms in expected_axioms.items():
            require(set(actual_axioms[name]) == set(axioms), "axiom report mismatch: " + name)
        counts["named_axiom_reports"] += len(actual_axioms)
        details[label] = {"receipt": identity(packet / "receipt.json"),
                          "named_axioms": actual_axioms, "archive": identity(archive)}

    # Shared import modules must resolve to the very same compiled objects.
    for name in ("EndpointGapInvolution3727", "DecreasingPairWeight7759", "EndpointWeightCore7759"):
        paths = [str((BRIDGES / p / "build" / "lemmas" / (name + ".olean")).relative_to(ROOT))
                 for p in ("lower", "upper")]
        require(bindings[paths[0]]["sha256"] == bindings[paths[1]]["sha256"], "shared object mismatch: " + name)

    return {"status": "PASS", "operation": "read_only_packet_authentication",
            "sources_match_prior_reports": True, "unique_custom_sources": len(EXPECTED_SOURCES),
            "counts": counts, "packets": details,
            "bindings": sorted(bindings.values(), key=lambda x: x["path"])}


def authenticate_integration(summary):
    path = HERE / "receipt.json"
    if not path.exists():
        return None
    receipt = json.loads(path.read_text())
    require(receipt["result"] == "JOINT_SIGNATURES_STRICT_AND_KERNEL_ACCEPTED", "joint verdict")
    require(receipt["components"] == summary, "joint component binding mismatch")
    component_bindings = {x["path"]: x for x in summary["bindings"]}
    for pair in receipt["staged_custom_objects"].values():
        original, staged = pair["original"], pair["staged"]
        require(component_bindings.get(original["path"]) == original, "unbound staged input")
        require(original["sha256"] == staged["sha256"] and original["bytes"] == staged["bytes"],
                "staged/original mismatch")
        staged_path = ROOT / staged["path"]
        if staged_path.exists():
            check_bytes(staged_path.read_bytes(), staged, staged["path"])
    for rec in receipt["local_artifacts"]:
        check_bytes((ROOT / rec["path"]).read_bytes(), rec, rec["path"])
    manifest = json.loads((HERE / "objects.json").read_text())
    archive = HERE / manifest["archive"]
    check_bytes(archive.read_bytes(), manifest, str(archive))
    with zipfile.ZipFile(archive) as z:
        require(z.namelist() == ["Signatures.olean"], "joint archive members")
        data = z.read("Signatures.olean")
        check_bytes(data, receipt["compiled_object"], "archived Signatures.olean")
        obj = HERE / "Signatures.olean"
        if obj.exists():
            check_bytes(obj.read_bytes(), receipt["compiled_object"], str(obj))
    expected_names = set(receipt["axiom_reports"])
    actual = axiom_reports((HERE / "compile.stdout.log").read_text())
    require(set(actual) == expected_names, "joint theorem coverage")
    require(actual == receipt["axiom_reports"], "joint axiom mismatch")
    for cmd in receipt["commands"]:
        require(cmd["exit_code"] == 0, "joint command failed")
        for stream in ("stdout", "stderr"):
            rec = cmd[stream]
            check_bytes((ROOT / rec["path"]).read_bytes(), rec, rec["path"])
    require((HERE / "kernel.stdout.log").read_text() == "replaying Signatures\n", "joint replay target")
    return {"receipt": identity(path), "named_axiom_reports": len(actual), "status": "PASS"}


if __name__ == "__main__":
    try:
        result = authenticate_components(require_builds="--require-builds" in sys.argv)
        joint = authenticate_integration(result)
        if joint is not None:
            result = dict(result, integration=joint)
        print(json.dumps(result, indent=2) + "\n", end="")
    except Exception as exc:
        print("authentication failed: " + str(exc), file=sys.stderr)
        raise SystemExit(1)
