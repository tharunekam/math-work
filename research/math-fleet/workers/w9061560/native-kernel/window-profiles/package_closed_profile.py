"""Archive a complete, source-bound Lean import closure after every check succeeds."""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import gzip
import hashlib
import io
import json
import re
import tarfile


D = Path(__file__).resolve().parent
OUT = D.parent / "balanced-repaired"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked_module(name, binary_sha):
    source = D / (name + ".lean")
    receipt_path = D / "kernel-receipts" / (name + ".json")
    artifact = D / (name + ".olean")
    receipt = json.loads(receipt_path.read_bytes())
    assert receipt["status"] == 0, (name, receipt["status"])
    assert not receipt["stderr"], name
    assert receipt["source_sha256"] == sha(source.read_bytes()), name
    assert receipt["olean_sha256"] == sha(artifact.read_bytes()), name
    assert receipt["lean_binary_sha256"] == binary_sha, name
    assert "version 4.33.1" in receipt["lean_version"], name
    for line in receipt["stdout"].splitlines():
        if not line.strip():
            continue
        found = re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]", line)
        if found:
            axioms = {part.strip() for part in found[1].split(",") if part.strip()}
            assert axioms <= ALLOWED_AXIOMS, (name, axioms)
        else:
            assert re.fullmatch(r"'[^']+' does not depend on any axioms", line), (name, line)
    return source, receipt_path, receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root")
    parser.add_argument("--stem", required=True)
    parser.add_argument("--theorem", required=True)
    parser.add_argument("--profile", type=int, required=True)
    args = parser.parse_args()
    pending = [args.root]
    modules = {}
    external = set()
    members = {}
    binary_sha = sha((D / "runtime/bin/lean").read_bytes())
    while pending:
        name = pending.pop()
        if name in modules or name in external:
            continue
        source_path = D / (name + ".lean")
        if not source_path.is_file():
            assert name.startswith(("Init.", "Lean.", "Std.")), name
            external.add(name)
            continue
        source, receipt_path, receipt = checked_module(name, binary_sha)
        imports = []
        for line in re.findall(r"^import\s+([^\n]+)", source.read_text(), re.MULTILINE):
            imports.extend(line.split())
        pending.extend(imports)
        modules[name] = {
            "source_sha256": receipt["source_sha256"],
            "olean_sha256": receipt["olean_sha256"],
            "receipt_sha256": sha(receipt_path.read_bytes()),
            "imports": imports,
            "max_rss_kb": int(receipt["max_rss_kb"]),
            "cpu_user_seconds": receipt.get("cpu_user_seconds"),
            "stdout": receipt["stdout"],
        }
        members[name + ".lean"] = source.read_bytes()
        members["kernel-receipts/" + name + ".json"] = receipt_path.read_bytes()
    assert args.theorem in modules[args.root]["stdout"], "No final theorem axiom audit"
    manifest = {
        "verified_at": datetime.now(timezone.utc).isoformat(),
        "problem": "Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4",
        "root_module": args.root,
        "theorem": args.theorem,
        "first_red_profile": args.profile,
        "checked_module_count": len(modules),
        "modules": modules,
        "external_original_runtime_modules": sorted(external),
        "source_regeneration": "render_windows.py and the source-bound profile witnesses in all-positive-window-witnesses.tar.gz",
    }
    members["manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    members["package_closed_profile.py"] = Path(__file__).read_bytes()
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for name, data in sorted(members.items()):
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            entry.mode = 0o644
            entry.mtime = 0
            archive.addfile(entry, io.BytesIO(data))
    path = OUT / (args.stem + ".tar.gz")
    path.write_bytes(gzip.compress(buffer.getvalue(), compresslevel=9, mtime=0))
    with tarfile.open(path) as archive:
        assert set(archive.getnames()) == set(members)
        for name, data in members.items():
            assert archive.extractfile(name).read() == data, name
    manifest["artifact"] = path.name
    manifest["artifact_sha256"] = sha(path.read_bytes())
    manifest["artifact_bytes"] = path.stat().st_size
    (OUT / (args.stem + ".json")).write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: manifest[key] for key in ["theorem", "checked_module_count", "artifact", "artifact_sha256", "artifact_bytes"]}))


if __name__ == "__main__":
    main()
