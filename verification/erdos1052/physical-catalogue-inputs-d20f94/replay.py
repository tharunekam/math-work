"""Unpack and independently check the exact catalogue objects, or rebuild from source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import zipfile

HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(command, directory, env, log_name):
    start = time.monotonic()
    log = directory / log_name
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=directory, env=env, stdout=stream, stderr=subprocess.STDOUT)
    row = {"command": command, "exit": result.returncode, "seconds": round(time.monotonic() - start, 3),
           "log": log.name, "log_sha256": digest(log.read_bytes())}
    print(f"{log_name}: exit {result.returncode} ({row['seconds']:.3f}s)", flush=True)
    if result.returncode:
        raise RuntimeError(f"Failed {command!r}. See {log}")
    return row


def replay(mode, directory, bindir):
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    archive = HERE / manifest["package"]["filename"]
    if digest(archive.read_bytes()) != manifest["package"]["sha256"]:
        raise ValueError("Archive SHA-256 differs from the manifest")
    directory.mkdir(parents=True, exist_ok=True)
    if any(directory.iterdir()):
        raise ValueError(f"Use an empty output directory: {directory}")
    if bindir:
        bin_path = str(bindir.resolve())
    else:
        exe = shutil.which("lean")
        if not exe:
            raise ValueError("Put the pinned Lean release on PATH or supply --bin")
        bin_path = str(Path(exe).parent)
    env = dict(os.environ, PATH=bin_path + os.pathsep + os.environ.get("PATH", ""),
               LEAN_PATH=str(directory), LEAN_NUM_THREADS="1")
    lean = shutil.which("lean", path=bin_path)
    checker = shutil.which("leanchecker", path=bin_path)
    if not lean or not checker:
        raise ValueError("The bin directory must contain both lean and leanchecker")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    if f"version {manifest['lean_version']}," not in version or manifest["lean_commit"] not in version:
        raise ValueError(f"Unexpected toolchain: {version}")

    rows = manifest["modules"]
    expected = {row["name"] + ext for row in rows for ext in (".lean", ".olean")}
    if len(rows) != 15 or len(expected) != 30:
        raise ValueError("Expected the fifteen distinct catalogue modules")
    with zipfile.ZipFile(archive) as files:
        if len(files.infolist()) != len(expected) or set(files.namelist()) != expected:
            raise ValueError("Archive member set differs")
        available = {"Init"}
        for row in rows:
            name = row["name"]
            if not re.fullmatch(r"Support53791Catalogue[A-Za-z0-9]*", name):
                raise ValueError(f"Unexpected module name: {name}")
            source = files.read(name + ".lean")
            if digest(source) != row["source_sha256"] or len(source) != row["source_bytes"]:
                raise ValueError(f"Source mismatch: {name}")
            imports = re.findall(r"^import (\w+)$", source.decode(), re.MULTILINE)
            if imports != row["imports"] or not set(imports) <= available:
                raise ValueError(f"Unexpected imports or dependency order: {name}")
            available.add(name)
            (directory / (name + ".lean")).write_bytes(source)
            if mode == "restore":
                obj = files.read(name + ".olean")
                if digest(obj) != row["object_sha256"] or len(obj) != row["object_bytes"]:
                    raise ValueError(f"Object mismatch: {name}")
                (directory / (name + ".olean")).write_bytes(obj)

    report = {"mode": mode, "archive_sha256": manifest["package"]["sha256"],
              "lean": version, "initially_empty": True, "modules": {}}
    def save():
        (directory / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    def compile_source(name):
        return run([lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "--root=.",
                    "-o", name + ".olean", name + ".lean"], directory, env, name + ".compiler.log")
    for row in rows:
        name = row["name"]
        result = report["modules"][name] = {"source_sha256": row["source_sha256"]}
        if mode == "build":
            result["compiler"] = compile_source(name)
        result["object_sha256"] = digest((directory / (name + ".olean")).read_bytes())
        result["kernel"] = run([checker, name], directory, env, name + ".kernel.log")
        save()

    audit = "CatalogueInputsPublicAudit"
    theorem = manifest["theorem"]
    (directory / (audit + ".lean")).write_text(f"import {manifest['root_module']}\n#check {theorem}\n#print axioms {theorem}\n")
    report["audit"] = {"compiler": compile_source(audit)}
    output = (directory / (audit + ".compiler.log")).read_text()
    expected_axioms = ", ".join(manifest["axioms"])
    exact_line = f"'{theorem}' depends on axioms: [{expected_axioms}]"
    if exact_line not in output.splitlines():
        raise ValueError("The public theorem did not report the pinned axiom list")
    report["audit"]["output"] = output
    report["audit"]["kernel"] = run([checker, audit], directory, env, audit + ".kernel.log")
    save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("restore", "build"))
    parser.add_argument("directory", type=Path, help="An empty directory for source, objects and receipts")
    parser.add_argument("--bin", type=Path, help="Pinned Lean release's bin directory")
    args = parser.parse_args()
    replay(args.mode, args.directory.resolve(), args.bin)
