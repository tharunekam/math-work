#!/usr/bin/env python3
"""Rebuild the indexed worker lemmas with the pinned stock Lean release."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    header = f"blob {len(data)}\0".encode()
    return hashlib.sha1(header + data).hexdigest()

def check(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
    record = {"command": command, "exit_code": result.returncode,
              "stdout": result.stdout, "stderr": result.stderr}
    if result.returncode or result.stderr:
        raise RuntimeError(json.dumps(record, indent=2))
    return record

def dependency_order(sources):
    deps = {}
    for name, data in sources.items():
        imports = re.findall(rb"(?m)^\s*(?:public\s+)?import\s+([\w.]+)", data)
        deps[name] = {m.decode() for m in imports if m.decode() in sources}
    order = []
    while deps:
        ready = sorted(name for name, needed in deps.items() if not needed)
        if not ready:
            raise ValueError(f"Local import cycle among {sorted(deps)}")
        order.extend(ready)
        for name in ready:
            del deps[name]
        for needed in deps.values():
            needed.difference_update(ready)
    return order

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--index", type=Path, default=ROOT / "VERIFICATION-INDEX.json")
    parser.add_argument("--receipt", type=Path, help="Write the full replay log to a new path")
    parser.add_argument("--stock-path", type=Path, action="append", default=[],
                        help="Additional path to stock modules from the same pinned release")
    parser.add_argument("--memory-mb", type=int, help="Optional per-process Lean memory bound")
    parser.add_argument("--inline-audit", action="store_true",
                        help="Append #print commands to a temporary byte-identical source copy")
    args = parser.parse_args()
    binary = shutil.which(args.lean)
    if not binary:
        raise SystemExit(f"Cannot find {args.lean}")
    binary = str(Path(binary).resolve())
    index_bytes = args.index.read_bytes()
    index = json.loads(index_bytes)
    files = {}
    sources = {}
    for entry in index["files"]:
        path = ROOT / entry["source"]
        name = path.stem
        data = path.read_bytes()
        if name in sources or not name.isidentifier():
            raise ValueError(f"Invalid or duplicate module name: {name}")
        if digest(data) != entry["expected_sha256"] or git_blob(data) != entry["remote_git_blob"]:
            raise ValueError(f"Source hash mismatch: {path}")
        sources[name] = data
        files[name] = entry

    result = {"start_utc": datetime.now(timezone.utc).isoformat(),
              "source_commit": index["github_source_commit"],
              "index_sha256": digest(index_bytes), "modules": []}
    with tempfile.TemporaryDirectory(prefix="erdos101-core-") as tmp:
        build = Path(tmp)
        search = os.pathsep.join([str(build)] + [str(p.resolve()) for p in args.stock_path])
        env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS="1")
        version = check([binary, "--version"], build, env)
        if index["pinned_lean_commit"] not in version["stdout"] or "4.33.1," not in version["stdout"]:
            raise ValueError(f"Unexpected Lean toolchain: {version['stdout'].strip()}")
        result["toolchain"] = version
        result["working_directory"] = str(build)
        result["lean_path"] = search
        for name, data in sources.items():
            (build / f"{name}.lean").write_bytes(data)
        accepted = set()
        for name in dependency_order(sources):
            entry = files[name]
            flags = [binary, "-j1", "-DwarningAsError=true"]
            if args.memory_mb:
                flags += ["-M", str(args.memory_mb)]
            expected = entry["audited_declarations"]
            prints = "".join(f"#print axioms {n}\n" for n in expected)
            if args.inline_audit:
                existing = set(re.findall(
                    r"(?m)^\s*#print\s+axioms\s+([\w.]+)", sources[name].decode()
                ))
                missing = [n for n in expected if n not in existing and n.rsplit(".", 1)[-1] not in existing]
                driver = "".join(f"#print axioms {n}\n" for n in missing)
                if driver:
                    (build / f"{name}.lean").write_bytes(sources[name] + b"\n" + driver.encode())
            else:
                driver = f"prelude\nimport {name}\n" + prints
            compilation = check(flags + ["-o", f"{name}.olean", f"{name}.lean"], build, env)
            if args.inline_audit:
                audit = compilation
            else:
                (build / "WorkerAxiomAudit.lean").write_text(driver)
                audit = check(flags + ["WorkerAxiomAudit.lean"], build, env)
            found = {}
            for decl, axioms in AXIOM_LINE.findall(audit["stdout"]):
                used = {a.strip() for a in axioms.split(",") if a.strip()}
                if not used <= ALLOWED_AXIOMS:
                    raise ValueError(f"Unexpected axioms for {decl}: {used-ALLOWED_AXIOMS}")
                found[decl] = sorted(used)
            if set(found) != set(expected) or accepted.intersection(found):
                raise ValueError(f"Declaration audit mismatch for {name}: {sorted(found)}")
            accepted.update(found)
            result["modules"].append({"source": entry["source"], "git_blob": git_blob(sources[name]),
                                      "sha256": digest(sources[name]), "compile": compilation,
                                      "object_sha256": digest((build / f"{name}.olean").read_bytes()),
                                      "checked_input_sha256": digest((build / f"{name}.lean").read_bytes()),
                                      "audit_driver": driver, "inline_audit": args.inline_audit,
                                      "audit": audit if not args.inline_audit else {"see": "compile"},
                                      "axioms": found})
        if len(accepted) != index["verified_declaration_audits"]:
            raise ValueError("Final declaration count differs from the index")
    result.update(finish_utc=datetime.now(timezone.utc).isoformat(), exit_code=0,
                  verified_sources=len(sources), verified_declarations=len(accepted))
    if args.receipt:
        with args.receipt.open("x") as out:
            json.dump(result, out, indent=2)
            out.write("\n")
    print(f"Verified {len(accepted)} declarations across {len(sources)} sources with Lean 4.33.1.")

if __name__ == "__main__":
    main()
