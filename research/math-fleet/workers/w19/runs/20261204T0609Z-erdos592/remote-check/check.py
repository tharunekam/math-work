#!/usr/bin/env python3
"""Rebuild selected W19 helper theorems and audit exactly their declared axioms."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


PINS = {
    "lean_toolchain": "leanprover/lean4:v4.33.1",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
}
WORKER = re.compile(r"W19[A-Za-z0-9_]+")
MODULE_TOKEN = r"(?:[A-Za-z_][\w']*|«[^»\n]+»)(?:\.(?:[A-Za-z_][\w']*|«[^»\n]+»))*"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.*)$")
PRINT = re.compile(r"#print\s+axioms\s+([^\s]+)")
REPORT = re.compile(
    r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|axioms|unsafe|native_decide|partial)\b")


def utc():
    return datetime.now(timezone.utc).isoformat()


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def json_write(path, contents):
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(contents, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    pending.replace(path)


def read_request(path):
    obj = json.loads(path.read_bytes())
    require(isinstance(obj, dict) and "roots" in obj and not set(obj) - {"roots", "draft_modules"},
            "Request must contain roots and optionally draft_modules")
    for key, values in obj.items():
        require(isinstance(values, list) and (key != "roots" or values),
                f"{key} must be a list, with at least one root")
        require(all(isinstance(x, str) and WORKER.fullmatch(x) and not x.endswith("Audit")
                    for x in values), f"Invalid module name in {key}")
        require(len(values) == len(set(values)), f"Duplicate module name in {key}")
    return obj


def code_without_comments(source):
    """Preserve newlines, strings and escaped Lean identifiers across nested comments."""
    result = []
    i = depth = 0
    while i < len(source):
        if not depth and source[i] in {'"', '«'}:
            start = i
            closer = '"' if source[i] == '"' else '»'
            i += 1
            while i < len(source) and source[i] != closer:
                i += 2 if closer == '"' and source[i] == '\\' else 1
            require(i < len(source), "Unclosed quoted Lean token")
            i += 1
            result.append(source[start:i])
        elif source.startswith("/-", i):
            result.append(" ")
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and source.startswith("--", i):
            end = source.find("\n", i)
            i = end if end >= 0 else len(source)
        else:
            if not depth or source[i] == "\n":
                result.append(source[i])
            i += 1
    require(depth == 0, "Unclosed Lean block comment")
    return "".join(result)


def source_info(raw, module):
    code = code_without_comments(raw.decode("utf-8"))
    imports = []
    declarations = []
    is_audit = module.endswith("Audit")
    for line in code.splitlines():
        line = line.strip()
        if not line:
            continue
        match = IMPORT.fullmatch(line)
        if match:
            names = match[1].split()
            require(names and all(re.fullmatch(MODULE_TOKEN, s) for s in names),
                    f"Unsupported import in {module}: {line}")
            imports.extend(name.replace("«", "").replace("»", "") for name in names)
        elif is_audit:
            print_match = PRINT.fullmatch(line)
            require(print_match and re.fullmatch(MODULE_TOKEN, print_match[1]),
                    f"Unexpected audit command in {module}: {line}")
            declarations.append(print_match[1])
    if is_audit:
        require(module.removesuffix("Audit") in imports, f"{module} must import its root")
        require(declarations and len(declarations) == len(set(declarations)),
                f"Empty or duplicate #print axioms declarations in {module}")
    else:
        forbidden = FORBIDDEN.search(code)
        require(not forbidden, f"Forbidden proof token in {module}: {forbidden and forbidden[0]}")
    return imports, declarations


def parse_audit(output, expected):
    reports = {}
    pos = 0
    for match in REPORT.finditer(output):
        require(not output[pos:match.start()].strip(), "Unexpected compiler output in axiom audit")
        name = match[1]
        require(name not in reports, f"Duplicate axiom report for {name}")
        axioms = [] if not match[2] else [s.strip() for s in match[2].split(",")]
        require(set(axioms) <= ALLOWED, f"Unapproved axioms for {name}: {axioms}")
        reports[name] = axioms
        pos = match.end()
    require(not output[pos:].strip(), "Unexpected trailing compiler output in axiom audit")
    require(list(reports) == expected, f"Expected audit reports {expected}, got {list(reports)}")
    return reports


def snapshot(run_dir, request, src, receipt):
    drafts = set(request.get("draft_modules", []))
    requested = set(request["roots"])
    directories = [run_dir / "lean", run_dir / "finite-model"]
    require(all(d.is_dir() for d in directories), "Run needs both lean/ and finite-model/")
    active = set()
    sources = {}
    ext = set()

    def visit(name):
        if name in sources:
            return
        require(name not in active, f"Cyclic import at {name}")
        active.add(name)
        base = name.removesuffix("Audit")
        places = [run_dir / "drafts"] if base in drafts else directories
        paths = [d / (name + ".lean") for d in places if (d / (name + ".lean")).is_file()]
        require(paths, f"Missing selected source {name} in {[str(p) for p in places]}")
        for p in paths:
            require(p.resolve().is_relative_to(run_dir), f"Source outside run: {p}")
        raw = paths[0].read_bytes()
        require(all(p.read_bytes() == raw for p in paths[1:]), f"Conflicting copies of {name}")
        imports, declarations = source_info(raw, name)
        (src / (name + ".lean")).write_bytes(raw)
        receipt["inputs"][name] = {
            "paths": [str(p.relative_to(run_dir)) for p in paths], "sha256": sha256(raw),
            "bytes": len(raw), "imports": imports, "declarations": declarations,
            "draft": base in drafts,
        }
        for dep in imports:
            if dep.startswith("W19"):
                require(WORKER.fullmatch(dep), f"Unsupported worker import: {dep}")
                visit(dep)
            else:
                ext.add(dep)
        active.remove(name)
        sources[name] = declarations

    for root in request["roots"]:
        visit(root)
        visit(root + "Audit")
    require(drafts <= {n.removesuffix("Audit") for n in sources},
            "draft_modules contains a module outside the requested dependency closure")
    require(requested <= sources.keys(), "Missing a requested root")
    return sources, sorted(ext)


def git(directory, *args, optional=False):
    proc = subprocess.run(["git", "-C", str(directory), *args], capture_output=True)
    if optional and proc.returncode:
        return None
    require(proc.returncode == 0, f"git {args} in {directory}: {proc.stderr.decode(errors='replace')}")
    return proc.stdout


def bind_git(run_dir, src, receipt):
    top = git(run_dir, "rev-parse", "--show-toplevel", optional=True)
    if top is None:
        receipt["worker_git"] = {"head": None, "sources_bound": False}
        return
    root = Path(top.decode().strip()).resolve()
    head = git(root, "rev-parse", "HEAD").decode().strip()
    fmt = git(root, "rev-parse", "--show-object-format").decode().strip()
    require(fmt in {"sha1","sha256"}, f"Unsupported Git object format {fmt}")
    prefix = run_dir.relative_to(root)
    raw_tree = git(root, "ls-tree", "-r", "-z", head, "--", str(prefix))
    blobs = {}
    for entry in raw_tree.split(b"\0"):
        if entry:
            header, path = entry.split(b"\t", 1)
            mode, kind, obj = header.split()
            if kind == b"blob" and mode in {b"100644", b"100755"}:
                blobs[os.fsdecode(path)] = obj.decode()
    for name, inp in receipt["inputs"].items():
        raw = (src / (name + ".lean")).read_bytes()
        blob = hashlib.new(fmt, b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        for rel in inp["paths"]:
            require(blobs.get(str(prefix / rel)) == blob, f"Source {rel} differs from worker HEAD {head}")
        inp["git_blob"] = blob
    receipt["worker_git"] = {"head": head, "sources_bound": True, "run_path": str(prefix)}


def capture(out, receipt, label, cmd, cwd, env):
    args = [str(x) for x in cmd]
    logs = out / "logs"
    log_id = f"{len(receipt['commands']):03d}-{label}"
    row = {"label": label, "command": args, "cwd": str(cwd), "started_at": utc()}
    receipt["commands"].append(row)
    print(f"[{label}] {' '.join(args)}", flush=True)
    stdout, stderr = logs / (log_id + ".stdout"), logs / (log_id + ".stderr")
    with stdout.open("wb") as so, stderr.open("wb") as se:
        proc = subprocess.run(args, cwd=cwd, env=env, stdout=so, stderr=se)
    row.update({"exit_status": proc.returncode, "finished_at": utc()})
    for category, path in [("stdout", stdout), ("stderr", stderr)]:
        row[category] = {"path": str(path.relative_to(out)), "sha256": sha256(path.read_bytes()),
                         "bytes": path.stat().st_size}
    json_write(out / "receipt.json", receipt)
    require(proc.returncode == 0, f"{label} exited {proc.returncode}; see {stdout.name} and {stderr.name}")
    return stdout.read_bytes().decode("utf-8"), stderr.read_bytes().decode("utf-8")


def check(args, out, receipt):
    run_dir, formal = args.run_dir.resolve(), args.formal.resolve()
    receipt["run_dir"], receipt["formal"] = str(run_dir), str(formal)
    request = read_request(args.request)
    receipt.update({"request": request, "request_sha256": sha256(args.request.read_bytes()),
                    "driver_sha256": sha256(Path(__file__).read_bytes())})
    for key, repo in [("formal_conjectures", formal), ("mathlib", formal / ".lake/packages/mathlib")]:
        require(git(repo, "rev-parse", "HEAD").decode().strip() == PINS[key], f"{key} revision mismatch")
    manifest_path = formal / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_bytes())
    require((formal/"lean-toolchain").read_text().strip() == PINS["lean_toolchain"],
            "Formal Conjectures toolchain mismatch")
    require(any(p["name"] == "mathlib" and p["rev"] == PINS["mathlib"] for p in manifest["packages"]),
            "Mathlib manifest mismatch")
    receipt["formal_manifest_sha256"] = sha256(manifest_path.read_bytes())
    env = os.environ.copy()
    for k in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_ABORT_ON_PANIC"]:
        env.pop(k, None)
    explicit = args.lean.resolve() if args.lean else None
    lake = explicit.with_name("lake") if explicit else shutil.which("lake", path=env.get("PATH"))
    if explicit:
        env["PATH"] = str(explicit.parent) + os.pathsep + env.get("PATH", "")
    prebuilt = args.prebuilt_fc_objects
    receipt["read_only_prebuilt_mode"] = prebuilt is not None
    if prebuilt is None:
        require(lake, "Lake executable unavailable")
        prefix, _ = capture(out, receipt, "lake-prefix", [lake, "env", "lean", "--print-prefix"], formal, env)
        lean = Path(prefix.strip()) / "bin/lean"
    else:
        require(explicit, "Read-only prebuilt mode requires --lean")
        lean = explicit
    version, _ = capture(out, receipt, "lean-version", [lean, "--version"], formal, env)
    require(PINS["lean_commit"] in version and "version 4.33.1," in version, "Wrong Lean binary")
    receipt["lean_version"] = version.strip()
    with tempfile.TemporaryDirectory(prefix="w19-remote-check-") as tmp:
        work = Path(tmp)
        src = work / "source"
        objects = work / "objects"
        src.mkdir()
        objects.mkdir()
        sources, external = snapshot(run_dir, request, src, receipt)
        bind_git(run_dir, src, receipt)
        receipt.update({"worker_compile_order": list(sources), "external_imports": external})
        if prebuilt is None:
            targets = ["+" + m + ":olean" for m in external
                       if m.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}]
            if targets:
                capture(out, receipt, "lake-prerequisites", [lake, "build", *targets], formal, env)
            paths, _ = capture(out, receipt, "lake-path",
                              [lake, "env", sys.executable, "-I", "-c",
                               "import os; print(os.environ['LEAN_PATH'])"], formal, env)
            deps = [Path(p) if Path(p).is_absolute() else formal / p
                    for p in paths.strip().split(os.pathsep) if p]
        else:
            deps = [prebuilt.resolve(), formal / ".lake/build/lib/lean"]
            deps += [formal / manifest["packagesDir"] / p["name"] / ".lake/build/lib/lean"
                     for p in manifest["packages"]]
        deps = list(dict.fromkeys(p.resolve() for p in deps if p.is_dir()))
        for directory in deps:
            require(not any(directory.glob("W19*.olean*")), f"Worker cache in dependency search path {directory}")
        receipt["dependency_object_paths"] = [str(p) for p in deps]
        env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *deps]))
        for name, declarations in sources.items():
            dest = objects / (name + ".olean")
            source = src / (name + ".lean")
            so, se = capture(out, receipt, name, [lean, "-j1", "-R", ".", "-o", dest, source.name], src, env)
            require(not se, f"{name} produced unexpected stderr")
            if declarations:
                receipt["audits"][name] = parse_audit(so, declarations)
            else:
                require(not so, f"{name} produced unexpected stdout")
            require(dest.is_file(), f"Missing output object for {name}")
            require(sha256(source.read_bytes()) == receipt["inputs"][name]["sha256"], f"{name} source changed")
            receipt["inputs"][name]["olean_sha256"] = sha256(dest.read_bytes())
        receipt["verified_roots"] = request["roots"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["run-dir", "formal", "out", "request"]:
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--lean", type=Path, help="explicit pinned Lean binary")
    parser.add_argument("--prebuilt-fc-objects", type=Path,
                        help="read-only pinned FC object overlay; skips all Lake build steps")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), f"Output directory is not empty: {out}")
    (out / "logs").mkdir()
    receipt = {"status": "RUNNING", "scope": "worker helper roots", "official_target_check": False,
               "started_at": utc(), "pins": PINS, "commands": [], "inputs": {}, "audits": {}}
    try:
        check(args, out, receipt)
        receipt.update(status="PASS", exit_status=0)
    except (ValueError, OSError, KeyError, UnicodeError, subprocess.SubprocessError) as exc:
        receipt.update(status="FAIL", exit_status=1, error=str(exc))
        print(str(exc), file=sys.stderr)
    finally:
        receipt["finished_at"] = utc()
        json_write(out / "receipt.json", receipt)
    return receipt["exit_status"]


if __name__ == "__main__":
    sys.exit(main())
