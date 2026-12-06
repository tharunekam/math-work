"""Check changed Lean modules on a pinned runner, reusing only verified dependency chains."""
import argparse
import base64
import gzip
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
from pathlib import Path
import re
import subprocess
import sys


def command(argv):
    p = subprocess.run(argv, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    return {"command": argv, "exit": p.returncode, "output": p.stdout}


def digest(source):
    return hashlib.sha256(source).hexdigest()


def warm_overlay(source, result, revision):
    """Run the isolated quantitative checker before the full warm repair."""
    target = result / "quantitative"
    script = source / "quantitative" / "check_overlay.py"
    argv = [sys.executable, "-I", "-X", "utf8", str(script), str(source),
            str(target), revision, "--formal", str(Path.cwd())]
    names = ("overlay-manifest.json", "helper-receipt.json")
    target.mkdir(parents=True, exist_ok=True)
    for name in names:
        (target / name).unlink(missing_ok=True)
    status = subprocess.run(argv).returncode
    # The original runner uploads just its top-level helper-receipt.json. Keep
    # exact output bytes there and print bounded chunks before costly checks.
    record = {"revision": revision, "exit": status, "encoding": "gzip+base64", "files": {}}
    for name in names:
        path = target / name
        if path.is_file():
            raw = path.read_bytes()
            record["files"][name] = {
                "bytes": len(raw), "sha256": digest(raw),
                "data": base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii"),
            }
    encoded = json.dumps(record, ensure_ascii=True, separators=(",", ":"))
    for offset in range(0, len(encoded), 3000):
        print(f"W390_OVERLAY {revision} {offset}/{len(encoded)} {encoded[offset:offset+3000]}", flush=True)
    return record


def clean_audit(names, result):
    lines = re.sub(r"\n[ \t]+", " ", result["output"]).splitlines()
    if result["exit"] or len(lines) != len(names):
        return False
    for name, line in zip(names, lines, strict=True):
        allow = {"propext", "Classical.choice", "Quot.sound"}
        if line == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", line)
        if not m or not set(m.group(1).split(", ")) <= allow:
            return False
    return True


def select_roots(source, manifest, roots):
    """Keep the complete local import closure of the requested research modules."""
    selected = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        filename = module + ".lean"
        if filename in selected:
            continue
        if not re.fullmatch(r"W390[A-Za-z0-9]+", module) or filename not in manifest:
            raise ValueError(f"Unknown local research module: {module}")
        selected.add(filename)
        for line in (source / filename).read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                imported = line[7:].strip()
                if imported.startswith("W390"):
                    pending.append(imported)
    return {file: names for file, names in manifest.items() if file in selected}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("result", type=Path)
    parser.add_argument("revision")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--registered-only", action="store_true",
                       help="Check the exact module set bound to the registered theorem.")
    scope.add_argument("--roots", nargs="+", metavar="MODULE",
                       help="Check a research module and its full local import closure.")
    args = parser.parse_args()
    args.result.mkdir(parents=True, exist_ok=True)
    # A rolling repair or registered check already owns the pinned toolchain. Keep its official
    # one-file verdict inside the same uploaded artifact as the module reports.
    stock = None
    stage = args.source / "receipts" / "fork-stage.json"
    fork = json.loads(stage.read_bytes()) if stage.is_file() else None
    marker = args.result.parent / ("accepted-fork-" + fork["head"] + ".json") if fork else None
    warm_repair = args.result.name.startswith("repair-") and not args.registered_only and not args.roots
    clean_fork = bool(fork and (args.registered_only or warm_repair)
                      and not marker.exists()
                      and not (args.source / "receipts" / "clean-fork-accepted.json").exists())
    if (os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work"
            and os.environ.get("GITHUB_ACTIONS") == "true"
            and (platform.system() == "Linux" or (platform.system() == "Windows" and clean_fork))
            and (clean_fork or (warm_repair and not fork))):
        stock_dir = args.result / "stock"
        stock_script = args.source / "verification" / "warm_stock.py"
        command_line = [sys.executable, "-I", "-X", "utf8", str(stock_script), str(args.source),
                        str(Path.cwd()), args.revision, str(stock_dir)]
        if clean_fork:
            command_line.extend(["--fork-stage", str(stage)])
        status = subprocess.run(command_line).returncode
        record = stock_dir / "stock-receipt.json"
        stock = (json.loads(record.read_bytes()) if status == 0 and record.is_file()
                 else {"status": "infrastructure_error", "script_exit": status})
        if (clean_fork and stock.get("submission_commit") == fork["head"]
                and stock.get("exit_code") == 0 and stock.get("verdict", {}).get("verdict") == "accepted"):
            marker.write_text(json.dumps({"worker": args.revision, "receipt": str(record)}), encoding="utf-8")
        partial = {"commit": args.revision, "scope": "all_partial", "passed": False,
                   "files": {}, "stock_check": stock}
        (args.result / "helper-receipt.json").write_text(
            json.dumps(partial, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    overlay = None
    if (warm_repair and os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work"
            and os.environ.get("GITHUB_ACTIONS") == "true"
            and (args.source / "quantitative" / "check_overlay.py").is_file()):
        try:
            overlay = warm_overlay(args.source.resolve(), args.result.resolve(), args.revision)
        except OSError as error:
            overlay = {"revision": args.revision, "infrastructure_error": str(error)}
            print(f"Quantitative overlay infrastructure error: {error}", flush=True)
    objects = Path("W390Objects").resolve()
    objects.mkdir(exist_ok=True)
    audits = Path("W390Audits").resolve()
    audits.mkdir(exist_ok=True)
    cache_path = objects / "records.json"
    cache = json.loads(cache_path.read_text(encoding="utf-8")) if cache_path.exists() else {}
    manifest = json.loads((args.source / "helpers.json").read_text(encoding="utf-8"))
    registered = {}
    if args.registered_only:
        binding = json.loads((args.source / "candidate-binding.json").read_text(encoding="utf-8"))
        registered = {name + ".lean": sha for name, sha in binding["modules"].items()}
        if not registered or not registered.keys() <= manifest.keys():
            raise ValueError("Registered theorem references modules missing from helpers.json")
        manifest = {file: names for file, names in manifest.items() if file in registered}
    elif args.roots:
        manifest = select_roots(args.source, manifest, args.roots)
        print("Selected research roots:", ", ".join(args.roots), flush=True)
        print("Selected local modules:", ", ".join(manifest), flush=True)
    for file, names in manifest.items():
        if not re.fullmatch(r"W390[A-Za-z0-9]+\.lean", file):
            raise ValueError(f"Invalid module filename {file}")
        if not names or not all(re.fullmatch(r"[A-Za-z0-9_.]+", n) for n in names):
            raise ValueError(f"Invalid audit declaration in {file}")
    modules = {Path(f).stem: f for f in manifest}
    dependencies = {}
    external = set()
    hashes = {}
    for file in manifest:
        data = (args.source / file).read_bytes()
        Path(file).write_bytes(data)
        hashes[file] = digest(data)
        imports = [line[7:].strip() for line in data.decode().splitlines() if line.startswith("import ")]
        if registered:
            if hashes[file] != registered[file]:
                raise ValueError(f"Registered theorem digest differs for {file}")
            missing = [m for m in imports if m.startswith("W390") and m not in modules]
            if missing:
                raise ValueError(f"Unbound local imports in {file}: {missing}")
        dependencies[file] = [modules[m] for m in imports if m in modules]
        external.update(m for m in imports if m not in modules)
    warm_path = Path("W390Warm.lean")
    warm_path.write_text("".join(f"import {m}\n" for m in sorted(external)), encoding="utf-8")
    warm = command(["lake", "lean", warm_path.name])
    if warm["exit"]:
        raise RuntimeError(warm["output"])
    lean_environment = """
import os
import subprocess
import sys

objects = os.path.abspath("W390Objects")
paths = [objects, os.environ.get("LEAN_PATH", "")]
os.environ["LEAN_PATH"] = os.pathsep.join(path for path in paths if path)
raise SystemExit(subprocess.call(["lean", *sys.argv[1:]]))
"""
    env_cmd = ["lake", "env", sys.executable, "-c", lean_environment]
    records = {}
    keys = {}

    def check(file):
        module = Path(file).stem
        key = digest(json.dumps([hashes[file], manifest[file], [keys[d] for d in dependencies[file]]]).encode())
        keys[file] = key
        obj = objects / (module + ".olean")
        blocked = [d for d in dependencies[file] if not records[d].get("importable", records[d]["passed"])]
        if blocked:
            return {"sha256": hashes[file], "passed": False, "importable": False, "skipped_dependencies": blocked}
        cached = cache.get(file, {})
        if (cached.get("key") == key and obj.is_file()
                and cached.get("object_sha256") == digest(obj.read_bytes())):
            return cached["record"]
        obj.unlink(missing_ok=True)
        cmp = command(env_cmd + ["-o", str(obj), file])
        record = {"sha256": hashes[file], "compile": cmp, "passed": False}
        if cmp["exit"] == 0:
            audit_path = audits / (module + "Audit.lean")
            audit_path.write_text(f"import {module}\n\n/-! # Axiom audit -/\n\n" +
                                  "".join(f"#print axioms _root_.{n}\n" for n in manifest[file]), encoding="utf-8")
            audit = command(env_cmd + [str(audit_path)])
            audited = clean_audit(manifest[file], audit)
            record.update(audit=audit, importable=audited, passed=audited and not cmp["output"].strip())
        if record.get("importable", False):
            cache[file] = {"key": key, "object_sha256": digest(obj.read_bytes()), "record": record}
        return record

    with ThreadPoolExecutor(max_workers=2) as pool:
        while len(records) < len(manifest):
            ready = [f for f in manifest if f not in records and all(d in records for d in dependencies[f])]
            if not ready:
                raise ValueError("Module dependency cycle")
            for file, result in zip(ready, pool.map(check, ready), strict=True):
                records[file] = result
                print(file, "passed" if result["passed"] else result.get("compile", {}).get("output",
                      "waiting for " + ", ".join(result.get("skipped_dependencies", []))), flush=True)
    cache_tmp = cache_path.with_name(cache_path.name + ".tmp")
    cache_tmp.write_text(json.dumps(cache), encoding="utf-8")
    cache_tmp.replace(cache_path)
    scope_name = "registered" if registered else ("selected" if args.roots else "all")
    report = {"commit": args.revision, "scope": scope_name,
              "lean": command(["lean", "--version"]),
              "platform": {"system": platform.system(), "machine": platform.machine()},
              "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
              "files": {f: records[f] for f in manifest}, "passed": all(v["passed"] for v in records.values())}
    if args.roots:
        report["roots"] = args.roots
    if overlay is not None:
        report["quantitative_overlay"] = overlay
    if stock is not None:
        report["stock_check"] = stock
    (args.result / "helper-receipt.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("Verified" if report["passed"] else "Corrections required", args.revision, flush=True)


if __name__ == "__main__":
    main()
