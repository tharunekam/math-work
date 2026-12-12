"""Exact-source, stock Lean verification for the owned E1191 remote annular statistic.

The registered H2 and root remain open. This records research checks only.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback

ROOT = Path.cwd().resolve()
DRIVER, BASELINE, W96, FORMAL, RESULT = [ROOT / x for x in ("harness", "baseline", "w96", "formal", "result")]
REL = Path("verification/erdos1191/remote-annular/session-l8f5")
WORKFLOW = Path(".github/workflows/e1191-remote-annular-l8f5.yml")
BUILD = RESULT / "build"
SESSION = "sess-20261211-2248-l8f5"
BASE = "b54398d401f3e68b4a8dcb278bc71edcbaba8a5c"
W96_REF = "c79b371afe7bc86f13d74b1bf77136a04864a9ab"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST_SHA = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
ARCHIVE_BYTES = 570405234
EXECUTABLES = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
}
PACKAGES = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": MATHLIB,
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["EndpointTriangle", "DyadicMass", "EndpointScale", "W96WeightInput", "CodeEnergy", "UniformCounts",
           "lemmas.WeightedFiberCauchyC022", "lemmas.RemoteAnnularPartitionL8f5", "lemmas.RemoteAnnularWindowL8f5",
           "lemmas.RemoteAnnularSecondMomentL8f5", "RemoteAnnularExpectedTypesL8f5"]
PUBLIC = {
    "lemmas.RemoteAnnularPartitionL8f5": ["binCount", "energy", "annulus_card_eq_sum", "annulus_sq_le",
        "energy_consecutive", "sum_energy_consecutive", "index_windows_disjoint",
        "four_pow_boundaries_monotone", "sum_energy_four_pow"],
    "lemmas.RemoteAnnularWindowL8f5": ["annulus_card", "window_lower"],
    "lemmas.RemoteAnnularSecondMomentL8f5": ["remote_annular_second_moment"],
}
AUDIT_NAMES = ["Erdos1191." + module.removeprefix("lemmas.") + "." + name
               for module, names in PUBLIC.items() for name in names]
AUDIT_NAMES += ["Erdos1191.CodeEnergy.count_lower", "Erdos1191.UniformCounts.fixed_jumps"]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def safe(path):
    p = Path(path)
    need(not p.is_absolute() and ".." not in p.parts, "unsafe relative path")
    return p


def committed(root, row):
    path = root / safe(row["path"])
    data = path.read_bytes()
    need(len(data) == row["bytes"], "source size: " + row["path"])
    need(hashlib.sha256(data).hexdigest() == row["sha256"], "source hash: " + row["path"])
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    need(blob == row["git_blob"] == git(root, "rev-parse", "HEAD:" + row["path"]), "tracked source blob: " + row["path"])
    return data


def lean_code(text):
    """Ignore nested comments and strings for the limited prohibited-token gate."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i): depth, i = depth + 1, i + 2
            elif text.startswith("-/", i): depth, i = depth - 1, i + 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\": i += 2
            elif text[i] == '"': quoted, i = False, i + 1
            else: i += 1
        elif text.startswith("/-", i): depth, i = 1, i + 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i] == '"': quoted, i = True, i + 1
        else:
            out.append(text[i])
            i += 1
    need(depth == 0 and not quoted, "unterminated source comment/string")
    return "".join(out)


def source_gate(module, data):
    code = lean_code(data.decode())
    stripped = re.sub(r"#print\s+axioms\b", "", code)
    need(not re.search(r"\b(sorry|admit|axiom|axioms|native_decide|unsafe|implemented_by|extern)\b", stripped),
         "admission, new axiom or unsafe implementation in " + module)
    need(not re.search(r"decide\s+\+native|skipKernelTC|addDeclWithoutChecking|ofReduceBool|trustCompiler", stripped),
         "unchecked evaluation/trust override in " + module)
    if module in PUBLIC:
        names = re.findall(r"(?m)^(?:(?:public|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|opaque|class|structure|instance)\s+([A-Za-z_][A-Za-z0-9_]*)", code)
        need(names == PUBLIC[module], "new public export inventory: " + module)
        namespace = "Erdos1191." + module.removeprefix("lemmas.")
        need(re.findall(r"(?m)^namespace\s+(\S+)\s*$", code) == [namespace], "new namespace: " + module)


def command(label, argv, timeout, env, cwd):
    raw = RESULT / "raw"
    raw.mkdir(parents=True, exist_ok=True)
    out, err, resources = [raw / (label + "." + suffix) for suffix in ("stdout", "stderr", "resources")]
    records_path = RESULT / "commands.json"
    records = json.loads(records_path.read_bytes()) if records_path.exists() else []
    need(not any(x["label"] == label for x in records), "duplicate command record")
    actual = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", str(timeout) + "s", *map(str, argv)]
    start, stamp = time.monotonic(), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    with out.open("wb") as stdout, err.open("wb") as stderr:
        result = subprocess.run(actual, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    record = {"label": label, "argv": list(map(str, argv)), "executed_argv": actual, "cwd": str(cwd),
              "utc": stamp, "seconds": round(time.monotonic() - start, 3), "timeout_seconds": timeout,
              "exit_code": result.returncode, "stdout": out.relative_to(RESULT).as_posix(), "stdout_sha256": sha(out),
              "stderr": err.relative_to(RESULT).as_posix(), "stderr_sha256": sha(err), "resources_sha256": sha(resources),
              "LEAN_PATH": env.get("LEAN_PATH")}
    records.append(record)
    write(records_path, records)
    print(label, record["exit_code"], record["seconds"], flush=True)
    if result.returncode:
        print(out.read_text(errors="replace")[-16000:] + err.read_text(errors="replace")[-8000:], flush=True)
    need(result.returncode == 0, label + " failed, exit " + str(result.returncode))
    return out, err, record


def request():
    r = json.loads((DRIVER / REL / "request.json").read_bytes())
    need(r["schema"] == "e1191-remote-annular-l8f5-v1", "request schema")
    need(r["official_checked"] is False and r["registered_H2_proved"] is False
         and r["root_proved"] is False and r["stock_verdict"] is None, "research-only scope")
    need(r["session"] == SESSION and r["baseline_commit"] == BASE and r["w96_commit"] == W96_REF, "source revision inventory")
    need([row["module"] for row in r["modules"]] == MODULES and r["audit_names"] == AUDIT_NAMES, "module or audit inventory")
    need(r["formal_commit"] == FC and r["mathlib_commit"] == MATHLIB and r["lean_commit"] == LEAN, "toolchain inventory")
    need(r["executable_sha256"] == EXECUTABLES and r["package_revisions"] == PACKAGES, "binary/package inventory")
    need(r["lean_archive_sha256"] == ARCHIVE_SHA and r["lean_archive_bytes"] == ARCHIVE_BYTES, "archive inventory")
    need(r["allowed_recursive_axioms"] == sorted(ALLOWED), "axiom whitelist inventory")
    need(r["compiler_flags"] == ["--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "--json"],
         "compiler flag inventory")
    return r


def source():
    r = request()
    need(git(BASELINE, "rev-parse", "HEAD") == BASE and git(W96, "rev-parse", "HEAD") == W96_REF, "original checkout revisions")
    head = git(DRIVER, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "owned checkout differs from hosted head")
    need(Path(__file__).resolve() == (DRIVER / REL / "check.py").resolve(), "driver outside owned checkout")
    for path in [REL / "check.py", REL / "request.json", WORKFLOW]:
        need(subprocess.check_output(["git", "-C", str(DRIVER), "show", "HEAD:" + path.as_posix()]) == (DRIVER / path).read_bytes(),
             "uncommitted driver/request/workflow")
    BUILD.mkdir(parents=True, exist_ok=True)
    need(not list(BUILD.rglob("*.olean*")), "preexisting proof objects")
    original = RESULT / "originals"
    original.mkdir(exist_ok=True)
    candidate = committed(W96, r["w96_source"])
    generator = committed(BASELINE, r["w96_generator"])
    (original / "W96Candidate.lean").write_bytes(candidate)
    (original / "prepare_weight_input.py").write_bytes(generator)
    rows = []
    for row in r["modules"]:
        module = row["module"]
        path = BUILD / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if row["checkout"] == "generated":
            need(module == "W96WeightInput", "unexpected generated module")
            command("extract-W96WeightInput", [sys.executable, "-I", str(original / "prepare_weight_input.py"),
                    str(original / "W96Candidate.lean"), str(path)], 60, dict(os.environ), ROOT)
            data = path.read_bytes()
        else:
            need(row["checkout"] in {"baseline", "owned"}, "unexpected source checkout")
            data = committed(BASELINE if row["checkout"] == "baseline" else DRIVER, row)
            path.write_bytes(data)
        need(hashlib.sha256(data).hexdigest() == row["sha256"], "staged source hash: " + module)
        need(len(data) == row["bytes"], "staged source size: " + module)
        source_gate(module, data)
        rows.append({**row, "bytes": len(data), "staged_path": path.relative_to(RESULT).as_posix()})
    for name in ("check.py", "request.json"):
        shutil.copyfile(DRIVER / REL / name, RESULT / name)
    shutil.copyfile(DRIVER / WORKFLOW, RESULT / "workflow.yml")
    write(RESULT / "source-authentication.json", {"session": SESSION, "driver_commit": head,
          "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
          "driver_sha256": sha(DRIVER / REL / "check.py"), "request_sha256": sha(DRIVER / REL / "request.json"),
          "workflow_path": WORKFLOW.as_posix(), "workflow_sha256": sha(DRIVER / WORKFLOW),
          "baseline_commit": BASE, "w96_commit": W96_REF, "w96_source": r["w96_source"], "w96_generator": r["w96_generator"],
          "modules": rows, "audit_names": AUDIT_NAMES, "original_archives_modified": False})


def binaries():
    result = {}
    for name, expected in EXECUTABLES.items():
        found = shutil.which(name)
        need(found is not None, "missing executable " + name)
        path = Path(found).resolve()
        need(sha(path) == expected, "wrong executable " + name)
        result[name] = {"path": str(path), "sha256": expected, "bytes": path.stat().st_size}
    return result


def setup():
    request()
    need(os.environ.get("GITHUB_ACTIONS") == "true" and "GITHUB_PATH" in os.environ, "setup is hosted only")
    need(git(FORMAL, "rev-parse", "HEAD") == FC and sha(FORMAL / "lake-manifest.json") == MANIFEST_SHA, "formal setup pins")
    runtime = Path(os.environ["RUNNER_TEMP"]) / "e1191-l8f5-runtime"
    runtime.mkdir()
    archive = runtime / "lean-4.33.1-linux.tar.zst"
    command("runtime-download", ["curl", "--fail", "--location", "--retry", "3", "--output", str(archive),
            "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"], 1200, dict(os.environ), ROOT)
    need(archive.stat().st_size == ARCHIVE_BYTES and sha(archive) == ARCHIVE_SHA, "release archive hash/size")
    write(RESULT / "runtime-archive.json", {"sha256": ARCHIVE_SHA, "bytes": ARCHIVE_BYTES})
    command("runtime-extract", ["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)], 300, dict(os.environ), ROOT)
    archive.unlink()
    bindir = runtime / "lean-4.33.1-linux/bin"
    os.environ["PATH"] = str(bindir) + os.pathsep + os.environ["PATH"]
    write(RESULT / "setup-executables.json", binaries())
    need((FORMAL / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "formal toolchain")
    command("mathlib-cache", ["lake", "exe", "cache", "get"], 2400, dict(os.environ), FORMAL)
    with Path(os.environ["GITHUB_PATH"]).open("a") as stream:
        stream.write(str(bindir) + "\n")


def objects(path):
    return {p.name: sha(p) for p in sorted(path.parent.glob(path.stem + ".olean*")) if p.is_file()}


def reports(out, err, source):
    need(err.read_bytes() == b"", "nonempty compiler stderr")
    messages = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
    need(all(m.get("severity") == "information" for m in messages), "compiler warning/error diagnostic")
    axioms = []
    for message in messages:
        text = " ".join(message.get("data", "").split())
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
        if match:
            used = [a.strip() for a in (match[2] or "").split(",") if a.strip()]
            need(set(used) <= ALLOWED, "unapproved recursive axioms: " + text)
            lines = source.read_text().splitlines()
            directive = "#print axioms " + match[1]
            locations = [i + 1 for i, line in enumerate(lines) if line.strip() == directive]
            need(len(locations) == 1 and Path(message.get("fileName", "")).name == source.name
                 and message.get("pos", {}).get("line") == locations[0]
                 and message.get("pos", {}).get("column") == 0,
                 "axiom report source location: " + match[1])
            axioms.append({"name": match[1], "axioms": used, "report": text,
                           "line": locations[0], "column": 0})
    return messages, axioms


def check():
    r = request()
    binding = json.loads((RESULT / "source-authentication.json").read_bytes())
    need(binding["driver_commit"] == git(DRIVER, "rev-parse", "HEAD") == os.environ.get("GITHUB_SHA"), "driver head changed")
    need(binding["driver_sha256"] == sha(DRIVER / REL / "check.py") and binding["request_sha256"] == sha(DRIVER / REL / "request.json"), "driver/request changed")
    need(git(FORMAL, "rev-parse", "HEAD") == FC and sha(FORMAL / "lake-manifest.json") == MANIFEST_SHA, "formal revision or manifest")
    actual_packages = {}
    packages = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    need({p["name"]: p["rev"] for p in packages} == PACKAGES and len(packages) == len(PACKAGES), "package manifest inventory")
    for package in packages:
        root = FORMAL / ".lake/packages" / package["name"]
        actual_packages[package["name"]] = git(root, "rev-parse", "HEAD")
        need(actual_packages[package["name"]] == package["rev"], "package revision " + package["name"])
        subprocess.run(["git", "-C", str(root), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lake-manifest.json"], check=True)
    subprocess.run(["git", "-C", str(FORMAL), "diff", "--quiet", "HEAD", "--", "*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"], check=True)
    executables = binaries()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    need("version 4.33.1," in version and LEAN in version, "Lean version")
    runtime = {"version": version, "executables": executables, "formal_commit": FC, "package_revisions": actual_packages,
               "lake_manifest_sha256": MANIFEST_SHA, "mathlib_commit": MATHLIB}
    write(RESULT / "runtime.json", runtime)
    shutil.copyfile(FORMAL / "lake-manifest.json", RESULT / "lake-manifest.json")
    shutil.copyfile(FORMAL / "lean-toolchain", RESULT / "lean-toolchain")
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL, text=True).strip()
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    paths = [BUILD] + [(FORMAL / p).resolve() for p in search.split(os.pathsep) if p] + [prefix / "lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
    result = {"session": SESSION, "complete": False, "official_checked": False, "stock_verdict": None,
              "registered_H2_proved": False, "root_proved": False, "modules": [], "audit": None,
              "runtime_sha256": sha(RESULT / "runtime.json"), "source_authentication_sha256": sha(RESULT / "source-authentication.json")}
    write(RESULT / "summary.json", result)
    done = set()
    for row in r["modules"]:
        module = row["module"]
        source = BUILD / (module.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        need(sha(source) == row["sha256"], "compiler source changed: " + module)
        need(not objects(obj), "preexisting candidate objects: " + module)
        imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        direct = {}
        for dep in imports:
            need(dep not in MODULES or dep in done, "local dependency order: " + dep)
            rel = Path(dep.replace(".", "/") + ".olean")
            imported = next((root / rel for root in paths if (root / rel).is_file()), None)
            need(imported is not None, "missing genuine imported object: " + dep)
            direct[dep] = {"sha256": sha(imported), "objects": objects(imported)}
        stem = module.replace(".", "_")
        compiler = [executables["lean"]["path"], "--root=.", "-j1", "-M12000", "-DElab.async=false", "-DwarningAsError=true", "--json",
                    "-o", str(obj.relative_to(BUILD)), str(source.relative_to(BUILD))]
        out, err, compile_record = command(stem + "-compile", compiler, 2400, env, BUILD)
        messages, axioms = reports(out, err, source)
        if module == "RemoteAnnularExpectedTypesL8f5":
            need([x["name"] for x in axioms] == AUDIT_NAMES, "exact fourteen-name recursive axiom audit")
            result["audit"] = axioms
        out, err, kernel_record = command(stem + "-kernel", [executables["leanchecker"]["path"], "-v", module], 1800, env, BUILD)
        need(err.read_bytes() == b"" and out.read_text().strip() == "replaying " + module, "unexpected stock kernel output")
        need(sha(source) == row["sha256"], "source changed during checking")
        with obj.open("rb") as stream:
            need(stream.read(5) == b"olean", "invalid native Lean object")
        result["modules"].append({"module": module, "source_sha256": row["sha256"], "direct_imports": direct,
            "objects": objects(obj), "compiler": compile_record, "kernel": kernel_record,
            "compiler_axiom_reports": axioms, "strict": True, "synchronous": True, "complete": True})
        done.add(module)
        write(RESULT / "summary.json", result)
    need(result["audit"] is not None and len(done) == len(MODULES), "incomplete final audit")
    result["complete"] = True
    result["research_status"] = "STRICT_COMPILE_AND_KERNEL_REPLAY_PASSED"
    write(RESULT / "summary.json", result)


def manifest():
    if RESULT.exists():
        files = [{"path": p.relative_to(RESULT).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
                 for p in sorted(RESULT.rglob("*")) if p.is_file() and p.name != "artifact-manifest.json"]
        write(RESULT / "artifact-manifest.json", {"files": files})


if __name__ == "__main__":
    need(__debug__, "optimized Python is unsupported")
    RESULT.mkdir(parents=True, exist_ok=True)
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    try:
        need(mode in {"source", "setup", "check", "manifest"}, "usage: check.py source|setup|check|manifest")
        {"source": source, "setup": setup, "check": check, "manifest": manifest}[mode]()
    except Exception as exc:
        write(RESULT / "failure.json", {"mode": mode, "exception": type(exc).__name__, "message": str(exc),
              "traceback": traceback.format_exc(), "official_checked": False, "registered_H2_proved": False, "root_proved": False})
        raise
    finally:
        manifest()
