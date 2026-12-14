#!/usr/bin/env python3
"""Pinned q=3, j=2 research verification over complete genuine canonical imports.

Adapted from accepted donor-three-first verification at 32355c44716fb294c5bd79569395b2b6380f1fbb.
Only the three new/current target modules and the literal audit are independently
kernel-replayed. This is not --fresh replay of all imports or a stock verdict.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import traceback

AREA = "verification/erdos1052/session-qx4d/donor-three-second/gate"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NATIVE_ENDINGS = (".olean", ".olean.server", ".olean.private", ".ir", ".ilean")
HERE = Path(__file__).resolve().parent

EXPECTED = json.loads(r'''{
  "schema": "e1052-donor-three-second-qx4d-request-v1",
  "state": "READY",
  "session": "sess-20261214-0559-qx4d",
  "repository_commits": {
    "prior": "32355c44716fb294c5bd79569395b2b6380f1fbb",
    "core": "720d41473dfb3e4cb1957a5063a2225afa1d1a35",
    "application": "8a9465d60fe57e9dae1b46da5a00b7e3286a281b",
    "canonical": "c73ac2880df97f53198524ada47b44565d33a98e",
    "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
  },
  "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
  "lean_toolchain": "leanprover/lean4:v4.33.1",
  "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
  "lean_archive_sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
  "lean_archive_url": "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst",
  "canonical_modules": [
    "OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4",
    "OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3"
  ],
  "canonical_source_blobs": [
    {
      "path": "reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean",
      "blob": "f7e1afa1db209db34aa8dbc480226de513d3d223"
    },
    {
      "path": "reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.lean",
      "blob": "2a6e3fc814a5bf8c595a8280f555a7fdfa230ced"
    }
  ],
  "controls": [
    {
      "repository": "prior",
      "path": "verification/erdos1052/session-7759/donor-three-first/verify.py",
      "bytes": 15123,
      "sha256": "446574cb1dda404dc4f035531c87b9e7dbe165925c1dae39e7ba5a37437116e9",
      "git_blob": "b4dfd209dce4bc0003026818ff9dac7a2b5407bd"
    },
    {
      "repository": "prior",
      "path": "verification/erdos1052/session-7759/donor-three-first/workflow.yml",
      "bytes": 3600,
      "sha256": "9d1fefbe90c8fc5511510cc00ea40c71adb8ad62dda308f1ca59fb188fcde923",
      "git_blob": "dc512a0723f771930bb46554bc5a1404100a5b19"
    },
    {
      "repository": "prior",
      "path": "verification/erdos1052/session-7759/donor-three-first/inputs.json",
      "bytes": 1547,
      "sha256": "6198b86e2277308f9076f2f90f8353aa39624887a2c33b5438b6be0482d5021e",
      "git_blob": "d0dbfb952d400424a33cf52f7229b58f48a02c1a"
    },
    {
      "repository": "canonical",
      "path": "tools/oma_stage.lean",
      "bytes": 3990,
      "sha256": "ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4",
      "git_blob": "e0e6064c6c70e6e184a9186571a4a4131bfc128b"
    },
    {
      "repository": "canonical",
      "path": "data/catalog.json",
      "bytes": 3585968,
      "sha256": "a037b4bd39441b59c25580d4679d790e6a980e6b6a2c8c63f594d753bde6ceb7",
      "git_blob": "10e6e697b302cac7a54d10e514cf5295230a034a"
    },
    {
      "repository": "formal",
      "path": "lake-manifest.json",
      "bytes": 3152,
      "sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
      "git_blob": "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6"
    }
  ],
  "formal_original_lakefile": {
    "path": "lakefile.toml",
    "bytes": 2409,
    "sha256": "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c",
    "git_blob": "60747447a0d682d104038a393118e7d36d334199"
  },
  "modules": [
    {
      "module": "DonorThreeSecondCoreQx4d",
      "repository": "core",
      "path": "lemmas/E1052SessionQx4d/DonorThreeSecondCoreQx4d.lean",
      "bytes": 6398,
      "sha256": "4de40c9ef5f64929bc12304560ee6fd5a6363b7be1c8f1f2f52a0a535a239329",
      "git_blob": "5e3738c82a8d689700bdc578c32af6a71193ed75",
      "theorems": [
        "DonorThreeSecondCoreQx4d.balance_impossible"
      ]
    },
    {
      "module": "DonorThreeFirst7759",
      "repository": "prior",
      "path": "lemmas/DonorThreeFirst7759.lean",
      "bytes": 7817,
      "sha256": "b005f1e31fdc197f6ea6f274bb15a89deec49cc759eecfeaab2f65796d50a02c",
      "git_blob": "87f9ef0bf61287c0bb95a1118f675448abff68b3",
      "theorems": [
        "DonorThreeFirst7759.order_two_mod_three",
        "DonorThreeFirst7759.three_donor_valuation",
        "DonorThreeFirst7759.three_window_product_lt",
        "DonorThreeFirst7759.three_one_window_impossible",
        "DonorThreeFirst7759.registered_slice"
      ]
    },
    {
      "module": "DonorThreeSecondApplicationQx4d",
      "repository": "application",
      "path": "lemmas/E1052SessionQx4d/DonorThreeSecondApplicationQx4d.lean",
      "bytes": 5829,
      "sha256": "46ecfa1833085c08763d48ae588550d0c262810c2a8a4db1b1fc141566365847",
      "git_blob": "255b03130f2dfc68ea667f6850d0fd58802474da",
      "theorems": [
        "DonorThreeSecondApplicationQx4d.three_two_window_forces_four",
        "DonorThreeSecondApplicationQx4d.registered_slice"
      ]
    }
  ],
  "type_audit": {
    "module": "TypeAuditQx4d",
    "repository": "application",
    "path": "verification/erdos1052/session-qx4d/donor-three-second/source-review/type-audit.lean",
    "bytes": 2587,
    "sha256": "3b6f84db061eff2ee8701c1f17e6e6fda7b60896a40ad667fb3417fd3b0e9952",
    "git_blob": "66a2af36daf9df340e672b44b22baeff46512eda"
  },
  "kernel_modules": [
    "DonorThreeSecondCoreQx4d",
    "DonorThreeFirst7759",
    "DonorThreeSecondApplicationQx4d",
    "TypeAuditQx4d"
  ],
  "kernel_mode": "each_target_module_over_genuine_imports",
  "compile_timeout_seconds": 7200,
  "kernel_timeout_seconds": 7200,
  "canonical_timeout_seconds": 7200,
  "total_timeout_seconds": 14400,
  "active_workflow_path": ".github/workflows/e1052-donor-three-second-qx4d.yml"
}''')


def identity(raw: bytes) -> dict:
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def git_blob(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def safe_path(value: str) -> Path:
    path = PurePosixPath(value)
    require(bool(value) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in value, "Unsafe relative path")
    return Path(*path.parts)


def lean_messages(raw: bytes) -> list[dict]:
    rows = []
    for line in raw.decode("utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            require(isinstance(row, dict) and "severity" in row, "Non-diagnostic Lean JSON")
            rows.append(row)
    return rows


def parse_axiom_messages(rows: list[dict], names: list[str]) -> dict:
    require(len(rows) == len(names), "Wrong number of named axiom reports")
    found = {}
    for row, expected in zip(rows, names):
        require(row["severity"] == "information", "Non-information axiom report")
        match = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            str(row.get("data", "")), re.S)
        require(match is not None and match[1] == expected, "Unexpected axiom report")
        values = [x.strip() for x in match[2].split(",") if x.strip()] if match[2] else []
        require(expected not in found and len(values) == len(set(values)),
                "Duplicate name or axiom")
        require(set(values) <= ALLOWED_AXIOMS, "Nonstandard axiom in " + expected)
        found[expected] = values
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=Path.cwd())
    parser.add_argument("--request", type=Path, default=HERE / "request.json")
    args = parser.parse_args()
    root = args.workspace.resolve()
    results = root / "results" / "donor-three-second-qx4d"
    stage = root / "stage-donor-three-second-qx4d"
    results.mkdir(parents=True, exist_ok=True)
    receipt_path = results / "receipt.json"
    receipt = {
        "schema": "e1052-donor-three-second-qx4d-receipt-v1",
        "session": EXPECTED["session"], "status": "running", "success": False,
        "kernel_mode": EXPECTED["kernel_mode"], "fresh_all_imports": False,
        "stock_verdict": None, "started_utc": utc(),
        "scope": "Exact q=3,j=2 support slice; no full donor or root completion",
        "commands": [], "errors": [], "objects": {}, "passed_kernel_modules": [],
        "fresh_target_objects": True,
    }
    repos = {name: root / directory for name, directory in {
        "evidence": "evidence", "prior": "prior-source", "core": "core-source",
        "application": "application-source", "canonical": "checker", "formal": "formal",
    }.items()}
    formal = repos["formal"]
    request = None
    tracked = []
    runtime = {}
    object_paths = {}
    staged_sources = {}
    canonical_sources = None
    canonical_built = False
    expected_lakefile = None
    baseline = None
    passed = False
    deadline = time.monotonic() + EXPECTED["total_timeout_seconds"]

    def save() -> None:
        temporary = results / "receipt.json.tmp"
        temporary.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        temporary.replace(receipt_path)

    def command(label: str, argv: list[str], cwd: Path, env: dict | None = None,
                timeout: int = 60, lean_json: bool = False, cleanup: bool = False) -> bytes:
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", label) is not None, "Unsafe command label")
        require(not any(row["label"] == label for row in receipt["commands"]),
                "Duplicate command label")
        available = timeout if cleanup else min(timeout, max(1, int(deadline - time.monotonic())))
        require(cleanup or time.monotonic() < deadline, "Verifier total time budget exhausted")
        out, err = results / (label + ".stdout"), results / (label + ".stderr")
        row = {
            "label": label, "argv": argv, "cwd": str(cwd), "started_utc": utc(),
            "timeout_seconds": available, "exit_code": None, "timed_out": False,
            "stdout": out.name, "stderr": err.name,
        }
        if env is not None:
            row["LEAN_PATH"] = env.get("LEAN_PATH")
        receipt["commands"].append(row)
        save()
        proc = None
        started = time.monotonic()
        failure = None

        def kill_group(reason: str) -> None:
            if proc is None:
                return
            row["process_group_cleanup"] = {"pid": proc.pid, "signal": "SIGKILL", "reason": reason}
            try:
                os.killpg(proc.pid, signal.SIGKILL)
                row["process_group_cleanup"]["signal_sent"] = True
            except ProcessLookupError:
                row["process_group_cleanup"]["signal_sent"] = False
            proc.wait(timeout=30)

        try:
            with out.open("wb") as stdout, err.open("wb") as stderr:
                proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                                        start_new_session=True)
                try:
                    proc.wait(timeout=available)
                except subprocess.TimeoutExpired:
                    row["timed_out"] = True
                    kill_group("command timeout")
                except BaseException:
                    kill_group("interrupted command")
                    raise
        except BaseException as error:
            failure = error
            row["exception"] = f"{type(error).__name__}: {error}"
        finally:
            row["exit_code"] = proc.returncode if proc is not None else None
            row["elapsed_seconds"] = round(time.monotonic() - started, 6)
            row["finished_utc"] = utc()
            for path, key in ((out, "stdout_identity"), (err, "stderr_identity")):
                if path.exists():
                    row[key] = identity(path.read_bytes())
            save()
            print(json.dumps(row, sort_keys=True), flush=True)
        if failure is not None:
            raise failure
        if row["timed_out"] or row["exit_code"] != 0:
            for path in (out, err):
                print(path.read_bytes()[-20000:].decode("utf-8", errors="replace"), flush=True)
        require(not row["timed_out"], label + ": timeout, regardless of reported exit code")
        require(row["exit_code"] == 0, label + ": nonzero or missing process exit")
        raw = out.read_bytes()
        if lean_json:
            require(not err.read_bytes().strip(), label + ": unexpected strict-compiler stderr")
            messages = lean_messages(raw)
            require(all(item["severity"] == "information" for item in messages),
                    label + ": warning or error in strict compilation")
        return raw

    def git(label: str, repo: Path, *arguments: str, cleanup: bool = False) -> str:
        return command(label, ["git", *arguments], repo, timeout=60,
                       cleanup=cleanup).decode("utf-8").strip()

    def binding(record: dict, phase: str, index: int) -> dict:
        repo = repos[record["repository"]]
        path = repo / safe_path(record["path"])
        require(path.is_file() and not path.is_symlink(), "Missing or symlinked bound source")
        raw = path.read_bytes()
        actual = identity(raw)
        for key in ("bytes", "sha256"):
            if key in record:
                require(actual[key] == record[key], "Source identity changed: " + record["path"])
        actual_blob = git(f"{phase}-blob-{index}", repo, "rev-parse", "HEAD:" + record["path"],
                          cleanup=phase == "after")
        require(actual_blob == git_blob(raw), "Working bytes differ from committed Git blob")
        if "git_blob" in record:
            require(actual_blob == record["git_blob"], "Wrong pinned Git source blob")
        return {"repository": record["repository"], "path": record["path"],
                **actual, "git_blob": actual_blob}

    def snapshot(phase: str) -> dict:
        heads, dirty = {}, {}
        for name, repo in repos.items():
            heads[name] = git(f"{phase}-head-{name}", repo, "rev-parse", "HEAD",
                              cleanup=phase == "after")
            expected = os.environ["GITHUB_SHA"] if name == "evidence" else EXPECTED["repository_commits"][name]
            require(heads[name] == expected, "Wrong repository head: " + name)
            dirty[name] = git(f"{phase}-diff-{name}", repo, "diff", "--name-only", "HEAD",
                              cleanup=phase == "after")
            allowed = "lakefile.toml" if name == "formal" else ""
            require(dirty[name] == allowed, "Unexpected tracked modification: " + name)
        manifest_raw = (formal / "lake-manifest.json").read_bytes()
        require(identity(manifest_raw)["sha256"] == EXPECTED["controls"][-1]["sha256"],
                "FormalConjectures dependency manifest changed")
        package_heads = {}
        for package in json.loads(manifest_raw)["packages"]:
            name = package["name"]
            package_repo = formal / ".lake/packages" / name
            actual = git(f"{phase}-package-{name}", package_repo, "rev-parse", "HEAD",
                         cleanup=phase == "after")
            require(actual == package["rev"], "Package revision differs from pinned manifest")
            clean = git(f"{phase}-package-diff-{name}", package_repo, "diff", "--name-only", "HEAD",
                        cleanup=phase == "after")
            require(not clean, "Tracked package source changed: " + name)
            package_heads[name] = actual
        require(package_heads.get("mathlib") == EXPECTED["mathlib_commit"], "Wrong Mathlib")
        require((formal / "lakefile.toml").read_bytes() == expected_lakefile,
                "Staged lakefile changed unexpectedly")
        return {
            "heads": heads, "tracked_changes": dirty, "packages": package_heads,
            "files": [binding(record, phase, i) for i, record in enumerate(tracked)],
            "runtime": {name: {"path": str(path), **identity(path.read_bytes())}
                        for name, path in sorted(runtime.items())},
            "staged_lakefile": identity(expected_lakefile),
        }

    def source_snapshot(directory: Path) -> dict:
        return {str(path.relative_to(directory)): identity(path.read_bytes())
                for path in sorted(directory.rglob("*.lean")) if path.is_file()}

    def native_files(include_canonical: bool = True) -> dict[str, Path]:
        found = {}
        for path in (sorted(stage.iterdir()) if stage.exists() else []):
            if path.is_file() and path.name.endswith(NATIVE_ENDINGS):
                require(not path.is_symlink(), "Symlinked target object")
                found["stage/" + path.name] = path
        if not include_canonical:
            return found
        build = formal / ".lake/build/lib/lean"
        for directory in ("OMAStatements", "OMAReductions", "FormalConjectures"):
            for path in sorted((build / directory).rglob("*")):
                if path.is_file() and path.name.endswith(NATIVE_ENDINGS):
                    require(not path.is_symlink(), "Symlinked canonical object")
                    found["formal/.lake/build/lib/lean/" + str(path.relative_to(build))] = path
        return found

    def remember_objects() -> None:
        for name, path in native_files(include_canonical=canonical_built).items():
            current = identity(path.read_bytes())
            if name in receipt["objects"]:
                require(receipt["objects"][name] == current, "Compiled object changed: " + name)
            else:
                receipt["objects"][name] = current
            object_paths[name] = path
        save()

    def compile_target(name: str, env: dict) -> bytes:
        require(not list(stage.glob(name + ".olean*")), "Pre-existing target object: " + name)
        raw = command("compile-" + name,
                      [str(runtime["lean"]), "-j1", "-DElab.async=false", "-DwarningAsError=true",
                       "--json", "-o", name + ".olean", name + ".lean"],
                      stage, env, timeout=EXPECTED["compile_timeout_seconds"], lean_json=True)
        require((stage / (name + ".olean")).is_file(), "Compiler did not produce target object")
        remember_objects()
        return raw

    def kernel_target(name: str, env: dict) -> None:
        require(name not in receipt["passed_kernel_modules"], "Duplicate target kernel invocation")
        remember_objects()
        command("kernel-" + name, [str(runtime["leanchecker"]), "-v", name], stage, env,
                timeout=EXPECTED["kernel_timeout_seconds"])
        remember_objects()
        receipt["passed_kernel_modules"].append(name)
        save()

    def interrupted(signum, _frame) -> None:
        raise RuntimeError("Verifier interrupted by signal " + str(signum))

    signal.signal(signal.SIGTERM, interrupted)
    save()
    try:
        request_raw = args.request.read_bytes()
        request = json.loads(request_raw)
        require(set(request) == set(EXPECTED) | {"driver_sha256", "prepared_workflow_sha256"},
                "Unexpected request schema")
        require({key: request[key] for key in EXPECTED} == EXPECTED, "Request differs from frozen pins")
        require(args.request.resolve() == (repos["evidence"] / AREA / "request.json").resolve(),
                "Only the activated, committed request is executable")
        require(identity(Path(__file__).read_bytes())["sha256"] == request["driver_sha256"],
                "Wrong driver bytes")
        require(not stage.exists(), "A completely fresh target stage is required")
        stage.mkdir()
        receipt["request"] = identity(request_raw)
        receipt["driver"] = identity(Path(__file__).read_bytes())
        (results / "request.json").write_bytes(request_raw)
        (results / "verify.py").write_bytes(Path(__file__).read_bytes())
        tracked.extend(EXPECTED["controls"])
        tracked.extend(EXPECTED["modules"])
        tracked.append(EXPECTED["type_audit"])
        tracked.extend([
            {"repository": "evidence", "path": AREA + "/verify.py",
             "sha256": request["driver_sha256"]},
            {"repository": "evidence", "path": AREA + "/request.json",
             **identity(request_raw)},
            {"repository": "evidence", "path": AREA + "/prepared-workflow.yml",
             "sha256": request["prepared_workflow_sha256"]},
            {"repository": "evidence", "path": EXPECTED["active_workflow_path"],
             "sha256": request["prepared_workflow_sha256"]},
            {"repository": "formal", "path": "lean-toolchain"},
        ])
        for entry in EXPECTED["canonical_source_blobs"]:
            tracked.append({"repository": "canonical", "path": entry["path"], "git_blob": entry["blob"]})
        catalog = json.loads((repos["canonical"] / "data/catalog.json").read_text())
        require(catalog["meta"]["upstreamCommit"] == EXPECTED["repository_commits"]["formal"],
                "Canonical catalog has another FormalConjectures pin")
        require((formal / "lean-toolchain").read_text().strip() == EXPECTED["lean_toolchain"],
                "Wrong FormalConjectures toolchain")
        prior = json.loads((repos["prior"] / EXPECTED["controls"][2]["path"]).read_text())
        for key in ("canonical_modules", "canonical_source_blobs", "formal_commit",
                    "mathlib_commit", "lean_toolchain", "lean_commit", "lean_archive_sha256"):
            expected = EXPECTED["repository_commits"]["formal"] if key == "formal_commit" else EXPECTED[key]
            require(prior[key] == expected, "An accepted 7759 invariant changed: " + key)
        for record in tracked:
            source = repos[record["repository"]] / safe_path(record["path"])
            destination = results / "input-sources" / record["repository"] / safe_path(record["path"])
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
        original_lakefile = (formal / "lakefile.toml").read_bytes()
        original_binding = EXPECTED["formal_original_lakefile"]
        require(identity(original_lakefile) == {k: original_binding[k] for k in ("bytes", "sha256")}
                and git_blob(original_lakefile) == original_binding["git_blob"],
                "Original lakefile differs from the frozen genuine source")
        (results / "lakefile.original.toml").write_bytes(original_lakefile)
        suffix = ""
        for library in ("OMAStatements", "OMAReductions"):
            require(not (formal / library).exists(), "Pre-existing canonical staging directory")
            require(('name = "' + library + '"').encode() not in original_lakefile,
                    "Pre-existing canonical library options")
            (formal / library).mkdir()
            suffix += ('\n[[lean_lib]]\nname = "' + library + '"\nglobs = ["' + library + '.+"]\n'
                       'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        expected_lakefile = original_lakefile + suffix.encode()
        (formal / "lakefile.toml").write_bytes(expected_lakefile)
        (results / "lakefile.staged.toml").write_bytes(expected_lakefile)
        release = Path(os.environ["LEAN_RELEASE_ROOT"]).resolve()
        for name in ("lean", "lake", "leanchecker"):
            executable = release / "bin" / name
            require(executable.is_file() and Path(shutil.which(name) or "").resolve() == executable.resolve(),
                    "Runtime executable is not from the verified official release: " + name)
            runtime[name] = executable
        for path in sorted((release / "lib/lean").glob("*.so*")):
            if path.is_file():
                runtime["shared-library:" + path.name] = path.resolve()
        installation = root / "results" / "lean-installation.json"
        install_data = json.loads(installation.read_text())
        require(install_data["archive_sha256"] == EXPECTED["lean_archive_sha256"]
                and install_data["archive_url"] == EXPECTED["lean_archive_url"]
                and install_data["release_root"] == str(release)
                and install_data["archive_verified"] is True, "Official release installation receipt mismatch")
        receipt["installation"] = install_data
        (results / "lean-installation.json").write_bytes(installation.read_bytes())
        version = command("lean-version", [str(runtime["lean"]), "--version"], formal).decode().strip()
        require("version 4.33.1," in version and EXPECTED["lean_commit"] in version, "Wrong Lean binary")
        receipt["lean_version"] = version
        baseline = snapshot("before")
        receipt["bindings_before"] = baseline
        all_names = [name for module in EXPECTED["modules"] for name in module["theorems"]]
        require(len(all_names) == len(set(all_names)) == 8, "Wrong named theorem inventory")
        for module in EXPECTED["modules"]:
            raw = (repos[module["repository"]] / module["path"]).read_bytes()
            source = raw.decode()
            actual_names = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", source, re.M)
            require(actual_names == [name.rsplit(".", 1)[1] for name in module["theorems"]],
                    "Public theorem inventory changed: " + module["module"])
            require(re.search(r"\b(sorry|admit|axiom|native_decide)\b", source) is None,
                    "Disallowed proof token in bound source")
            (stage / (module["module"] + ".lean")).write_bytes(raw)
        audit = EXPECTED["type_audit"]
        (stage / (audit["module"] + ".lean")).write_bytes((repos[audit["repository"]] / audit["path"]).read_bytes())
        named_audit = "".join("import " + module["module"] + "\n" for module in EXPECTED["modules"])
        named_audit += "\n/-!\n# Named donor theorem axiom audit\n\nSession sess-20261214-0559-qx4d.\nThis file requests the exact eight named declarations in the frozen source manifest.\n-/\n\n" + "".join("#print axioms " + name + "\n" for name in all_names)
        (stage / "NamedAxiomsQx4d.lean").write_text(named_audit)
        staged_sources = source_snapshot(stage)
        receipt["staged_sources_before"] = staged_sources
        for path in stage.glob("*.lean"):
            shutil.copyfile(path, results / path.name)
        build_env = dict(os.environ, LEAN_NUM_THREADS="1")
        build_env.pop("LEAN_PATH", None)
        raw_path = command("lean-path", [str(runtime["lake"]), "env", "printenv", "LEAN_PATH"],
                           formal, build_env).decode().strip()
        require(raw_path and "\n" not in raw_path, "Ambiguous Lake search path")
        paths = [str((formal / path).resolve()) for path in raw_path.split(os.pathsep) if path]
        env = dict(build_env, LEAN_PATH=os.pathsep.join([str(stage), *paths]))
        receipt["LEAN_PATH"] = env["LEAN_PATH"]
        save()

        # The independent Mathlib-only core is checked before the expensive genuine
        # canonical staging/build. It is not compiled or replayed a second time below.
        compile_target("DonorThreeSecondCoreQx4d", env)
        kernel_target("DonorThreeSecondCoreQx4d", env)
        for index, module in enumerate(EXPECTED["canonical_modules"], 1):
            command("stage-canonical-" + str(index),
                    [str(runtime["lean"]), "--run", str(repos["canonical"] / "tools/oma_stage.lean"),
                     str(repos["canonical"]), module, "--git"], formal, build_env,
                    timeout=EXPECTED["canonical_timeout_seconds"])
        canonical_sources = {}
        for library in ("OMAStatements", "OMAReductions"):
            for path in sorted((formal / library).rglob("*.lean")):
                name = str(path.relative_to(formal))
                canonical_sources[name] = identity(path.read_bytes())
                destination = results / "canonical-sources" / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
        require(bool(canonical_sources), "Canonical staging produced no source files")
        receipt["canonical_sources_before_build"] = canonical_sources
        save()
        command("build-canonical",
                [str(runtime["lake"]), "build", *EXPECTED["canonical_modules"]],
                formal, build_env, timeout=EXPECTED["canonical_timeout_seconds"])
        canonical_built = True
        remember_objects()
        for module in EXPECTED["modules"][1:]:
            compile_target(module["module"], env)
            kernel_target(module["module"], env)
        audit_stdout = compile_target("TypeAuditQx4d", env)
        audit_rows = lean_messages(audit_stdout)
        require(len(audit_rows) == 2 and all(row["severity"] == "information" for row in audit_rows),
                "Literal expected-signature audit must emit exactly two information messages")
        signature_name = "DonorThreeSecondApplicationQx4d.registered_slice"
        require(signature_name + " :" in str(audit_rows[0].get("data", "")),
                "Expected literal registered-slice type witness is missing")
        receipt["literal_type_axioms"] = parse_axiom_messages(audit_rows[1:], [signature_name])
        kernel_target("TypeAuditQx4d", env)
        named_stdout = command("named-axioms",
            [str(runtime["lean"]), "-j1", "-DElab.async=false", "-DwarningAsError=true",
             "--json", "NamedAxiomsQx4d.lean"], stage, env,
            timeout=EXPECTED["compile_timeout_seconds"], lean_json=True)
        receipt["axioms"] = parse_axiom_messages(lean_messages(named_stdout), all_names)
        require(receipt["passed_kernel_modules"] == EXPECTED["kernel_modules"],
                "An independent target-module kernel gate is missing")
        for name in EXPECTED["kernel_modules"]:
            require("stage/" + name + ".olean" in receipt["objects"], "Missing fresh target object")
        passed = True
    except BaseException as error:
        receipt["errors"].append({"type": type(error).__name__, "message": str(error)})
        traceback.print_exc()
    finally:
        try:
            after = snapshot("after")
            receipt["bindings_after"] = after
            require(baseline is not None and after == baseline, "Input/runtime/package identity changed")
            receipt["staged_sources_after"] = source_snapshot(stage)
            require(receipt["staged_sources_after"] == staged_sources, "Staged source identity changed")
            if canonical_sources is not None:
                current = {}
                for library in ("OMAStatements", "OMAReductions"):
                    for path in sorted((formal / library).rglob("*.lean")):
                        current[str(path.relative_to(formal))] = identity(path.read_bytes())
                receipt["canonical_sources_after"] = current
                require(current == canonical_sources, "Genuine staged canonical sources changed")
        except BaseException as error:
            receipt["errors"].append({"type": type(error).__name__, "message": str(error),
                                      "phase": "final identity checks"})
            traceback.print_exc()
        try:
            current = native_files()
            for name, path in object_paths.items():
                require(name in current and identity(path.read_bytes()) == receipt["objects"][name],
                        "A previously recorded native object changed or disappeared")
            receipt["all_native_objects_after"] = {
                name: identity(path.read_bytes()) for name, path in current.items()
            }
            if passed:
                require(set(current) == set(object_paths), "Unexpected native object after final gate")
            if current:
                archive_path = results / "native-objects.tar.gz"
                with tarfile.open(archive_path, "w:gz") as archive:
                    for name, path in current.items():
                        archive.add(path, arcname=name, recursive=False)
                receipt["native_archive"] = {
                    "path": archive_path.name, "members": len(current),
                    **identity(archive_path.read_bytes()),
                    "includes_partial_failure_outputs": not passed,
                }
        except BaseException as error:
            receipt["errors"].append({"type": type(error).__name__, "message": str(error),
                                      "phase": "native object preservation"})
            traceback.print_exc()
        receipt["success"] = passed and not receipt["errors"]
        receipt["status"] = "passed" if receipt["success"] else "failed"
        receipt["finished_utc"] = utc()
        save()

    # Full, byte-bound final receipt and authentic audit streams remain in the job
    # log on failure as well as success; missing audits are explicitly distinguished.
    receipt_raw = receipt_path.read_bytes()
    logs = {
        "TYPE_AUDIT": results / "compile-TypeAuditQx4d.stdout",
        "NAMED_AXIOMS": results / "named-axioms.stdout",
    }
    bindings = {"receipt": identity(receipt_raw),
                "streams": {key: identity(path.read_bytes()) if path.is_file() else None
                            for key, path in logs.items()}}
    print("QX4D_DONOR_TEXT_BINDINGS " + json.dumps(bindings, sort_keys=True), flush=True)
    print("QX4D_DONOR_RECEIPT_JSON_BEGIN", flush=True)
    sys.stdout.buffer.write(receipt_raw)
    sys.stdout.buffer.flush()
    print("QX4D_DONOR_RECEIPT_JSON_END", flush=True)
    for name, path in logs.items():
        if path.is_file():
            raw = path.read_bytes()
            print("QX4D_DONOR_" + name + "_BEGIN", flush=True)
            sys.stdout.buffer.write(raw)
            if raw and not raw.endswith(b"\n"):
                sys.stdout.buffer.write(b"\n")
            sys.stdout.buffer.flush()
            print("QX4D_DONOR_" + name + "_END", flush=True)
        else:
            print("QX4D_DONOR_" + name + "_MISSING", flush=True)
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
