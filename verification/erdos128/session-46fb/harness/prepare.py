#!/usr/bin/env python3
"""Prepare exactly Lean 4.33.1 and its pinned Mathlib closure on a hosted runner.

Without --bootstrap, both directories must already exist. Bootstrap is deliberately
restricted to GitHub Actions; invoking this script locally cannot start a large install.
"""
import argparse
import json
import os
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, clean_environment, sha256_file, utc, write_json

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--toolchain-dir", required=True)
    parser.add_argument("--formal-dir", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--bootstrap", action="store_true")
    args = parser.parse_args()
    pins = json.loads((HERE / "pins.json").read_bytes())
    out = Path(args.output).resolve()
    rec = Recorder(out)
    result = {"scope": "Pinned environment only", "status": "running", "started_at_utc": utc(),
              "pins": binding(HERE / "pins.json")}
    toolchain = Path(args.toolchain_dir).resolve()
    formal = Path(args.formal_dir).resolve()
    try:
        if args.bootstrap:
            if os.environ.get("GITHUB_ACTIONS") != "true":
                raise ValueError("--bootstrap is only allowed on a GitHub Actions runner")
            archive = toolchain.parent / "e12846fb-lean-4.33.1-linux.tar.zst"
            toolchain.parent.mkdir(parents=True, exist_ok=True)
            if not archive.exists():
                rec.run("download-lean", ["curl", "--fail", "--location", "--retry", "3",
                        "--output", archive, pins["lean_release_url"]],
                        cwd=toolchain.parent, timeout=1200)
            if sha256_file(archive) != pins["lean_release_sha256"]:
                raise ValueError("Lean release archive digest mismatch")
            result["lean_release_archive"] = {"sha256": sha256_file(archive),
                                              "bytes": archive.stat().st_size}
            if toolchain.exists() and any(toolchain.iterdir()):
                raise ValueError("Bootstrap requires an empty new toolchain directory")
            toolchain.mkdir(exist_ok=True)
            rec.run("extract-lean", ["tar", "--zstd", "-xf", archive,
                    "--strip-components=1", "-C", toolchain],
                    cwd=toolchain.parent, timeout=1200)
            archive.unlink()
            if not formal.exists():
                formal.mkdir(parents=True)
                rec.run("formal-init", ["git", "init"], cwd=formal)
                rec.run("formal-remote", ["git", "remote", "add", "origin",
                        pins["formal_repository"]], cwd=formal)
                rec.run("formal-fetch", ["git", "fetch", "--depth=1", "--no-tags",
                        "origin", pins["formal_commit"]], cwd=formal, timeout=600)
                rec.run("formal-checkout", ["git", "checkout", "--detach",
                        pins["formal_commit"]], cwd=formal)
        compiler, checker, lake = [toolchain / "bin" / n for n in ("lean", "leanchecker", "lake")]
        for binary in (compiler, checker, lake):
            if not binary.is_file():
                raise ValueError(f"Required binary is absent: {binary}")
        env = clean_environment(toolchain)
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=formal, env=env)
        if pins["compiler_commit"] not in version.decode() or "4.33.1" not in version.decode():
            raise ValueError("Wrong compiler version")
        _, head, _ = rec.run("formal-commit", ["git", "rev-parse", "HEAD"], cwd=formal, env=env)
        if head.decode().strip() != pins["formal_commit"]:
            raise ValueError("Wrong Formal Conjectures commit")
        if (formal / "lean-toolchain").read_bytes().decode().strip() != pins["toolchain"]:
            raise ValueError("Wrong lean-toolchain")
        _, changed, _ = rec.run("formal-clean", ["git", "status", "--porcelain", "--untracked-files=no"],
                                cwd=formal, env=env)
        if changed.strip():
            raise ValueError("Formal Conjectures has modified tracked sources")
        manifest_path = formal / "lake-manifest.json"
        manifest = json.loads(manifest_path.read_bytes())
        packages = {x["name"]: x["rev"] for x in manifest["packages"]}
        if packages != pins["packages"]:
            raise ValueError("Package manifest differs from all nine pinned dependencies")
        (out / "lake-manifest.json").write_bytes(manifest_path.read_bytes())
        manifest_binding = binding(manifest_path)
        if args.bootstrap:
            first, _, _ = rec.run("mathlib-cache", [lake, "exe", "cache", "get"],
                                  cwd=formal, env=env, timeout=1800, required=False)
            if first["exit_code"] != 0 or first.get("timed_out"):
                rec.run("mathlib-cache-retry", [lake, "exe", "cache", "get"],
                        cwd=formal, env=env, timeout=1800)
        if binding(manifest_path) != manifest_binding:
            raise ValueError("Cache preparation changed the dependency lock")
        actual = {}
        for name, expected in packages.items():
            _, raw, _ = rec.run("package-" + name, ["git", "rev-parse", "HEAD"],
                               cwd=formal / ".lake/packages" / name, env=env)
            actual[name] = raw.decode().strip()
            if actual[name] != expected:
                raise ValueError("Wrong package checkout: " + name)
            _, changed, _ = rec.run("package-clean-" + name,
                ["git", "status", "--porcelain", "--untracked-files=no"],
                cwd=formal / ".lake/packages" / name, env=env)
            if changed.strip():
                raise ValueError("Modified tracked package sources: " + name)
        _, raw_path, _ = rec.run("lake-path", [lake, "env", "printenv", "LEAN_PATH"],
                                cwd=formal, env=env)
        path_value = raw_path.decode().strip()
        if not path_value:
            raise ValueError("Empty Lean import path")
        lean_paths = [str(formal)] + [
            str((formal / x).resolve()) for x in path_value.split(os.pathsep) if x
        ]
        # Lake lists every package's build directory, including optional libraries
        # (such as Cli) that the Mathlib cache need not build. Preserve that genuine
        # search path exactly; source compilation checks every actual import.
        missing_optional_paths = [p for p in lean_paths if not Path(p).is_dir()]
        mathlib_object = formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        if not mathlib_object.is_file():
            raise ValueError("The required genuine Mathlib.olean is missing")
        runtime = {
            "schema_version": 1, "status": "prepared", "pins": binding(HERE / "pins.json"),
            "compiler": str(compiler), "checker": str(checker), "lake": str(lake),
            "formal_directory": str(formal), "compiler_version": version.decode().strip(),
            "formal_manifest": manifest_binding,
            "authenticated_release": {
                "verified_by_bootstrap": args.bootstrap,
                "archive_sha256": pins["lean_release_sha256"] if args.bootstrap else None,
            },
            "package_revisions": actual,
            "unbuilt_optional_search_paths": missing_optional_paths,
            "mathlib_root_object": binding(mathlib_object),
            "vars": {"PATH": env["PATH"], "LEAN_PATH": os.pathsep.join(lean_paths)},
            "binaries": {x.name: binding(x) for x in (compiler, checker, lake)},
        }
        write_json(out / "runtime.json", runtime)
        result.update(status="prepared", runtime="runtime.json",
                      formal_manifest=binding(manifest_path))
    except Exception as exc:
        result.update(status="environment_fault", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(out / "result.json", result)
        rec.index()
    if result["status"] != "prepared":
        print(result["error"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
