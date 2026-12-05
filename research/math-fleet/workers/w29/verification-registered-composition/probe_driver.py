#!/usr/bin/env python3
"""Research-only Lean execution; never an official target acceptance receipt."""
import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile


# This file and the common driver come from the same immutable evidence checkout.
COMMON = runpy.run_path(str(Path(__file__).resolve().with_name("driver.py")))
require = COMMON["require"]
sha256 = COMMON["sha256"]
identity = COMMON["identity"]
relative = COMMON["relative"]
write_json = COMMON["write_json"]
git = COMMON["git"]
tree_entry = COMMON["tree_entry"]
invoke = COMMON["invoke"]
utc = COMMON["utc"]


MODULES = ('OMAReductions/R_mo_361229_R1', 'OMAReductions/R_mo_361229_R1_H2_R1', 'OMAReductions/R_mo_361229_R1_H3_R1', 'OMAReductions/R_mo_361229_R1_H3_R1_H1_R1', 'OMAReductions/R_mo_361229_R1_H3_R1_H1_R1_H1_R1', 'W29LeafReduced', 'W29LeafPositiveBertini', 'W29LeafPositiveCount', 'W29LeafPositiveTransfer', 'W29LeafArithmeticBertini', 'W29LeafArithmeticCount', 'W29LeafArithmeticSpecialization', 'W29LeafArithmeticTransport', 'W29LeafArithmeticTransfer')


def research_modules(request, packet):
    manifest = json.loads((packet / "composition-manifest.json").read_bytes())
    require(manifest["modules_in_build_order"] == list(MODULES), "invalid registration order")
    require(manifest["file_count"] == 14 and manifest["leaves"] == 9 and manifest["reductions"] == 5,
            "invalid registration graph")
    actual = {row["output_path"]: row["output_sha256"] for row in manifest["files"].values()}
    require(request["research_modules"] == actual, "not the frozen registration sources")
    require(sha256((packet / "composition-manifest.json").read_bytes()) == request["manifest_sha256"],
            "registration manifest changed")
    names = [module + ".lean" for module in MODULES]
    require(set(names) == set(actual), "registration graph has missing sources")
    for name in names:
        require(identity(relative(packet, name))["sha256"] == actual[name], "source identity differs: " + name)
    return names


def request_at(packet):
    request = json.loads((packet / "probe_request.json").read_text())
    require(request.get("schema_version") == 1 and request.get("mode") == "research_only", "wrong research request mode")
    require(COMMON["SHA1"].fullmatch(request["checker_commit"]) is not None, "canonical pin must be an immutable commit")
    require(request["formal_commit"] == COMMON["FORMAL_COMMIT"], "runtime change requires review")
    require(COMMON["TARGET"].fullmatch(request["target_id"]) is not None, "invalid exact target ID")
    require(request["source_input"] == "probe.lean", "research source must be probe.lean")
    require(COMMON["SHA256"].fullmatch(request["source_sha256"]) is not None, "missing actual research source digest")
    source = relative(packet, request["source_input"])
    require(identity(source)["sha256"] == request["source_sha256"], "research source digest differs")
    require(source.stat().st_size <= 524288, "research source exceeds 512 KiB")
    module = request["import_module"]
    require(re.fullmatch(r"(?:Mathlib(?:\.[A-Za-z0-9_]+)*|OMAReductions\.[A-Za-z0-9_]+|OMAStatements\.[A-Za-z0-9_]+|FormalConjectures\.[A-Za-z0-9_.]+)", module), "invalid import module")
    require(source.read_text(encoding="utf-8").lstrip().startswith("import " + module + "\n"), "first source line must import the requested module")
    require(isinstance(request["timeout_seconds"], int) and 1 <= request["timeout_seconds"] <= 5400, "invalid research timeout")
    require(isinstance(request.get("inspect_target_inventory", True), bool), "invalid inventory selection")
    prerequisite = request["expected_prerequisite"]
    require(COMMON["SOURCE_PATH"].fullmatch(prerequisite["path"]) is not None and prerequisite["path"].startswith(("reductions/", "statements/")), "invalid canonical prerequisite")
    require(COMMON["SHA1"].fullmatch(prerequisite["git_blob"]) is not None, "invalid canonical prerequisite identity")
    require(sha256((packet / "elan-init.sh").read_bytes()) == COMMON["INSTALLER_SHA256"], "installer hash mismatch")
    research_modules(request, packet)
    return request


def canonical_inventory(checker, request, results):
    proof = "proofs/" + request["target_id"] + ".lean"
    names = subprocess.check_output([sys.executable, "-I", "tools/proof_checkout.py", "--prerequisites", proof], cwd=checker, text=True).splitlines()
    rows, absent = [], []
    for path in names:
        require(COMMON["SOURCE_PATH"].fullmatch(path) is not None, "unsafe canonical prerequisite path")
        blob = tree_entry(checker, path)
        if blob is None:
            absent.append(path)
            continue
        data = subprocess.check_output(["git", "-C", str(checker), "show", "HEAD:" + path])
        destination = checker / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        row = identity(destination, path)
        require(row["git_blob"] == blob, "canonical prerequisite bytes changed")
        rows.append(row)
    expected = request["expected_prerequisite"]
    require(any(row["path"] == expected["path"] and row["git_blob"] == expected["git_blob"] for row in rows), "immediate target prerequisite mismatch")
    record = {"checker_commit": request["checker_commit"], "target_id": request["target_id"],
              "complete_for_official_lint_helper": True, "present": rows, "absent": absent,
              "canonical_proof_blob": tree_entry(checker, proof), "official_checked": False}
    write_json(results / "canonical-lint-inventory.json", record)
    return record


def configure_canonical_libraries(formal):
    path = formal / "lakefile.toml"
    text = path.read_text()
    for library in ("OMAReductions", "OMAStatements"):
        require('name = "' + library + '"' not in text, "unexpected preexisting canonical library")
        # The options and module mapping are those used by canonical check.sh.
        text += '\n[[lean_lib]]\nname = "' + library + '"\nglobs = ["' + library + '.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
        (formal / library).mkdir(exist_ok=True)
    path.write_text(text)


def sandbox_root(path):
    path.mkdir(parents=True, exist_ok=True)
    for name in ("usr", "etc", "tmp", "out", "probe"):
        (path / name).mkdir(exist_ok=True)
    for name in ("bin", "sbin", "lib", "lib64"):
        (path / name).symlink_to("usr/" + name)
    archive = path.parent / "rootfs.tar"
    with tarfile.open(archive, "w") as output:
        output.add(path, arcname=".")
    return archive


def run(args):
    packet, checker, formal, results = [p.resolve() for p in (args.packet, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=True)
    outcome = {"schema_version": 1, "mode": "research_only", "status": "infrastructure_fault",
               "official_checked": False, "exact_target_acceptance": False, "parent_problem_solved": False,
               "sorry_or_custom_commands_may_be_present": True, "upstream_merged": False,
               "started_at": utc(), "github_sha": os.environ.get("GITHUB_SHA"),
               "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    try:
        request = request_at(packet)
        outcome.update(target_id=request["target_id"], source_sha256=request["source_sha256"],
                       checker_commit=request["checker_commit"], formal_commit=COMMON["FORMAL_COMMIT"],
                       import_module=request["import_module"])
        require(git(packet, "rev-parse", "HEAD") == os.environ.get("GITHUB_SHA"), "wrong immutable evidence checkout")
        require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong canonical source checkout")
        require(git(formal, "rev-parse", "HEAD") == COMMON["FORMAL_COMMIT"], "wrong Formal Conjectures checkout")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "runtime starts modified")
        require(json.loads((checker / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == COMMON["FORMAL_COMMIT"], "canonical runtime pin changed")
        dependencies = research_modules(request, packet)
        for name in ["probe_request.json", "probe_driver.py", "driver.py", "probe.lean", "assemble.py", "composition-manifest.json", *dependencies]:
            (results / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / name, results / name)
        before = [COMMON["canonical_identity"](checker, p) for p in COMMON["TRUSTED_PATHS"]]
        write_json(results / "checker-before.json", before)
        if request.get("inspect_target_inventory", True):
            canonical_inventory(checker, request, results)
        else:
            expected = request["expected_prerequisite"]
            require(tree_entry(checker, expected["path"]) == expected["git_blob"], "immediate target source pin differs")
            write_json(results / "canonical-lint-inventory.json", {
                "checker_commit": request["checker_commit"], "target_id": request["target_id"],
                "complete_for_official_lint_helper": False, "inventory_deferred": True,
                "reason": "Independent Mathlib research probe; ancestor sources are not staged or built.",
                "expected_prerequisite": expected, "official_checked": False})
        env = {k: v for k, v in os.environ.items() if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_")) and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        require(sha256((formal / "lake-manifest.json").read_bytes()) == COMMON["MANIFEST_SHA256"], "manifest differs before acquisition")
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0, "cache acquisition failed")
        runtime_before = COMMON["runtime_snapshot"](formal)
        write_json(results / "runtime-before.json", runtime_before)
        require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text()
        require("version 4.33.1" in version and COMMON["LEAN_COMMIT"][:8] in version, "compiler identity differs")
        outcome["lean_version"] = version.strip()
        module = request["import_module"]
        if module.startswith(("OMAReductions.", "OMAStatements.")):
            configure_canonical_libraries(formal)
            require(invoke(["lean", "--run", str(checker / "tools/oma_stage.lean"), str(checker), module, "--git"], formal, results, "canonical-staging", env, 120) == 0, "canonical staging failed")
        if module != "Mathlib":
            require(invoke(["lake", "build", module], formal, results, "canonical-import-build", env, 1200) == 0, "canonical import build failed")
        write_json(results / "canonical-staged-modules.json", COMMON["staged_modules"](checker, formal, results))
        compiler = Path(subprocess.check_output(["elan", "which", "lean"], cwd=formal, env=env, text=True).strip())
        toolchain = compiler.parent.parent
        write_json(results / "compiler.json", {"path": str(compiler), "sha256": sha256(compiler.read_bytes()), "version": version.strip()})
        temp = Path(os.environ["RUNNER_TEMP"]) / "w29-lean-probe"
        temp.mkdir(exist_ok=True)
        rootfs = sandbox_root(temp / "rootfs")
        sandbox_out = temp / "out"
        sandbox_out.mkdir(exist_ok=True)
        image = "w29-lean-probe-rootfs:local"
        require(invoke(["docker", "import", str(rootfs), image], checker, results, "sandbox-image", env, 60) == 0, "could not create isolated runner")
        argv = ["docker", "run", "--rm", "--network", "none", "--read-only", "--cap-drop", "ALL",
                "--security-opt", "no-new-privileges", "--pids-limit", "512", "--memory", "6g",
                "--user", str(os.getuid()) + ":" + str(os.getgid()),
                "--tmpfs", "/tmp:rw,nosuid,nodev,size=1g,mode=1777",
                "-v", "/usr:/usr:ro", "-v", "/etc/ld.so.cache:/etc/ld.so.cache:ro",
                "-v", str(toolchain) + ":" + str(toolchain) + ":ro",
                "-v", str(formal) + ":" + str(formal) + ":ro",
                "-v", str(packet) + ":/probe:ro", "-v", str(sandbox_out) + ":/out:rw",
                "-e", "LANG=C.UTF-8", "-e", "HOME=/tmp", "-e", "PATH=" + str(toolchain / "bin") + ":/usr/bin:/bin",
                "-w", str(formal), image, "lake", "env", "stdbuf", "-oL", "-eL",
                "lean", "-j1", "--json", "/probe/probe.lean"]
        if dependencies:
            # Each source compiles in the same network-free, read-only runtime.
            # Only freshly compiled .olean files from this invocation are on /out.
            compile_modules = """
set -eu
export LEAN_PATH="/out:${LEAN_PATH:-}"
mkdir -p /out/OMAReductions
result=0
for name in "$@"; do
    echo "W29_MODULE_BEGIN $name" >&2
    if lean -DautoImplicit=false -DrelaxedAutoImplicit=false -j1 --json --root=/probe -o "/out/$name.olean" "/probe/$name.lean"; then
        echo "W29_MODULE_OK $name" >&2
    else
        echo "W29_MODULE_FAILED $name" >&2
        result=1
    fi
done
if [ "$result" -ne 0 ]; then exit 1; fi
exec lean -DautoImplicit=false -DrelaxedAutoImplicit=false -j1 --json --root=/probe -o /out/probe.olean /probe/probe.lean
"""
            argv = argv[:-4] + ["sh", "-c", compile_modules, "w29-modules", *MODULES]
        rc = invoke(argv, formal, results, "research-lean", env, request["timeout_seconds"])
        if dependencies:
            research_modules(request, packet)
            write_json(results / "research-module-identities.json", {
                name: {"source": identity(packet / (name + ".lean")),
                       "compiled": identity(sandbox_out / (name + ".olean"))
                           if (sandbox_out / (name + ".olean")).exists() else None}
                for name in MODULES})

        if rc == 0:
            diagnostics = [json.loads(line) for line in (results / "research-lean.stdout.log").read_text().splitlines() if line.strip()]
            require(not any(d.get("severity") == "error" for d in diagnostics), "Lean reported an error")
            reports = [d["data"] for d in diagnostics if d.get("severity") == "information" and "'W29Registered.profinite_completion_domain_transfer' depends on axioms:" in d.get("data", "")]
            require(len(reports) == 1, "missing distinct final theorem axiom report")
            names = re.search(r"depends on axioms:\s*\[([^\]]*)\]", reports[0], re.S)
            require(names is not None and {x.strip() for x in names[1].split(",")} == {"propext", "Classical.choice", "Quot.sound"}, "unexpected final axioms: " + repr(reports))
            final = identity(sandbox_out / "probe.olean")
            require(all((sandbox_out / (module + ".olean")).is_file() for module in MODULES), "missing generated module")
            outcome.update(registered_family_composed=True, final_declaration="W29Registered.profinite_completion_domain_transfer", final_axioms=reports, final_olean=final)
        outcome.update(compiler_exit_code=rc, compiler_success=rc == 0, status="research_compile_success" if rc == 0 else "research_compile_failure")
        require(before == [COMMON["canonical_identity"](checker, p) for p in COMMON["TRUSTED_PATHS"]], "canonical checker inputs changed")
        require(identity(packet / "probe.lean")["sha256"] == request["source_sha256"], "research source changed")
        runtime_after = COMMON["runtime_snapshot"](formal)
        require(runtime_before == runtime_after, "runtime source identities changed")
        write_json(results / "runtime-after.json", runtime_after)
        (results / "canonical-library-config.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
    except Exception as error:
        outcome.update(status="infrastructure_fault", error=str(error))
    finally:
        outcome["finished_at"] = utc()
        write_json(results / "probe-result.json", outcome)
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["status"] == "research_compile_success" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="op", required=True)
    prepare = commands.add_parser("prepare")
    prepare.add_argument("--packet", type=Path, required=True)
    check = commands.add_parser("run")
    for name in ("packet", "checker", "formal", "results"):
        check.add_argument("--" + name, type=Path, required=True)
    receipt = commands.add_parser("archive")
    receipt.add_argument("--results", type=Path, required=True)
    receipt.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.op == "prepare":
        request = request_at(args.packet.resolve())
        values = {"checker_commit": request["checker_commit"], "formal_commit": request["formal_commit"]}
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
                for key, value in values.items():
                    stream.write(key + "=" + value + "\n")
        print(json.dumps(values))
        return 0
    if args.op == "archive":
        # A distinct prefix prevents research receipts being mistaken for final ones.
        framed = io.StringIO()
        with contextlib.redirect_stdout(framed):
            COMMON["archive"](args.results.resolve(), args.output.resolve())
        for line in framed.getvalue().splitlines():
            print(line.replace("W29_RECEIPT_", "W29_PROBE_RECEIPT_", 1))
        return 0
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
