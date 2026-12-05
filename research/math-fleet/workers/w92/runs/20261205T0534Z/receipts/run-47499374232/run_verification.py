#!/usr/bin/env python3
"""Compile research helpers or check an exact proof with the pinned official checker.

An exploration result is never an official proof verdict. Official mode retains
the original checker verdict, target guard, lint result, and axiom audit.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
TARGET = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")
MODULE = re.compile(r"[A-Za-z0-9_.«»]+\Z")


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def inside(root, relative):
    path = Path(relative)
    require(relative and not path.is_absolute() and ".." not in path.parts, "unsafe path")
    result = root / path
    require(result.resolve().is_relative_to(root.resolve()), "path escapes packet")
    require(not result.is_symlink(), "symlink input is not permitted")
    return result


def invoke(command, cwd, results, label, env, timeout):
    started = time.monotonic()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
        timed_out = False
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            code = 124
    write_json(results / (label + ".invocation.json"), {
        "argv": command, "cwd": str(cwd), "exit_code": code,
        "timed_out": timed_out, "elapsed_seconds": round(time.monotonic() - started, 3),
    })
    print(label + ": exit " + str(code), flush=True)
    if label.startswith("explore") or code:
        for suffix in (".stdout.log", ".stderr.log"):
            content = (results / (label + suffix)).read_text(errors="replace")
            if content:
                print(content[-24000:], flush=True)
    return code


def snapshot_runtime(formal):
    manifest_bytes = (formal / "lake-manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    packages = {}
    for package in manifest["packages"]:
        name, revision = package["name"], package["rev"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), "unsafe package name")
        directory = formal / ".lake/packages" / name
        require(git(directory, "rev-parse", "HEAD") == revision, "package pin differs: " + name)
        require(not git(directory, "diff", "--name-only", "HEAD", "--"), "modified dependency: " + name)
        packages[name] = revision
    return {
        "formal_commit": git(formal, "rev-parse", "HEAD"),
        "lean_toolchain": (formal / "lean-toolchain").read_text().strip(),
        "manifest_sha256": digest(manifest_bytes),
        "packages": packages,
    }


def lint_identity(value, expected):
    require(value.get("ok") is True and value.get("errors") == [], "official lint rejected")
    for key in ("file", "type", "problem", "theorem", "target", "imports", "prerequisite"):
        require(key in expected, "expected_lint is missing " + key)
        require(value.get(key) == expected[key], "lint identity differs: " + key)
    for key in ("skipAxiomsOf", "placeholders", "hypotheses"):
        require(value.get(key) == expected.get(key), "lint obligations differ: " + key)


def read_axioms(verdict, expected):
    require(verdict.get("verdict") == "accepted", "official checker did not accept")
    require(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
            "unexpected official acceptance reason")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", verdict.get("log", "")))
    require(markers, "missing official nonce-bound axiom report")
    audit = verdict["log"][markers[-1].end():].strip()
    name = re.escape("'" + expected["theorem"] + "'")
    reports = re.findall(name + r" (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", audit)
    require(len(reports) == 1, "ambiguous axiom report")
    if "does not depend on any axioms" in reports[0]:
        return []
    match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", reports[0], re.S)
    require(match is not None, "invalid axiom report")
    axioms = {item.strip() for item in match.group(1).split(",") if item.strip()}
    require(axioms <= ALLOWED_AXIOMS, "forbidden axioms")
    return sorted(axioms)


def stage_exploration_imports(checker, formal, imports, results, env):
    require(isinstance(imports, list), "imports must be a list")
    lakefile = formal / "lakefile.toml"
    text = lakefile.read_text()
    for library in ("OMAReductions", "OMAStatements"):
        require('name = "' + library + '"' not in text, "unexpected preexisting merged library")
        text += '\n[[lean_lib]]\nname = "' + library + '"\nglobs = ["' + library + '.+"]\n'
        text += 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
        (formal / library).mkdir(exist_ok=True)
    lakefile.write_text(text)
    for index, module in enumerate(imports):
        require(isinstance(module, str) and MODULE.fullmatch(module), "invalid import module")
        if module.startswith(("OMAReductions.", "OMAStatements.")):
            require(invoke(["lean", "--run", str(checker / "tools/oma_stage.lean"),
                            str(checker), module, "--git"],
                           formal, results, "stage-" + str(index), env, 120) == 0,
                    "canonical import staging failed")
        if module != "Mathlib":
            require(invoke(["lake", "build", module], formal, results, "build-" + str(index), env, 1200) == 0,
                    "could not build canonical import")


def inspect_exploration_axioms(log, filename, audits):
    messages = []
    for line in log.splitlines():
        try:
            value = json.loads(line)
        except ValueError:
            continue
        if isinstance(value, dict):
            messages.append(value)
    records = []
    for audit in audits:
        def at(line):
            return [m for m in messages if m.get("fileName") == filename
                    and m.get("severity") == "information" and not m.get("caption")
                    and m.get("pos", {}).get("line") == line
                    and m.get("pos", {}).get("column") == 0]
        marks = at(audit["marker_line"])
        require(len(marks) == 1 and marks[0].get("data") == audit["nonce"],
                "missing research axiom marker for " + audit["declaration"])
        reports = at(audit["report_line"])
        require(len(reports) == 1, "ambiguous research axiom report")
        report = reports[0].get("data", "").rstrip()
        name = re.escape("'" + audit["declaration"] + "'")
        if re.fullmatch(name + r" does not depend on any axioms", report):
            axioms = set()
        else:
            match = re.fullmatch(name + r" depends on axioms: \[([^\]]*)\]", report, re.S)
            require(match is not None, "invalid research axiom report")
            axioms = {item.strip() for item in match.group(1).split(",") if item.strip()}
        require(axioms <= ALLOWED_AXIOMS, "forbidden research axioms: " + ", ".join(sorted(axioms)))
        records.append({"declaration": audit["declaration"], "axioms": sorted(axioms),
                        "report": report, "file": filename})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {
        "schema_version": 1, "official_checked": False, "upstream_merged": False,
        "status": "infrastructure_fault", "github_sha": os.environ.get("GITHUB_SHA"),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"), "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    }
    try:
        packet = inside(evidence, args.packet)
        request = json.loads((packet / "request.json").read_text())
        require(request.get("schema_version") == 1, "unsupported request")
        mode = request["mode"]
        require(mode in {"explore", "official"}, "invalid verification mode")
        outcome["mode"] = mode
        require(COMMIT.fullmatch(request["checker_commit"]), "checker pin is not immutable")
        require(COMMIT.fullmatch(request["formal_commit"]), "formal pin is not immutable")
        require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong checker commit")
        require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong Formal Conjectures commit")
        require(git(evidence, "rev-parse", "HEAD") == os.environ.get("GITHUB_SHA", git(evidence, "rev-parse", "HEAD")),
                "evidence commit differs from workflow head")
        outcome.update(evidence_commit=git(evidence, "rev-parse", "HEAD"),
                       checker_commit=request["checker_commit"], formal_commit=request["formal_commit"])
        require(not git(checker, "diff", "--name-only", "HEAD", "--"), "checker starts modified")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "runtime starts modified")
        catalog = json.loads((checker / "data/catalog.json").read_text())
        require(catalog["meta"]["upstreamCommit"] == request["formal_commit"], "catalog runtime differs")
        require((formal / "lean-toolchain").read_text().strip() == request["lean_toolchain"], "toolchain differs")
        manifest = (formal / "lake-manifest.json").read_bytes()
        require(digest(manifest) == request["lake_manifest_sha256"], "manifest differs")
        require(digest((packet / "inputs/runtime/elan-init.sh").read_bytes()) == request["elan_installer_sha256"],
                "installer differs")
        shutil.copyfile(packet / "request.json", results / "request.json")
        shutil.copyfile(packet / "run_verification.py", results / "run_verification.py")
        sources = request["sources"]
        require(isinstance(sources, list) and sources, "no source files")
        require(len({row["path"] for row in sources}) == len(sources), "duplicate source path")
        for row in sources:
            require(SHA256.fullmatch(row["sha256"]), "invalid source digest")
            source = inside(packet, row["path"])
            require(source.suffix == ".lean", "source is not a Lean file")
            require(source.is_file() and digest(source.read_bytes()) == row["sha256"], "source digest differs")
            archived = results / row["path"]
            archived.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, archived)
        (results / "checker-policy-tree.txt").write_text(
            git(checker, "ls-tree", "-r", "HEAD", "--", "tools", "data") + "\n")
        env = {key: value for key, value in os.environ.items()
               if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["OMA_FC"] = str(formal)
        require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1800) == 0,
                "cache setup failed")
        before = snapshot_runtime(formal)
        require(before["formal_commit"] == request["formal_commit"], "Formal Conjectures pin changed during setup")
        require(before["manifest_sha256"] == request["lake_manifest_sha256"], "manifest changed during setup")
        require(before["packages"].get("mathlib") == request["mathlib_commit"], "Mathlib pin differs")
        write_json(results / "runtime-before.json", before)
        require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0,
                "Lean version failed")
        version = (results / "lean-version.stdout.log").read_text()
        require("version " + request["lean_toolchain"].rsplit(":v", 1)[-1] in version, "compiler version differs")
        require(request["lean_compiler_commit"][:8] in version, "compiler commit differs")
        outcome["lean_version"] = version.strip()
        if mode == "explore":
            stage_exploration_imports(checker, formal, request.get("imports", []), results, env)
            codes = []
            audited = []
            for index, row in enumerate(sources):
                filename = "FleetExplore_" + str(index) + ".lean"
                destination = formal / filename
                content = inside(packet, row["path"]).read_text().rstrip() + "\n"
                declarations = row.get("axiom_targets", [])
                require(len(set(declarations)) == len(declarations), "duplicate research audit declaration")
                if request.get("require_axiom_audit"):
                    require(declarations, "research source has no requested axiom audit")
                audits = []
                for declaration in declarations:
                    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", declaration), "invalid declaration name")
                    nonce = "FLEET_AUDIT_" + os.urandom(16).hex()
                    marker_line = content.count("\n") + 1
                    content += '#print "' + nonce + '"\n#print axioms _root_.' + declaration + "\n"
                    audits.append({"declaration": declaration, "nonce": nonce,
                                   "marker_line": marker_line, "report_line": marker_line + 1})
                destination.write_text(content)
                shutil.copyfile(destination, results / ("audited-" + filename))
                code = invoke(["lake", "env", "lean", "--json", filename], formal, results,
                              "explore-" + str(index), env, 1800)
                codes.append(code)
                if code == 0:
                    audited.extend(inspect_exploration_axioms(
                        (results / ("explore-" + str(index) + ".stdout.log")).read_text(), filename, audits))
                destination.unlink()
            outcome["compile_exit_codes"] = codes
            outcome["axiom_audits"] = audited
            write_json(results / "research-axiom-audits.json", audited)
            outcome["status"] = "exploratory_compile_passed" if all(code == 0 for code in codes) else "exploratory_compile_failed"
        else:
            require(len(sources) == 1, "official request needs exactly one candidate")
            target = request["target_id"]
            require(TARGET.fullmatch(target), "invalid exact target")
            proof_path = "proofs/" + target + ".lean"
            expected = request["expected_lint"]
            require(expected["file"] == proof_path and expected["problem"] == target and expected["type"] == "proof",
                    "official request is not the exact proof target")
            require(expected["theorem"] in {"OMA.solution", "OMA.disproof"}, "unexpected proof theorem")
            require(not git(checker, "ls-tree", "HEAD", "--", proof_path), "target already has a canonical proof")
            proof = checker / proof_path
            proof.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(inside(packet, sources[0]["path"]), proof)
            outcome.update(target_id=target, proof_sha256=sources[0]["sha256"])
            require(invoke(["python3", "-I", "tools/lint.py", proof_path, "data/catalog.json"],
                           checker, results, "lint", env, 120) == 0, "official lint failed")
            lint_identity(json.loads((results / "lint.stdout.log").read_text()), expected)
            code = invoke(["bash", "tools/check.sh", proof_path, str(results / "verdict.json")],
                          checker, results, "official-check", env, 3150)
            outcome["official_checker_exit_code"] = code
            verdict = json.loads((results / "verdict.json").read_text())
            print(json.dumps(verdict, ensure_ascii=False), flush=True)
            outcome["official_verdict"] = verdict.get("verdict")
            outcome["status"] = "checker_" + str(verdict.get("verdict"))
            require(code == 0, "official checker failed")
            lint_identity(verdict, expected)
            outcome["axioms"] = read_axioms(verdict, expected)
            require(digest(proof.read_bytes()) == sources[0]["sha256"], "checked proof bytes changed")
            outcome["verdict_sha256"] = digest((results / "verdict.json").read_bytes())
        require(not git(checker, "diff", "--name-only", "HEAD", "--"), "trusted checker source changed")
        after = snapshot_runtime(formal)
        require(before == after, "runtime identities changed")
        require(set(git(formal, "diff", "--name-only", "HEAD", "--").splitlines()) <= {"lakefile.toml"},
                "unexpected runtime source mutation")
        write_json(results / "runtime-after.json", after)
        for row in sources:
            require(digest(inside(packet, row["path"]).read_bytes()) == row["sha256"], "archived source changed")
        (results / "official-lakefile.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
        if mode == "official":
            outcome["status"] = "official_checked"
            outcome["official_checked"] = True
    except Exception as error:
        if outcome["status"] not in {"checker_rejected", "checker_fault", "exploratory_compile_failed"}:
            outcome["status"] = "infrastructure_fault"
        outcome["error"] = str(error)
    finally:
        write_json(results / "result.json", outcome)
        rows = [digest(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(outcome, sort_keys=True), flush=True)
    return 0 if outcome["official_checked"] or outcome["status"] == "exploratory_compile_passed" else 1


if __name__ == "__main__":
    sys.exit(main())

