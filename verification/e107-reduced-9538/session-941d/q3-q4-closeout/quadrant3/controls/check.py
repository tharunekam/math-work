"""Compile an exact E107 quadrant graph from source in one fresh native root.

SOURCE_CLEAN performs no subgroup stock checks and consumes no peer object cache.
It proves only the named quadrant after strict compilation, independent candidate
kernel replay, literal-type examples, and source-positioned recursive axiom reports.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

SESSION = "sess-20261214-0558-5a57"
SOURCE_COMMIT = "b698deaa4f2165a7b72285a482a0dd4889e46253"
UPSTREAM_COMMIT = "c73ac2880df97f53198524ada47b44565d33a98e"
STRICT = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
          "-DwarningAsError=true", "-DautoImplicit=false",
          "-DrelaxedAutoImplicit=false", "--json"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BOUNDARY = ["FormalConjectures.ErdosProblems.\u00ab107\u00bb",
            "Mathlib.Logic.Relation", "Mathlib.Tactic"]
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
RUNTIME = {
    "repository": "google-deepmind/formal-conjectures",
    "commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "lean_release": "4.33.1",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_archive_sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
    "compiler_sha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker_sha256": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
    "lake_sha256": "60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3",
    "lake_manifest_sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
}
EXECUTION = {"base_build_timeout_seconds": 1200, "native_timeout_seconds": 1800,
             "outer_kill_grace_seconds": 30, "driver_budget_seconds": 18000,
             "strict_compiler_flags": STRICT, "source_cap_bytes": 524288}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def fingerprint(path):
    need(path.is_file() and not path.is_symlink(), "Missing or symlinked file: " + str(path))
    n = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
            g.update(chunk)
    return {"bytes": n, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def relative(value):
    p = Path(value)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in value, "Unsafe relative path")
    return p


def module_path(name):
    need(MODULE.fullmatch(name) or name in BOUNDARY, "Unapproved module identity: " + name)
    return Path(name.replace("\u00ab", "").replace("\u00bb", "").replace(".", "/"))


def imports_of(path):
    return re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", path.read_text())


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def family(primary):
    need(primary.is_file(), "Missing primary native object: " + str(primary))
    with primary.open("rb") as f:
        need(f.read(5) == b"olean", "Invalid native object header")
    return {p.name: fingerprint(p) for p in sorted(primary.parent.glob(primary.stem + ".olean*"))}


def search_roots(build, formal, sdk, search, packages):
    raw = [build] + [(formal / x).resolve() for x in search.split(os.pathsep) if x] + [sdk / "lib/lean"]
    allowed = {formal / ".lake/build/lib/lean", sdk / "lib/lean"}
    allowed.update(formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean" for p in packages)
    need(all(p in allowed for p in raw[1:]), "Unexpected runtime search root")
    return raw, list(dict.fromkeys(raw))


def reject_candidate_fallback(candidates, roots):
    for name in candidates:
        rel = module_path(name).with_suffix(".olean")
        need(not any((root / rel).exists() for root in roots[1:]),
             "Candidate object fallback exists outside fresh output root")


def validate_graph(rows, quadrant):
    need(quadrant in (3, 4), "Wrong owned quadrant")
    need(len(rows) == {3: 27, 4: 20}[quadrant], "Wrong complete source inventory")
    names = [r["module"] for r in rows]
    need(len(set(names)) == len(names) and all(MODULE.fullmatch(n) for n in names),
         "Duplicate or unsafe candidate module")
    seen, runtime_used = set(), set()
    for row in rows:
        need(row["repository"] in {"tharunekam/math-work", "lefttosolve2/open-math-agents"},
             "Unexpected source repository")
        need(0 < row["bytes"] <= 524288, "Source exceeds original per-file cap")
        need(len(row["imports"]) == len(set(row["imports"])), "Duplicate direct import")
        for dep in row["imports"]:
            need(dep in seen or dep in BOUNDARY, "Missing, forward, cyclic or foreign import: " + dep)
            if dep in BOUNDARY:
                runtime_used.add(dep)
        seen.add(row["module"])
    need(runtime_used == set(BOUNDARY), "Runtime boundary inventory differs")
    need(names[-2:] == [f"E107Quadrant{quadrant}Close5a57", f"E107Quadrant{quadrant}Audit5a57"],
         "Wrong final assembly/audit order")
    need(rows[-1]["imports"] == [names[-2]], "Audit does not import only the new assembly")


def audit_source(path, audit):
    examples = [{"type": " ".join(t.split()), "term": term}
                for t, term in re.findall(
                    r"(?ms)^example\s*:\s*(.*?)\s*:=\s*([A-Za-z_][A-Za-z0-9_.]*)\s*$",
                    path.read_text())]
    expected = [{"type": " ".join(r["type"].split()), "term": r["term"]} for r in audit["examples"]]
    need(examples == expected, "Literal type examples differ from exact public contract")
    lines = path.read_text().splitlines()
    positions = [(i, t.removeprefix("#print axioms ")) for i, t in enumerate(lines, 1)
                 if t.startswith("#print axioms ")]
    need([n for _, n in positions] == audit["axiom_names"], "Wrong ordered source axiom directives")
    need(not any(t.startswith("#check") for t in lines), "This audit has no #check directives")
    return positions


def parse_diagnostics(stdout, stderr, source, audit=None):
    need(stderr.read_bytes() == b"", "Strict compiler emitted stderr")
    messages = [json.loads(s) for s in stdout.read_text().splitlines() if s.strip()]
    need(all(m.get("severity") == "information" for m in messages), "Compiler warning/error diagnostic")
    if audit is None:
        need(not any("depends on axioms:" in str(m.get("data", "")) for m in messages),
             "Unexpected axiom report outside the fixed audit")
        return messages, []
    positions = audit_source(source, audit)
    need(len(messages) == len(positions), "Wrong exact number of audit messages")
    reports = []
    for message, (line, name) in zip(messages, positions, strict=True):
        need(Path(message.get("fileName", "")).name == source.name
             and message.get("pos", {}).get("line") == line
             and message.get("pos", {}).get("column") == 0 and not message.get("caption"),
             "Axiom message is not at its fixed source position")
        found = re.fullmatch(
            r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            str(message.get("data", "")).strip())
        need(found is not None and found[1] == name, "Wrong named recursive axiom report")
        used = [x.strip() for x in (found[2] or "").split(",") if x.strip()]
        need(set(used) <= ALLOWED, "Unapproved recursive axiom: " + name)
        reports.append({"name": name, "axioms": used, "message": message})
    return messages, reports


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    for name in ("source", "upstream", "formal", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    request = json.loads(args.request.read_bytes())
    source, upstream, formal, output = [getattr(args, n).resolve() for n in
                                         ("source", "upstream", "formal", "output")]
    output.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    receipt = {
        "schema": "e107-source-clean-quadrant-receipt-v1", "session": SESSION,
        "mode": "SOURCE_CLEAN", "complete": False, "failure": None, "quadrant_proved": False,
        "official_stock_accepted": False, "peer_artifact_reused": False,
        "root_problem_proved": False, "publication_performed": False,
        "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "native": {}, "commands": [],
    }

    def checkpoint():
        save(output / "receipt.json", receipt)

    def command(label, argv, cwd, env, seconds):
        need(time.monotonic() - started + seconds + 60 <= 18000, "Driver budget exhausted")
        directory = output / "raw"
        directory.mkdir(exist_ok=True)
        paths = {k: directory / (label + "." + k) for k in ("stdout", "stderr", "resources")}
        executed = ["/usr/bin/time", "-v", "-o", str(paths["resources"]),
                    "timeout", "--kill-after=30s", str(seconds) + "s", *argv]
        record = {"label": label, "argv": argv, "executed_argv": executed, "cwd": str(cwd),
                  "utc": datetime.now(timezone.utc).isoformat(), "timeout_seconds": seconds,
                  "kill_grace_seconds": 30, "completed": False,
                  **{k: p.relative_to(output).as_posix() for k, p in paths.items()}}
        receipt["commands"].append(record)
        checkpoint()
        begin = time.monotonic()
        with paths["stdout"].open("wb") as out, paths["stderr"].open("wb") as err:
            result = subprocess.run(executed, cwd=cwd, env=env, stdout=out, stderr=err)
        record.update(completed=True, exit_code=result.returncode,
                      seconds=round(time.monotonic() - begin, 3),
                      **{k + "_sha256": fingerprint(p)["sha256"] for k, p in paths.items()})
        save(directory / (label + ".json"), record)
        checkpoint()
        print(label, result.returncode, record["seconds"], flush=True)
        need(result.returncode == 0, "Command failed: " + label)
        return paths["stdout"], paths["stderr"], record

    checkpoint()
    try:
        need(request["schema"] == "e107-source-clean-quadrant-v1" and request["enabled"] is True,
             "Source-clean request is not enabled after independent review")
        need(request["mode"] == "SOURCE_CLEAN" and request["session"] == SESSION,
             "Wrong owned mode/session")
        need(request["source_commit"] == SOURCE_COMMIT and request["upstream_commit"] == UPSTREAM_COMMIT
             and request["runtime"] == RUNTIME and request["execution"] == EXECUTION, "Changed fixed policy")
        quadrant, rows = request["quadrant"], request["modules"]
        validate_graph(rows, quadrant)
        audit = request["audit"]
        need(audit["module"] == rows[-1]["module"] and len(audit["examples"]) == {3: 5, 4: 4}[quadrant]
             and len(audit["axiom_names"]) == len(audit["examples"]), "Wrong public audit inventory")
        need(audit["axiom_names"][-1] == request["theorem"]
             == f"E107Quadrant{quadrant}_5a57.closed", "Wrong final theorem")
        need(audit["examples"][-1] == {"term": request["theorem"], "type": request["target"]},
             "Final literal theorem contract differs")
        driver = Path(git(args.request.parent.resolve(), "rev-parse", "--show-toplevel")).resolve()
        head = git(driver, "rev-parse", "HEAD")
        need(head == os.environ.get("GITHUB_SHA"), "Driver checkout is not the actual run commit")
        receipt.update(quadrant=quadrant, theorem=request["theorem"], target=request["target"],
                       execution=request["execution"], driver_commit=head, source_commit=SOURCE_COMMIT,
                       upstream_commit=UPSTREAM_COMMIT, modules=rows, audit_contract=audit)
        for path in (Path(__file__).resolve(), args.request.resolve(),
                     driver / relative(request["workflow_path"])):
            rel = path.relative_to(driver).as_posix()
            need(subprocess.check_output(["git", "-C", str(driver), "show", "HEAD:" + rel]) == path.read_bytes(),
                 "Uncommitted executing control: " + rel)
            destination = output / "provenance" / rel
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
        receipt["control_pins"] = {p.relative_to(driver).as_posix(): fingerprint(p) for p in
                                  (Path(__file__).resolve(), args.request.resolve(),
                                   driver / request["workflow_path"])}
        for repo, expected in ((source, SOURCE_COMMIT), (upstream, UPSTREAM_COMMIT),
                               (formal, RUNTIME["commit"])):
            need(git(repo, "rev-parse", "HEAD") == expected, "Wrong immutable source checkout")
            need(not git(repo, "diff", "--name-only", "HEAD", "--"), "Tracked source modified before check")
        need(json.loads((upstream / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
             == RUNTIME["commit"], "Current canonical catalog selects a different runtime")
        for key in ("LEAN_PATH", "LEAN_SYSROOT", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES"):
            need(not os.environ.get(key), "Unexpected inherited compiler setting: " + key)
        lean, lake = shutil.which("lean"), shutil.which("lake")
        need(lean and lake, "Pinned runtime not installed")
        sdk = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip()).resolve()
        checker = sdk / "bin/leanchecker"
        version = subprocess.check_output([lean, "--version"], text=True).strip()
        need("version 4.33.1," in version and RUNTIME["lean_commit"] in version, "Wrong Lean runtime")
        lock = formal / "lake-manifest.json"
        need((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
             "Wrong toolchain selector")
        need(fingerprint(lock)["sha256"] == RUNTIME["lake_manifest_sha256"], "Wrong package lock")
        packages = json.loads(lock.read_bytes())["packages"]
        need(next(p["rev"] for p in packages if p["name"] == "mathlib") == RUNTIME["mathlib_commit"],
             "Wrong Mathlib revision")
        for package in packages:
            need(git(formal / ".lake/packages" / package["name"], "rev-parse", "HEAD") == package["rev"],
                 "Wrong package revision")
        executables = {"compiler_sha256": Path(lean), "lake_sha256": Path(lake),
                       "leanchecker_sha256": checker}
        for key, path in executables.items():
            need(fingerprint(path)["sha256"] == RUNTIME[key], "Runtime executable differs: " + key)
        receipt["runtime"] = {"pins": RUNTIME, "version": version, "packages": packages}
        before = {}
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            before[name] = fingerprint(formal / name)
            dest = output / "runtime" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(formal / name, dest)
        env = {k: v for k, v in os.environ.items() if k not in
               {"GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN"}}
        env.update(LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
        command("pinned-formal-base", [lake, "build", "FormalConjectures.ErdosProblems.«107»"],
                formal, env, 1200)
        build = output / "native/build"
        need(not build.exists(), "Candidate output root is not fresh")
        build.mkdir(parents=True)
        search = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
        raw_roots, roots = search_roots(build, formal, sdk, search, packages)
        candidates = {row["module"] for row in rows}
        reject_candidate_fallback(candidates, roots)
        env["LEAN_PATH"] = os.pathsep.join(map(str, roots))
        receipt["native_search_roots_reported"] = list(map(str, raw_roots))
        receipt["native_search_roots"] = list(map(str, roots))
        sources, completed = {}, {}

        def resolve(name):
            if name in candidates:
                need(name in completed, "Unbuilt candidate import: " + name)
                primary = build / module_path(name).with_suffix(".olean")
                need(family(primary) == completed[name], "Earlier candidate family changed")
            else:
                need(name in BOUNDARY, "Foreign runtime boundary")
                expected = (formal / ".lake/build/lib/lean" if name.startswith("FormalConjectures.")
                            else formal / ".lake/packages/mathlib/.lake/build/lib/lean")
                primary = expected / module_path(name).with_suffix(".olean")
                matches = [p / module_path(name).with_suffix(".olean") for p in roots
                           if (p / module_path(name).with_suffix(".olean")).is_file()]
                need(matches == [primary], "Ambiguous or incorrect runtime object origin")
            return {"path": str(primary), "objects": family(primary)}

        receipt["external_imports_before"] = {name: resolve(name) for name in BOUNDARY}
        for row in rows:
            module = row["module"]
            origin = (upstream if row["repository"] == "lefttosolve2/open-math-agents" else source)
            original = origin / relative(row["source_path"])
            need(fingerprint(original) == pin(row), "Exact source bytes differ: " + module)
            need(git(origin, "rev-parse", "HEAD:" + row["source_path"]) == row["git_blob"],
                 "Source is not in the pinned repository tree")
            need(imports_of(original) == row["imports"], "Source import graph differs")
            path = build / module_path(module).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, path)
            need(fingerprint(path) == pin(row), "Staged source differs")
            sources[module] = (original, path, pin(row))
            direct = {name: resolve(name) for name in row["imports"]}
            record = {"source": pin(row), "imports": direct, "complete": False}
            receipt["native"][module] = record
            primary = path.with_suffix(".olean")
            need(not list(primary.parent.glob(primary.stem + ".olean*")), "Preexisting candidate object")
            argv = [lean, *STRICT, "-o", str(primary.relative_to(build)), str(path.relative_to(build))]
            out, err, cmd = command("native-" + module + "-compiler", argv, build, env, 1800)
            record["compiler"] = cmd
            messages, reports = parse_diagnostics(out, err, path, audit if module == audit["module"] else None)
            record.update(diagnostics=messages, axiom_reports=reports, objects=family(primary))
            checkpoint()
            out, err, cmd = command("native-" + module + "-kernel", [str(checker), "-v", module],
                                    build, env, 1800)
            record["kernel"] = cmd
            need(err.read_bytes() == b"" and out.read_text().strip() == "replaying " + module,
                 "Unexpected independent candidate kernel output")
            need(record["objects"] == family(primary), "Object family changed during kernel replay")
            need(direct == {name: resolve(name) for name in row["imports"]},
                 "Direct import family changed during compilation or kernel replay")
            record["complete"] = True
            completed[module] = record["objects"]
            checkpoint()
        need(len(completed) == len(rows) and len(receipt["commands"]) == 1 + 2 * len(rows),
             "Incomplete compiler/kernel command inventory")
        for module, (original, staged, expected) in sources.items():
            need(fingerprint(original) == fingerprint(staged) == expected, "Final source invariant failed")
            need(family(staged.with_suffix(".olean")) == completed[module], "Final object invariant failed")
        need(receipt["external_imports_before"] == {name: resolve(name) for name in BOUNDARY},
             "Runtime boundary family changed")
        for name, identity in before.items():
            need(fingerprint(formal / name) == identity, "Runtime configuration changed")
        for key, path in executables.items():
            need(fingerprint(path)["sha256"] == RUNTIME[key], "Runtime executable changed")
        for package in packages:
            repo = formal / ".lake/packages" / package["name"]
            need(git(repo, "rev-parse", "HEAD") == package["rev"]
                 and not git(repo, "diff", "--name-only", "HEAD", "--"), "Runtime package changed")
        for repo in (source, upstream, formal):
            need(not git(repo, "diff", "--name-only", "HEAD", "--"), "Tracked source tree changed")
        reports = receipt["native"][audit["module"]]["axiom_reports"]
        need([r["name"] for r in reports] == audit["axiom_names"], "Final audit incomplete")
        receipt.update(complete=True, quadrant_proved=True, native_module_count=len(rows),
                       literal_type_examples=len(audit["examples"]), recursive_axiom_reports=reports,
                       result="Exact owned unconditional quadrant checked from source; upstream stock acceptance remains separate.")
    except Exception as error:
        receipt["failure"] = str(error)
        print("SOURCE_CLEAN failed: " + str(error), flush=True)
    finally:
        checkpoint()
        files = sorted(p for p in output.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        (output / "SHA256SUMS").write_text("".join(
            fingerprint(p)["sha256"] + "  " + p.relative_to(output).as_posix() + "\n" for p in files))
    return 0 if receipt["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
