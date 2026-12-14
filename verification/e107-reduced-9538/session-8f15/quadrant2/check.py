"""Integrate exact Root.H2 from four independently accepted current artifacts.

Disabled or unbound requests cannot invoke Lean or open artifacts. All four
current full stock/native reports are required, including a new Group366 gate
against the repaired Root and current official checker. Shared binary families
and every recorded direct import are checked before a coherent Group376 prefix
is retained. Only incompatible whole subgroups are rebuilt. The two new exact
assembly/audit modules always receive strict compilation and fresh kernel replay.
No historical old-Root Group366 objects satisfy the new current-run binding.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import time
import zipfile

SCHEMA = "e107-quadrant2-artifact-integration-v1"
SESSION = "sess-20261214-0409-8f15"
STRICT = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
          "-DwarningAsError=true", "-DautoImplicit=false",
          "-DrelaxedAutoImplicit=false", "--json"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUAD = ROOT + "_H2_R2"
THEOREM = "E107Quadrant2_8f15.closed"
FRESH = ["E107Quadrant2Assembly8f15", "E107Quadrant2Audit8f15"]
GROUPS = ("group256", "group366", "group376", "group434")
COMMON = "group376"
UNIQUE_COUNTS = {"group256": 6, "group366": 5, "group376": 5, "group434": 5}
INVENTORIES = {
    "group256": {"stock": 7, "native": 17, "types": 21, "axioms": 37, "messages": 74, "commands": 41},
    "group366": {"stock": 6, "native": 14, "types": 16, "axioms": 28, "messages": 56, "commands": 34},
    "group376": {"stock": 6, "native": 14, "types": 16, "axioms": 28, "messages": 56, "commands": 34},
    "group434": {"stock": 6, "native": 14, "types": 16, "axioms": 28, "messages": 56, "commands": 34},
}
AXIOM_NAMES = ["E107Group256_8738.closed", "E107Group366_82f0.closed",
               "E107Group376_8f15.closed", "E107Group434Df99.closed", QUAD + ".main", THEOREM]
EXECUTION = {"strict_compiler_flags": STRICT, "native_timeout_seconds": 1800,
             "outer_kill_grace_seconds": 30, "driver_budget_seconds": 18000,
             "proof_source_cap_bytes": 524288, "stock_commands": 0,
             "minimum_new_pairs": 2, "maximum_new_pairs": 18,
             "common_group": COMMON}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def strict_json(data):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fingerprint(path):
    need(path.is_file() and not path.is_symlink(), "Missing or symlinked file: " + str(path))
    size = path.stat().st_size
    sha, blob = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sha.update(chunk)
            blob.update(chunk)
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def safe(text):
    path = PurePosixPath(text)
    need(text and not path.is_absolute() and ".." not in path.parts
         and "\\" not in text and str(path) == text, "Unsafe relative path: " + text)
    return Path(text)


def module_path(module, suffix):
    need(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module),
         "Unsafe module: " + module)
    return Path(module.replace(".", "/") + suffix)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def revision(repo):
    return git(repo, "rev-parse", "HEAD").decode().strip()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def imports(data):
    # Includes FormalConjectures.ErdosProblems.«107», a quoted canonical import.
    return re.findall(r"^import\s+([^\s]+)\s*$", data.decode(), re.M)


def family(primary):
    need(primary.is_file(), "Missing object: " + str(primary))
    with primary.open("rb") as stream:
        need(stream.read(5) == b"olean", "Invalid object: " + str(primary))
    return {p.name: fingerprint(p) for p in sorted(primary.parent.glob(primary.stem + ".olean*"))}


class Archive:
    def __init__(self, group, path, binding, request, checkout):
        need(group in GROUPS, "Unexpected prerequisite group")
        inventory = INVENTORIES[group]
        self.group, self.path = group, path
        need(binding is not None, "Owner artifact authentication is not bound: " + group)
        self.initial = fingerprint(path)
        need(self.initial["sha256"] == binding["archive_sha256"]
             and self.initial["bytes"] == binding["archive_bytes"], "Wrong original archive: " + group)
        report_pin = binding["report"]
        need(re.fullmatch(r"[0-9a-f]{40}", report_pin["commit"]), "Acceptance report needs a full commit pin")
        raw = git(checkout, "show", report_pin["commit"] + ":" + str(safe(report_pin["path"])))
        need(identity(raw) == pin(report_pin), "Accepted report bytes differ: " + group)
        report = strict_json(raw)
        expected = {"schema": "e107-" + group + "-independent-artifact-audit-v1",
                    "complete": True, "failure": None, "external_artifact_authenticated": True,
                    "stock_sequence_accepted": True, "strict_native_sequence_accepted": True,
                    group + "_closed": True, "run_conclusion": "success", "job_conclusion": "success",
                    "run_id": request["run_id"], "job_id": request["job_id"], "attempt": 1,
                    "head_sha": request["activation"], "artifact_id": binding["artifact_id"],
                    "artifact_sha256": binding["archive_sha256"], "artifact_bytes": binding["archive_bytes"],
                    "summary_sha256": binding["summary_sha256"], "stock_stages": inventory["stock"],
                    "strict_compiler_passes": inventory["native"], "independent_kernel_passes": inventory["native"],
                    "exact_type_checks": inventory["types"], "source_positioned_audit_messages": inventory["messages"],
                    "trusted_files": 109, "root_problem_proved": False,
                    "all_990_canonical_leaves_proved": False, "publication_performed": False}
        need(all(report.get(k) == v for k, v in expected.items()), "Incomplete owner acceptance: " + group)
        need(len(report["public_axiom_reports"]) == inventory["axioms"], "Incomplete original axiom audit")
        self.report = report
        self.zip = zipfile.ZipFile(path)
        infos = self.zip.infolist()
        need(len({i.filename for i in infos}) == len(infos), "Duplicate ZIP member")
        for info in infos:
            safe(info.filename.rstrip("/"))
            need(not stat.S_ISLNK(info.external_attr >> 16), "Symlinked ZIP member")
        self.names = {i.filename for i in infos if not i.is_dir()}
        self.prefix = binding["result_prefix"]
        safe(self.prefix.rstrip("/"))
        need(self.prefix.endswith("/"), "Result prefix must end in slash")
        summary_bytes = self.read("summary.json")
        need(identity(summary_bytes)["sha256"] == binding["summary_sha256"], "Wrong accepted summary")
        self.summary = strict_json(summary_bytes)
        original = self.read("provenance/request.json")
        need(identity(original) == pin(request["request"]), "Wrong original gate request")
        self.request = strict_json(original)
        s = self.summary
        need(s["schema"] == "e107-" + group + "-stock-native-receipt-v1"
             and s["complete"] is True and s["failure"] is None
             and s["stock_sequence_accepted"] is True and s["strict_native_sequence_accepted"] is True
             and s[group + "_closed"] is True
             and str(s["github_run_id"]) == str(request["run_id"])
             and str(s["github_run_attempt"]) == "1"
             and s["github_sha"] == s["driver_checkout_commit"] == request["activation"]
             and s["request_sha256"] == request["request"]["sha256"], "Original summary identity differs")
        need(s["execution_policy"] == self.request["execution"]
             and s["execution_policy"]["strict_compiler_flags"] == STRICT
             and self.request["proof_source_cap_bytes"] == 524288, "Original execution policy differs")
        need(len(s["stock"]) == inventory["stock"] and all(r["accepted"] is True for r in s["stock"].values())
             and len(s["native"]) == inventory["native"] and all(r["complete"] is True for r in s["native"].values())
             and len(s["commands"]) == inventory["commands"]
             and all(r["completed"] is True and r["exit_code"] == 0 for r in s["commands"]),
             "Original accepted command inventory differs")
        need(s["inputs_before"] == s["inputs_after"] and len(s["inputs_before"]) == 109,
             "Original trusted inputs were not immutable")
        self.modules = {}

    def read(self, relative):
        safe(relative)
        name = self.prefix + relative
        need(name in self.names, "Missing authenticated archive member: " + name)
        return self.zip.read(name)

    def module(self, row, canonical):
        name = row["module"]
        rel = module_path(name, ".olean")
        summary = self.summary
        if canonical:
            record = summary["native_canonical_inputs"][name]
            seed = summary["stock"][self.request["native_seed_stock_stage"]]["modules"][name]
            need(record["source"] == seed["source"] == pin(row)
                 and record["objects"] == seed["objects"], "Canonical seed differs from genuine stock")
            source = self.read("inputs/upstream/" + row["source_path"])
        else:
            record = summary["native"][name]
            need(record["complete"] is True and record["source"] == pin(row), "Native source differs")
            for kind in ("compiler", "kernel"):
                cmd = record[kind]
                need(cmd["completed"] is True and cmd["exit_code"] == 0
                     and cmd["timeout_seconds"] == 1800 and cmd["kill_grace_seconds"] == 30,
                     "Native command was not strictly accepted")
            need(record["compiler"]["argv"][1:9] == STRICT, "Original strict flags differ")
            need(record["kernel"]["argv"][1:] == ["-v", name], "Original fresh kernel target differs")
            source = self.read("native/build/" + str(module_path(name, ".lean")))
            need(set(record["imports"]) == set(row["imports"]), "Original direct import inventory differs")
        need(identity(source) == pin(row) and imports(source) == row["imports"], "Source pin or imports differ")
        parent = self.prefix + "native/build/" + (rel.parent.as_posix() + "/" if str(rel.parent) != "." else "")
        actual_names = {x[len(parent):] for x in self.names if x.startswith(parent + rel.name)}
        need(actual_names == set(record["objects"]) and rel.name in actual_names,
             "Original object family is incomplete or has unrecorded sidecars")
        need(not any(parent + rel.stem + suffix in self.names for suffix in (".ir", ".private", ".server")),
             "Unrecorded native artifact requires a new complete-family review")
        for basename, expected in record["objects"].items():
            need(Path(basename).name == basename and basename.startswith(rel.name), "Unsafe object sidecar")
            data = self.zip.read(parent + basename)
            need(identity(data) == expected, "Original object bytes differ: " + name)
            if basename == rel.name:
                need(data[:5] == b"olean", "Original primary is not a Lean object")
        self.modules[name] = {"source": pin(row), "objects": record["objects"],
                              "imports": record.get("imports", {}), "archive_parent": parent}
        return source

    def check_bindings(self, rows):
        for row in rows:
            record = self.modules[row["module"]]
            if row["role"] == "canonical":
                continue  # Accepted stock ancestry is bound above; no invented native edge metadata.
            for name in row["imports"]:
                bound = record["imports"][name]
                need(name in self.modules and bound["objects"] == self.modules[name]["objects"],
                     "Original native direct import is not its authenticated dependency: " + name)
                need(bound["path"].endswith("/native/build/" + str(module_path(name, ".olean"))),
                     "Original native import resolved outside its authenticated prefix")

    def stage(self, module, build):
        record = self.modules[module]
        primary = build / module_path(module, ".olean")
        primary.parent.mkdir(parents=True, exist_ok=True)
        need(not list(primary.parent.glob(primary.stem + ".olean*")), "Seed destination is not fresh")
        for name, expected in record["objects"].items():
            dst = primary.parent / name
            dst.write_bytes(self.zip.read(record["archive_parent"] + name))
            need(fingerprint(dst) == expected, "Copied authenticated object differs")
        need(family(primary) == record["objects"], "Copied object family differs")


def parse_diagnostics(stdout, stderr, source, names):
    need(stderr.read_bytes() == b"", "Unexpected strict compiler stderr")
    messages = [strict_json(x) for x in stdout.read_text().splitlines() if x.strip()]
    expected = [(i, t.split(" ", 1)[0], t.split(" ", 1)[1])
                for i, t in enumerate(source.read_text().splitlines(), 1)
                if t.startswith("#check ") or t.startswith("#print axioms ")]
    need(len(messages) == len(expected), "Unexpected positioned diagnostic inventory")
    reports = []
    for item, (line, kind, name) in zip(messages, expected):
        need(item.get("severity") == "information"
             and item.get("pos") == {"line": line, "column": 0}
             and Path(item.get("fileName", "")).name == source.name,
             "Unexpected compiler diagnostic or source position")
        text = str(item.get("data", "")).strip()
        if kind == "#check":
            need(text.startswith(name + " ") and ":" in text, "Wrong named type report")
        else:
            name = name.removeprefix("axioms ")
            match = re.fullmatch(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
            need(match and match.group(1) == name, "Wrong named axiom report")
            axioms = [a.strip() for a in (match.group(2) or "").split(",") if a.strip()]
            need(set(axioms) <= ALLOWED and len(set(axioms)) == len(axioms), "Unapproved recursive axiom")
            reports.append({"name": name, "axioms": axioms, "message": item})
    need([r["name"] for r in reports] == names, "Incomplete ordered axiom audit")
    return messages, reports


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    for name in ("checkout", "upstream", "formal", "output", *(g + "-zip" for g in GROUPS)):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    request = strict_json(args.request.read_bytes())
    # Fail closed before opening artifacts, invoking Lean, or writing outputs.
    need(request["schema"] == SCHEMA and request["session"] == SESSION, "Wrong integration request")
    need(request["enabled"] is True, "Integration request is disabled pending prerequisite acceptance/review")
    need(set(request["prerequisites"]) == set(GROUPS), "Exact four prerequisite bindings are required")
    need(all(request["prerequisites"][g]["acceptance"] is not None for g in GROUPS),
         "All four current original artifacts must first be independently accepted and bound")
    need(all(type(request["prerequisites"][g]["run_id"]) is int
             and request["prerequisites"][g]["run_id"] > 0
             and type(request["prerequisites"][g]["job_id"]) is int
             and request["prerequisites"][g]["job_id"] > 0
             and re.fullmatch(r"[0-9a-f]{40}", request["prerequisites"][g]["activation"] or "")
             and request["prerequisites"][g]["request"] is not None for g in GROUPS),
         "Every actual current run, activation, job and executed request must be bound")
    need(request["execution"] == EXECUTION and request["target"] == ROOT + ".H2"
         and request["interval"] == [256, 512] and request["new_premises"] == 0, "Changed integration boundary")
    checkout, upstream, formal, output = (getattr(args, n).resolve() for n in ("checkout", "upstream", "formal", "output"))
    need(not output.exists(), "Integration output must be fresh")
    output.mkdir(parents=True)
    began = time.monotonic()
    result = {"schema": "e107-quadrant2-integration-receipt-v1", "session": SESSION,
              "complete": False, "failure": None, "quadrant2_closed": False,
              "root_problem_proved": False, "all_990_canonical_leaves_proved": False,
              "publication_performed": False, "commands": [], "native": {},
              "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
              "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "execution_policy": EXECUTION}
    archives = {}

    def save():
        write_json(output / "summary.json", result)

    def command(label, argv, cwd, env):
        need(time.monotonic() - began + 1860 <= 18000, "Command would exceed unchanged driver budget")
        raw = output / "raw"
        raw.mkdir(exist_ok=True)
        out, err, resources, receipt = [raw / (label + s) for s in (".stdout", ".stderr", ".resources", ".json")]
        executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", "1800s", *argv]
        record = {"label": label, "argv": argv, "executed_argv": executed, "cwd": str(cwd),
                  "utc": datetime.now(timezone.utc).isoformat(), "timeout_seconds": 1800,
                  "kill_grace_seconds": 30, "completed": False,
                  **{n: str(p.relative_to(output)) for n, p in (("stdout", out), ("stderr", err), ("resources", resources))}}
        result["commands"].append(record)
        write_json(receipt, record)
        save()
        start = time.monotonic()
        with out.open("wb") as stdout, err.open("wb") as stderr:
            proc = subprocess.run(executed, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
        record.update(completed=True, exit_code=proc.returncode, seconds=round(time.monotonic() - start, 3),
                      stdout_sha256=fingerprint(out)["sha256"], stderr_sha256=fingerprint(err)["sha256"],
                      resources_sha256=fingerprint(resources)["sha256"])
        write_json(receipt, record)
        save()
        need(proc.returncode == 0, "Strict command failed: " + label)
        return out, err, record

    try:
        head = revision(checkout)
        need(head == os.environ.get("GITHUB_SHA"), "Executing checkout is not the actual hosted commit")
        result["driver_checkout_commit"] = head
        for file in (Path(__file__).resolve(), args.request.resolve(), checkout / safe(request["workflow_path"])):
            rel = file.relative_to(checkout)
            need(git(checkout, "show", "HEAD:" + str(rel)) == file.read_bytes(), "Uncommitted executing control")
            dst = output / "provenance" / file.name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, dst)
            result[file.suffix.lstrip(".") + "_control"] = fingerprint(file)
        rows = request["dependencies"]
        new = request["new_sources"]
        need(len(rows) == len({r["module"] for r in rows}) == 29
             and [r["module"] for r in new] == FRESH, "Wrong existing or fresh module inventory")
        shared = [r for r in rows if r["groups"] == list(GROUPS)]
        unique = {g: [r for r in rows if r["groups"] == [g]] for g in GROUPS}
        need(len(shared) == 8 and [r["role"] for r in shared] == ["canonical"] * 6 + ["candidate"] * 2
             and all(len(unique[g]) == UNIQUE_COUNTS[g] for g in GROUPS), "Wrong common/subgroup partition")
        need(new[0]["imports"] == ["E107Group256CloseGroup8738", "E107Group366CloseGroup82f0",
                                       "E107Group376CloseGroup8f15", "E107Group434CloseDf99"]
             and new[1]["imports"] == [FRESH[0]], "Wrong assembly import boundary")
        sources = {}
        for row in rows + new:
            repo = upstream if row["role"] == "canonical" else checkout
            src = repo / safe(row["source_path"])
            need(fingerprint(src) == pin(row) and row["bytes"] <= 524288
                 and imports(src.read_bytes()) == row["imports"], "Source identity, cap, or imports differ")
            need(git(repo, "rev-parse", "HEAD:" + row["source_path"]).decode().strip() == row["git_blob"],
                 "Source is not in the executing immutable tree")
            sources[row["module"]] = src
        need(re.findall(r"^#print axioms (.+)$", sources[FRESH[1]].read_text(), re.M) == AXIOM_NAMES
             and len(re.findall(r"^example :", sources[FRESH[1]].read_text(), re.M)) == 6,
             "Changed exact-type or axiom source contract")
        runtime_pin = request["runtime"]
        need(revision(upstream) == request["upstream"]["commit"] and revision(formal) == runtime_pin["commit"],
             "Wrong pinned upstream or Formal Conjectures checkout")
        need(git(upstream, "rev-parse", "HEAD:tools").decode().strip() == request["upstream"]["tools_tree"],
             "Changed genuine checker tools tree")
        trusted = request["upstream"]["trusted_files"]

        def snapshot():
            records = {}
            for row in trusted:
                actual = fingerprint(upstream / safe(row["path"]))
                need(actual["bytes"] == row["bytes"] and actual["git_blob"] == row["git_blob"]
                     and ("sha256" not in row or actual["sha256"] == row["sha256"])
                     and git(upstream, "rev-parse", "HEAD:" + row["path"]).decode().strip() == row["git_blob"],
                     "Changed trusted canonical input")
                records[row["path"]] = actual
            return records

        need(len(trusted) == 103, "Wrong trusted source inventory")
        result["inputs_before"] = snapshot()
        need(strict_json((upstream / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == runtime_pin["commit"],
             "Catalog/runtime mismatch")
        for group in GROUPS:
            prerequisite = request["prerequisites"][group]
            archive = Archive(group, getattr(args, group + "_zip").resolve(), prerequisite["acceptance"], prerequisite, checkout)
            archives[group] = archive
            need(archive.request["runtime"] == runtime_pin, "Accepted original runtime pin differs")
            need({r["path"]: (r["git_blob"], r["bytes"]) for r in archive.request["upstream"]["trusted_files"]}
                 == {r["path"]: (r["git_blob"], r["bytes"]) for r in trusted}, "Accepted trust inventory differs")
            subset = shared + unique[group]
            for row in subset:
                data = archive.module(row, row["role"] == "canonical")
                need(data == sources[row["module"]].read_bytes(), "Archive/source-tree bytes differ")
            archive.check_bindings(subset)
            result.setdefault("prerequisites", {})[group] = {"request": prerequisite,
                "archive": archive.initial, "selected_modules": archive.modules,
                "owner_report": pin(prerequisite["acceptance"]["report"])}
            write_json(output / "provenance" / (group + "-acceptance.json"), archive.report)
        need(all(archives[g].summary["runtime"] == archives[COMMON].summary["runtime"] for g in GROUPS),
             "Original runtime binary/package identities differ")
        comparisons = {g: {r["module"]: archives[g].modules[r["module"]]["objects"]
                          == archives[COMMON].modules[r["module"]]["objects"] for r in shared}
                       for g in GROUPS if g != COMMON}
        result["shared_family_equal"] = comparisons
        need(len(comparisons) == 3 and all(len(rows) == 8 for rows in comparisons.values()),
             "Incomplete shared family comparison")
        rebuild_groups = [g for g in GROUPS if g != COMMON and not all(comparisons[g].values())]
        rebuild = [r for g in rebuild_groups for r in unique[g]]
        result["mode"] = "reuse-coherent-current-graphs" if not rebuild else "rebuild-incompatible-subgroups"
        result["common_group"] = COMMON
        result["rebuild_groups"] = rebuild_groups
        result["rebuild_modules"] = [r["module"] for r in rebuild]
        lock = formal / "lake-manifest.json"
        need((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
             and fingerprint(lock)["sha256"] == runtime_pin["lake_manifest_sha256"], "Wrong toolchain or manifest")
        packages = strict_json(lock.read_bytes())["packages"]
        lean, lake = shutil.which("lean"), shutil.which("lake")
        need(lean and lake, "Official runtime is unavailable")
        prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
        checker = prefix / "bin/leanchecker"
        version = subprocess.check_output([lean, "--version"], text=True).strip()
        runtime = {"version": version, "formal_commit": revision(formal),
                   "mathlib_commit": next(p["rev"] for p in packages if p["name"] == "mathlib"),
                   "compiler_sha256": fingerprint(Path(lean))["sha256"],
                   "lake_sha256": fingerprint(Path(lake))["sha256"],
                   "leanchecker_sha256": fingerprint(checker)["sha256"],
                   "lake_manifest_sha256": fingerprint(lock)["sha256"],
                   "packages": [{"name": p["name"], "rev": p["rev"]} for p in packages]}
        need(runtime == archives[COMMON].summary["runtime"], "Current runtime is not the accepted original runtime")
        for package in packages:
            need(revision(formal / ".lake/packages" / package["name"]) == package["rev"], "Changed pinned package")
        for repo in (upstream, formal):
            need(not git(repo, "diff", "--name-only", "HEAD", "--").strip(), "Modified runtime or trusted checkout")
        for key in ("LEAN_PATH", "LEAN_SYSROOT", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE"):
            need(not os.environ.get(key), "Unexpected inherited verification setting: " + key)
        result["runtime"] = runtime
        original_runtime_files = {n: fingerprint(formal / n) for n in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
        build = output / "native/build"
        build.mkdir(parents=True)
        selected = {}
        retained = [(COMMON, row) for row in shared] + [
            (g, row) for g in GROUPS if g not in rebuild_groups for row in unique[g]]
        for group, row in retained:
            archives[group].stage(row["module"], build)
            selected[row["module"]] = {"group": group, "objects": archives[group].modules[row["module"]]["objects"]}
        search = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
        paths = [build] + [(formal / p).resolve() for p in search.split(os.pathsep) if p] + [prefix / "lib/lean"]
        need(all(p.is_dir() for p in paths), "Missing genuine Lean search root")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
        result["native_search_roots"] = list(map(str, paths))
        result["reused_modules"] = selected

        def resolve(module):
            primary = build / module_path(module, ".olean")
            need(primary.is_file(), "Imported dependency is absent from coherent prefix: " + module)
            return primary

        # Bind every retained native edge to the object family actually selected.
        for module, record in selected.items():
            original = archives[record["group"]].modules[module]
            for dependency, binding in original["imports"].items():
                need(family(resolve(dependency)) == binding["objects"], "Reused module import binding changed")

        def native(row):
            module = row["module"]
            source = build / module_path(module, ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[module], source)
            need(fingerprint(source) == pin(row), "Fresh native source differs")
            direct = {n: {"path": str(resolve(n)), "objects": family(resolve(n))} for n in row["imports"]}
            record = {"source": pin(row), "imports": direct, "complete": False}
            result["native"][module] = record
            primary = source.with_suffix(".olean")
            need(not list(primary.parent.glob(primary.stem + ".olean*")), "New candidate object already exists")
            argv = [lean, *STRICT, "-o", str(primary.relative_to(build)), str(source.relative_to(build))]
            out, err, record["compiler"] = command("native-" + module + "-compiler", argv, build, env)
            names = AXIOM_NAMES if module == FRESH[1] else []
            diagnostics, reports = parse_diagnostics(out, err, source, names)
            record.update(diagnostics=diagnostics, axiom_reports=reports, objects=family(primary))
            out, err, record["kernel"] = command("native-" + module + "-kernel", [str(checker), "-v", module], build, env)
            need(err.read_bytes() == b"" and out.read_text().strip() == "replaying " + module, "Wrong fresh kernel output")
            need(record["objects"] == family(primary)
                 and direct == {n: {"path": str(resolve(n)), "objects": family(resolve(n))} for n in row["imports"]},
                 "Native object or direct import mutated during verification")
            record["complete"] = True
            save()

        for row in rebuild + new:
            native(row)
        need(len(result["native"]) == len(rebuild) + 2
             and len(result["commands"]) == 2 * (len(rebuild) + 2)
             and all(r["complete"] is True for r in result["native"].values()), "Incomplete fresh native sequence")
        need(len(result["native"][FRESH[1]]["axiom_reports"]) == 6
             and len(result["native"][FRESH[1]]["diagnostics"]) == 6, "Incomplete public type/axiom reports")
        for row in rows + new:
            need(fingerprint(sources[row["module"]]) == pin(row), "Source changed during integration")
        for module, record in selected.items():
            need(family(resolve(module)) == record["objects"], "Reused object changed during integration")
        for archive in archives.values():
            need(fingerprint(archive.path) == archive.initial, "Accepted archive changed during integration")
        result["inputs_after"] = snapshot()
        need(result["inputs_after"] == result["inputs_before"] and
             original_runtime_files == {n: fingerprint(formal / n) for n in original_runtime_files},
             "Canonical input or runtime source changed")
        for package in packages:
            need(revision(formal / ".lake/packages" / package["name"]) == package["rev"], "Package revision changed")
        for repo in (upstream, formal):
            need(not git(repo, "diff", "--name-only", "HEAD", "--").strip(), "Tracked trusted/runtime input changed")
        need(fingerprint(Path(lean))["sha256"] == runtime["compiler_sha256"]
             and fingerprint(Path(lake))["sha256"] == runtime["lake_sha256"]
             and fingerprint(checker)["sha256"] == runtime["leanchecker_sha256"], "Runtime binary changed")
        result.update(complete=True, quadrant2_closed=True, exact_type_examples=6, public_axiom_reports=6,
                      result="Exact unconditional Root.H2 for cases256 through511; no other quadrant/root claim.")
    except Exception as error:
        result["failure"] = str(error)
    finally:
        for archive in archives.values():
            archive.zip.close()
        save()
        files = sorted(p for p in output.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        (output / "SHA256SUMS").write_text("".join(fingerprint(p)["sha256"] + "  " + str(p.relative_to(output)) + "\n" for p in files))
    print(json.dumps({k: result[k] for k in ("complete", "failure", "quadrant2_closed", "root_problem_proved")}))
    return 0 if result["complete"] else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as error:
        print("Integration remains disabled or blocked: " + str(error))
        raise SystemExit(2)
