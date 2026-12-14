"""Authenticate the original Fin10 numerical sources/objects for a new final join.

The old event/run checks are kept against their actual historical values. This
separate reader imports only the disjoint 939 direct-root and 951 split-module
objects, after the eight exact common objects have already been installed.
It returns the original 247 deferred and 44 final assembly modules for fresh
compilation. It does not report Lean or independent-kernel acceptance.
"""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tarfile
import zipfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "harness"))
from reuse_common import download_artifact, file_sha, flat_tar_members, require, sha, write_json

OLD_RUN = "47988183201"
OLD_EVENT = "1fa9bc3cf8301c5f40433fea6adbbc3c6a24d5ff"
PLAN_SHA = "167c4c63b7debd6da3d5cd2f24447f8c1d5f4f0565310eeb73a2c3692b2f1bf3"
SOURCE_ARTIFACT_SHA = "4c17118bc8e22cb80ea27ea374b607a651411707e2fcbf36e4c988cc7378c6af"
HISTORIC_ARTIFACT_SHA = "66dcce134d086f2caef5b9d63237da9d9d4d7c0cebe0d687110e306a3ce83466"
SPLIT_SHA = "3802bb279777095a390cca67f059cb78cca2fda9c2b94ce27f858192913bf6de"
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")


def spec(row):
    return {"artifact_id": row["id"], "name": row["name"], "bytes": row["size"],
            "sha256": row["digest"].removeprefix("sha256:")}


def imports(data):
    return re.findall(r"^import\s+(\S+)", data.decode("utf-8"), flags=re.M)


def plan_partitions(plan):
    require(len(plan["shards"]) == 12, "Twelve original shards required")
    shared = list(plan["shared"])
    direct = [m for shard in plan["shards"] for m in shard]
    historic = [n.removesuffix(".olean") for n in plan["archived"] if n.endswith(".olean")]
    deferred, aggregate = list(plan["remaining"]), list(plan["aggregate"])
    parts = shared + direct + historic + deferred + aggregate
    require([len(x) for x in [shared, direct, historic, deferred, aggregate]] == [8, 939, 951, 247, 44],
            "Exact original source partition counts")
    require(len(parts) == len(set(parts)) == 2189 and set(parts) == set(plan["sources"]),
            "Disjoint complete source partition")
    require(all(NAME.fullmatch(m) for m in parts), "Invalid source module")
    require(all(re.fullmatch(r"Root[0-9]+", m) for m in direct), "Direct shard root names")
    require(aggregate[-1] == "OriginalTenClass", "Exact final assembly endpoint")
    for name in plan["archived"]:
        require(any(name == m + suffix for m in historic for suffix in SUFFIXES),
                "Unexpected historical object name")
    return shared, direct, historic, deferred, aggregate


def load_bound_plan(pin, source_zip, out):
    require(pin["schema"] == "e128_fin10_legacy_v1"
            and str(pin["old_run_id"]) == OLD_RUN and pin["old_event_commit"] == OLD_EVENT,
            "Immutable legacy request provenance")
    require(pin["source_plan_sha256"] == PLAN_SHA, "Immutable original plan identity")
    with zipfile.ZipFile(source_zip) as archive:
        require(archive.namelist() == ["ten-source.tar.gz"], "Exact source ZIP member")
        with archive.open("ten-source.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r:gz") as tar:
            members = flat_tar_members(tar)
            raw = tar.extractfile(members["plan.json"]).read()
            require(sha(raw) == PLAN_SHA, "Original source-plan bytes")
            plan = json.loads(raw)
            plan_partitions(plan)
            require(set(members) == {m + ".lean" for m in plan["sources"]} | {"plan.json"},
                    "Exact source tar member set")
    (out / "source-plan-original.json").write_bytes(raw)
    return plan


def stage_sources(source_zip, plan, build, out):
    """A sequential second pass avoids quadratic gzip seeks on 2,189 sources."""
    source_index, source_imports = {}, {}
    with zipfile.ZipFile(source_zip) as archive:
        with archive.open("ten-source.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            seen = set()
            for item in tar:
                name = item.name.removeprefix("./")
                if name in ("", ".") and item.isdir():
                    continue
                require(item.isfile() and name not in seen, "Unexpected or repeated source tar entry")
                seen.add(name)
                data = tar.extractfile(item).read()
                if name == "plan.json":
                    require(sha(data) == PLAN_SHA, "Repeated source plan binding")
                    continue
                module = name.removesuffix(".lean")
                require(name == module + ".lean" and module in plan["sources"], "Unexpected Lean source")
                require(sha(data) == plan["sources"][module], "Original Lean source SHA256")
                dest = build / name
                require(not dest.exists() or dest.read_bytes() == data, "Staged original source collision")
                if not dest.exists():
                    dest.write_bytes(data)
                source_index[module] = {"bytes": len(data), "sha256": sha(data)}
                source_imports[module] = imports(data)
            require(seen == {m + ".lean" for m in plan["sources"]} | {"plan.json"},
                    "Complete original source tar replay")
    write_json(out / "source-index.json", source_index)
    write_json(out / "source-imports.json", source_imports)
    return source_imports


def authenticate_shard(pin, plan, row, build, out, env):
    index = row["index"]
    expected_modules = plan["shards"][index]
    folder = out / ("shard-" + str(index))
    folder.mkdir(exist_ok=True)
    object_zip, transport = download_artifact(spec(row["objects"]), pin["repository"], out / "archives", env)
    logs_zip, log_transport = download_artifact(spec(row["logs"]), pin["repository"], out / "archives", env)
    with zipfile.ZipFile(logs_zip) as archive:
        require(len(archive.namelist()) == len(set(archive.namelist()))
                and set(archive.namelist()) == {m + ".log" for m in expected_modules} | {"checks.json"},
                "Exact shard raw-log member set")
        logs = {name: archive.read(name) for name in archive.namelist()}
    checks = json.loads(logs["checks.json"])
    require(checks["event"] == OLD_EVENT and str(checks["run"]) == OLD_RUN
            and checks["source_plan"] == PLAN_SHA and checks["compiler"] == pin["compiler"],
            "Actual historical shard event/run/compiler/plan")
    require(set(checks["checks"]) == set(expected_modules), "Exact shard compile coverage")
    for module, check in checks["checks"].items():
        require(check["exit"] == 0 and check["source_sha256"] == plan["sources"][module]
                and check["command"] == ["lean", "-j1", "-o", module + ".olean", module + ".lean"],
                "Historical shard command/source/exit")
        require(sha(logs[module + ".log"]) == check["stdout_sha256"],
                "Historical shard raw command output")
        require(not re.search(rb"sorryAx|declaration uses .sorry.|error:", logs[module + ".log"]),
                "Historical shard proof error")
    object_index = {}
    with zipfile.ZipFile(object_zip) as archive:
        require(archive.namelist() == ["compiled.tar.gz"], "Exact shard object ZIP member")
        with archive.open("compiled.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r:gz") as tar:
            members = flat_tar_members(tar)
            raw_manifest = tar.extractfile(members["manifest.json"]).read()
            manifest = json.loads(raw_manifest)
            require({k: v for k, v in manifest.items() if k != "objects"} == checks,
                    "Shard source/command/object manifests disagree")
            require(set(members) == set(manifest["objects"]) | {"manifest.json"},
                    "Exact shard object tar members")
            require({n.removesuffix(".olean") for n in manifest["objects"] if n.endswith(".olean")}
                    == set(expected_modules), "Exact shard root object coverage")
            for name in manifest["objects"]:
                require(any(name == m + suffix for m in expected_modules for suffix in SUFFIXES),
                        "Unexpected shard object name")
        # A physical-order second pass avoids repeated gzip decompression.
        with archive.open("compiled.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            seen = set()
            for item in tar:
                name = item.name.removeprefix("./")
                if name in ("", ".") and item.isdir():
                    continue
                require(item.isfile() and name in members and name not in seen,
                        "Shard streaming member set")
                seen.add(name)
                data = tar.extractfile(item).read()
                if name == "manifest.json":
                    require(data == raw_manifest, "Shard manifest streaming identity")
                    continue
                digest = manifest["objects"][name]
                require(sha(data) == digest, "Shard object hash")
                dest = build / name
                require(not dest.exists() or dest.read_bytes() == data, "Cross-source object collision")
                if not dest.exists():
                    dest.write_bytes(data)
                object_index[name] = {"bytes": len(data), "sha256": digest}
            require(seen == set(members), "Complete shard object replay")
    raw_dir = folder / "raw-logs"
    raw_dir.mkdir(exist_ok=True)
    for name, data in logs.items():
        (raw_dir / name).write_bytes(data)
    (folder / "manifest-original.json").write_bytes(raw_manifest)
    result = {"status": "historical_plain_compilation_source_objects_authenticated",
              "index": index, "modules": expected_modules, "old_run_id": OLD_RUN,
              "old_event_commit": OLD_EVENT, "objects": object_index,
              "warnings_retained": sum(b.count(b"warning:") for n, b in logs.items() if n.endswith(".log")),
              "transport": [transport, log_transport], "new_kernel_check": False}
    write_json(folder / "authentication.json", result)
    return result


def authenticate_historical(pin, plan, split_bytes, source_imports, build, out, env):
    require(sha(split_bytes) == SPLIT_SHA, "Pinned split provenance source")
    split = json.loads(gzip.decompress(split_bytes))
    require(len(split) == 19, "Nineteen original split roots")
    bound = {}
    for root, record in split.items():
        require(record["source_sha256"] == plan["sources"][root], "Original split root source")
        require(source_imports[root] == record["ordered_slices"], "Exact ordered split-root imports")
        require(set(record["module_sources"]) == set(record["archived_objects"])
                == set(record["ordered_slices"]) | {root}, "Split source/object closure")
        for module, digest in record["module_sources"].items():
            require(module not in bound and plan["sources"][module] == digest, "Split source identity")
            require(plan["archived"][module + ".olean"] == record["archived_objects"][module],
                    "Split object identity across old archives")
            if module != root:
                require(source_imports[module] == ["TenCover"], "Split leaf import policy")
            bound[module] = {"source_sha256": digest, "object_sha256": record["archived_objects"][module],
                             "original_run": record["run"], "original_artifact": record["artifact"],
                             "root": root}
    require(len(bound) == 951, "Exact historical module closure")
    row = pin["artifacts"]["historical"]
    require(row["id"] == 16219159583 and row["size"] == 216281697
            and row["digest"] == "sha256:" + HISTORIC_ARTIFACT_SHA, "Historical consolidated artifact pin")
    archive_path, transport = download_artifact(spec(row), pin["repository"], out / "archives", env)
    object_index = {}
    with zipfile.ZipFile(archive_path) as archive:
        require(archive.namelist() == ["ten-archived.tar.gz"], "Exact historical ZIP member")
        with archive.open("ten-archived.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            seen = set()
            for item in tar:
                name = item.name.removeprefix("./")
                if name in ("", ".") and item.isdir():
                    continue
                require(item.isfile() and name in plan["archived"] and name not in seen,
                        "Historical tar member set or duplicate")
                seen.add(name)
                data = tar.extractfile(item).read()
                require(sha(data) == plan["archived"][name], "Historical object SHA256")
                dest = build / name
                require(not dest.exists() or dest.read_bytes() == data, "Historical object collision")
                if not dest.exists():
                    dest.write_bytes(data)
                object_index[name] = {"bytes": len(data), "sha256": sha(data)}
            require(seen == set(plan["archived"]), "Complete historical object coverage")
    result = {"status": "historical_source_object_bytes_authenticated_pending_current_kernel",
              "modules": sorted(bound), "objects": object_index, "source_bindings": bound,
              "transport": transport, "original_19_root_audits": split,
              "older_951_raw_compile_logs_reauthenticated_here": False,
              "new_kernel_check": False}
    write_json(out / "historical-authentication.json", result)
    return result


def import_ordinary(request, repo, build, evidence, env):
    """Return the exact deferred/aggregate compile order; perform no Lean commands."""
    repo, build, evidence = Path(repo), Path(build), Path(evidence)
    pin = request["ordinary_reuse"]
    require(pin["repository"] == "tharunekam/math-work", "Unexpected numerical source repository")
    require(str(pin["old_run_id"]) == OLD_RUN and pin["old_event_commit"] == OLD_EVENT
            and pin["source_plan_sha256"] == PLAN_SHA, "Immutable original numerical provenance")
    common = pin["shared_compilation"]
    require(common["run"] == OLD_RUN and common["event"] == OLD_EVENT
            and common["source_plan"] == PLAN_SHA and common["compiler"] == pin["compiler"],
            "Common/numerical provenance identity")
    require(set(common["checks"]) == set(pin["shared_module_order"]) and len(common["checks"]) == 8,
            "Eight immutable common source modules")
    for module, check in common["checks"].items():
        require(file_sha(build / (module + ".lean")) == check["source_sha256"],
                "Common source basis changed before numerical import")
    for name, digest in common["objects"].items():
        require(file_sha(build / name) == digest, "Common object basis changed before numerical import")
    out = evidence / "legacy-numerical"
    out.mkdir(parents=True, exist_ok=True)
    row = pin["artifacts"]["sources"]
    require(row["id"] == 16220009344 and row["size"] == 11447079
            and row["digest"] == "sha256:" + SOURCE_ARTIFACT_SHA, "Immutable original source archive pin")
    archive, transport = download_artifact(spec(row), pin["repository"], out / "archives", env)
    plan = load_bound_plan(pin, archive, out)
    shared, direct, historic, deferred, aggregate = plan_partitions(plan)
    require(shared == pin["shared_module_order"], "Original shared module order")
    source_imports = stage_sources(archive, plan, build, out)
    for module in direct:
        require(source_imports[module] == ["TenCover"], "Direct numerical-root import policy")
    shards = pin["artifacts"]["shards"]
    require([r["index"] for r in shards] == list(range(12)), "Complete ordered shard metadata")
    shard_results = []
    for row in shards:
        shard_results.append(authenticate_shard(pin, plan, row, build, out, env))
    split_path = Path(__file__).with_name("split-19.json.gz")
    historical = authenticate_historical(pin, plan, split_path.read_bytes(), source_imports, build, out, env)
    require(set(historical["modules"]) == set(historic), "Historical/source-plan module set")
    require({m for result in shard_results for m in result["modules"]} == set(direct),
            "Shard/source-plan module set")
    require(set(direct).isdisjoint(historic) and set(shared).isdisjoint(direct + historic),
            "Reuse component collision")
    for name, digest in common["objects"].items():
        require(file_sha(build / name) == digest, "Common object basis mutated during import")
    result = {
        "status": "original_numerical_objects_authenticated_pending_current_kernel",
        "modules": direct + historic,
        "deferred_modules": deferred, "aggregate_modules": aggregate,
        "old_event_commit": OLD_EVENT, "old_run_id": OLD_RUN,
        "current_event_commit": env.get("GITHUB_SHA"), "current_run_id": env.get("GITHUB_RUN_ID"),
        "compiler": pin["compiler"], "source_plan_sha256": PLAN_SHA,
        "source_transport": transport, "counts": {"sources":2189,"shared_unchanged":8,
        "direct_roots":939,"historical_modules":951,"deferred":247,"aggregate":44},
        "historical_warnings_as_errors": False,
        "fresh_kernel_and_literal_endpoint_and_axioms_required": True,
        "old_same_run_checker_unchanged": True,
        "no_current_Lean_command_executed_by_reader": True,
        "historical_old_raw_compile_log_boundary": historical["older_951_raw_compile_logs_reauthenticated_here"],
    }
    write_json(out / "authentication.json", result)
    return result

