#!/usr/bin/env python3
"""Generate and strictly check bounded positive nine-core certificate ranges.

The default is two cores. An explicit --count 14664 emits the complete
indexed numeric closure. --generate-only never launches Lean. Even a complete
numeric pass is not a claim that the catalogue or graph theorem has passed.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import time


TOTAL = 14664
EXPERIMENTS = "research/math-fleet/workers/w868/experiments"
CI = "research/math-fleet/workers/w868/ci"
COVER = "research/lefttosolve/Erdos595.erdos_595/w868/cover-nine"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
NORMAL_ARCHIVE_SHA256 = "4481bfffc296ef8da1d3e499d4c2666bd5d5e98283cf9e6747f622af9ea80fc1"
GENERATORS = {
    "nine_positive_lean.py": "86ace79d43e4906c6e5aeb3b2e7546c788a07758c9902e70e090ff51f0314140",
    "nine_positive_words.py": "d62131cef9dfad75d5ddec5840b635338df2553746611c22a13f1bd9ae01405c",
    "nine_word_batch.py": "d4c13b1ca17c76c1d67b663566315e4bf60a4aa9ce3379504065d7ad5f74f3d7",
    "nine_word_assemble.py": "95880d8889490d44446b649de73568cbdee21b3165e237088e8f325eb7af2cc3",
}
RULES = {
    "CoverSearchSound": "cab48146e3230197d3a19301f00a30f5c9d621aa7c8a9a22f2810fdfa6b252b2",
    "CountedCoverSearch": "ff7a746603bff68c9160a0a2a28e6f51297f6806cedd88ec95784f6bba7305d6",
    "WeightedCoverCore": "ba256c2ee7780a651199e6db81ba574d3ceb10876b6cb4265cd2692d5680ee1a",
    "CountedCoverLeaves": "731afdc39b8ce0e433ad58c549cbbb7dae3b3281f374f0b7168dac777ce48e86",
    "SevenFamilyCert": "07a6f47180acee6ebfc7f55bc68549ed65900748e7feb84a65adf7f44a31b585",
    "SevenCatalogueStep": "fcd10ee1e717e14bc609bb0cf3a69fd65c24fa401779ee6fe6673dd8aff292e6",
    "NineMaskSemantics": "71568c56a2d0ffd61275068e47cacc0193f3000f205558d5d9f8b326d5ba786e",
    "NineMaskWords": "1e4e7e178cb68353c50e8b1286ea6585cfa14be9f81c495e9b3ba7e9f7c451c5",
    "NineMaskWordLeaves": "bdee2df19a9452aebc83f74a0c176a8daa58004738e2938450f85a12e7712aad",
    "NineMaskPivot": "d17b4d96df2a977c56ae0ab5e62cc560a919d2f554edbf4eb2f67c4577c7ca22",
    "NineCatalogueData": "7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c",
}
ARCHIVES = {
    "positive-nine-packet.tar.gz": {
        "sha256": "ded6bafc4aab40e0c04449c315a7d04e614efbdf147382795dcec22cdc5e5c36",
        "member": "nine-positive-certificates.jsonl.gz",
        "member_sha256": "8cfeeee9ece3ead3c4d57131fb30313cbef23c13c1f624de5ca9f1b7dc589abf",
    },
    "cover-nine-packet.tar.gz": {
        "sha256": "8319c44f28727df5e405f5613eb4fa186fb29465e30905dd95bfb09008d58e26",
        "member": "cores-9.json",
        "member_sha256": "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9",
    },
}
GENERATOR_BOOTSTRAP = (
    "import json, pathlib, runpy, sys\n"
    "arguments = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding='utf-8'))\n"
    "sys.argv = arguments\n"
    "sys.path.insert(0, str(pathlib.Path(arguments[0]).parent))\n"
    "runpy.run_path(arguments[0], run_name='__main__')\n"
)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def write_json(path: Path, value: object) -> None:
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def repository_file(evidence: Path, relative: str, expected: str | None = None,
                    committed: bool = False) -> bytes:
    path = (evidence / relative).resolve()
    if not path.is_relative_to(evidence):
        raise ValueError("Repository path escapes evidence checkout: " + relative)
    data = path.read_bytes()
    if expected is not None and digest(data) != expected:
        raise ValueError("Frozen source or archive changed: " + relative)
    if committed:
        result = subprocess.run(
            ["git", "show", "HEAD:" + relative], cwd=evidence, capture_output=True, check=True
        )
        if result.stdout != data:
            raise ValueError("Evidence file differs from its committed bytes: " + relative)
    return data


def launch(command: list[str], cwd: Path, log: Path) -> dict:
    started = utc_now()
    clock = time.monotonic()
    print("+ " + " ".join(command), flush=True)
    with log.open("wb") as output:
        process = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert process.stdout is not None
        for chunk in iter(lambda: process.stdout.read1(65536), b""):
            output.write(chunk)
            output.flush()
            sys.stdout.buffer.write(chunk)
            sys.stdout.buffer.flush()
        code = process.wait()
    return {
        "command": command, "cwd": str(cwd), "started_at": started,
        "finished_at": utc_now(), "elapsed_seconds": time.monotonic() - clock,
        "exit_code": code, "stdout_path": str(log), "stdout_sha256": digest(log.read_bytes()),
    }


def extract_input(evidence: Path, name: str, specification: dict, directory: Path) -> dict:
    relative = COVER + "/" + name
    archive = (evidence / relative).resolve()
    repository_file(evidence, relative, specification["sha256"])
    with tarfile.open(archive, "r:gz") as bundle:
        matches = [member for member in bundle.getmembers()
                   if member.isfile() and Path(member.name).name == specification["member"]]
        if len(matches) != 1:
            raise ValueError("Archive must contain exactly one requested data member: " + name)
        stream = bundle.extractfile(matches[0])
        if stream is None:
            raise ValueError("Cannot read frozen data member")
        data = stream.read()
    if digest(data) != specification["member_sha256"]:
        raise ValueError("Frozen archive member changed: " + specification["member"])
    output = directory / specification["member"]
    output.write_bytes(data)
    return {
        "archive_repository_path": relative, "archive_sha256": specification["sha256"],
        "archive_member": matches[0].name, "path": str(output), "sha256": digest(data),
    }


def import_checker(path: Path):
    spec = importlib.util.spec_from_file_location("w868_hosted_checker", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load the committed checker")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    required = {
        "-DautoImplicit=false", "-DwarningAsError=true",
        "-Dexponentiation.threshold=1024",
    }
    if not required <= set(checker.LEAN_FLAGS):
        raise ValueError("Hosted checker lacks the required strict or exponent-threshold flags")
    if checker.TOOLCHAIN != TOOLCHAIN or checker.COMPILER_COMMIT != COMPILER_COMMIT:
        raise ValueError("Hosted checker selects another compiler")
    return checker


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True, help="A fresh campaign directory")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--batch-size", type=int, default=2)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1,
                        help="Maximum independent Lean modules checked concurrently")
    parser.add_argument("--generate-only", action="store_true")
    parser.add_argument("--interval-plan", type=Path,
                        help="Optional complete contiguous schedule; this range must follow its boundaries")
    parser.add_argument("--catalogue-manifest", type=Path,
                        help="Optional complete core-only coverage manifest; requires all 14664 cores")
    args = parser.parse_args()
    if not 1 <= args.count <= TOTAL or not 0 <= args.start < TOTAL:
        parser.error("Use a positive count and a start within the catalogue")
    if args.start + args.count > TOTAL or not 1 <= args.batch_size <= 32:
        parser.error("The interval must stay within 14664 and batch size must be 1 to 32")
    full = args.start == 0 and args.count == TOTAL
    if args.catalogue_manifest is not None and not full:
        parser.error("Coverage-manifest merging is only for a complete numeric campaign")
    evidence = args.evidence.resolve()
    output = args.out_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError("Use a fresh campaign directory; existing evidence is never overwritten")
    for relative in ("inputs", "tools", "sources/W868Draft", "logs", "arguments"):
        (output / relative).mkdir(parents=True)
    report_path = output / "campaign.json"
    report = {
        "schema_version": 1, "status": "PREPARING",
        "started_at": utc_now(), "source_generation_complete": False,
        "kernel_verification": "NOT_RUN", "graph_result_verified": False,
        "start": args.start, "stop": args.start + args.count,
        "count": args.count, "batch_size": args.batch_size, "jobs": args.jobs,
        "full_numeric_coverage": full, "generate_only": args.generate_only,
        "evidence": str(evidence), "output": str(output),
        "driver_sha256": digest(Path(__file__).read_bytes()), "command_count": 0,
        "command_journal": "commands.jsonl",
    }
    write_json(report_path, report)
    try:
        git = subprocess.run(["git", "rev-parse", "HEAD"], cwd=evidence, capture_output=True,
                             text=True, check=True)
        head = git.stdout.strip()
        if len(head) != 40 or any(c not in "0123456789abcdef" for c in head):
            raise ValueError("Invalid immutable evidence commit")
        report["evidence_commit"] = head
        tools = output / "tools"
        checker_bytes = repository_file(evidence, CI + "/hosted_modules.py", committed=True)
        checker_path = tools / "hosted_modules.py"
        checker_path.write_bytes(checker_bytes)
        checker = import_checker(checker_path)
        base_path = evidence / CI / "hosted-modules-manifest.json"
        base_bytes = repository_file(evidence, CI + "/hosted-modules-manifest.json", committed=True)
        base = json.loads(base_bytes)
        report["checker_sha256"] = digest(checker_bytes)
        report["base_manifest_sha256"] = digest(base_bytes)
        report["effective_lean_flags"] = list(checker.LEAN_FLAGS)
        report["generators"] = []
        for filename, expected in GENERATORS.items():
            data = repository_file(evidence, EXPERIMENTS + "/" + filename, expected)
            (tools / filename).write_bytes(data)
            report["generators"].append({"repository_path": EXPERIMENTS + "/" + filename,
                                         "sha256": digest(data)})

        rows = list(base["modules"])
        pivot_module = "W868Draft.NineMaskPivot"
        if not any(row["module"] == pivot_module for row in rows):
            rows.append({
                "module": pivot_module,
                "repository_path": EXPERIMENTS + "/NineMaskPivot.lean",
                "sha256": RULES["NineMaskPivot"], "source_commit": head,
                "expected_declarations": ["W868.NineMasks.pivot"],
            })
        available = {row["module"]: row for row in
                     checker.load_sources({**base, "modules": rows}, base_path, evidence)}
        for stem, expected in RULES.items():
            if available["W868Draft." + stem]["sha256"] != expected:
                raise ValueError("Base manifest changes a frozen numeric rule: " + stem)

        inputs = [extract_input(evidence, name, specification, output / "inputs")
                  for name, specification in ARCHIVES.items()]
        report["inputs"] = inputs
        certificate = output / "inputs/nine-positive-certificates.jsonl.gz"
        cores = output / "inputs/cores-9.json"
        table = output / "inputs/NineCatalogueData.lean"
        table.write_bytes(available["W868Draft.NineCatalogueData"]["data"])
        report["table_module_sha256"] = digest(table.read_bytes())
        source_root = output / "sources/W868Draft"
        batch_manifests = []
        batches = []

        def record_command(result: dict, label: str) -> None:
            receipt = output / "logs" / (label + ".json")
            write_json(receipt, result)
            reference = {"label": label, "receipt": str(receipt.relative_to(output)),
                         "sha256": digest(receipt.read_bytes()), "exit_code": result["exit_code"]}
            with (output / "commands.jsonl").open("a", encoding="utf-8") as journal:
                journal.write(json.dumps(reference, ensure_ascii=False) + "\n")
            report["command_count"] += 1
            report["last_command"] = reference

        def generate(filename: str, arguments: list[str], label: str) -> None:
            script = tools / filename
            if digest(script.read_bytes()) != GENERATORS[filename]:
                raise ValueError("Staged generator changed before invocation: " + filename)
            argv = [str(script), *arguments]
            argv_path = output / "arguments" / (label + ".json")
            write_json(argv_path, argv)
            command = [sys.executable, "-c", GENERATOR_BOOTSTRAP, str(argv_path)]
            result = launch(command, output, output / "logs" / (label + ".stdout"))
            result["generator_sha256"] = GENERATORS[filename]
            result["argument_file_sha256"] = digest(argv_path.read_bytes())
            result["logical_argv"] = argv
            record_command(result, label)
            write_json(report_path, report)
            if result["exit_code"] != 0:
                raise RuntimeError("Source generation failed: " + label)
            if digest(script.read_bytes()) != GENERATORS[filename]:
                raise ValueError("Generator changed during invocation: " + filename)

        if args.interval_plan is None:
            intervals = [(lo, min(lo + args.batch_size, args.start + args.count))
                         for lo in range(args.start, args.start + args.count, args.batch_size)]
        else:
            plan_path = args.interval_plan.resolve()
            plan_data = plan_path.read_bytes()
            plan = json.loads(plan_data)
            if (plan.get("data_sha256") != ARCHIVES["positive-nine-packet.tar.gz"]["member_sha256"]
                    or plan.get("table_sha256") != ARCHIVES["cover-nine-packet.tar.gz"]["member_sha256"]):
                raise ValueError("Interval plan selects different frozen data")
            intervals = []
            boundary = 0
            for entry in plan["intervals"]:
                lo, hi = entry["start"], entry["stop"]
                if (type(lo) is not int or type(hi) is not int or lo != boundary
                        or not lo < hi <= TOTAL or entry["count"] != hi - lo
                        or hi - lo > 32):
                    raise ValueError("Invalid complete interval plan")
                boundary = hi
                if hi > args.start and lo < args.start + args.count:
                    if lo < args.start or hi > args.start + args.count or hi - lo > args.batch_size:
                        raise ValueError("Requested range cuts a scheduled batch or exceeds the batch-size cap")
                    intervals.append((lo, hi))
            if (boundary != TOTAL or not intervals or intervals[0][0] != args.start
                    or intervals[-1][1] != args.start + args.count):
                raise ValueError("Interval plan is incomplete for the requested range")
            report["interval_plan"] = {"path": str(plan_path), "sha256": digest(plan_data)}
        for lo, hi in intervals:
            path = source_root / f"NineWordBatch{lo}To{hi}.lean"
            generate("nine_word_batch.py",
                     [str(certificate), str(cores), str(table), str(path),
                      "--start", str(lo), "--count", str(hi - lo)], f"batch-{lo}-{hi}")
            local_manifest = path.with_suffix(".sources.json")
            batch = json.loads(local_manifest.read_text(encoding="utf-8"))
            if (batch["start"], batch["stop"]) != (lo, hi):
                raise ValueError("Generated interval differs from request")
            if not batch["indexed_table_transport"]:
                raise ValueError("Generated batch lacks its checked table-index transport")
            batch_manifests.append(local_manifest)
            batches.append(batch)

        selected = {}
        def stage(row: dict) -> None:
            module = row["module"]
            metadata = checker.source_metadata(row["data"])
            if metadata["expected_declarations"] != row["expected_declarations"]:
                raise ValueError("Staged source print inventory changed: " + module)
            if digest(row["data"]) != row["sha256"]:
                raise ValueError("Staged source hash differs: " + module)
            if module in selected:
                old = selected[module]
                if (old["sha256"], old["expected_declarations"]) != (
                        row["sha256"], row["expected_declarations"]):
                    raise ValueError("Conflicting ordinary module sources: " + module)
                return
            relative = Path("sources") / Path(*module.split(".")).with_suffix(".lean")
            destination = output / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists() and destination.read_bytes() != row["data"]:
                raise ValueError("Generated module name collision: " + module)
            destination.write_bytes(row["data"])
            selected[module] = {
                "module": module, "source_path": str(relative), "sha256": row["sha256"],
                "source_commit": row["source_commit"],
                "expected_declarations": row["expected_declarations"],
                "provenance": row.get("provenance", {
                    "repository_path": row.get("repository_path"),
                    "original_source_path": str(row.get("resolved_source_path", "")),
                }),
            }

        def require(module: str) -> None:
            if module in selected:
                return
            row = available[module]
            for dependency in row["dependencies"]:
                require(dependency)
            stage(row)

        require("W868Draft.NineMaskWordLeaves")
        require("W868Draft.NineCatalogueData")
        if any(batch["pivot_required"] for batch in batches):
            require(pivot_module)

        def stage_generated(path: Path, expected: dict) -> None:
            data = path.read_bytes()
            if digest(data) != expected["sha256"]:
                raise ValueError("Generated source hash differs from its manifest: " + str(path))
            stage({
                "module": expected.get("module", "W868Draft." + path.stem),
                "data": data, "sha256": expected["sha256"], "source_commit": head,
                "expected_declarations": expected["expected_declarations"],
                "provenance": {"kind": "GENERATED_FROM_PINNED_INPUTS", "evidence_commit": head,
                               "generator_sha256": expected.get("generator_sha256")},
            })

        for batch, path in zip(batches, batch_manifests):
            stage_generated(path.parent / Path(batch["source"]).name, batch)

        targets = ["W868Draft." + Path(batch["source"]).stem for batch in batches]
        graph_plan = None
        if full:
            generate("nine_word_assemble.py",
                     [str(source_root), *map(str, batch_manifests)], "assemble")
            assembly_path = source_root / "nine-word-assembly.json"
            assembly = json.loads(assembly_path.read_text(encoding="utf-8"))
            for row in assembly["generated"]:
                path = Path(row["source"])
                if digest(path.read_bytes()) != row["sha256"]:
                    raise ValueError("Assembly source differs from its generated manifest")
                if row["module"] == assembly["final_graph_module"]:
                    graph_plan = {
                        "status": "PREPARED_REQUIRES_SEPARATE_PINNED_GRAPH_BUILD",
                        "source_path": str(path.relative_to(output)), "sha256": row["sha256"],
                        "module": row["module"], "expected_declarations": row["expected_declarations"],
                        "required_numeric_module": assembly["final_numeric_module"],
                        "required_coverage_module": assembly["coverage_module"],
                        "required_coverage_theorem": assembly["coverage_theorem"],
                        "normal_source_archive": COVER + "/normal-entrypoint-source-packet.tar.gz",
                        "normal_source_archive_sha256": NORMAL_ARCHIVE_SHA256,
                        "mathlib_commit": MATHLIB_COMMIT,
                        "graph_result_verified": False,
                    }
                else:
                    stage_generated(path, row)
            targets = [assembly["final_numeric_module"]]
            report["assembly_manifest_sha256"] = digest(assembly_path.read_bytes())

        if args.catalogue_manifest is not None:
            catalogue_path = args.catalogue_manifest.resolve()
            catalogue_bytes = catalogue_path.read_bytes()
            catalogue = json.loads(catalogue_bytes)
            catalogue_rows = checker.load_sources(catalogue, catalogue_path, evidence)
            coverage = "W868Draft.NineCatalogueStage9Coverage"
            if not any(row["module"] == coverage for row in catalogue_rows):
                raise ValueError("Catalogue manifest omits the final coverage module")
            for row in catalogue_rows:
                stage(row)
            targets.append(coverage)
            report["catalogue_manifest"] = {
                "path": str(catalogue_path), "sha256": digest(catalogue_bytes),
                "module_count": len(catalogue_rows),
            }
        manifest = {
            "schema_version": 1,
            "description": "Indexed numeric certificate campaign; graph checking is separate.",
            "toolchain": TOOLCHAIN, "compiler_commit": COMPILER_COMMIT,
            "allowed_axioms": sorted(checker.ALLOWED_AXIOMS),
            "generated_root": ".", "target_modules": targets,
            "modules": list(selected.values()),
            "verification_status": "PREPARED_PENDING_EXACT_KERNEL_EXECUTION",
        }
        manifest_path = output / "numeric-manifest.json"
        write_json(manifest_path, manifest)
        checker.load_sources(manifest, manifest_path, evidence)
        if graph_plan is not None:
            write_json(output / "graph-stage-requirements.json", graph_plan)
        report.update({
            "status": "GENERATED_PENDING_KERNEL", "source_generation_complete": True,
            "manifest_path": str(manifest_path), "manifest_sha256": digest(manifest_path.read_bytes()),
            "module_count": len(selected), "batch_count": len(batches),
            "expected_axiom_reports": sum(len(row["expected_declarations"]) for row in selected.values()),
            "target_modules": targets,
            "graph_stage_prepared": graph_plan is not None,
        })
        write_json(report_path, report)
        if args.generate_only:
            report["finished_at"] = utc_now()
            write_json(report_path, report)
            print(json.dumps({"status": report["status"], "manifest": str(manifest_path),
                              "modules": len(selected), "graph_result_verified": False}), flush=True)
            return 0

        execution = launch(
            [sys.executable, str(checker_path), "--evidence", str(evidence),
             "--workdir", str(output / "kernel-project"), "--receipts", str(output / "receipts"),
             "--manifest", str(manifest_path), "--jobs", str(args.jobs)],
            output, output / "logs/hosted-checker.stdout",
        )
        record_command(execution, "hosted-checker")
        summary_path = output / "receipts/summary.json"
        summary = json.loads(summary_path.read_text(encoding="utf-8")) if summary_path.exists() else {}
        passed = execution["exit_code"] == 0 and summary.get("passed") is True
        report["kernel_verification"] = "PASSED" if passed else "FAILED"
        report["status"] = (
            ("ALL_NUMERIC_CORES_KERNEL_VERIFIED" if full else "NUMERIC_RANGE_KERNEL_VERIFIED")
            if passed else "KERNEL_CHECK_FAILED"
        )
        report["kernel_summary_sha256"] = digest(summary_path.read_bytes()) if summary_path.exists() else None
        report["finished_at"] = utc_now()
        write_json(report_path, report)
        print(json.dumps({"status": report["status"], "graph_result_verified": False,
                          "campaign": str(report_path)}), flush=True)
        return 0 if passed else 1
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as error:
        report["status"] = "PREPARATION_OR_EXECUTION_FAILED"
        report["error"] = str(error)
        report["finished_at"] = utc_now()
        write_json(report_path, report)
        print(str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
