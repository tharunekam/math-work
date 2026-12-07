#!/usr/bin/env python3
"""Generate and optionally verify the complete finite graph catalogue with Lake.

All graph tables and extension records are bound to the published frozen hashes.
The generated Lean modules use ordinary imports and kernel reduction. The shared
hosted verifier compiles their complete dependency graph in a fresh Lake project.
"""
import argparse
import gzip
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
EXPERIMENTS = Path("research/math-fleet/workers/w868/experiments")
RESEARCH = Path("research/lefttosolve/Erdos595.erdos_595/w868")
STATIC_HASHES = {
    "SevenFamilyCert.lean": "07a6f47180acee6ebfc7f55bc68549ed65900748e7feb84a65adf7f44a31b585",
    "SevenCatalogueStep.lean": "fcd10ee1e717e14bc609bb0cf3a69fd65c24fa401779ee6fe6673dd8aff292e6",
    "NineCatalogue.lean": "9fd83c4cdf7762fdba9aa366fc318a5a18c51ea2ea4d34f0259f5f390bad433e",
    "NineCatalogueBoolean.lean": "fc116ef5f61a0917746c94a7d3b91bcae5a5f9f9b5a4db61bc76b8b9a9cec40d",
    "NineCatalogueStage9Batch0.lean": "2b404c43db6efa5188cd136059203015adaa78a9b1d0467b3d1b62ef8a77a3dc",
    "NineCatalogueRows.lean": "a22cf6692e251ad940a88ab6b43251315dd3dc0a653be16a5d83025c6cf9b02c",
    "NineCatalogueCached.lean": "fa3e6f7331e13ff26d803a3f99daf0a998bff16828e1a8af10333f867192106c",
    "NineCatalogueData.lean": "7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c",
    "NineCatalogueFilter.lean": "b3ed99683ae72247fb1157d4a3fdf879b952e7b49a66a9fb8496bdee4bbb1690",
    "NineCatalogueRanges.lean": "08bc30460d824f6ed3e072731d48f0411d3f09d4ee2501eb7042be33d8c00afd",
    "NineCatalogueFilterBoolean.lean": "e13e5137a40a9e5ec426081d365a93eef15b238dbd985e8d16826e286f86b677"
}
STATIC_SOURCE_COMMITS = {
    "NineCatalogueFilterBoolean.lean": "01a07e5db33b04ee64943de1df16e984f7146ac1",
}
GENERATOR_HASHES = {
    "nine_catalogue_lean.py": "4babd72213b44161d206fa4eade259ef75b13e444472b2ef020a82ea085e9fd7",
    "nine_catalogue_batches.py": "7ed40cbdc1333b62a987b169c0e6b3f982cdb7119ce499f5230f80656963385b",
    "lower_catalogue_batches.py": "981a76f45d42bb3f9fca715e2bb8bcb98f3538170dc99e94a0beb64b7ec29b3d",
    "nine_seven_filter.py": "a8610b23b59521ba884bf104e652b7240ddd9a1b7c2a033322095fb46fb6bed7",
    "seven_catalogue.py": "3daa1d8de1f11237588c0b5cc061e22c9b7ea301797e195ee805f24154cd2367"
}
FROZEN_HASHES = {
    "seven-colouring-family.json.gz": "8f77224df234ad9041220cc2b4b6bfd9b496cdf49d3d8de2421228e3d4cd6915",
    "tables/cores-8.json": "057e01cebf4faceb4c060eb3a87ff45c68b1326fff776860568e774153a7da61",
    "tables/cores-9.json": "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9",
    "tables/extensions-8.u64.gz": "a237f6ba394192062bdf6e523fa58ac14b988fc45d06d4ad77056d4b8abb31e3",
    "tables/extensions-9.u64.gz": "d62c2a0a8484a43c97a9d192070aa4b345644499c21fba1518107f3e0db0b6ff"
}
LEVEL_COUNTS = [1, 1, 2, 4, 11, 34, 156, 1044]
ALL_LEVELS_SHA256 = "99d550da61818d9bc9afc315481022965899c5cd20069060967996014a921a00"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    return digest(Path(path).read_bytes())


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    pending = path.with_suffix(path.suffix + ".pending")
    pending.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    pending.replace(path)


def canonical_digest(values):
    return digest((json.dumps(values, separators=(",", ":")) + "\n").encode())


def checked_read(path, expected):
    data = Path(path).read_bytes()
    actual = digest(data)
    if actual != expected:
        raise ValueError(f"Source hash mismatch for {path}: {actual}")
    return data


def declared_audits(source):
    names = []
    for line in source.splitlines():
        words = line.split("--", 1)[0].split()
        if words[:2] == ["#print", "axioms"]:
            if len(words) != 3:
                raise ValueError("Unsupported axiom-print command: " + line)
            names.append(words[2])
    if len(set(names)) != len(names):
        raise ValueError("Duplicate axiom-print declaration")
    return names


def imports_of(source):
    imports = []
    for line in source.splitlines():
        words = line.split("--", 1)[0].split()
        if words[:1] == ["import"]:
            imports.extend(words[1:])
        elif words[:2] == ["public", "import"]:
            imports.extend(words[2:])
    return imports


def prepare_frozen(packet, output):
    destination = output / "frozen"
    destination.mkdir(parents=True, exist_ok=True)
    if packet.is_dir():
        for relative, expected in FROZEN_HASHES.items():
            data = checked_read(packet / relative, expected)
            target = destination / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    else:
        with tarfile.open(packet, "r:gz") as archive:
            for relative, expected in FROZEN_HASHES.items():
                member = archive.getmember(relative)
                if not member.isfile():
                    raise ValueError("Frozen input is not a regular file: " + relative)
                handle = archive.extractfile(member)
                if handle is None:
                    raise ValueError("Cannot read frozen input: " + relative)
                data = handle.read()
                if digest(data) != expected:
                    raise ValueError("Frozen archive hash mismatch: " + relative)
                target = destination / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
    records = [
        {"path": relative, "sha256": expected,
         "bytes": (destination / relative).stat().st_size}
        for relative, expected in FROZEN_HASHES.items()
    ]
    return destination, records


def prepare_generators(evidence, output):
    directory = output / "scripts"
    directory.mkdir(parents=True, exist_ok=True)
    records = []
    for name, expected in GENERATOR_HASHES.items():
        relative = RESEARCH / name if name == "seven_catalogue.py" else EXPERIMENTS / name
        data = checked_read(evidence / relative, expected)
        (directory / name).write_bytes(data)
        records.append({
            "repository_path": str(relative),
            "sha256": expected,
            "bytes": len(data),
        })
    return directory, records


def run_generator(scripts, output, log_name, name, *arguments):
    command = [sys.executable, str(scripts / name), *map(str, arguments)]
    result = subprocess.run(
        command, cwd=output, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, check=False,
    )
    log_path = output / "generation-logs" / (log_name + ".stdout")
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(result.stdout, encoding="utf-8")
    record = {
        "command": command,
        "cwd": str(output),
        "exit_code": result.returncode,
        "stdout_path": str(log_path.relative_to(output)),
        "stdout_sha256": file_digest(log_path),
    }
    if result.returncode:
        raise RuntimeError("Generation failed; inspect " + str(log_path))
    return record


def load_tables(frozen):
    with gzip.open(frozen / "seven-colouring-family.json.gz", "rt") as handle:
        certificate = json.load(handle)
    levels = certificate["levels"]
    if [len(level) for level in levels] != LEVEL_COUNTS:
        raise ValueError("Unexpected all-graph level counts")
    for order, level in enumerate(levels):
        if level != sorted(set(level)):
            raise ValueError("All-graph table is not strictly sorted")
        bound = 1 << (order * (order - 1) // 2)
        if any(value < 0 or value >= bound for value in level):
            raise ValueError("Graph code exceeds its vertex order")
    tables = {
        7: [code for code, witness in zip(levels[7], certificate["witnesses"])
            if "four" not in witness],
        8: json.loads((frozen / "tables/cores-8.json").read_text(encoding="utf-8")),
        9: json.loads((frozen / "tables/cores-9.json").read_text(encoding="utf-8")),
    }
    for order, expected_count in ((7, 685), (8, 6431), (9, 14664)):
        table = tables[order]
        if len(table) != expected_count or table != sorted(set(table)):
            raise ValueError("Unexpected K4-free table at order " + str(order))
    for order in (8, 9):
        with gzip.open(frozen / f"tables/extensions-{order}.u64.gz", "rb") as handle:
            size = len(handle.read())
        expected = len(tables[order - 1]) * (1 << (order - 1)) * 8
        if size != expected:
            raise ValueError("Unexpected extension table length")
    return certificate, tables


def generate_all_levels(certificate, destination):
    lines = [
        "module", "prelude", "public import W868Draft.SevenCatalogueStep", "",
        "@[expose] public section", "namespace W868.SevenFamily", "",
        "def table0 (_ : Fin 1) : Nat := 0", "",
    ]
    for order in range(1, 8):
        level = certificate["levels"][order]
        width = order * (order - 1) // 2
        words = [
            sum(value << (width * offset)
                for offset, value in enumerate(level[start:start + 16]))
            for start in range(0, len(level), 16)
        ]
        for index, expected in enumerate(level):
            decoded = (words[index // 16] >> (width * (index % 16))) % (1 << width)
            if decoded != expected:
                raise ValueError("Packed all-level table lookup differs")
        literal = "#[" + ",".join(map(str, words)) + "]"
        lines.extend([
            f"def numbers{order} : Array Nat := {literal}", "",
            f"def table{order} (k : Fin {len(level)}) : Nat :=",
            f"  (numbers{order}[k.val / 16]?.getD 0 >>> ({width} * (k.val % 16))) % {1 << width}",
            "",
        ])
    lines.extend(["end W868.SevenFamily", ""])
    source = "\n".join(lines)
    if digest(source.encode()) != ALL_LEVELS_SHA256:
        raise ValueError("Regenerated all-level source differs from the reviewed source")
    path = destination / "SevenCatalogueData.lean"
    path.write_text(source, encoding="utf-8")
    return path


def write_module(destination, name, imports, body, reports):
    lines = [
        "module", "prelude",
        *("public import W868Draft." + item for item in imports), "",
        "set_option maxRecDepth 65536", "",
        "@[expose] public section", "", body, "",
        *("#print axioms " + item for item in reports), "",
    ]
    path = destination / (name + ".lean")
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def balanced_join(names):
    if len(names) == 1:
        return names[0]
    midpoint = len(names) // 2
    left = balanced_join(names[:midpoint])
    right = balanced_join(names[midpoint:])
    return f"(joinRange {left} {right})"


def generate_assembly(destination, order, blocks):
    parent_count, target_count = (685, 6431) if order == 8 else (6431, 14664)
    position = 0
    for block in blocks:
        if block["first_parent"] != position or block["parent_count"] <= 0:
            raise ValueError("Coverage blocks do not form a consecutive partition")
        position += block["parent_count"]
    if position != parent_count:
        raise ValueError("Coverage partition is incomplete")
    previous = order - 1
    mask_count = 1 << previous
    allow_three = "false" if order == 8 else "true"
    namespace = f"W868.NineCatalogue.Stage{order}Coverage"
    lines = [
        f"namespace {namespace}", "", "open W868.SevenFamily", "",
        f"def parentAt (k : Nat) : Fin {parent_count} :=",
        f"  ⟨k%{parent_count},Nat.mod_lt _ (by decide)⟩", "",
        "def P (k : Nat) : Prop :=",
        f"  ∀ m : Fin {mask_count}, HasFour (extension {previous} (table{previous} (parentAt k)) m.val) ∨",
        f"    ({allow_three} = true ∧ ThreeColourable (extension {previous} (table{previous} (parentAt k)) m.val)) ∨",
        f"    ∃ i, Represents (bits (table{order} i)) (extension {previous} (table{previous} (parentAt k)) m.val)",
        "",
    ]
    span_names = []
    for block in blocks:
        start = block["first_parent"]
        count = block["parent_count"]
        span = "span" + str(start)
        span_names.append(span)
        lines.extend([
            f"theorem {span} : RangeFor P {start} {count} := by",
            "  intro j m",
            f"  exact W868.NineCatalogue.Stage{order}Batch{start}.complete j m", "",
        ])
    lines.extend([
        f"theorem completeRange : RangeFor P 0 {parent_count} :=",
        "  " + balanced_join(span_names), "",
        f"theorem steps (k : Fin {parent_count}) (m : Fin (2^{previous})) :",
        f"    HasFour (extension {previous} (table{previous} k) m.val) ∨",
    ])
    if order == 9:
        lines.append(f"      ThreeColourable (extension {previous} (table{previous} k) m.val) ∨")
    lines.extend([
        f"      ∃ i, Represents (bits (table{order} i)) (extension {previous} (table{previous} k) m.val) := by",
        "  have equal : parentAt k.val = k := by",
        "    apply Fin.ext",
        "    exact Nat.mod_eq_of_lt k.isLt",
        "  have result := fromRange completeRange k m",
        "  rw [equal] at result",
        "  rcases result with four | three | represented",
        "  · exact Or.inl four",
    ])
    if order == 8:
        lines.extend([
            "  · cases three.1",
            "  · exact Or.inr represented", "",
            f"theorem coverage : CoversFree 8 {target_count} table8 :=",
            "  advance_free seven_coverage steps",
        ])
    else:
        lines.extend([
            "  · exact Or.inr (Or.inl three.2)",
            "  · exact Or.inr (Or.inr represented)", "",
            f"theorem coverage : CoversOrThree 9 {target_count} table9 :=",
            "  advance_terminal W868.NineCatalogue.Stage8Coverage.coverage steps",
        ])
    lines.extend(["", "end " + namespace])
    imports = [
        "NineCatalogueRanges", "NineCatalogueData",
        "NineCatalogueSevenCoverage" if order == 8 else "NineCatalogueStage8Coverage",
        *(block["module"].split(".")[-1] for block in blocks),
    ]
    return write_module(
        destination, f"NineCatalogueStage{order}Coverage", imports,
        "\n".join(lines), [namespace + ".coverage"],
    )


def module_row(module, path, commit, output, repository_path=None, provenance=None):
    source = path.read_text(encoding="utf-8")
    row = {
        "module": module,
        "sha256": file_digest(path),
        "source_commit": commit,
        "expected_declarations": declared_audits(source),
        "imports": imports_of(source),
        "bytes": path.stat().st_size,
    }
    if repository_path is None:
        row["source_path"] = str(path.relative_to(output))
    else:
        row["repository_path"] = str(repository_path)
    if provenance:
        row["provenance"] = provenance
    return row


def range_provenance(order, first, count, tables, levels=None):
    parent_table = levels[order - 1] if levels is not None else tables[order - 1]
    target_table = levels[order] if levels is not None else tables[order]
    if levels is not None or order == 8:
        parent_input = "seven-colouring-family.json.gz"
    else:
        parent_input = "tables/cores-8.json"
    target_input = "seven-colouring-family.json.gz" if levels is not None else f"tables/cores-{order}.json"
    inputs = {
        parent_input: FROZEN_HASHES[parent_input],
        target_input: FROZEN_HASHES[target_input],
    }
    if levels is None:
        relative = f"tables/extensions-{order}.u64.gz"
        inputs[relative] = FROZEN_HASHES[relative]
    return {
        "order": order,
        "first_parent": first,
        "parent_count": count,
        "extension_count": count * (1 << (order - 1)),
        "parent_table_count": len(parent_table),
        "target_table_count": len(target_table),
        "parent_table_values_sha256": canonical_digest(parent_table),
        "parent_range_values_sha256": canonical_digest(parent_table[first:first + count]),
        "target_table_values_sha256": canonical_digest(target_table),
        "frozen_inputs": inputs,
    }


def generate_campaign(args):
    evidence = args.evidence.resolve()
    output = args.out_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    commit = subprocess.check_output(
        ["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True,
    ).strip()
    if args.evidence_commit and commit != args.evidence_commit:
        raise ValueError("Evidence checkout differs from the requested commit")
    packet = args.packet.resolve() if args.packet else evidence / RESEARCH / "cover-nine/cover-nine-packet.tar.gz"
    frozen, frozen_records = prepare_frozen(packet, output)
    certificate, tables = load_tables(frozen)
    scripts, generator_records = prepare_generators(evidence, output)
    generated = output / "sources"
    generated.mkdir(parents=True, exist_ok=True)
    modules = []
    commands = []
    parent_ranges = []

    for filename, expected in STATIC_HASHES.items():
        if filename == "NineCatalogueStage9Batch0.lean":
            continue
        relative = EXPERIMENTS / filename
        checked_read(evidence / relative, expected)
        modules.append(module_row(
            "W868Draft." + Path(filename).stem, evidence / relative,
            STATIC_SOURCE_COMMITS.get(filename, commit), output,
            repository_path=relative,
        ))
    data = generate_all_levels(certificate, generated)
    modules.append(module_row(
        "W868Draft.SevenCatalogueData", data, commit, output,
        provenance={"frozen_input_sha256": FROZEN_HASHES["seven-colouring-family.json.gz"],
                    "level_counts": LEVEL_COUNTS, "all_lookup_values_checked": 1253},
    ))

    lower = output / "lower"
    commands.append(run_generator(
        scripts, output, "lower", "lower_catalogue_batches.py",
        frozen / "seven-colouring-family.json.gz", lower,
        "--batch-size", args.batch_size,
    ))
    lower_manifest = json.loads((lower / "lower-catalogue-manifest.json").read_text(encoding="utf-8"))
    for record in lower_manifest["sources"]:
        path = Path(record["source"])
        match = re.fullmatch(r"AllCatalogueStage(\d+)Batch(\d+)", path.stem)
        provenance = None
        if match:
            order, first = map(int, match.groups())
            count = min(args.batch_size, len(certificate["levels"][order - 1]) - first)
            provenance = range_provenance(
                order, first, count, tables, certificate["levels"],
            )
            parent_ranges.append({"module": record["module"], **provenance})
        modules.append(module_row(record["module"], path, commit, output, provenance=provenance))

    filtered = output / "filter"
    commands.append(run_generator(
        scripts, output, "filter", "nine_seven_filter.py",
        frozen / "seven-colouring-family.json.gz", filtered,
    ))
    filter_source = filtered / "NineCatalogueSevenFilter.lean"
    modules.append(module_row(
        "W868Draft.NineCatalogueSevenFilter", filter_source, commit, output,
        provenance={"frozen_input_sha256": FROZEN_HASHES["seven-colouring-family.json.gz"],
                    "all_graphs": 1044, "retained_graphs": 685},
    ))
    seven = write_module(
        generated, "NineCatalogueSevenCoverage",
        ["AllCatalogueCoverage7", "NineCatalogueSevenFilter"],
        "namespace W868.NineCatalogue\n\n"
        "theorem seven_coverage : CoversFree 7 685 table7 :=\n"
        "  filteredSevenCoverage coverageAll7\n\n"
        "end W868.NineCatalogue",
        ["W868.NineCatalogue.seven_coverage"],
    )
    modules.append(module_row("W868Draft.NineCatalogueSevenCoverage", seven, commit, output))
    final_module = "W868Draft.NineCatalogueSevenCoverage"
    final_declaration = "W868.NineCatalogue.seven_coverage"

    for order in range(8, args.last_order + 1):
        directory = output / ("stage" + str(order))
        total = len(tables[order - 1])
        blocks = []
        start = 0
        if order == 9 and args.batch_size >= 16:
            name = "NineCatalogueStage9Batch0.lean"
            relative = EXPERIMENTS / name
            checked_read(evidence / relative, STATIC_HASHES[name])
            provenance = range_provenance(order, 0, 16, tables)
            module = "W868Draft.NineCatalogueStage9Batch0"
            modules.append(module_row(
                module, evidence / relative, commit, output,
                repository_path=relative, provenance=provenance,
            ))
            blocks.append({"module": module, "first_parent": 0, "parent_count": 16})
            parent_ranges.append({"module": module, **provenance})
            start = 16
        count = total - start
        commands.append(run_generator(
            scripts, output, f"stage{order}", "nine_catalogue_batches.py",
            frozen, directory, "--order", order, "--first", start,
            "--parents", count, "--batch-size", args.batch_size, "--checker", "full",
        ))
        stage_manifest = json.loads(
            (directory / f"stage{order}-{start}-{count}-manifest.json").read_text(encoding="utf-8")
        )
        for record in stage_manifest["sources"]:
            provenance = range_provenance(
                order, record["first_parent"], record["parent_count"], tables,
            )
            modules.append(module_row(
                record["module"], Path(record["source"]), commit, output,
                provenance=provenance,
            ))
            blocks.append({
                "module": record["module"],
                "first_parent": record["first_parent"],
                "parent_count": record["parent_count"],
            })
            parent_ranges.append({"module": record["module"], **provenance})
        assembly = generate_assembly(generated, order, blocks)
        final_module = f"W868Draft.NineCatalogueStage{order}Coverage"
        final_declaration = f"W868.NineCatalogue.Stage{order}Coverage.coverage"
        modules.append(module_row(
            final_module, assembly, commit, output,
            provenance={"parent_count": total, "blocks": blocks},
        ))

    by_module = {row["module"]: row for row in modules}
    if len(by_module) != len(modules):
        raise ValueError("Duplicate generated module name")
    for row in modules:
        missing = [
            name for name in row["imports"]
            if name.startswith("W868Draft.") and name not in by_module
        ]
        if missing:
            raise ValueError(f"Incomplete import closure for {row['module']}: {missing}")
    manifest = {
        "schema_version": 1,
        "toolchain": TOOLCHAIN,
        "compiler_commit": COMPILER_COMMIT,
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "generated_root": ".",
        "evidence_commit": commit,
        "generator": {"path": str(Path(__file__).resolve()),
                      "sha256": file_digest(__file__)},
        "frozen_inputs": frozen_records,
        "generators": generator_records,
        "generation_commands": commands,
        "parent_ranges": parent_ranges,
        "batch_size": args.batch_size,
        "verification_jobs": args.jobs,
        "last_order": args.last_order,
        "target_modules": [final_module],
        "expected_final_declarations": [final_declaration],
        "verification_status": "GENERATED_INDEPENDENT_LEAN_VERIFICATION_PENDING",
        "modules": modules,
    }
    path = output / "catalogue-manifest.json"
    write_json(path, manifest)
    return path, manifest


def verify_campaign(args, manifest_path, manifest):
    evidence = args.evidence.resolve()
    output = args.out_dir.resolve()
    verifier = args.verifier.resolve() if args.verifier else (
        evidence / "research/math-fleet/workers/w868/ci/hosted_modules.py"
    )
    workdir = args.workdir.resolve() if args.workdir else output / "lake-project"
    receipts = args.receipts.resolve() if args.receipts else output / "receipts"
    receipts.mkdir(parents=True, exist_ok=True)
    command = [
        sys.executable, str(verifier), "--evidence", str(evidence),
        "--workdir", str(workdir), "--receipts", str(receipts),
        "--manifest", str(manifest_path), "--jobs", str(args.jobs),
    ]
    result = subprocess.run(command, check=False)
    failures = []
    if result.returncode:
        failures.append("Hosted verifier exited with code " + str(result.returncode))
    by_module = {row["module"]: row for row in manifest["modules"]}
    for target in manifest["target_modules"]:
        path = receipts / (target.replace(".", "-") + ".json")
        if not path.exists():
            failures.append("Missing target receipt " + str(path))
            continue
        receipt = json.loads(path.read_text(encoding="utf-8"))
        required = by_module[target]
        if (
            receipt.get("module") != target
            or receipt.get("passed") is not True
            or receipt.get("source_identical") is not True
            or receipt.get("exit_code") != 0
            or receipt.get("source", {}).get("sha256") != required["sha256"]
            or receipt.get("expected_declarations") != required["expected_declarations"]
            or receipt.get("compiler", {}).get("commit") != COMPILER_COMMIT
        ):
            failures.append("Target receipt does not verify the exact manifest source")
    summary = {
        "schema_version": 1,
        "manifest": str(manifest_path),
        "manifest_sha256": file_digest(manifest_path),
        "verifier_sha256": file_digest(verifier),
        "command": command,
        "verifier_exit_code": result.returncode,
        "last_order": args.last_order,
        "targets": manifest["target_modules"],
        "expected_final_declarations": manifest["expected_final_declarations"],
        "status": "PASSED" if not failures else "FAILED",
        "passed": not failures,
        "full_zero_through_nine": not failures and args.last_order == 9,
        "failures": failures,
    }
    write_json(output / "catalogue-verification.json", summary)
    return 0 if not failures else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--packet", type=Path)
    parser.add_argument("--evidence-commit")
    parser.add_argument("--batch-size", type=int, default=32)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--last-order", type=int, choices=[7, 8, 9], default=9)
    parser.add_argument("--verifier", type=Path)
    parser.add_argument("--workdir", type=Path)
    parser.add_argument("--receipts", type=Path)
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Frozen witness validation requires Python assertions enabled")
    if args.batch_size < 1:
        parser.error("--batch-size must be positive")
    manifest_path, manifest = generate_campaign(args)
    print(json.dumps({
        "manifest": str(manifest_path),
        "sha256": file_digest(manifest_path),
        "modules": len(manifest["modules"]),
        "generated_source_bytes": sum(
            row["bytes"] for row in manifest["modules"] if "source_path" in row
        ),
        "targets": manifest["target_modules"],
        "verification_status": manifest["verification_status"],
    }, indent=2), flush=True)
    if args.generate_only:
        return 0
    return verify_campaign(args, manifest_path, manifest)


if __name__ == "__main__":
    sys.exit(main())
