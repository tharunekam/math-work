"""Stage the accepted split implementations for the W160 ordinary-cell build."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + bytes(1) + data).hexdigest()


def read_pin(directory, name, expected):
    raw = (directory / name).read_bytes()
    require(digest(raw) == expected, f"input digest mismatch: {name}")
    return json.loads(raw)


def write_json(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def packed_cell(source):
    name = re.search(r"theorem sparse_root\s*:\s*Good (\w+) ", source).group(1)
    coordinates = re.search(r"def " + name + r"\s*:\s*Array ℕ\s*:=\s*#\[([^\]]+)\]", source)
    return name, [int(n) for n in coordinates.group(1).split(",")]


def verify_exports(args, base, replacements, output):
    """Run the frozen endpoint checker with the updated root source identities."""
    verifier = args.provenance / "check-vertices.mjs"
    require(digest(verifier.read_bytes()) == "1bd601f8872175b8cd9034664df603df98bb6664be1982ce4f27fd3ee35469fe",
            "endpoint checker digest mismatch")
    read_pin(args.provenance, "vertex-equalities.json", "02d4add29cae9172189348df2e7614f10aa3e6fd0e970a256580003a5df5d6fe")
    with TemporaryDirectory(dir=output.parent) as temp:
        stage = Path(temp)
        for name in ("check-vertices.mjs", "origins.json", "vertex-equalities.json"):
            shutil.copyfile(args.provenance / name, stage / name)
        identities = dict(base["modules"])
        for name in replacements:
            identities[name] = git_blob((output / "sources" / (name + ".lean")).read_bytes())
        write_json(stage / "modules.json", {**base, "modules": identities})
        result = subprocess.run(["node", stage / "check-vertices.mjs", args.repository, output / "sources"],
                                check=True, capture_output=True, text=True)
    return result.stdout.strip()


def collect(args, output):
    origins = read_pin(args.provenance, "origins.json", "bf377f4a0c81c9f8acd453dbcae75882ac0f63759bd10864863a130f0e4abf1d")
    base = read_pin(args.provenance, "modules.json", "4d7d4dc093c2531e44a04f32a524bbe34e1f91bebc8ead7aa7c9ab1ee7a9c172")
    receipts = read_pin(args.receipts, "native-991.json", "10cf58ecf7bf62990e0b1b870f6f3532400e9a81084b92b3fc69efba53e05849")
    archives = read_pin(args.receipts, "artifacts.json", "b8e73e3e6653926c16b305cec5af7f0d74a21e0bef47e7cbf951014351ebbaeb")
    geometry = receipts["geometry_sha256"]
    vertices = read_pin(args.geometry, "polytope.json", geometry["polytope.json"])["vertices"]
    simplices = read_pin(args.geometry, "triangulation.json", geometry["triangulation.json"])["simplices"]
    originals = {r["id"]: r["source"] for r in origins["rows"]}
    proofs = {r["root"]: r for r in receipts["recovered_proofs"]}
    by_archive = defaultdict(list)
    for root, record in proofs.items():
        if record["source_sha256"] != originals[root]["sha256"]:
            by_archive[record["artifact"]].append(root)
    # This replacement was already counted in the 970-cell ledger.
    by_archive[15989443044].append(152)
    archive_pins = {a["id"]: a["sha256"] for a in archives}
    packages = origins["shared_sources"]
    dependencies = dict(base["imports"])
    replacements, modules, core_objects = {}, {}, {}
    (output / "sources").mkdir()

    for artifact, roots in sorted(by_archive.items()):
        path = args.archives / f"{artifact}.zip"
        with path.open("rb") as file:
            require(hashlib.file_digest(file, "sha256").hexdigest() == archive_pins[artifact], str(path))
        with ZipFile(path) as archive:
            checksums = {}
            for line in archive.read("SHA256SUMS").decode().splitlines():
                checksum, member = line.split("  ", 1)
                require(member not in checksums, f"duplicate digest: {member}")
                checksums[member] = checksum

            def checked(member):
                data = archive.read(member)
                require(digest(data) == checksums[member], member)
                return data

            command = {c["label"]: c for c in json.loads(checked("commands.json"))}
            require(origins["compiler"] in checked("compiler.log").decode(), f"compiler: {artifact}")
            pin = json.loads(checked("checker-inputs/request.json"))
            require((pin["formal"], pin["mathlib"], pin["lean_commit"]) ==
                    (origins["formal"], origins["mathlib"], origins["compiler"]), f"toolchain pins: {artifact}")
            for name, source in pin["core"].items():
                require(digest(checked(f"sources/{name}.lean")) == packages[name]["sha256"] == source["sha256"], name)
                object_hash = digest(checked(f"objects/{name}.olean"))
                require(core_objects.setdefault(name, object_hash) == object_hash, f"shared object: {name}")
            verdict = json.loads(checked("verdict.json"))["roots"]
            for root in sorted(roots):
                name = f"Root{root}"
                original = checked(f"original-{name}.lean")
                require(digest(original) == originals[root]["sha256"], f"old root: {root}")
                cell, endpoints = packed_cell(original.decode())
                expected = [sum((256 * w) << (14 * j) for j, w in enumerate(vertices[v])) for v in simplices[root]]
                require(len(endpoints) == 10 and endpoints == expected, f"original endpoints: {root}")
                partition = json.loads(checked(f"partition-{root}.json"))
                parts = partition["order"][:-1]
                require(parts == [f"{name}Slice{i}" for i in range(len(parts))] and
                        partition["order"][-1] == name and parts, f"partition: {root}")
                for module in [*parts, name]:
                    require(module not in modules, f"repeated module: {module}")
                    require(module == name or module not in dependencies, f"module collision: {module}")
                    src = checked(f"sources/{module}.lean")
                    obj = checked(f"objects/{module}.olean")
                    imports = re.findall(r"^import ([\w.]+)\s*$", src.decode(), re.MULTILINE)
                    require(imports == (parts if module == name else ["TenCover"]), f"imports: {module}")
                    comp = command[f"module-{module}"]
                    argv = comp["command"]
                    require(comp["exit"] == 0 and argv[0] == "lean" and
                            argv[argv.index("-o")+1].endswith(f"/objects/{module}.olean") and
                            argv[-1].endswith(f"/sources/{module}.lean"), f"compiler command: {module}")
                    require(digest(checked(f"module-{module}.log")) == comp["stdout_sha256"] ==
                            digest(b"") and obj, f"compiler output: {module}")
                    dependencies[module] = imports
                    modules[module] = {"artifact": artifact, "source_sha256": digest(src),
                                       "object_sha256": digest(obj), "bytes": len(src)}
                    (output / "sources" / f"{module}.lean").write_bytes(src)
                require(packed_cell(src.decode()) == (cell, expected), f"new endpoints: {root}")
                decl = f"W160TenRoot{root}.sparse_root"
                fresh = command[f"fresh-{name}"]
                log = checked(f"fresh-{name}.log")
                require(fresh["exit"] == 0 and fresh["command"][0] == "lean" and
                        fresh["command"][-1].endswith(f"/sources/Fresh{name}.lean"), f"fresh command: {root}")
                require(checked(f"sources/Fresh{name}.lean").decode().splitlines() ==
                        [f"import {name}", f"#check {decl}", f"#print axioms {decl}"], f"fresh input: {root}")
                require(digest(log) == fresh["stdout_sha256"] == verdict[str(root)]["fresh_stdout_sha256"] and
                        verdict[str(root)]["ok"], f"fresh result: {root}")
                actual_type, actual_axioms = log.decode().strip().splitlines()
                require(actual_type == f"{decl} : W160TenCover.Good W160TenRoot{root}.{cell}", actual_type)
                require(actual_axioms.startswith(f"'{decl}' depends on axioms: [") and
                        actual_axioms.endswith("]") and
                        set(actual_axioms.split("[", 1)[1][:-1].split(", ")) ==
                        {"propext", "Classical.choice", "Quot.sound"}, actual_axioms)
                if root in proofs:
                    require(digest(src) == proofs[root]["source_sha256"], f"original receipt: {root}")
                replacements[name] = {"archive": artifact, "source_sha256": digest(src),
                                      "previous_source_sha256": digest(original), "slice_count": len(parts),
                                      "fresh_stdout_sha256": digest(log), "simplex": simplices[root]}

    available = set(packages)
    order = list(packages)
    # Original modules already have a topological order. A replacement's slices
    # import only TenCover, so they can enter immediately before their root.
    for name in base["order"]:
        for module in [*(dependencies[name] if name in replacements else []), name]:
            require(module not in available and set(dependencies[module]) <= available, f"build order: {module}")
            available.add(module)
            order.append(module)
    require(available == set(packages) | set(dependencies), "incomplete build order")
    require(set(originals) == {i for i in range(1006) if f"Root{i}" in available}, "ordinary root coverage")
    require(all(not (set(v) & replacements.keys()) for k, v in base["imports"].items()), "unexpected downstream root use")
    complete_hashes = {}
    for module in order:
        source_file = output / "sources" / f"{module}.lean"
        if module not in modules:
            raw = (args.base_sources / source_file.name).read_bytes()
            if module in packages:
                require(digest(raw) == packages[module]["sha256"], f"base source: {module}")
            else:
                require(git_blob(raw) == base["modules"][module], f"base source: {module}")
            source_file.write_bytes(raw)
        raw = source_file.read_bytes()
        complete_hashes[module] = digest(raw)
        if module not in packages:
            require(re.findall(r"^import ([\w.]+)\s*$", raw.decode(), re.MULTILINE) == dependencies[module],
                    f"source dependencies: {module}")
    verified_exports = verify_exports(args, base, replacements, output)
    write_json(output / "source-hashes.json", complete_hashes)
    write_json(output / "build-order.json", order)
    write_json(output / "module-hashes.json", modules)
    report = {"ordinary_roots": len(originals), "replacement_roots": replacements,
              "split_roots": len(replacements), "new_slice_modules": len(modules) - len(replacements),
              "individual_native_modules": len(modules), "max_staged_source_bytes": max(m["bytes"] for m in modules.values()),
              "shared_compiled_object_sha256": core_objects, "geometry_replay": verified_exports,
              "complete_source_bytes": sum(f.stat().st_size for f in (output / "sources").iterdir()),
              "complete_source_hashes_sha256": digest((output / "source-hashes.json").read_bytes()),
              "source_bytes": sum(m["bytes"] for m in modules.values()), "build_modules_including_core": len(order),
              "build_order_sha256": digest((output / "build-order.json").read_bytes()),
              "module_hashes_sha256": digest((output / "module-hashes.json").read_bytes())}
    write_json(output / "receipt.json", report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for path in ("repository", "provenance", "receipts", "geometry", "archives", "base_sources", "output"):
        parser.add_argument(path, type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("output must be a new directory")
    with TemporaryDirectory(dir=args.output.parent) as temp:
        stage = Path(temp) / "stage"
        stage.mkdir()
        collect(args, stage)
        stage.rename(args.output)


if __name__ == "__main__":
    main()
