"""Compile independent certificates concurrently, using the original kernel receipt checker."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha1, sha256
import heapq
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def main():
    generated, objects, results, contract_path, checker = (Path(s).resolve() for s in sys.argv[1:])
    modules = (generated / "modules.txt").read_text(encoding="utf-8").splitlines()
    positions = {module: index for index, module in enumerate(modules)}
    if len(positions) != len(modules) or not all(module.isidentifier() for module in modules):
        raise ValueError("invalid or repeated module")
    checker_bytes = checker.read_bytes()
    checker_blob = sha1(b"blob " + str(len(checker_bytes)).encode() + b"\0" + checker_bytes).hexdigest()
    if checker_blob != "9ff4ccb1d7adefbf26d46928973dde8ca140b359":
        raise ValueError("original kernel checker changed")
    contract = read(contract_path)
    if set(contract) - positions.keys():
        raise ValueError("unknown contract module")
    if objects.exists() and any(objects.iterdir()):
        raise ValueError("object directory must start empty")
    objects.mkdir(parents=True, exist_ok=True)
    results.mkdir(parents=True, exist_ok=True)
    tasks = objects.parent / (objects.name + "-tasks")
    tasks.mkdir()
    dependencies = {}
    for module in modules:
        source = (generated / (module + ".lean")).read_text(encoding="utf-8")
        local = set()
        for line in source.splitlines():
            tokens = line.partition("--")[0].split()
            if tokens[:1] in (["public"], ["private"]):
                tokens = tokens[1:]
            if tokens[:1] == ["import"]:
                local.update(name for name in tokens[1:] if name in positions)
        if any(positions[name] >= positions[module] for name in local):
            raise ValueError("original dependency order disagrees at " + module)
        dependencies[module] = sorted(local)
    topology = TopologicalSorter(dependencies)
    topology.prepare()
    exports = {module: set(contract.get(module, [])) for module in modules}
    records = {}

    def compile_one(module):
        unit = tasks / module
        unit.mkdir()
        original = generated / (module + ".lean")
        source = unit / original.name
        shutil.copyfile(original, source)
        content_digest = sha256(original.read_bytes()).hexdigest()
        if sha256(source.read_bytes()).hexdigest() != content_digest:
            raise ValueError("source copy mismatch")
        (unit / "modules.txt").write_text(module + "\n", encoding="utf-8", newline="\n")
        unit_contract = unit / "contract.json"
        write(unit_contract, {module: contract.get(module, [])})
        proof = results / "units" / module
        proof.mkdir(parents=True)
        command = [sys.executable, "-I", str(checker), str(unit), str(objects), str(proof), str(unit_contract)]
        with (proof / "driver.log").open("wb") as stream:
            subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, check=True)
        verdict = read(proof / "success.json")
        if verdict != {"modules": 1, "exit": 0, "theorems": len(exports[module])}:
            raise ValueError("incomplete kernel receipt: " + module)
        row, = read(proof / "commands.json")
        if (row["module"] != module or row["source_sha256"] != content_digest or row["exit"] != 0
                or set(row["axioms"]) != exports[module]
                or row["olean_sha256"] != sha256((objects / (module + ".olean")).read_bytes()).hexdigest()):
            raise ValueError("source, object or contract mismatch: " + module)
        return row

    limit = max(1, min(3, os.cpu_count() or 1))
    write(results / "schedule.json", {"parallelism": limit, "dependencies": dependencies, "checker_blob": checker_blob})
    ready = []
    running = {}
    with ThreadPoolExecutor(max_workers=limit) as workers:
        while topology.is_active():
            for module in topology.get_ready():
                heapq.heappush(ready, (positions[module], module))
            while ready and len(running) < limit:
                module = heapq.heappop(ready)[1]
                running[workers.submit(compile_one, module)] = module
            if not running:
                raise ValueError("dependency scheduler made no progress")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                records[module] = future.result()
                topology.done(module)
                print(f"{len(records)}/{len(modules)} {module} exit 0", flush=True)
    if set(records) != set(modules):
        raise ValueError("incomplete compilation")
    ordered = [records[module] for module in modules]
    write(results / "commands.json", ordered)
    write(results / "success.json", {"modules": len(ordered), "exit": 0,
                                    "theorems": sum(len(row["axioms"]) for row in ordered)})


if __name__ == "__main__":
    main()
