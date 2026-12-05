"""Replay the compressed distributed certificates with the existing geometric Lean generator."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "halves"))
sys.path.insert(0, str(HERE.parent / "unit"))
from assemble import render as assemble
from packed import atoms, entries, family
from render import geometry
from replay_duals import physical_rows, verify


def main():
    build = Path(sys.argv[1]).resolve()
    prior = Path(sys.argv[2]).resolve()
    executable = Path(sys.argv[3]).resolve()
    build.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location("stock_checker", HERE.parent / "extrema" / "check.py")
    stock = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stock)
    version = subprocess.check_output([str(executable), "--version"], text=True).strip()
    assert "4.33.1" in version and stock.COMPILER in version

    def native_process(working, log, *arguments):
        command = [str(executable), *arguments]
        log.with_suffix(".command").write_text(json.dumps(command) + "\n", encoding="utf-8")
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(
                command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                stdout=stream, stderr=subprocess.STDOUT, timeout=7200,
            )
        output = log.read_text(encoding="utf-8")
        if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
            raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-6000:]}")

    # Keep the existing source gate and axiom auditor. The verified executable
    # selects the native toolchain directly.
    stock.checked_process = native_process
    receipt = json.loads((HERE / "compressed21-receipt.json").read_bytes())
    raw = (HERE / "compressed21.jsonl").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == receipt["compressed_sha256"]
    records = [json.loads(line) for line in raw.splitlines()]
    numeric = verify(records)
    expected = receipt["independent_physical_replay"]
    for key in ("profiles", "nodes", "leaves"):
        assert numeric[key] == expected[key]
    assert numeric["weighted_rows"] == expected["weightedRows"]
    assert numeric["denominators"] == {int(k): v for k, v in expected["denominators"].items()}
    original = HERE.parent / "erasures" / "spread21"
    original_receipt = json.loads((original / "receipt.json").read_bytes())
    original_trace = gzip.decompress((original / "physical-trees.jsonl.gz").read_bytes())
    assert hashlib.sha256(original_trace).hexdigest() == receipt["source_trace"] == original_receipt["trace_sha256"]
    words = (original / "source-masks.txt").read_bytes()
    assert hashlib.sha256(words).hexdigest() == original_receipt["words_sha256"]
    masks = [mask for mask, _ in records]
    assert masks == list(map(int, words.splitlines())) and len(set(masks)) == 1011
    (build / "independent-integer-replay.json").write_text(json.dumps(numeric, indent=2) + "\n")

    written = set()

    def restore(module):
        if module == "Std" or module in written:
            return
        target = build / (module + ".lean")
        if module in stock.BASE:
            relative, expected_blob = stock.BASE[module]
            data = (prior / relative).read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert blob == expected_blob, module
            if module == "AffineCover":
                before = "cases e : s i <;> by_cases f : i ∈ points r <;> simp [coefficient, e, f]".encode()
                assert data.count(before) == 1
                data = data.replace(before, before.replace(b"coefficient, e, f", b"coefficient, f"))
            target.write_bytes(data)
        else:
            shutil.copyfile(HERE.parent / "halves" / (module + ".lean"), target)
        for dependency in stock.imports(target):
            restore(dependency)
        stock.kernel(build, module)
        written.add(module)

    for module in ("DigitCover", "AdjacentAssembly", "AdjacentBank"):
        restore(module)

    geometric = geometry()
    independent = physical_rows()
    assert len(geometric) == len(independent)
    for (start, step, width, capacity, _), (points, limit) in zip(geometric, independent, strict=True):
        assert points == [start + i * step for i in range(width)] and capacity == limit

    def convert(node):
        if node[0] == "s":
            return ["s", 45 + node[1], convert(node[2]), convert(node[3])]
        weighted = [(index, 1) for index in node[2]] if node[0] == "l" else node[2]
        return ["l", node[1], [list(geometric[index][:4]) + [weight] for index, weight in weighted]]

    cases = {mask: convert(tree) for mask, tree in records}
    keys = set().union(*(entries(cases[mask]) for mask in masks))
    identifiers, pages = atoms(keys, build, "Compressed21")

    def compile_module(module):
        path = build / (module + ".lean")
        path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
        stock.kernel(build, module)
        print(json.dumps({"checked": module, "exit_status": 0}), flush=True)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, pages))
    groups = []
    for first in range(0, len(masks), 16):
        module = f"Compressed21Group{first//16:03}"
        family(masks[first:first+16], cases, identifiers, pages, build, module)
        groups.append(module)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, groups))
    root = "Compressed21Catalogue"
    assemble(groups, build, root, masks)
    compile_module(root)
    namespace = "Erdos142Interval90.AdjacentHalves."
    exports = stock.audit(build, "AuditCompressed21", [
        ("AdjacentBank", namespace + "bounds_sound"),
        (root, namespace + root + ".aligned"),
        (root, namespace + root + ".upper"),
    ])
    result = {
        "worker": os.environ["GITHUB_SHA"],
        "compiler": version,
        "original_source": receipt["source_trace"],
        "compressed_source": receipt["compressed_sha256"],
        "numeric": numeric,
        "atom_pages": len(pages),
        "groups": len(groups),
        "axioms": exports,
        "exit_status": 0,
        "scope": "All original 1011 sampled 21-point prefixes imply total count at most 40.",
        "complete_population_21": False,
        "sources": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(build.glob("*.lean"))
        },
    }
    (build / "compressed21-kernel.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items() if key != "sources"}, indent=2), flush=True)


if __name__ == "__main__":
    main()
