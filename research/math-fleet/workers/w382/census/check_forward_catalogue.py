"""Check exact catalogue completeness using cached forward rules and literal membership."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from forward_tables import render_tables

HERE = Path(__file__).resolve().parent
PINNED_COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
build = Path(sys.argv[1]).resolve()
prior = Path(sys.argv[2]).resolve()
executable = Path(sys.argv[3]).resolve()
build.mkdir(parents=True, exist_ok=True)

spec = importlib.util.spec_from_file_location("original_stock_helpers", HERE.parent / "extrema" / "check.py")
stock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
version = subprocess.check_output([str(executable), "--version"], text=True).strip()
assert "4.33.1" in version and PINNED_COMPILER in version
assert executable.is_file()


def native_process(working, log, *arguments):
    """Select the pinned executable directly and preserve the stock diagnostic checks."""
    command = [str(executable), *arguments]
    log.with_suffix(".command").write_text(json.dumps(command) + "\n")
    with log.open("w", encoding="utf-8", newline="\n") as stream:
        result = subprocess.run(
            command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
            stdout=stream, stderr=subprocess.STDOUT, timeout=7200,
        )
    output = log.read_text(encoding="utf-8")
    if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
        raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-6000:]}")


# Source restrictions, the kernel invocation, and the axiom auditor are retained.
# The native executable supplies toolchain selection in place of the elan prefix.
stock.checked_process = native_process
visited = set()


def restore(module):
    if module == "Std" or module in visited:
        return
    relative, expected_blob = stock.BASE[module]
    data = (prior / relative).read_bytes()
    actual_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert actual_blob == expected_blob, module
    destination = build / (module + ".lean")
    destination.write_bytes(data)
    for dependency in stock.imports(destination):
        restore(dependency)
    stock.kernel(build, module)
    visited.add(module)


restore("SpanBounds")
for module in ("CappedSearch", "ForwardCappedSearch"):
    shutil.copyfile(HERE / (module + ".lean"), build / (module + ".lean"))
    stock.kernel(build, module)

plan = json.loads((HERE / "maxima-through-45.json").read_bytes())
capacities = plan["caps"]
assert len(capacities) == 46 and capacities[0] == 0
restore("Extrema")
shutil.copyfile(HERE / "ForwardCatalogue.lean", build / "ForwardCatalogue.lean")
stock.kernel(build, "ForwardCatalogue")
core_exports = stock.audit(build, "AuditForwardCatalogue", [
    ("ForwardCatalogue", "FourTermInterval.ForwardCatalogue." + name)
    for name in ("MaskSet.contains_mem", "mask_zero_of_count_zero", "classify_split",
                 "classify_blocked", "complete", "covers")
])
pilots = json.loads((HERE / "catalogue-pilots.json").read_bytes())["pilots"]
assert [row["width"] for row in pilots] == [12, 18, 24]
(build / "catalogue-core.receipt.json").write_text(json.dumps({
    "worker": os.environ["GITHUB_SHA"], "compiler": version,
    "exports": core_exports, "exit_status": 0,
}, indent=2) + "\n")


def write_module(module, lines):
    (build / (module + ".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")
    stock.kernel(build, module)


def literal_tree(masks):
    if not masks:
        return ".empty"
    middle = len(masks) // 2
    return f"(.node {literal_tree(masks[:middle])} {masks[middle]} {literal_tree(masks[middle+1:])})"


for width in range(1, 25):
    previous_module = "CappedSearch" if width == 1 else f"CatalogueCap{width-1:02}"
    previous_proof = "first" if width == 1 else f"CatalogueCap{width-1:02}.all"
    module = f"CatalogueCap{width:02}"
    cap = capacities[width]
    if cap == capacities[width-1] + 1:
        proof = f"next {previous_proof} (by decide +kernel) selection free"
    else:
        assert cap == capacities[width-1]
        proof = f"upper {previous_proof} (by decide +kernel) selection free"
    write_module(module, [
        f"import {previous_module}", "", "namespace FourTermInterval.Capped",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", "",
        f"namespace {module}", "",
        f"theorem upper_bound (selection : Nat → Bool) (free : Free selection {width}) :",
        f"    count selection 0 {width} ≤ {cap} :=", "  " + proof, "",
        f"theorem all : CapsValid {capacities[:width+1]} := extend {previous_proof} upper_bound",
        "", f"end {module}", "end FourTermInterval.Capped", "",
    ])

receipts = []
for pilot in pilots:
    width, population, masks = pilot["width"], pilot["population"], pilot["masks"]
    assert population == capacities[width] and len(masks) == pilot["profiles"]
    expected = []
    for word in range(1 << width):
        if word.bit_count() != population:
            continue
        if all(not (word & (word >> step) & (word >> (2*step)) & (word >> (3*step)))
               for step in range(1, (width-1)//3+1)):
            expected.append(word)
    assert expected == masks
    module = f"ForwardCataloguePilot{width:02}"
    lines = [
        "import ForwardCatalogue", f"import CatalogueCap{width-1:02}", "",
        "namespace FourTermInterval.Capped", "open FourTermInterval.Extrema",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", "",
        f"namespace {module}", "",
    ]
    lines.extend(render_tables(width, capacities))
    lines += [
        "def catalogue : ForwardCatalogue.MaskSet :=", "  " + literal_tree(masks), "",
        f"private theorem words_exact : catalogue.words = {masks} := by",
        "  decide +kernel", "",
        "private theorem checked :",
        "    ForwardCatalogue.classify fastCap (fun word => catalogue.contains word)",
        f"      rows {width} 0 0 0 0 {population} = true := by",
        "  decide +kernel", "",
        f"theorem complete (selection : Nat → Bool) (free : Free selection {width})",
        f"    (size : count selection 0 {width} = {population}) :",
        f"    mask selection 0 {width} ∈ {masks} := by",
        "  rw [← words_exact]",
        f"  apply ForwardCatalogue.covers CatalogueCap{width-1:02}.all rows catalogue ?_ free size",
        "  rw [← funext fastCap_eq]",
        "  exact checked", "",
    ]
    declarations = [(module, "FourTermInterval.Capped." + module + ".complete")]
    if width == 12:
        lines += [
            "def incomplete : ForwardCatalogue.MaskSet :=", "  " + literal_tree(masks[1:]), "",
            "theorem omission_detected :",
            "    ForwardCatalogue.classify fastCap (fun word => incomplete.contains word)",
            f"      rows {width} 0 0 0 0 {population} = false := by",
            "  decide +kernel", "",
        ]
        declarations.append((module, "FourTermInterval.Capped." + module + ".omission_detected"))
    lines += [f"end {module}", "end FourTermInterval.Capped", ""]
    started = time.monotonic()
    write_module(module, lines)
    axioms = stock.audit(build, "Audit" + module, declarations)
    receipts.append({
        "width": width, "population": population, "profiles": len(masks),
        "independent_assignments": 1 << width,
        "seconds": time.monotonic() - started, "exports": axioms,
        "exit_status": 0,
    })
    (build / "catalogue-pilots.progress.json").write_text(json.dumps(receipts, indent=2) + "\n")
    print(json.dumps(receipts[-1]), flush=True)

result = {
    "worker": os.environ["GITHUB_SHA"], "compiler": version,
    "core_exports": core_exports, "pilots": receipts,
    "exit_status": 0, "scope": "Exact completeness for the three stated finite catalogues.",
    "population21_width45_complete": False,
    "population22_width45_complete": False,
    "sources": {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                for path in sorted(build.glob("*.lean"))},
}
(build / "catalogue-pilots.receipt.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2), flush=True)
