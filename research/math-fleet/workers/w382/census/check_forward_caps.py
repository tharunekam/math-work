"""Verify the exact interval capacities with cached forward rules and balanced lookup."""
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
def lookup(variable, entries, first=0):
    if len(entries) == 1:
        return entries[0]
    middle = len(entries) // 2
    left = lookup(variable, entries[:middle], first)
    right = lookup(variable, entries[middle:], first+middle)
    if left == right:
        return left
    return f"(if {variable} < {first+middle} then {left} else {right})"


core_exports = stock.audit(build, "AuditForwardCore", [
    ("ForwardCappedSearch", "FourTermInterval.ForwardCapped." + name)
    for name in ("Rule.forward", "Rule.cached", "applyRule_sound", "propagate_sound", "complete", "upper")
])
(build / "forward-core.receipt.json").write_text(json.dumps({
    "worker": os.environ["GITHUB_SHA"], "compiler": version,
    "exports": core_exports, "exit_status": 0,
    "sources": {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                for path in sorted(build.glob("*.lean"))},
}, indent=2) + "\n")
timings = []
for width in range(1, 46):
    previous_module = "ForwardCappedSearch" if width == 1 else f"ForwardCap{width-1:02}"
    previous_proof = "FourTermInterval.Capped.first" if width == 1 else f"ForwardCap{width-1:02}.all"
    cap = capacities[width]
    module = f"ForwardCap{width:02}"
    lines = [
        f"import {previous_module}", "", "namespace FourTermInterval.Capped",
        "set_option maxHeartbeats 0", "set_option maxRecDepth 65536", "",
        f"namespace {module}", "",
    ]
    if cap == capacities[width-1]:
        table = []
        for third in range(width):
            rows = []
            for step in range(1, min(third//2, width-third-1)+1):
                start = third-2*step
                required = (1<<start) | (1<<(start+step)) | (1<<third)
                excluded = 1<<(third+step)
                rows.append(
                    f"(ForwardCapped.Rule.forward {width} {start} {step} "
                    f"(by decide +kernel) (by decide +kernel)).cached "
                    f"{required} {excluded} (by decide +kernel)"
                )
            if rows:
                name = f"rows{third:02}"
                lines += [f"private def {name} : List (ForwardCapped.Rule {width}) :=",
                          "  [" + ",\n   ".join(rows) + "]", ""]
                table.append(name)
            else:
                table.append("[]")
        lines += [
            f"private def rows (point : Nat) : List (ForwardCapped.Rule {width}) :=",
            f"  if point < {width} then {lookup('point', table)} else []", "",
            "private def fastCap (length : Nat) : Nat :=",
            f"  if length < {width} then {lookup('length', list(map(str, capacities[:width])))} else length", "",
            "private theorem fastCap_values :",
            f"    (List.range {width}).all (fun length =>",
            f"      decide (fastCap length = Capped.bound {capacities[:width]} length)) = true := by",
            "  decide +kernel", "",
            f"private theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound {capacities[:width]} length := by",
            f"  by_cases inside : length < {width}",
            "  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))",
            "  · simp [fastCap, Capped.bound, inside]", "",
            f"private theorem rejected : ForwardCapped.search fastCap rows {width} 0 0 0 {cap+1} = false := by",
            "  decide +kernel", "",
            f"theorem upper_bound (selection : Nat → Bool) (free : Free selection {width}) : count selection 0 {width} ≤ {cap} := by",
            f"  apply ForwardCapped.upper {previous_proof} rows ?_ selection free",
            "  rw [← funext fastCap_eq]",
            "  exact rejected", "",
        ]
    else:
        assert cap == capacities[width-1] + 1
        lines += [
            f"theorem upper_bound (selection : Nat → Bool) (free : Free selection {width}) : count selection 0 {width} ≤ {cap} :=",
            f"  next {previous_proof} (by decide +kernel) selection free", "",
        ]
    lines += [
        f"theorem all : CapsValid {capacities[:width+1]} := extend {previous_proof} upper_bound", "",
        f"end {module}", "end FourTermInterval.Capped", "",
    ]
    source = "\n".join(lines)
    (build / (module + ".lean")).write_text(source, encoding="utf-8", newline="\n")
    start = time.monotonic()
    stock.kernel(build, module)
    timing = {"width": width, "upper": cap, "exit_status": 0,
              "seconds": time.monotonic()-start}
    timings.append(timing)
    (build / "forward-caps.progress.json").write_text(json.dumps({
        "worker": os.environ["GITHUB_SHA"], "compiler": version,
        "compiled_widths": timings, "complete": width == 45,
    }, indent=2) + "\n")
    print(json.dumps(timing), flush=True)

declarations = [
    ("ForwardCappedSearch", "FourTermInterval.ForwardCapped." + name)
    for name in ("Rule.forward", "Rule.cached", "applyRule_sound", "propagate_sound", "complete", "upper")
]
declarations.extend([
    ("ForwardCap45", "FourTermInterval.Capped.ForwardCap45.upper_bound"),
    ("ForwardCap45", "FourTermInterval.Capped.ForwardCap45.all"),
])
exports = stock.audit(build, "AuditForwardCaps", declarations)
receipt = {
    "worker": os.environ["GITHUB_SHA"],
    "prior_source": "ea256c557a19175ef7970286c71faa34f7479641",
    "compiler": version,
    "executable": str(executable),
    "capacities": capacities,
    "generated_modules": 45,
    "timings": timings,
    "exports": exports,
    "exit_status": 0,
    "sources": {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(build.glob("*.lean"))
    },
}
(build / "forward-caps.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
