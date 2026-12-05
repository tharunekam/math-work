"""Verify all 45 interval capacities with the exact native Lean 4.33.1 kernel."""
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
for module in ("CappedSearch", "MaskedCappedSearch"):
    shutil.copyfile(HERE / (module + ".lean"), build / (module + ".lean"))
    stock.kernel(build, module)

plan = json.loads((HERE / "maxima-through-45.json").read_bytes())
capacities = plan["caps"]
assert len(capacities) == 46 and capacities[0] == 0
for width in range(1, 46):
    previous_module = "MaskedCappedSearch" if width == 1 else f"MaskedCap{width-1:02}"
    previous_proof = "FourTermInterval.Capped.first" if width == 1 else f"MaskedCap{width-1:02}.all"
    cap = capacities[width]
    if cap == capacities[width-1]:
        proof = f"FourTermInterval.MaskedCapped.upper {previous_proof} (by decide +kernel)"
    else:
        assert cap == capacities[width-1] + 1
        proof = f"next {previous_proof} (by decide +kernel)"
    module = f"MaskedCap{width:02}"
    source = (
        f"import {previous_module}\n\nnamespace FourTermInterval.Capped\n"
        "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\n\n"
        f"namespace {module}\n\n"
        f"theorem upper_bound (s : Nat → Bool) (free : Free s {width}) : count s 0 {width} ≤ {cap} :=\n"
        f"  {proof} s free\n\n"
        f"theorem all : CapsValid {capacities[:width+1]} := extend {previous_proof} upper_bound\n\n"
        f"end {module}\nend FourTermInterval.Capped\n"
    )
    (build / (module + ".lean")).write_text(source, encoding="utf-8", newline="\n")
    stock.kernel(build, module)
    print(json.dumps({"width": width, "upper": cap, "exit_status": 0}), flush=True)

declarations = [
    ("MaskedCappedSearch", "FourTermInterval.MaskedCapped." + name)
    for name in ("permitted_of_free", "complete", "upper")
]
declarations.extend([
    ("MaskedCap45", "FourTermInterval.Capped.MaskedCap45.upper_bound"),
    ("MaskedCap45", "FourTermInterval.Capped.MaskedCap45.all"),
])
exports = stock.audit(build, "AuditMaskedCaps", declarations)
receipt = {
    "worker": os.environ["GITHUB_SHA"],
    "prior_source": "ea256c557a19175ef7970286c71faa34f7479641",
    "compiler": version,
    "executable": str(executable),
    "capacities": capacities,
    "generated_modules": 45,
    "exports": exports,
    "exit_status": 0,
    "sources": {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(build.glob("*.lean"))
    },
}
(build / "masked-caps.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
