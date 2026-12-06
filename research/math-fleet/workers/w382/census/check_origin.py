"""Check origin normalization using the exact native Lean 4.33.1 kernel."""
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


restore("WindowBound90")
for module in ("NormalizeOrigin",):
    shutil.copyfile(HERE / (module + ".lean"), build / (module + ".lean"))
    stock.kernel(build, module)

declarations = [
    ("NormalizeOrigin", "Erdos142Interval90.OriginNormalization." + name)
    for name in ("shifted_free", "normalize", "upper_of_origin_cases")
]
exports = stock.audit(build, "AuditOriginNormalization", declarations)
receipt = {
    "worker": os.environ["GITHUB_SHA"],
    "prior_source": "ea256c557a19175ef7970286c71faa34f7479641",
    "compiler": version,
    "executable": str(executable),
    "exports": exports,
    "exit_status": 0,
    "scope": "Translate every dense selector to a selector containing the origin, preserving its total count and increasing its first-half count.",
    "full_upper40": False,
    "sources": {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(build.glob("*.lean"))
    },
}
(build / "origin-normalization.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
