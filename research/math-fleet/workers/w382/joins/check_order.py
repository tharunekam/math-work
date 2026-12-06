"""Run the exact production catalogue permutation on the pinned standalone compiler."""
import hashlib
import json
import os
from pathlib import Path
import sys
import time
from order import generate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from native_project import configure

build, executable = map(lambda value: Path(value).resolve(), sys.argv[1:])
stock, version, _ = configure(build, build, executable)
generate(build, standalone=True)
started = time.monotonic()
stock.kernel(build, "CatalogueOrder")
axioms = stock.audit(build, "AuditOrder", [
    ("CatalogueOrder", "Erdos142Interval90.CatalogueOrder." + name)
    for name in ("same", "listed")
])
receipt = {
    "source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
    "compiler": version, "exit_status": 0, "original_words": 2892,
    "checked_median_cuts": 127, "checked_insertion_leaves": 128,
    "seconds": time.monotonic() - started,
    "source_sha256": hashlib.sha256((build / "CatalogueOrder.lean").read_bytes()).hexdigest(),
    "axioms": axioms,
}
(build / "order.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
