"""Run the next-prime-11 helper modules on a pinned host, preserving each outcome."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

source, output = (Path(a).resolve() for a in sys.argv[1:3])
output.mkdir(parents=True, exist_ok=True)
modules = ["SeedFloorSupply", "SeedFloorCut", "PeeledSupply385", "PeeledCore", "PriorSeventeen",
           "SupplierMinima", "PrefixSupplierBounds", "SmallSuppliersData", "SmallSuppliers", "ForcedSuppliersData", "ForcedSuppliers",
           "HardPrefixData", "HardPrefix", "Prior17BridgeOnly", "GlobalBridge"]
if len(sys.argv) > 3:
    changed = set(Path(sys.argv[3]).read_text().splitlines())
    modules = [name for name in modules if name + ".lean" in changed]
    # GlobalBridge includes the complete 173-piece PriorSeventeen certificate.
    if "GlobalBridge" in modules and "PriorSeventeen" in modules:
        modules.remove("PriorSeventeen")
failed = False
for name in modules:
    path = source / (name + ".lean")
    if not path.exists():
        continue
    dst = output / name
    dst.mkdir(exist_ok=True)
    # Compile each independent research module directly. Compilation outputs live
    # outside the submitted source; the logs retain each theorem's axiom audit.
    command = ["lean", "-j1", "-DautoImplicit=false", "-o", str(dst / (name + ".olean")), path.name]
    t = time.monotonic()
    with (dst/"stdout").open("w") as stdout, (dst/"stderr").open("w") as stderr:
        try:
            rc = subprocess.run(command, cwd=source, stdout=stdout, stderr=stderr, timeout=1500).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    olean = dst/(name+".olean")
    metadata = dict(module=name, command=command, exit=rc, seconds=round(time.monotonic()-t,2),
                    sha256=hashlib.sha256(path.read_bytes()).hexdigest(), source_commit=os.environ.get("GITHUB_SHA"),
                    formal_commit="9097e2f90e66d2f6244209cb1c07f7120d17ec53",
                    lean=subprocess.check_output(["lean","--version"],text=True).strip())
    if olean.exists():
        with olean.open("rb") as f:
            metadata["olean_sha256"] = hashlib.file_digest(f,"sha256").hexdigest()
        olean.unlink()
    (dst/"receipt.json").write_text(json.dumps(metadata,indent=2)+"\n")
    print(f"{name} exit {rc}",flush=True)
    failed = failed or rc != 0
raise SystemExit(int(failed))
