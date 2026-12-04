import hashlib
import json
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


root = Path(__file__).resolve().parents[2]
profile = root / "research-coin/profile"
archive = root / "research-coin/prior/ConditionalClassification.lean"
sources = [archive] + [
    profile / f"{name}.lean"
    for name in (
        "FiniteKernel", "PeriodProfile", "ProfileAssemblySuffix",
        "ProfileEndpointsSuffix", "CesaroDistance", "FiniteBudget",
        "CesaroBudgetSuffix", "ProfileFromPaymentsSuffix",
    )
]
assembled = "import Mathlib\n"
pieces = []
for path in sources:
    raw = path.read_bytes()
    source = raw.decode()
    if path != archive:
        source = "".join(
            line for line in source.splitlines(keepends=True)
            if not line.startswith("import ")
        )
    assembled += "\n"
    first = assembled.count("\n") + 1
    assembled += source.rstrip("\n") + "\n" if path != archive else source
    pieces.append({
        "path": str(path.relative_to(root)), "sha256": digest(raw),
        "first_aggregate_line": first, "last_aggregate_line": assembled.count("\n"),
    })

target = profile / "ProfileCore.lean"
data = assembled.encode()
reports = [line.removeprefix("#print axioms ") for line in assembled.splitlines()
           if line.startswith("#print axioms ")]
assert archive.read_bytes() in data and len(reports) == len(set(reports))
target.write_bytes(data)
manifest = {
    "schema": 1, "aggregate": str(target.relative_to(root)),
    "sha256": digest(data), "bytes": len(data), "lines": assembled.count("\n"),
    "construction": "Prepend import Mathlib, retain archived original verbatim, "
                    "strip succeeding import lines and normalize component end newlines.",
    "pieces": pieces, "print_axioms": reports, "compile_status": "awaiting pinned run",
}
(profile / "ProfileCore-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(manifest["sha256"], manifest["bytes"], manifest["lines"], len(reports))
