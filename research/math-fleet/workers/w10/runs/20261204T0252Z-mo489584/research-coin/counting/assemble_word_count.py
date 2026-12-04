import hashlib
import json
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


folder = Path(__file__).resolve().parent
base = folder.parents[1]
prior = base / "research-coin/prior/ConditionalClassification.lean"
words = base / "research-coin/analytic/WordSandwichSuffix.lean"
sources = [prior, words] + [folder / name for name in (
    "LowAmountsSuffix.lean", "RepeatedAmountsSuffix.lean", "FirstFailure.lean",
    "FirstFailurePaymentsSuffix.lean", "IntegerWordGrowth.lean", "AffineWordErrorSuffix.lean",
)]
text = "import Mathlib\n"
pieces = []
for path in sources:
    raw = path.read_bytes()
    content = raw.decode()
    if path == words:
        content = content.split("private theorem fixed_window_filter", 1)[0]
        content += "end OMA.CoinAnalytic489584\n"
    elif path != prior:
        content = "".join(line for line in content.splitlines(keepends=True)
                          if not line.startswith("import "))
    text += "\n"
    first = text.count("\n") + 1
    text += content
    pieces.append({"source": str(path.relative_to(base)), "source_sha256": sha(raw),
                   "assembled_component_sha256": sha(content.encode()),
                   "first_line": first, "last_line": text.count("\n")})
target = folder / "WordCountCore.lean"
target.write_text(text)
reports = [line.removeprefix("#print axioms ") for line in text.splitlines()
           if line.startswith("#print axioms ")]
record = {
    "path": str(target.relative_to(base)), "sha256": sha(target.read_bytes()),
    "bytes": len(target.read_bytes()), "lines": text.count("\n"),
    "pieces": pieces, "print_axioms": reports,
    "source_selection": "Archived ConditionalClassification verbatim. Analytic file "
        "uses first four complete declarations through mem_orderedPrefix verbatim, "
        "followed by namespace terminator. All counting source preserved except imports.",
}
(folder / "WordCountCore-manifest.json").write_text(json.dumps(record, indent=2) + "\n")
print(record["sha256"], record["lines"], len(reports), record["bytes"])
