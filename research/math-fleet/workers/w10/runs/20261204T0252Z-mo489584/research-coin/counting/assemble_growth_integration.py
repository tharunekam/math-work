import hashlib
import json
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


folder = Path(__file__).resolve().parent
base = folder.parents[1]
word = folder / "WordCountCore.lean"
finite = base / "research-coin/negative-cubes/FiniteCountCore.lean"
sources = [word, finite] + [folder / name for name in (
    "PermutationWords.lean", "NormalWordsSuffix.lean", "CriticalWordCountSuffix.lean",
    "ScaledWordLinksSuffix.lean", "ScaledInitialSuffix.lean", "OriginalWordGrowthSuffix.lean",
    "FactorialWordLowerSuffix.lean", "WordAsymptoticSuffix.lean",
)]
text = ""
pieces = []
for path in sources:
    raw = path.read_bytes()
    src = raw.decode()
    if path == finite:
        i = src.index("namespace OMA.S_mo_489584")
        j = src.index("end OMA.S_mo_489584", i) + len("end OMA.S_mo_489584")
        assert src[i:j] in text
        src = src[j:]
    elif path != word:
        src = "".join(line for line in src.splitlines(keepends=True)
                      if not line.startswith("import "))
    if text:
        text += "\n"
    first = text.count("\n") + 1
    text += src
    pieces.append({"source": str(path.relative_to(base)), "sha256": digest(raw),
                   "compiled_piece_sha256": digest(src.encode()),
                   "first_line": first, "last_line": text.count("\n")})
target = folder / "GrowthIntegration.lean"
target.write_text(text)
reports = [line.removeprefix("#print axioms ") for line in text.splitlines()
           if line.startswith("#print axioms ")]
assert len(reports) == len(set(reports))
manifest = {
    "path": str(target.relative_to(base)), "sha256": digest(target.read_bytes()),
    "bytes": len(target.read_bytes()), "lines": text.count("\n"),
    "pieces": pieces, "print_axioms": reports,
    "source_selection": "Whole word count aggregate, finite count aggregate with "
        "its byte-identical original statement definitions deduplicated, and "
        "complete named suffixes with their duplicate import lines removed.",
}
(folder / "GrowthIntegration-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(manifest["sha256"], manifest["bytes"], manifest["lines"], len(reports))
