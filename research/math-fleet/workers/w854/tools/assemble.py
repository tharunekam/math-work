"""Rebuild the single stock submission from the authored W854 source modules."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
paths = ["rank/SegmentDonor.lean","rank/SegmentRanks.lean","rank/RankTable.lean","lean/Forward.lean","lean/Trajectory.lean","lean/Assemble.lean"]
sources = {path: (root / path).read_text(encoding="utf-8") for path in paths}
head = sources["lean/Forward.lean"].splitlines()[0] + "\n"
head += "\n".join(re.findall(r"^import \S+$", sources["rank/SegmentDonor.lean"], re.M)) + "\n\n"
doc = "/-!\n# Forward rank traps for slopes 16 through 19\n\nFor each slope the certificate computes the strict prime ranks along a finite\nincreasing trajectory, then uses monotonicity to extend the trajectory to\n850 iterations. A shared segmented sieve covers every rank query.\n\nZhi-Wei Sun posed the conjecture and Khai-Hoan Nguyen-Dang found the\ncounterexample. This proof follows the registered reductions of @steveDOTdigital,\n@connoranderson and @Wrosoly. The segmented sieve and modular population count\nare due to @tushargupta-hy (PRs #167887, #168753 and #188865). The simultaneous\ninterval certificate and the trajectory assembly are by @tharunekam.\n-/\n\n"
parts = []
for path, content in sources.items():
    content = re.sub(r"^import [^\n]+\n", "", content, flags=re.M)
    content = re.sub(r"^#print axioms [^\n]+\n?", "", content, flags=re.M).strip()
    if path == "rank/RankTable.lean":
        content = content.replace("set_option maxRecDepth 250000\n", "", 1)
        content = re.sub(r"^theorem ", "set_option maxRecDepth 250000 in\ntheorem ", content, flags=re.M)
    parts.append(content)
candidate = head + doc + "\n\n".join(parts) + "\n"
out = root / "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.lean"
out.parent.mkdir(parents=True, exist_ok=True)
with out.open("w", encoding="utf-8", newline="\n") as handle:
    handle.write(candidate)
assert out.stat().st_size <= 512 * 1024
