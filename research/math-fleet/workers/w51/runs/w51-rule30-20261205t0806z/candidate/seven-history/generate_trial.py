"""Emit the last full-width calibration block of the center coverage proof."""
from argparse import ArgumentParser
from pathlib import Path

parser = ArgumentParser()
parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
start, cutoff = 100864, 101070
row = 1
history = seen = 0
samples = {}
for t in range(cutoff + 2):
    if t in (start, cutoff, cutoff + 1):
        samples[t] = row, history, seen
    center_and_east = (row >> t) & 3
    if t >= 7:
        seen |= 1 << (2 * history + (center_and_east >> 1))
    history = (history >> 1) + 64 * (center_and_east & 1)
    row = (row << 2) ^ ((row << 1) | row)

def state(t):
    return "⟨" + ",".join(hex(v) for v in samples[t]) + "⟩"

source = "import W51CoverageKernel\n\nnamespace W51.CenterCoverage.Trial\n\nopen W51.CenterCoverage\n"
source += "private def left : Sample := " + state(start) + "\n"
source += "private def before : Sample := " + state(cutoff) + "\n"
source += "set_option maxRecDepth 12000 in\nset_option maxHeartbeats 16000000 in\n"
source += "theorem last_predecessor : run 206 100864 left=before := by decide +kernel\n"
source += "theorem last_activation : before.seen.testBit 0=false ∧ (tick 101070 before).seen.testBit 0=true := by decide +kernel\n\n"
source += "#print axioms last_predecessor\n#print axioms last_activation\nend W51.CenterCoverage.Trial\n"
assert samples[cutoff][2] % 2 == 0 and samples[cutoff + 1][2] % 2 == 1
(args.output_dir / "W51CoverageTrial.lean").write_text(source)
