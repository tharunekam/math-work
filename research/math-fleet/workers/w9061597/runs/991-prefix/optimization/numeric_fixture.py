"""Build standalone stock-kernel diagnostics from the registered evaluator and candidate."""
import argparse
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--ancestor", type=Path, required=True, help="K4Split reduction, containing section -- FastSharp")
parser.add_argument("--candidate", type=Path, required=True, help="991 proof candidate containing the seven tab rows")
parser.add_argument("--oracle", type=Path, required=True)
parser.add_argument("--lean", type=Path, required=True)
parser.add_argument("--case", choices=["oracle", "3", "455", "1605"], default="oracle")
parser.add_argument("--memo", action="store_true")
args = parser.parse_args()

ancestor = args.ancestor.read_text()
block = ancestor[ancestor.index("section -- FastSharp\n"):ancestor.index("section -- FastSharpEq")]
preamble = """import Lean

namespace TernaryCheck
private abbrev Cand := Nat × List Nat × Nat
private abbrev State := Nat × Nat × List Nat × Nat × Nat
end TernaryCheck
"""
source = preamble + block
if args.case == "oracle" or args.memo:
    rows = args.oracle.read_text().splitlines()
    source += "\n".join(line for line in rows if not line.startswith(("import ", "open private "))) + "\n"
if args.case != "oracle":
    candidate = args.candidate.read_text()
    start = candidate.index("private def tab :")
    end = candidate.index("\n\nset_option", start)
    source += "\n" + candidate[start:end].replace("ℕ", "Nat") + "\n"
    states = {
        "3": (81033944177709482130800640, 50624303175953044678199785, [7927,1531,127,73,43,23], 7927, 4),
        "455": (62799262490898973033758720, 39231120778337271787332065, [6143,1531,991,127,73,43,23], 6143, 5),
        "1605": (1058371544976218135483248080322560, 660822656651047639230394689801035, [8191,4127,3061,991,127,73,23], 8191, 5),
    }
    num, den, tops, last, spent = states[args.case]
    evaluator = "Prefix991.MassMemo.run88" if args.memo else "FastSharp.runOf 12 8 88"
    source += "\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    source += f"example : {evaluator} tab [] {num} {den} {tops} {last} {spent} = {args.case} := by decide +kernel\n"
with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp) / "Numeric.lean"
    target.write_text(source)
    subprocess.run([str(args.lean), "-j1", str(target)], check=True)
