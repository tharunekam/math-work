"""Generate concrete full-reference Lean statements from exact rational weights."""
from pathlib import Path
from sys import argv, path
root = Path(__file__).resolve().parent.parent
path.insert(0, str(root))
from top_boxes import F, ref
start, end = map(int, argv[1:3])
N = 229
lo = F(1, 2) - F(1, 2*N)
hi = F(31, 34) + F(3, 34*N)
out = ["import HyperBox", "", "namespace MO121687.TopBox", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 10000000", ""]
for g in range(start, end+1):
    us, vs = ref(g, lo, N), ref(g, 2-2*hi-F(2,N), N)
    def array(a): return "#["+",".join(map(str,a))+"]"
    out.extend([f"def refU{g} : Array ℕ := {array(us)}", f"def refV{g} : Array ℕ := {array(vs)}", f"theorem checkRef_{g} : checkRef {g} refU{g} refV{g} = true := by decide +kernel", f"theorem refOKU_{g} : RefOK 229 229 114 {g} (weight refU{g}) := by decide +kernel", f"theorem refOKV_{g} : RefOK 229 3893 650 {g} (weight refV{g}) := by decide +kernel", ""])
out.append("end MO121687.TopBox")
(root / f"TopRef{start}To{end}.lean").write_text("\n".join(out)+"\n")
