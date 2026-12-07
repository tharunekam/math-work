"""Emit sparse Lean refinement hints indexed by (layer, source row, next triple)."""
from pathlib import Path
import sys
from itertools import combinations

directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("data")
destination = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("E19Hints.lean")
points = range(11)
pair_index = {p:i for i,p in enumerate(combinations(points,2))}
edge_masks = [sum(1 << pair_index[p] for p in combinations(t,2)) for t in combinations(points,3)]
lines = ["import Init", "", "namespace E19Data", ""]
count = 0
for d in range(18):
    states = (directory / f"layer-{d}.bin").read_bytes()
    hints = iter((directory / f"hint-{d}.bin").read_bytes())
    values = []
    for row in range(len(states)//18):
        used = sum(edge_masks[t] for t in states[18*row:18*row+d])
        for t, mask in enumerate(edge_masks):
            if used & mask:
                continue
            h, shift = 0, 0
            while True:
                b = next(hints)
                h += (b & 127) << shift
                if b < 128:
                    break
                shift += 7
            if h:
                assert h < 1024
                values.append((row*165+t)*1024+h)
    assert next(hints, None) is None
    count += len(values)
    text = ", ".join(str(v) for v in values)
    lines.append(f"private def hint{d:02} : Array Nat := #[{text}]")
lines.extend(["", "private def hints : Nat → Array Nat"])
for d in range(18):
    lines.append(f"  | {d} => hint{d:02}")
lines.extend(["  | _ => #[]", "", "private def hintLookup (a : Array Nat) (k : Nat) : Nat → Nat → Nat → Nat",
             "  | 0,_,_ => 0", "  | f+1,lo,hi =>", "    if lo < hi then",
             "      let m := (lo+hi)/2", "      let v := a[m]?.getD 0", "      let j := v/1024",
             "      if k == j then v%1024 else if k<j then hintLookup a k f lo m",
             "      else hintLookup a k f (m+1) hi", "    else 0", "",
             "def hint (d row t : Nat) : Nat :=", "  let a := hints d",
             "  hintLookup a (row*165+t) 16 0 a.size", "", "end E19Data", ""])
assert count == 1216
destination.write_text("\n".join(lines))
print(count, destination, destination.stat().st_size)
