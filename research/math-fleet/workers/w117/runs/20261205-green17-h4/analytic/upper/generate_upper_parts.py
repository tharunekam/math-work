"""Generate the exact kernel branches for each possible first red index."""
from pathlib import Path

def source(a):
    lines = ["import UpperBase", "", "namespace Green17Upper", "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0", ""]
    mask = 1 << a
    for b in range(a+1,15):
        joined = mask | (1 << b)
        lines.append(f"private theorem cell{a}_{b} : search {22-b} {b+1} {joined} 8 = false := by decide +kernel")
    lines.extend(["", f"private theorem end{a} : search 8 15 {mask} 9 = false := short _ _ _ _ (by decide)"])
    for b in reversed(range(a+1,15)):
        following = f"end{a}" if b == 14 else f"rest{a}_{b+1}"
        lines.extend([f"private theorem rest{a}_{b} : search {23-b} {b} {mask} 9 = false :=",
                      f"  close {22-b} {b} {mask} 8 {following} cell{a}_{b}"])
    lines.extend(["", f"theorem first{a} : search {22-a} {a+1} {mask} 9 = false := rest{a}_{a+1}",
                  "", f"#print axioms first{a}", "end Green17Upper", ""])
    return "\n".join(lines)

if __name__ == "__main__":
    for first in range(14):
        Path(f"UpperPart{first}.lean").write_text(source(first))
