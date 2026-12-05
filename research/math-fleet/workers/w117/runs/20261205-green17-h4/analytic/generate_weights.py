"""Write the 18 small integer-capacity modules checked by WeightCover.lean."""
from pathlib import Path

def source(block):
    offsets = list(range(16))
    cells = [f"private theorem c{i} : cell {block*16+i} = true := by decide +kernel" for i in offsets]
    cases = " ∨ ".join(f"j = {i}" for i in offsets)
    branches = " | ".join("h" for _ in offsets)
    body = [
        "import WeightData", "", "namespace Green17Weights", "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0", "", *cells, "",
        f"theorem capacity{block} : block {block} = true := by", "  apply all16",
        "  intro j", "  obtain ⟨j,hj⟩ := j", f"  have cs : {cases} := by omega",
        f"  rcases cs with {branches} <;> subst j",
        *(f"  · exact c{i}" for i in offsets), "", "end Green17Weights", ""
    ]
    return "\n".join(body)

if __name__ == "__main__":
    for block in range(18):
        Path(f"WeightPart{block}.lean").write_text(source(block))
