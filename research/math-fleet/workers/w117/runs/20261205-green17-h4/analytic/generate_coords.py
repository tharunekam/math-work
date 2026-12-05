"""Create small ordinary-kernel modules for each of the 17 possible first offsets."""
from pathlib import Path

def source(size, namespace, first):
    output = [f"import Flat{size}Base", "", f"namespace {namespace}", "open Green17Packed", "",
              "set_option maxRecDepth 10000", "set_option maxHeartbeats 0", ""]
    cells = []
    for second in range(17):
        name = f"cell{first}_{second}"
        cells.append(name)
        output.append(f"private theorem {name} : all17 (eqAt {first} {second}) = true := by decide +kernel")
    output.extend(["", f"theorem coords{first} : all17 (fun y => all17 (eqAt {first} y)) = true := by",
                   "  apply all17_of_fin",
                   f"  exact enumerate (p := fun y => all17 (eqAt {first} y) = true) " + " ".join(cells),
                   "", f"#print axioms coords{first}", f"end {namespace}", ""])
    return "\n".join(output)

if __name__ == "__main__":
    for size, namespace in [(73, "Green17FourBlocks"), (85, "Green17TwoRows")]:
        for first in range(17):
            Path(f"Flat{size}Part{first}.lean").write_text(source(size, namespace, first))
