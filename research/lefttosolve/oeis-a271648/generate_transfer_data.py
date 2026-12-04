"""Generate the finite transfer table and integer certificate in Lean syntax."""
from pathlib import Path
from transfer import graph, pull


def vector(values):
    return "#[" + ",".join(map(str, values)) + "]"


def main():
    states, edges, accepting = graph()
    path = Path(__file__).parent / "lean" / "TransferData.lean"
    with path.open("w") as f:
        f.write("import Mathlib\n\nnamespace OeisA271648.Transfer\n\n")
        f.write("/-- Event multiplicities in the reachable deterministic transfer graph. -/\n")
        f.write("def rows : Array (Array (Nat × Nat)) := #[\n")
        f.write(",\n".join("  #[" + ",".join(f"({j},{c})" for j,c in row) + "]" for row in edges))
        f.write("\n]\n\n")
        f.write("/-- Counts of accepted continuations of lengths zero through seven. -/\n")
        f.write("def initialLayers : Array (Array Int) := #[\n")
        value = list(map(int,accepting))
        layers = []
        for k in range(8):
            layers.append(vector(value))
            if k != 7:
                value = pull(edges,value)
        f.write(",\n".join("  "+row for row in layers))
        f.write("\n]\n\n")
        f.write("/-- Forward differences of lengths seven, nine, ... at the length-seven base. -/\n")
        f.write("def jets : Array (Array Int) := #[\n")
        out = []
        halves = []
        for _ in range(8):
            out.append(vector(value))
            half = pull(edges,value)
            halves.append(vector(half))
            new = pull(edges,half)
            value = [n-o for n,o in zip(new,value)]
        f.write(",\n".join("  "+row for row in out))
        f.write("\n]\n\n")
        f.write("/-- One more letter applied to each difference vector. -/\n")
        f.write("def halfJets : Array (Array Int) := #[\n")
        f.write(",\n".join("  "+row for row in halves))
        f.write("\n]\n\n")
        indices = [i for i,v in enumerate(accepting) if v]
        f.write(f"def accepting (i : Fin 370) : Int := if i.val = {indices[0]} ∨ i.val = {indices[1]} then 1 else 0\n\n")
        f.write("end OeisA271648.Transfer\n")
    print(len(states),"states",sum(map(len,edges)),"weighted arcs",indices,"accepting")


if __name__ == "__main__":
    main()
