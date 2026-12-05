"""Emit Lean kernel obligations for any independently verified pentagon region."""
import argparse
import json
from pathlib import Path
from verify import ROOT, endpoint

def packed(xs):
    assert len(xs) == 16 and all(0 <= x < 64 for x in xs)
    return sum(x << (6*i) for i,x in enumerate(xs))

def emit(region, basis=False):
    data = json.loads((ROOT/"regions.json").read_text())
    rec = json.loads((ROOT/"receipt.json").read_text())
    uniform, lines = data["polytopes"][region]
    rows = [endpoint(*line) for line in lines]
    if uniform != -1:
        rows.insert(0,endpoint(0,uniform,-1))
    if basis:
        assert region == data["interior_example"]["polytope"]
        rows = [rows[i] for i in rec["independent_endpoint_positions"]]
    n = len(rows)
    name = f"Region{region}" + ("Basis" if basis else "")
    out = ["import PentagonPacket", "", f"namespace W160Pentagon.{name}",
           "open W160Interpolation W160VegaRounding", "",
           "set_option maxRecDepth 200000", "set_option maxHeartbeats 0", "",
           "private def data : Array Point := #["]
    for i,(_,s,r,ds,dr,b) in enumerate(rows):
        entry = ", ".join(map(str, (packed(s),packed(r),packed(ds),packed(dr),b)))
        out.append("  ⟨"+entry+"⟩"+("," if i+1 < n else ""))
    out += ["]", "", f"def points (i : Fin {n}) : Point := data[i.val]!", "",
            f"private theorem allValid : ∀ i : Fin {n}, valid (points i) := by decide +kernel", ""]
    for i in range(n):
        out += [f"private theorem pair{i} : ∀ j : Fin {n}, compatible (points {i}) (points j) := by decide +kernel"]
    out += ["",f"private theorem allPairs : ∀ i j : Fin {n}, compatible (points i) (points j) := by",
            "  intro i","  fin_cases i"]
    out += [f"  · exact pair{i}" for i in range(n)]
    out += ["",f"theorem region (a : Fin {n} → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : (∑ i, a i) = 1) :",
            "    let w := mix a (fun i => capacity (points i))",
            "    ∃ (S : Finset V) (j : V), j ∉ S ∧ (∑ x ∈ S, w x) ≤ 1/2 ∧",
            "      1/2 - (∑ x ∈ S, w x) ≤ w j ∧",
            "      energy (choose w S j) + energy (fun x => w x-choose w S j x) ≤",
            "        ∑ i, a i*((points i).bound/6400 : ℝ) :=",
            "  atlas_region points allValid allPairs a ha hn", "",
            f"#print axioms W160Pentagon.{name}.region","",f"end W160Pentagon.{name}",""]
    return "\n".join(out)

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("region", type=int)
    p.add_argument("--basis",action="store_true")
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    args.output.write_text(emit(args.region,args.basis))
