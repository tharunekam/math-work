"""Generate the original-primality and minimal-index conclusions for each quartet."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
target = root / "concrete"
target.mkdir(exist_ok=True)
for row in json.loads((root/"certificates.json").read_text()):
    k = row["k"]
    e = row["exponent"]
    prime = f"SunA154258.QuartetConcrete.Q{k}Prime"
    out = "import RectangleProof\n" + "".join(f"import Q{k}Offset{j}\n" for j in range(4))
    out += f"\nnamespace SunA154258.QuartetComplete.K{k}\nopen SunA154258.HardRectangle\n\n"
    out += f"""theorem common_prime : {prime}.p.Prime :=
  prime_of_squares (k := {e-1}) {prime}.prime_shape.1 {prime}.prime_shape.2
    {prime}.size_bound {prime}.repeated_squaring

"""
    for j, h in enumerate(row["least_max_indices"]):
        winner_s, winner_t = (2*k-2,k-2) if j==0 else (j+1,k)
        ns = f"SunA154258.QuartetConcrete.Q{k}Offset{j}"
        out += f"""theorem exact_{j} :
    boundedRep {ns}.n {h} ∧ ¬boundedRep {ns}.n {h-1} := by
  constructor
  · refine ⟨{prime}.p,{winner_s},{winner_t},common_prime,{prime}.prime_shape.2,by decide,
      by decide,by decide,by decide,?_,?_⟩
    · simp only [← fastFib_eq]; decide +kernel
    · simpa only [fastFib_eq] using {ns}.winning_shift
  · exact exclude_covered {ns}.finite_cover

#print axioms exact_{j}

"""
    out += f"end SunA154258.QuartetComplete.K{k}\n"
    (target/f"CompleteQ{k}.lean").write_text(out)
