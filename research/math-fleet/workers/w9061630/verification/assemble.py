from pathlib import Path

root = Path(__file__).resolve().parents[1]
modules = ("MertensWeight", "ReciprocalMargin", "ReciprocalIntervals", "CutoffBounds", "PrimeBlockInjection")
parent = "OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3"
target = "Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.lean"
parts = [f"import {parent}\nimport Mathlib\n\n/-! A first-moment lower bound for sums of consecutive odd primes. -/\n\n-- Credit: @tharunekam\n"]
for module in modules:
    text = (root / "research" / f"{module}.lean").read_text()
    lines = [line for line in text.splitlines() if not line.startswith(("import ", "#print axioms"))]
    text = "\n".join(lines).strip()
    # Preserve the original attribution comment. Use ordinary block comments for internal module documentation.
    parts.append(text.replace("/-!", "/-"))
parts.append((root / "research" / "FirstMomentMain.lean").read_text().split("-- BEGIN FINAL THEOREM\n",1)[1].strip())
outfile = root / "proofs" / target
outfile.parent.mkdir(exist_ok=True)
outfile.write_text("\n\n".join(parts).rstrip()+"\n")
