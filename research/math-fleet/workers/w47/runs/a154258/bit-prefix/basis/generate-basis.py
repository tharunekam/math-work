"""Generate isolated prime-divisor and interval-cover obligations for the million-bit certificate."""
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent
primes = [q for q in range(2, 1001) if all(q % d for d in range(2, isqrt(q)+1))]
groups = [primes[i:i+8] for i in range(0, len(primes), 8)]
namespace = "A154258.Bits.Cert1000000.Basis"

def header(imports):
    return ("module\n\nprelude\n" + "".join(f"public import {m}\n" for m in imports)
            + f"\n@[expose] public section\nnamespace {namespace}\n"
            + "\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n")

def finish(name, source, audited):
    body = source + f"\nend {namespace}\n\n#print axioms {namespace}.{audited}\n"
    (root / (name + ".lean")).write_text(body)

for i, qs in enumerate(groups):
    source = header(["BitWords1000000", "DivisorBasis"])
    source += f"def group{i} : List Nat := {qs}\n\n"
    source += f"theorem verified{i} : group{i}.all (geometricTest P 1000000) = true := by decide +kernel\n"
    finish(f"TrialGroup{i:02d}", source, f"verified{i}")

source = header([f"TrialGroup{i:02d}" for i in range(len(groups))])
source += "def allDivisors := " + " ++ ".join(f"group{i}" for i in range(len(groups))) + "\n\n"
source += "theorem checked_factors : (List.range 1001).all (factorTest P 1000000) = true := by\n"
source += "  apply all_factors_of_basis _ _ _ allDivisors\n"
source += "  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n"
source += "  · simp only [allDivisors, List.all_append, " + ", ".join(f"verified{i}" for i in range(len(groups))) + ", Bool.true_and]\n"
finish("TrialMillion", source, "checked_factors")
source = header(["BitWords1000000"])
source += "theorem checked_cover :\n  ((shiftedUnion P (rows.map Prod.fst) ||| (2^5-1)) &&& (2^(1000000+1)-1)) =\n  2^(1000000+1)-1 := by decide +kernel\n"
finish("CoverMillion", source, "checked_cover")
source = header(["CorePrefix", "TrialMillion", "CoverMillion"])
source += "theorem core_million (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 1000000) : Core.Represents n := by\n"
source += "  exact Core.represents_of_certificate (P := P) (qs := 1001) (B := 1000000) (rows := rows)\n"
source += "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
source += "    checked_factors (by decide +kernel) checked_cover lo hi\n"
finish("CoreBasisMillion", source, "core_million")
