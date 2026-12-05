"""Construct the concrete Lean exclusion table for the second prime at level 23."""
from itertools import chain
import json
from math import gcd, isqrt, prod
from pathlib import Path
from sympy import factorint, primitive_root

from build_square_chains import candidates

HERE = Path(__file__).resolve().parent
Q = 970157363036161
SEEDS = {1: 76753971639749, 2: 2722791313129, 3: 17, 4: 577, 5: 120193, 6: 257,
         8: 39937, 9: 3798408193, 12: 1892353, 13: 557057, 14: 65537,
         15: 499580929, 16: 786433}


def lit(values):
    return "[" + ", ".join(map(str, values)) + "]"


def main():
    rows = []
    all_primes = set()
    for j, q in SEEDS.items():
        paths, r = candidates(q)
        used = set(chain.from_iterable(paths)) | {r}
        assert not used & {2, 53, Q} and pow(Q, 2**j, q) == q-1
        assert all(path[0] == q and all((p+1) % s == 0 for p, s in zip(path, path[1:]))
                   for path in paths)
        ends = [path[-1] for path in paths]
        assert (len(ends) == 1 and (ends[0]+1) % (r*r) == 0 or len(ends) == 2
                and ends[0] != ends[1] and all((p+1) % r == 0 for p in ends))
        all_primes.update(used)
        rows.append({"j": j, "seed": q, "paths": paths, "terminal": r})
    lines = ["import UnitaryOrdinaryPaths", "import Unitary53TwoRepeated", "",
             "/-! Restrictions on the second repeated exponent when v₂(v₅₃(n)) = 23. -/",
             "namespace Unitary53SecondExponent", ""]
    proofs = {}

    def prime_term(p):
        return f"prime_{p}" if p >= 30000 else f"(by norm_num : Nat.Prime {p})"

    def emit_prime(p):
        if p < 30000:
            assert p >= 2 and all(p % t for t in range(2, isqrt(p)+1))
            return
        if p in proofs:
            return
        factors = [(int(t), int(a)) for t, a in sorted(factorint(p-1).items())]
        witness = int(primitive_root(p))
        assert prod(t**a for t, a in factors) == p-1 and pow(witness, p-1, p) == 1
        for t, _ in factors:
            emit_prime(t)
            assert gcd(pow(witness, (p-1)//t, p)-1, p) == 1
        proofs[p] = {"g": witness, "factors": factors}
        lines.extend([f"private theorem prime_{p} : Nat.Prime {p} :=",
                      f"  Repeated53Levels.prime_of_lucas {p} {witness} {len(format(p, 'x'))} "
                      + lit(f"({t}, {a})" for t, a in factors),
                      "    (by norm_num) (by norm_num) (by decide +kernel)",
                      "    (by", "      intro x hx",
                      "      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx",
                      "      rcases hx with " + " | ".join("rfl" for _ in factors)])
        lines.extend("      · exact " + prime_term(t) for t, _ in factors)
        lines[-1] += ")"
        lines.extend(["    (by decide +kernel) (by decide +kernel)", ""])

    primes = sorted(all_primes)
    for p in primes:
        emit_prime(p)
    lines.extend(["private def ordinaryPrimes : List ℕ :=", "  " + lit(primes), "",
                  "private theorem admissible : ∀ p ∈ ordinaryPrimes,",
                  f"    p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ {Q} := by",
                  "  intro p hp",
                  "  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp",
                  "  rcases hp with " + " | ".join("rfl" for _ in primes)])
    lines.extend(f"  · exact ⟨{prime_term(p)}, by decide, by decide, by decide⟩" for p in primes)
    lines.extend(["", "/-- All thirteen excluded dyadic valuations of the second exponent. -/",
                  "theorem secondary_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)",
                  f"    (qn : {Q} ∣ n)",
                  f"    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = {Q}) :",
                  f"    ∀ j ∈ ({lit(SEEDS)} : List ℕ),",
                  f"      n.factorization {Q} % (2*2^j) ≠ 2^j := by",
                  "  have ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n := by",
                  "    intro p hp", "    obtain ⟨prime, p2, p53, pq⟩ := admissible p hp",
                  "    exact ⟨prime, p2, fun sq => pq ((cover p prime p2 sq).resolve_left p53)⟩",
                  "  intro j hj level",
                  "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj",
                  "  rcases hj with " + " | ".join("rfl" for _ in rows)])
    for row in rows:
        q, j, r, paths = row["seed"], row["j"], row["terminal"], row["paths"]
        m = 2**j
        lines.extend([f"  · have forced : {q} ∣ n := by",
                      f"      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn {prime_term(q)} (by decide) level",
                      f"      exact Repeated53Levels.dvd_pow_add_one_of_powMod {Q} (2^{j}) {q} {len(format(m,'x'))}",
                      "        (by norm_num) (by norm_num) (by decide +kernel)"])
        if len(paths) == 1:
            lines.extend([f"    exact UnitaryOrdinaryPaths.square h ordinary (p := {paths[0][-1]}) (r := {r})",
                          f"      {lit(paths[0][1:])} (by decide) (by decide) forced (by decide +kernel) (by decide)"])
        else:
            lines.extend([f"    exact UnitaryOrdinaryPaths.collision h ordinary (p := {paths[0][-1]}) (s := {paths[1][-1]}) (r := {r})",
                          f"      {lit(paths[0][1:])} {lit(paths[1][1:])} (by decide) (by decide) forced",
                          "      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)"])
    lines.extend(["", "/-- At level 23 the second repeated prime has exponent divisible by 128. -/",
                  "theorem second_exponent_multiple_128 {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)",
                  "    (level : n.factorization 53 % 16777216 = 8388608)",
                  "    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = r) :",
                  f"    r = {Q} ∧ {Q}^2 ∣ n ∧ 128 ∣ n.factorization {Q} := by",
                  "  obtain ⟨ident, sq, even⟩ := Unitary53TwoRepeated.second_prime_at_twenty_three h level cover",
                  "  subst r",
                  "  have excludes := secondary_levels h (Unitary53Level23.seed_dvd_of_level h level) cover",
                  "  refine ⟨rfl, sq, ?_⟩"])
    for j in range(1,7):
        lines.append(f"  have h{j} : n.factorization {Q} % {2**(j+1)} ≠ {2**j} := excludes {j} (by decide)")
    lines.extend(["  clear * - even h1 h2 h3 h4 h5 h6", "  omega", "", "end Unitary53SecondExponent", ""])
    (HERE/"Unitary53SecondExponent.lean").write_text("\n".join(lines))
    (HERE/"second-exponent-paths.json").write_text(json.dumps(
        {"base": Q, "level_at_53": 23, "rows": rows, "lucas": proofs},indent=2)+"\n")


if __name__ == "__main__":
    main()
