"""Expand a checked finite certificate into independent pinned Lean modules."""

from argparse import ArgumentParser
import importlib.util
import json
import re
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT.parent / "exact61"


def source_import(name, path):
    specification = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


def main():
    parser = ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    cost = json.loads(args.receipt.read_text())
    data = json.loads(args.certificate.read_text())
    exporter = source_import("leaf_exporter", ORIGINAL / "export_lean.py")
    cutoff, length, primes = data["cutoff"], data["length"], cost["primes"]
    previous = length - 1
    assert cost["cutoff"] == cutoff and cost["Y"] == previous and previous > 0
    ns = f"Fleet687.Exact{cutoff}"
    exporter.NAMESPACE = ns
    exporter.LENGTH = length
    exporter.PRIMES = tuple(primes)
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "WeightedCover.lean", out / "WeightedCover.lean")

    def module(name, imports, declarations):
        exporter.module(out, name, imports, declarations)

    spec = f"Spec{cutoff}"
    declared = [
        f"def primes : List Nat := {primes}",
        f"def spec : Fleet687.Weighted.Spec := ⟨primes, {length}, {max(primes).bit_length()}⟩",
        "abbrev Profile := Fleet687.Weighted.Profile",
        "abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec",
        "abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec",
        "abbrev BucketOK := Fleet687.Weighted.BucketOK spec",
        "abbrev blockedFromPrimes_of_all_residues := @Fleet687.Weighted.blockedFromPrimes_of_all_residues spec",
        "abbrev blockedFromPrimes_of_leaf := @Fleet687.Weighted.blockedFromPrimes_of_leaf spec",
        "abbrev leafOK_of_bucketOK := @Fleet687.Weighted.leafOK_of_bucketOK spec",
    ]
    module(spec, ["WeightedCover"], declared)

    reflection = (ORIGINAL / "Reflection61.lean").read_text()
    reflection = reflection.replace("WeightedLeaf61Core", spec).replace("Fleet687.Exact61", ns)
    reflection = re.sub(r"(?<![0-9])13[23](?![0-9])",
                        lambda m: str({132: length, 133: length + 1}[int(m[0])]), reflection)
    reflection = reflection.replace("  intro m lower upper\n",
                                    f"  intro m lower upper\n  change m ≤ {length} at upper\n")
    (out / f"Reflection{cutoff}.lean").write_text(reflection)

    leaves, joins = [], []
    profiles = sorted(data["profiles"], key=lambda row: row["profile"])
    odd_reflection = data.get("odd_reflection", False)
    if odd_reflection:
        assert length % 2 == 0 and cutoff <= length
        assert [row["profile"] for row in profiles] == [[0, b, c] for b in range(3) for c in range(5)]
        shutil.copyfile(ROOT / "OddReflection.lean", out / "OddReflection.lean")
    mirrored_joins = []
    leaves_represented_twice = 0
    for row in profiles:
        _, b, c = row["profile"]
        partner = ((length - b) % 3, (length - c) % 5)
        if odd_reflection and (b, c) > partner:
            fixed = [(2, 0), (3, b), (5, c)]
            paired = [(2, 0), (3, partner[0]), (5, partner[1])]
            mirrored_joins.append(f"theorem {exporter.name(fixed)} : BlockedFromPrimes {exporter.literal(reversed(fixed))} :=\n"
                                  f"  Fleet687.Weighted.blocked_of_oddFlip (spec := spec) (by decide) (by decide) {b} {c} {exporter.name(paired)}")
            continue
        before = len(leaves)
        exporter.visit(row["tree"], list(zip(primes[:3], row["profile"], strict=True)), leaves, joins)
        if odd_reflection and (b, c) != partner:
            leaves_represented_twice += len(leaves) - before
    assert len(leaves) + leaves_represented_twice == cost["proof"]["leaves"]
    assert not odd_reflection or len(mirrored_joins) == 7
    joins.extend(mirrored_joins)
    for b in range(3):
        joins.append(exporter.branch([(2, 0), (3, b)], 5))
    joins.append(exporter.branch([(2, 0)], 3))
    dependencies = [f"Reflection{cutoff}", "Init.Data.Fin.Lemmas"]
    if odd_reflection:
        dependencies.append("OddReflection")
    leaf_modules = []
    for i in range(0, len(leaves), exporter.LEAVES_PER_MODULE):
        stem = f"Leaves{cutoff}_{i // exporter.LEAVES_PER_MODULE:02}"
        module(stem, [spec], leaves[i:i + exporter.LEAVES_PER_MODULE])
        leaf_modules.append(stem)
    joins.append("theorem no_cover_from_primes : ¬ ∃ a : Nat → Nat, CoversFromPrimes a :=\n"
                 "  no_cover_of_even_profile blocked_p2r0")
    joins.append("#print axioms no_cover_from_primes")
    module(f"Cases{cutoff}", dependencies + leaf_modules, joins)

    witness = f"Witness{cutoff}"
    rs = cost["residues"]
    chosen = "def residue : Nat → Nat\n" + "".join(f"  | {p} => {r}\n" for p, r in zip(primes, rs)) + "  | _ => 0"
    integer = f"""theorem integer_cover : ∀ m : Nat, 1 ≤ m → m ≤ {previous} →
    ∃ p ∈ primes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range {length}, 1 ≤ m →
      ∃ p ∈ primes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive"""
    gap = (ORIGINAL / "GapWitness61.lean").read_text()
    gap = gap[gap.index("def firstUnit"):gap.index("end Fleet687.Exact61")].strip()
    gap = re.sub(r"\b13[12]\b", lambda m: str({131: previous, 132: length}[int(m[0])]), gap)
    gap = gap.replace("102569189200186718459719", str(cost["consecutive_units"][0]))
    gap = gap.replace("117288381359406970983270", str(cost["primorial"]))
    gap = gap.replace("listedPrimes", "primes").replace("61-primorial", f"{cutoff}-primorial")
    module(witness, [spec, "Init.Data.Nat.Gcd"], [chosen, integer, "#print axioms integer_cover", gap])

    # The canonical adapter uses the registered definitions, the complete prime list,
    # the lower witness and the checked upper tree. Numerals are inserted once.
    end = next(p for p in range(cutoff + 1, 2 * cutoff + 1)
               if all(p % q != 0 for q in range(2, p))) - 1
    adapter = f"""import FormalConjectures.ErdosProblems.«687»
import Cases{cutoff}
import {witness}

/-! The exact maximum covered interval for prime cutoff {cutoff}. -/

namespace {ns}

theorem cover_lower : Green46.IsCoveredByResidues {cutoff} {previous} := by
  have prime_list : ∀ p ∈ primes, p ≤ {cutoff} ∧ p.Prime := by decide +kernel
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := integer_cover m lo hi
  exact ⟨p, (prime_list p hp).1, (prime_list p hp).2, hit⟩

theorem not_cover_upper : ¬ Green46.IsCoveredByResidues {cutoff} {length} := by
  have complete : ∀ p : Fin {cutoff + 1}, p.val.Prime → p.val ∈ primes := by decide +kernel
  rintro ⟨a, whole⟩
  apply no_cover_from_primes
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, limit, hp, hit⟩ := whole m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ hp, hit⟩

theorem cover_iff (n : ℕ) : Green46.IsCoveredByResidues {cutoff} n ↔ n ≤ {previous} := by
  constructor
  · rintro ⟨a, whole⟩
    by_contra large
    apply not_cover_upper
    refine ⟨a, fun m hm => whole m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  · intro short
    obtain ⟨a, whole⟩ := cover_lower
    refine ⟨a, fun m hm => whole m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, hi.trans short⟩

theorem exact_on_interval {{x : ℕ}} (lo : {cutoff} ≤ x) (hi : x ≤ {end}) :
    Erdos687.Y x = {previous} := by
  have gap : ∀ p : Fin {end + 1}, p.val.Prime → p.val ≤ {cutoff} := by decide +kernel
  have equivalent (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues {cutoff} n := by
    constructor
    · rintro ⟨a, whole⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, lim, hp, hit⟩ := whole m hm
      exact ⟨p, gap ⟨p, by omega⟩ hp, hp, hit⟩
    · rintro ⟨a, whole⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, lim, hp, hit⟩ := whole m hm
      exact ⟨p, lim.trans lo, hp, hit⟩
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨(equivalent {previous}).mpr cover_lower, fun n hn =>
    (cover_iff n).mp ((equivalent n).mp hn)⟩

#print axioms cover_lower
#print axioms not_cover_upper
#print axioms cover_iff
#print axioms exact_on_interval

end {ns}
"""
    (out / f"Exact{cutoff}.lean").write_text(adapter)
    modules = ["WeightedCover", spec, f"Reflection{cutoff}", witness, *leaf_modules, f"Cases{cutoff}", f"Exact{cutoff}"]
    if odd_reflection:
        modules.insert(1, "OddReflection")
    (out / "modules.txt").write_text("\n".join(modules) + "\n")


if __name__ == "__main__":
    main()
