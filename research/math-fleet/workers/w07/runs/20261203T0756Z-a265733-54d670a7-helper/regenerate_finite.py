"""Recompute all 716 divisors and re-create the kernel-replayed finite proof.

Run with --check to compare against the saved Lean file without modifying it.
All proof obligations are independently recomputed by Lean in the output.
"""
import argparse
from math import isqrt, log, prod
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
parser.add_argument("--output", type=Path, default=Path(__file__).with_name("Finite.lean"))
args = parser.parse_args()
rows = []

primes = [p for p in range(2, 252) if all(p % d for d in range(2, isqrt(p) + 1))]
mods = [(p, [pow(10, i, p) for i in range(720)]) for p in primes]
# Using 9p instead of dividing modulo p is valid also at p=3.
reps = {p: [(pow(10, n, 9 * p) - 1) // 9 for n in range(720)] for p in primes}
digits = [-1, 1, 2, 3, 4, 5, 6, 7, 8]
# Per-position divisibility masks combined into arbitrarily wide Python integers.
chunks = {p: {} for p in primes}
for p, powers in mods:
    for residue in set(reps[p]):
        position_masks = []
        for t in powers:
            position_masks.append(sum((1 << j) for j, d in enumerate(digits) if (residue + d * t) % p == 0))
        chunks[p][residue] = int.from_bytes(b''.join(i.to_bytes(2,'little') for i in position_masks),'little')
all_bits = int.from_bytes(b'\xff\x01' * 720, 'little')

for n in range(4,720):
   bits = all_bits & ((1 << (16 * n)) - 1)
   masks = {p: chunks[p][reps[p][n]] & bits for p in primes}
   remaining = bits
   chosen = []
   while 1 + remaining.bit_count() > 4*n:
       p = max(primes, key=lambda q: (remaining & masks[q]).bit_count() / log(q))
       assert (remaining & masks[p]) and p not in chosen
       chosen.append(p)
       remaining &= ~masks[p]
   for p in sorted(chosen,reverse=True):
       survive = bits
       for q in chosen:
           if p != q: survive &= ~masks[q]
       if 1 + survive.bit_count() <= 4*n:
           remaining = survive
           chosen.remove(p)
   rows.append((n, prod(chosen)))

preamble = """
namespace A265733Sieve
open Finset

private def hit (m r power digit : ℕ) : Bool :=
  digit != 1 && (((r : ℤ) + ((digit : ℤ) - 1) * (power : ℤ)).gcd (m : ℤ) == 1)

private def digitCount (m r power : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => digitCount m r power d + if hit m r power d then 1 else 0

private def positionCount (m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => positionCount m r i + digitCount m r (10^i) 10

private theorem digitCount_eq (m r power k : ℕ) :
    digitCount m r power k = ((range k).filter (fun d => hit m r power d)).card := by
  induction k with
  | zero => simp [digitCount]
  | succ k ih =>
    rw [digitCount, ih, range_add_one]
    by_cases h : hit m r power k = true <;> simp [h, filter_insert]

private theorem positions_eq (m r i : ℕ) :
    positionCount m r i = ∑ j ∈ range i, ((range 10).filter (fun d => hit m r (10^j) d)).card := by
  induction i with
  | zero => simp [positionCount]
  | succ i ih => rw [positionCount, ih, digitCount_eq, sum_range_succ]

private theorem bound_by_smaller_sieve (m n : ℕ) (hm : m ∣ modulus) :
    surviving n ≤ positionCount m (rep n) n := by
  rw [positions_eq, surviving]
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro d hd
  rcases mem_filter.mp hd with ⟨hd, hne, hok⟩
  apply mem_filter.mpr
  refine ⟨hd, ?_⟩
  have hfull : (raw n i d).natAbs.Coprime modulus := by simpa [ok, Int.gcd, Nat.Coprime] using hok
  have hsmall := hfull.of_dvd_right hm
  simpa [hit, raw, hne, Nat.Coprime, Int.gcd] using hsmall

private def passes (n m : ℕ) : Bool :=
  modulus % m == 0 && decide (1 + positionCount m (rep n) n ≤ 4*n)

private theorem checked_row {n m : ℕ} (h : passes n m = true) :
    1 + surviving n ≤ 4*n := by
  have hh := Bool.and_eq_true_iff.mp h
  have hm := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hh.1)
  exact (Nat.add_le_add_left (bound_by_smaller_sieve m n hm) 1).trans (of_decide_eq_true hh.2)

private theorem at_length {n k m : ℕ} (e : n = k) (h : passes k m = true) :
    1 + surviving n ≤ 4*n := by
  subst n
  exact checked_row h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- Every length from 4 through 719 has at most 4n candidate codes left
by the primorial sieve. Each case supplies a divisor; the kernel checks
both divisibility and the count. -/
theorem finite_bound (n : Fin 720) (hn : 4 ≤ n.val) : 1 + surviving n.val ≤ 4*n.val := by
  have ht := n.isLt
"""

def emit(items, indent="  ", lead=""):
    if len(items) == 1:
        n, m = items[0]
        return [indent + lead + f"exact at_length (k := {n}) (m := {m}) (by omega) (by decide +kernel)"]
    middle = len(items) // 2
    pivot = items[middle][0]
    result = [indent + lead + f"by_cases h{pivot} : n.val < {pivot}"]
    nested = indent + " " * len(lead)
    result.extend(emit(items[:middle], nested, "· "))
    result.extend(emit(items[middle:], nested, "· "))
    return result

result = preamble + "\n".join(emit(rows)) + "\n\nend A265733Sieve\n"
if args.check:
    if args.output.read_text() != result:
        raise SystemExit("Generated finite certificate differs from the current proof.")
    print(f"Matched {len(rows)} rows and every proof byte.")
else:
    args.output.write_text(result)
