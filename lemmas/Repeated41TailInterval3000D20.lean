import Repeated41TailAfter1979D20

/-! Conditional interval extension for the repeated-41 half-exponent.
The 47 new-to-Lean rows in this interval are the original numerical evidence
of sess-20261209-0148-c6b93f (rows.json, Git blob d3c9ffe53563a675c9efe0074c19b7d02adebc66).
The earlier formal coverage supplies the three inherited rows at 2131, 2161 and 2179. -/

namespace Repeated41TailInterval3000D20

open Repeated41Tail1913Structure Repeated41TailRows
open Repeated41Tail1913Certificates Repeated41Tail1913Lucas

set_option exponentiation.threshold 3000
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem prime19115597 : PrimeDivisors 19115597 :=
  certify 19115597 3 [(2, 2), (19, 1), (97, 1), (2593, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 19) (by decide +kernel)) (knownCons (trialPrime_sound (p := 97) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2593) (by decide +kernel)) knownNil)))) (by rfl)

private theorem prime20464937 : PrimeDivisors 20464937 :=
  certify 20464937 3 [(2, 3), (1069, 1), (2393, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 1069) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2393) (by decide +kernel)) knownNil))) (by rfl)

private theorem prime45021749 : PrimeDivisors 45021749 :=
  certify 45021749 3 [(2, 2), (37, 1), (107, 1), (2843, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 37) (by decide +kernel)) (knownCons (trialPrime_sound (p := 107) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2843) (by decide +kernel)) knownNil)))) (by rfl)

private theorem prime18233804717 : PrimeDivisors 18233804717 :=
  certify 18233804717 5 [(2, 2), (17, 1), (2411, 1), (111217, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 17) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2411) (by decide +kernel)) (knownCons (trialPrime_sound (p := 111217) (by decide +kernel)) knownNil)))) (by rfl)

private theorem prime25669713977 : PrimeDivisors 25669713977 :=
  certify 25669713977 3 [(2, 3), (241, 1), (2699, 1), (4933, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 241) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2699) (by decide +kernel)) (knownCons (trialPrime_sound (p := 4933) (by decide +kernel)) knownNil)))) (by rfl)

private theorem prime32581404001 : PrimeDivisors 32581404001 :=
  certify 32581404001 23 [(2, 5), (3, 2), (5, 3), (359, 1), (2521, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel)) (knownCons (trialPrime_sound (p := 3) (by decide +kernel)) (knownCons (trialPrime_sound (p := 5) (by decide +kernel)) (knownCons (trialPrime_sound (p := 359) (by decide +kernel)) (knownCons (trialPrime_sound (p := 2521) (by decide +kernel)) knownNil))))) (by rfl)

private def largePrimes : List Nat := [19115597, 20464937, 45021749, 18233804717, 25669713977, 32581404001]

private theorem large_prime {q : Nat} (hq : q ∈ largePrimes) : PrimeDivisors q := by
  simp only [largePrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime19115597
  · exact prime20464937
  · exact prime45021749
  · exact prime18233804717
  · exact prime25669713977
  · exact prime32581404001

private def smallEndRows : List (Nat × List Nat) := [
  (2203, [26437, 13219]),
  (2251, [837373, 71]),
  (2273, [27277, 23]),
  (2297, [275641, 283]),
  (2441, [380797, 11]),
  (2467, [88813, 11]),
  (2473, [4540429, 19]),
  (2579, [30949, 619]),
  (2633, [4202269, 47]),
  (2683, [10733]),
  (2689, [548557, 157]),
  (2707, [584713, 43]),
  (2713, [10853]),
  (2753, [99109, 11]),
  (2803, [11213]),
  (2953, [11813]),
  (2963, [106669, 10667])]

private def supplierRows : List (Nat × Nat) := [
  (2137, 641101),
  (2153, 51673),
  (2243, 71777),
  (2281, 164233),
  (2339, 28069),
  (2347, 628997),
  (2371, 493169),
  (2377, 237701),
  (2393, 20464937),
  (2411, 18233804717),
  (2417, 48341),
  (2521, 32581404001),
  (2531, 20249),
  (2539, 101561),
  (2593, 19115597),
  (2609, 52181),
  (2617, 73277),
  (2699, 25669713977),
  (2729, 54581),
  (2731, 305873),
  (2777, 2288249),
  (2801, 22409),
  (2819, 293177),
  (2833, 45329),
  (2843, 45021749),
  (2851, 250889),
  (2857, 1279937),
  (2939, 199853),
  (2969, 23753)]


private def supplierRowB (r : Nat × Nat) : Bool :=
  (decide (r.2 ∈ largePrimes) || trialPrime r.2) &&
    decide (r.2 ∉ anchors ∧ r.2 ∣ 4^r.1 + 1 ∧ (3 ∣ r.2 + 1 ∨ 7 ∣ r.2 + 1))

private theorem supplier_sound {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (r : Nat × Nat) (h : supplierRowB r = true) : ¬ r.1 ∣ u := by
  simp only [supplierRowB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨prime, outside, seed, supplied⟩ := h
  exact collision_excludes L ⟨prime.elim large_prime trialPrime_sound, outside⟩ seed supplied

private theorem smallEndRows_checked : smallEndRows.all rowB = true := by decide +kernel

private theorem supplierRows_checked : supplierRows.all supplierRowB = true := by decide +kernel

/-- The remaining nonsingleton supplier chain ends at 18443, a second supplier of 3. -/
private theorem exclude2459 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) :
    ¬ 2459 ∣ u := by
  intro hd
  have q := L.seed 147541 (admissible_sound (by decide +kernel))
    (Repeated41TailOddMultiplier.lift (d := 2459) (by decide +kernel) hd L.odd)
  have p := L.child 147541 73771 q (admissible_sound (by decide +kernel)) (by decide)
  have r := L.child 73771 18443 p (admissible_sound (by decide +kernel)) (by decide)
  have eq := L.unique 3 (Or.inl rfl) 18443 5 r L.five (by decide) (by decide)
  exact (by decide : 18443 ≠ 5) eq

/-- The six indices deliberately left as explicit premises in the full transfer. -/
def exceptions : List Nat := [2129, 2267, 2657, 2659, 2897, 2971]

private theorem interval : ∀ i : Fin 871, let d := 2129 + i.val
    d % 8 = 1 ∨ d % 8 = 3 →
    d ∈ exceptions ∨ d ∈ Repeated41Tail1913Cover.exponents ∨ d = 2459 ∨
    smallEndRows.any (fun r => decide (r.1 = d)) = true ∨
    supplierRows.any (fun r => decide (r.1 = d)) = true ∨
    ∃ p : Fin 55, 2 ≤ p.val ∧ p.val ∣ d := by
  decide +kernel

/-- The complete interval, before assuming any of the six exceptional exclusions. -/
theorem lower_or_exception {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d ∣ u → 2 ≤ d → 2129 ≤ d)
    (classes : ∀ d, d ∣ u → d % 8 = 1 ∨ d % 8 = 3)
    (d : Nat) (hd : d ∣ u) (htwo : 2 ≤ d) : 3000 ≤ d ∨ d ∈ exceptions := by
  have lower := prior d hd htwo
  by_cases upper : 3000 ≤ d
  · exact Or.inl upper
  let i : Fin 871 := ⟨d - 2129, by omega⟩
  have hrow := interval i
  have value : 2129 + i.val = d := by dsimp [i]; omega
  dsimp only at hrow
  rw [value] at hrow
  rcases hrow (classes d hd) with ex | old | rfl | small | supplier | ⟨p, hp, hdiv⟩
  · exact Or.inr ex
  · exact (Repeated41Tail1913.excluded L d old hd).elim
  · exact (exclude2459 L hd).elim
  · obtain ⟨r, hr, eq⟩ := List.any_eq_true.mp small
    have same : r.1 = d := of_decide_eq_true eq
    exact (Repeated41Tail1913Structure.row_excludes L r
      (List.all_eq_true.mp smallEndRows_checked r hr) (same.symm ▸ hd)).elim
  · obtain ⟨r, hr, eq⟩ := List.any_eq_true.mp supplier
    have same : r.1 = d := of_decide_eq_true eq
    exact (supplier_sound L r (List.all_eq_true.mp supplierRows_checked r hr) (same.symm ▸ hd)).elim
  · have bound := prior p.val (Nat.dvd_trans hdiv hd) hp
    omega

/-- Raise the divisor bound to 2657 using only the exceptional exclusions below it. -/
theorem raise_to_2657 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d ∣ u → 2 ≤ d → 2129 ≤ d)
    (classes : ∀ d, d ∣ u → d % 8 = 1 ∨ d % 8 = 3)
    (h2129 : ¬ 2129 ∣ u) (h2267 : ¬ 2267 ∣ u)
    (d : Nat) (hd : d ∣ u) (htwo : 2 ≤ d) : 2657 ≤ d := by
  rcases lower_or_exception L prior classes d hd htwo with high | ex
  · omega
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at ex
  rcases ex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h2129 hd).elim
  · exact (h2267 hd).elim
  · decide
  · decide
  · decide
  · decide

/-- The original structural hypotheses and the specified exceptional nondivisibilities
force the full exponent to be at least 5314. -/
theorem structural_bounds_2657 {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a)
    (h2129 : ¬ 2129 ∣ a / 2) (h2267 : ¬ 2267 ∣ a / 2)
    : (∀ d, d ∣ a / 2 → 2 ≤ d → 2657 ≤ d) ∧ 5314 ≤ a := by
  have earlier := Repeated41TailAfter1979D20.structural_bounds L ha h20 h28 h64 h3
  have after := raise_to_2657 L earlier.1 (fun _ hd => Repeated41Tail1913.classes_of_laws L ha h20 hd)
    h2129 h2267
  refine ⟨after, ?_⟩
  have := after (a / 2) (Nat.dvd_refl _) (by omega)
  omega

/-- Raise the divisor bound to 3000 using only the exceptional exclusions below it. -/
theorem raise_to_3000 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d ∣ u → 2 ≤ d → 2129 ≤ d)
    (classes : ∀ d, d ∣ u → d % 8 = 1 ∨ d % 8 = 3)
    (h2129 : ¬ 2129 ∣ u) (h2267 : ¬ 2267 ∣ u) (h2657 : ¬ 2657 ∣ u)
    (h2659 : ¬ 2659 ∣ u) (h2897 : ¬ 2897 ∣ u) (h2971 : ¬ 2971 ∣ u)
    (d : Nat) (hd : d ∣ u) (htwo : 2 ≤ d) : 3000 ≤ d := by
  rcases lower_or_exception L prior classes d hd htwo with high | ex
  · omega
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at ex
  rcases ex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h2129 hd).elim
  · exact (h2267 hd).elim
  · exact (h2657 hd).elim
  · exact (h2659 hd).elim
  · exact (h2897 hd).elim
  · exact (h2971 hd).elim

/-- The original structural hypotheses and the specified exceptional nondivisibilities
force the full exponent to be at least 6000. -/
theorem structural_bounds_3000 {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a)
    (h2129 : ¬ 2129 ∣ a / 2) (h2267 : ¬ 2267 ∣ a / 2) (h2657 : ¬ 2657 ∣ a / 2)
    (h2659 : ¬ 2659 ∣ a / 2) (h2897 : ¬ 2897 ∣ a / 2) (h2971 : ¬ 2971 ∣ a / 2)
    : (∀ d, d ∣ a / 2 → 2 ≤ d → 3000 ≤ d) ∧ 6000 ≤ a := by
  have earlier := Repeated41TailAfter1979D20.structural_bounds L ha h20 h28 h64 h3
  have after := raise_to_3000 L earlier.1 (fun _ hd => Repeated41Tail1913.classes_of_laws L ha h20 hd)
    h2129 h2267 h2657 h2659 h2897 h2971
  refine ⟨after, ?_⟩
  have := after (a / 2) (Nat.dvd_refl _) (by omega)
  omega

end Repeated41TailInterval3000D20

#print axioms Repeated41TailInterval3000D20.lower_or_exception
#print axioms Repeated41TailInterval3000D20.raise_to_2657
#print axioms Repeated41TailInterval3000D20.structural_bounds_2657
#print axioms Repeated41TailInterval3000D20.raise_to_3000
#print axioms Repeated41TailInterval3000D20.structural_bounds_3000
