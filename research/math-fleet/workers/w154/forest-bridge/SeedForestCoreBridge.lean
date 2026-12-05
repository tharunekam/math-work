import TwoSeedCore
import SeedForestColor
import SeedForestProducts
import SeedForestSuppliers

/-! The seven-prime core as a subproduct of each actual color class. False denotes
seed U, the slot containing 2^a+1. The weighted endpoint theorem supplies the input
row, numerator, denominator and cost to the finite TwoSeedCore certificate. -/
namespace SeedForestCoreBridge

open scoped BigOperators

private def core : Finset ℕ := {3, 5, 7, 13, 127, 211, 421}

def side (P : Finset ℕ) (color : ℕ → Bool) (b : Bool) : Finset ℕ :=
  P.filter (fun p => color p = b)

def mass (S : Finset ℕ) : ℚ := ∏ p ∈ S, ((p : ℚ)+1)/(p : ℚ)

def cost (S : Finset ℕ) : ℕ := ∑ p ∈ S, (p+1).factorization 2

private def nameColor (b c d : Bool) (q : ℕ) : Bool :=
  if q = 3 ∨ q = 5 then false else if q = 7 ∨ q = 13 then !b else
    if q = 127 then !c else !d

/-- These exact masses and 2-adic costs derive from all seven primes individually. -/
private theorem named_packets (b c d : Bool) :
    let w := TwoSeedCore.colorRow b c d
    let f := nameColor b c d
    mass (side core f false) = (w.lowNum : ℚ)/w.lowDen ∧
    2/mass (side core f true) = (w.highNum : ℚ)/w.highDen ∧
    cost (side core f false) = w.firstCost := by
  cases b <;> cases c <;> cases d <;> decide +kernel

private theorem side_subset {P : Finset ℕ} {color : ℕ → Bool} (hcore : core ⊆ P)
    (h5 : color 5 = false) (h3 : color 3 = color 5) (h7 : color 7 = color 13)
    (h421 : color 421 = color 211) (label : Bool) :
    side core (nameColor (!(color 13)) (!(color 127)) (!(color 211))) label ⊆
      side P color label := by
  intro q hq
  obtain ⟨hqC, hqL⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_filter.mpr
  refine ⟨hcore hqC, ?_⟩
  have agree : color q = nameColor (!(color 13)) (!(color 127)) (!(color 211)) q := by
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [nameColor, h3, h5, h7, h421]
  exact agree.trans hqL

private theorem weight_one {p : ℕ} (hp : 0 < p) : 1 ≤ ((p : ℚ)+1)/(p : ℚ) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  apply (le_div_iff₀ hp').mpr
  linarith

private theorem mass_one {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p) : 1 ≤ mass S :=
  Finset.one_le_prod fun p hp => weight_one (hpos p hp)

private theorem mass_mono {S T : Finset ℕ} (hsub : S ⊆ T) (hpos : ∀ p ∈ T, 0 < p) :
    mass S ≤ mass T := by
  apply Finset.prod_le_prod_of_subset_of_one_le hsub
  · intro p hp
    exact zero_le_one.trans (weight_one (hpos p (hsub hp)))
  · intro p hp _
    exact weight_one (hpos p hp)

private theorem cost_mono {S T : Finset ℕ} (hsub : S ⊆ T) : cost S ≤ cost T :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem integer_scale {x k : ℕ}
    (hlo : 1 < (x : ℚ) / ((2^k : ℕ) : ℚ)) (hhi : (x : ℚ) / ((2^k : ℕ) : ℚ) < 2) :
    x.log2 = k := by
  have hy : 0 < ((2^k : ℕ) : ℚ) := by positivity
  have hl := (lt_div_iff₀ hy).mp hlo
  have hh := (div_lt_iff₀ hy).mp hhi
  have hlo' : 2^k ≤ x := by exact_mod_cast (show ((2^k : ℕ) : ℚ) ≤ x from by linarith)
  have hhi' : x < 2^(k+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact_mod_cast hh
  exact Nat.log2_eq_log_two.trans (Nat.log_eq_of_pow_le_of_lt_pow hlo' hhi')

/-- The actual weighted products for the two seed classes imply the exact certified
bounds. The premises `first` and `second` have the output form of
`SeedForestProducts.normalized_products`. The budget is the total 2-adic valuation. -/
theorem bounds_from_weights (P : Finset ℕ) (color : ℕ → Bool) (a k t : ℕ) (eps delta : ℚ)
    (hcore : ({3,5,7,13,127,211,421} : Finset ℕ) ⊆ P) (hpos : ∀ p ∈ P, 0 < p)
    (h5 : color 5 = false) (h3 : color 3 = color 5) (h7 : color 7 = color 13)
    (h421 : color 421 = color 211) (h13 : 3 ∣ a → color 13 = false)
    (heps : 0 < eps) (hdelta : 0 < delta)
    (first : (1+eps)*mass (side P color false) = ((53^t : ℕ) : ℚ)/((2^k : ℕ) : ℚ))
    (second : (1+delta)*((((53^t : ℕ) : ℚ)/((2^k : ℕ) : ℚ))*mass (side P color true)) = 2)
    (budget : k + cost (side P color false) ≤ a) (ha : a % 4 = 2) :
    (82 ≤ t ∧ 469 ≤ k ∧ 482 ≤ a) ∧ (3 ∣ a → 1948 ≤ t ∧ 11157 ≤ k ∧ 11178 ≤ a) := by
  let b := !(color 13)
  let c := !(color 127)
  let d := !(color 211)
  let w := TwoSeedCore.colorRow b c d
  let small := fun label => side core (nameColor b c d) label
  let big := fun label => side P color label
  let x : ℕ := 53^t
  let X : ℚ := (x : ℚ)/((2^k : ℕ) : ℚ)
  have sub (j : Bool) : small j ⊆ big j := side_subset hcore h5 h3 h7 h421 j
  have pos (j : Bool) : ∀ p ∈ big j, 0 < p := fun p hp => hpos p (Finset.mem_filter.mp hp).1
  have one (j : Bool) : 1 ≤ mass (small j) := mass_one (fun p hp => pos j p (sub j hp))
  have mono (j : Bool) : mass (small j) ≤ mass (big j) := mass_mono (sub j) (pos j)
  have h := SeedForestProducts.normalized_interval (X := X) (one false) (one true)
    (mono false) (mono true) heps hdelta first second
  have lowX : 1 < X := (one false).trans_lt h.1
  have highX : X < 2 := by
    have hle : (2 : ℚ)/mass (small true) ≤ 2 :=
      (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one true))).mpr (by linarith [one true])
    exact h.2.trans_le hle
  have scale : x.log2 = k := integer_scale lowX highX
  obtain ⟨hLow,hHigh,hCost⟩ := named_packets b c d
  obtain ⟨allRows, thirteenRows, ld, hd, _⟩ := TwoSeedCore.colorRow_spec b c d
  have fits : TwoSeedCore.Fits w x (2^x.log2) := by
    rw [scale]
    apply (TwoSeedCore.fits_iff_rat w x (2^k) (by positivity) ld hd).mpr
    exact ⟨hLow ▸ h.1, hHigh ▸ h.2⟩
  have cst : w.firstCost ≤ cost (big false) := hCost ▸ cost_mono (sub false)
  have money : x.log2 + w.firstCost ≤ a := by rw [scale]; exact (Nat.add_le_add_left cst k).trans budget
  constructor
  · have ans := TwoSeedCore.core_bound (t := t) (a := a) (w := w) allRows fits money ha
    exact ⟨ans.1, scale ▸ ans.2.1, ans.2.2⟩
  · intro hd3
    have hb : b = true := by simp [b, h13 hd3]
    have ans := TwoSeedCore.core_bound_three (t := t) (a := a) (w := w) (thirteenRows hb) fits money ha hd3
    exact ⟨ans.1, scale ▸ ans.2.1, ans.2.2⟩

/-- Read every known edge directly from the unique-supplier and coloring specifications.
The seeds are `U` (false) and `V` (true), as in `SeedForestSuppliers.value`. -/
theorem labels_from_suppliers (P : Finset ℕ) (U V : ℕ) (supplier : ℕ → Bool ⊕ ℕ)
    (color : ℕ → Bool) (hcore : ({3,5,7,13,127,211,421} : Finset ℕ) ⊆ P)
    (spec : ∀ q ∈ P, SeedForestSuppliers.Supplies P U V q (supplier q))
    (coloring : SeedForestColor.IsColoring P supplier color) (h5U : 5 ∣ U) :
    color 5 = false ∧ color 3 = color 5 ∧ color 7 = color 13 ∧ color 421 = color 211 ∧
      (13 ∣ U → color 13 = false) := by
  have root (q : ℕ) (hq : q ∈ P) (hd : q ∣ U) : color q = false := by
    have slot : Sum.inl false ∈ SeedForestSuppliers.slots P := Finset.mem_insert_self _ _
    have hit := ((spec q hq).2.2.1 (Sum.inl false) slot).mp hd
    exact coloring.1 q hq false hit.symm
  have edge (q p : ℕ) (hq : q ∈ P) (hp : p ∈ P) (hd : q ∣ p+1) : color q = color p := by
    have slot : Sum.inr p ∈ SeedForestSuppliers.slots P := by
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
    have hit := ((spec q hq).2.2.1 (Sum.inr p) slot).mp hd
    exact coloring.2 q hq p hit.symm
  exact ⟨root 5 (hcore (by decide)) h5U, edge 3 5 (hcore (by decide)) (hcore (by decide)) (by decide),
    edge 7 13 (hcore (by decide)) (hcore (by decide)) (by decide),
    (edge 211 421 (hcore (by decide)) (hcore (by decide)) (by decide)).symm,
    root 13 (hcore (by decide))⟩

private theorem seed_dvd {a L r m : ℕ} (h : a % L = r) (period : (2 : ZMod m)^L = 1)
    (zero : (2 : ZMod m)^r + 1 = 0) : m ∣ (2^a + 1 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have eqn : a = L*(a/L)+r := by simpa only [h] using (Nat.div_add_mod a L).symm
  rw [eqn, pow_add, pow_mul, period, one_pow, one_mul]
  exact zero

/-- Raw product identities for the two colored components now suffice. All seven
factors, the seed orientation, the row table, the strict inequalities, the
integer normalization, and the finite lower-bound calculation are discharged here. -/
theorem bounds_from_component_products (P : Finset ℕ) (supplier : ℕ → Bool ⊕ ℕ)
    (color : ℕ → Bool) (a e kU kV tU tV : ℕ)
    (hcore : ({3,5,7,13,127,211,421} : Finset ℕ) ⊆ P) (hpos : ∀ p ∈ P, 0 < p)
    (spec : ∀ q ∈ P, SeedForestSuppliers.Supplies P (2^a+1) ((53^e+1)/2) q (supplier q))
    (coloring : SeedForestColor.IsColoring P supplier color) (ha : a % 4 = 2)
    (hK : a = kU+kV) (hT : e = tU+tV) (hU : kU = cost (side P color false))
    (u : ((2 : ℚ)^a+1)*mass (side P color false) = (2 : ℚ)^kU*(53 : ℚ)^tU)
    (v : ((53 : ℚ)^e+1)*mass (side P color true) = 2*(2 : ℚ)^kV*(53 : ℚ)^tV) :
    (82 ≤ tU ∧ 469 ≤ kV ∧ 482 ≤ a) ∧
      (3 ∣ a → 1948 ≤ tU ∧ 11157 ≤ kV ∧ 11178 ≤ a) := by
  have h5seed : 5 ∣ 2^a+1 := seed_dvd ha (by decide +kernel) (by decide +kernel)
  obtain ⟨h5,h3,h7,h421,h13⟩ := labels_from_suppliers P _ _ supplier color hcore spec coloring h5seed
  have h13' (hd : 3 ∣ a) : color 13 = false := h13 (seed_dvd (L := 12) (r := 6)
    (by omega) (by decide +kernel) (by decide +kernel))
  rw [hK, pow_add] at u
  rw [hT, pow_add] at v
  obtain ⟨left,right⟩ := SeedForestProducts.normalized_products
    (D := (2 : ℚ)^kU) (B := (2 : ℚ)^kV) (H := (53 : ℚ)^tU) (J := (53 : ℚ)^tV)
    (by positivity) (by positivity) (by positivity) (by positivity) u v
  apply bounds_from_weights P color a kV tU (1/((2 : ℚ)^kU*2^kV))
    (1/((53 : ℚ)^tU*53^tV)) hcore hpos h5 h3 h7 h421 h13' (by positivity) (by positivity)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using left
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using right
  · omega
  · exact ha

end SeedForestCoreBridge
