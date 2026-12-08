import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t4607 := AffineClosure.negative t3355 l3355
def l4607 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4608 := AffineClosure.positive t4607 l4607
def l4608 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4650 := AffineClosure.negative t4608 l4608
def l4650 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5114 := AffineClosure.negative t4650 l4650
def l5114 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5118 := AffineClosure.negative t5114 l5114
def l5118 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1]
def t5142 := AffineClosure.negative t5118 l5118
def l5142 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5156 := AffineClosure.negative t5142 l5142
def l5156 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,-1,1,1,1]
def t5157 := AffineClosure.positive t5156 l5156
def l5157 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t5289 := AffineClosure.negative t5157 l5157
def l5289 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t5290 := AffineClosure.positive t5289 l5289
def l5290 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5304 := AffineClosure.negative t5290 l5290
def l5304 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5305 := AffineClosure.positive t5304 l5304
def l5305 : Linear 13 := ![1,1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5306 := AffineClosure.positive t5305 l5305
def l5306 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5307 := AffineClosure.positive t5306 l5306
def l5307 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t5308 := AffineClosure.positive t5307 l5307
def l5308 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5309 := AffineClosure.positive t5308 l5308
def t5310 := AffineClosure.negative t5308 l5308
def l5310 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t5311 := AffineClosure.positive t5310 l5310
def t5312 := AffineClosure.negative t5310 l5310
def l5312 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5313 := AffineClosure.positive t5312 l5312
def t5314 := AffineClosure.negative t5312 l5312
def t5315 := AffineClosure.negative t5307 l5307
def t5316 := AffineClosure.negative t5306 l5306
def l5316 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t5317 := AffineClosure.positive t5316 l5316
def l5317 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t5318 := AffineClosure.positive t5317 l5317
def t5319 := AffineClosure.negative t5317 l5317
def t5320 := AffineClosure.negative t5316 l5316
def l5320 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t5321 := AffineClosure.positive t5320 l5320
def l5321 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5322 := AffineClosure.positive t5321 l5321
def t5323 := AffineClosure.negative t5321 l5321
def l5323 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5324 := AffineClosure.positive t5323 l5323
def t5325 := AffineClosure.negative t5323 l5323
def t5326 := AffineClosure.negative t5320 l5320
def t5327 := AffineClosure.negative t5305 l5305
def l5327 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5328 := AffineClosure.positive t5327 l5327
def t5329 := AffineClosure.negative t5327 l5327
def l5329 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5330 := AffineClosure.positive t5329 l5329
def l5330 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t5331 := AffineClosure.positive t5330 l5330
def t5332 := AffineClosure.negative t5330 l5330
def l5332 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t5333 := AffineClosure.positive t5332 l5332
def t5334 := AffineClosure.negative t5332 l5332
def l5334 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t5335 := AffineClosure.positive t5334 l5334
def t5336 := AffineClosure.negative t5334 l5334
def l5336 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5337 := AffineClosure.positive t5336 l5336
def t5338 := AffineClosure.negative t5336 l5336
def t5339 := AffineClosure.negative t5329 l5329
def l5339 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5340 := AffineClosure.positive t5339 l5339
def l5340 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t5341 := AffineClosure.positive t5340 l5340
def t5342 := AffineClosure.negative t5340 l5340
def l5342 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5343 := AffineClosure.positive t5342 l5342
def t5344 := AffineClosure.negative t5342 l5342
def l5344 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5345 := AffineClosure.positive t5344 l5344
def t5346 := AffineClosure.negative t5344 l5344
def l5346 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t5347 := AffineClosure.positive t5346 l5346
def t5348 := AffineClosure.negative t5346 l5346
def l5348 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t5349 := AffineClosure.positive t5348 l5348
def l5349 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5350 := AffineClosure.positive t5349 l5349
def t5351 := AffineClosure.negative t5349 l5349
def l5351 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t5352 := AffineClosure.positive t5351 l5351
def t5353 := AffineClosure.negative t5351 l5351
def l5353 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5354 := AffineClosure.positive t5353 l5353
def t5355 := AffineClosure.negative t5353 l5353
def l5355 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t5356 := AffineClosure.positive t5355 l5355
def t5357 := AffineClosure.negative t5355 l5355
def l5357 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,1,-1]
def t5358 := AffineClosure.positive t5357 l5357
def l5358 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,-1,1,1,1]
def t5359 := AffineClosure.positive t5358 l5358
def t5360 := AffineClosure.negative t5358 l5358
def l5360 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,-1,-1,1,1,1,-1]
def t5361 := AffineClosure.positive t5360 l5360
def l5361 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,-1]
def t5362 := AffineClosure.positive t5361 l5361
def l5362 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t5363 := AffineClosure.positive t5362 l5362
def l5363 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,-1,1,1,-1,1]
def t5364 := AffineClosure.positive t5363 l5363
def t5365 := AffineClosure.negative t5363 l5363
def l5365 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t5366 := AffineClosure.positive t5365 l5365
def l5366 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t5367 := AffineClosure.positive t5366 l5366
def t5368 := AffineClosure.negative t5366 l5366
def l5368 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5369 := AffineClosure.positive t5368 l5368
def l5369 : Linear 13 := ![-1,1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t5370 := AffineClosure.positive t5369 l5369
def t5371 := AffineClosure.negative t5369 l5369
def l5371 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,-1,1,1]
def t5372 := AffineClosure.positive t5371 l5371
def t5373 := AffineClosure.negative t5371 l5371
def l5373 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t5374 := AffineClosure.positive t5373 l5373
def t5375 := AffineClosure.negative t5373 l5373
def l5375 : Linear 13 := ![-1,-1,1,-1,1,-1,-1,-1,1,-1,1,1,1]
def t5376 := AffineClosure.positive t5375 l5375
def l5376 : Linear 13 := ![1,-1,-1,-1,-1,-1,-1,1,1,1,1,-1,1]
def t5377 := AffineClosure.positive t5376 l5376
def l5377 : Linear 13 := ![-1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t5378 := AffineClosure.positive t5377 l5377
def t5379 := AffineClosure.negative t5377 l5377
def l5379 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,-1]
def t5380 := AffineClosure.positive t5379 l5379
def t5381 := AffineClosure.negative t5379 l5379
def l5381 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5382 := AffineClosure.positive t5381 l5381
def l5382 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,-1,1,-1]
def t5383 := AffineClosure.positive t5382 l5382
def l5383 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t5384 := AffineClosure.positive t5383 l5383
def l5384 : Linear 13 := ![-1,-1,1,-1,1,-1,-1,-1,1,-1,1,1,-1]
def t5385 := AffineClosure.positive t5384 l5384
def l5385 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t5386 := AffineClosure.positive t5385 l5385
def t5387 := AffineClosure.negative t5385 l5385
def l5387 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5388 := AffineClosure.positive t5387 l5387
def l5388 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t5389 := AffineClosure.positive t5388 l5388
def t5390 := AffineClosure.negative t5388 l5388
def l5390 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t5391 := AffineClosure.positive t5390 l5390
def t5392 := AffineClosure.negative t5390 l5390
def t5393 := AffineClosure.negative t5387 l5387
def t5394 := AffineClosure.negative t5384 l5384
def t5395 := AffineClosure.negative t5383 l5383
def t5396 := AffineClosure.negative t5382 l5382
def t5397 := AffineClosure.negative t5381 l5381
def t5398 := AffineClosure.negative t5376 l5376
def t5399 := AffineClosure.negative t5375 l5375
def t5400 := AffineClosure.negative t5368 l5368
def t5401 := AffineClosure.negative t5365 l5365
def t5402 := AffineClosure.negative t5362 l5362
def t5403 := AffineClosure.negative t5361 l5361
def t5404 := AffineClosure.negative t5360 l5360
def t5405 := AffineClosure.negative t5357 l5357
def t5406 := AffineClosure.negative t5348 l5348
def t5407 := AffineClosure.negative t5339 l5339
def l5407 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5408 := AffineClosure.positive t5407 l5407
def t5409 := AffineClosure.negative t5407 l5407
end W113Vega13.C08

namespace W113Vega13.C08.N5309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x74d9585a0eeb030e5dd59b2,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x2165d724f26ef32b8e57e54a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x576ae2cc69896b5eca120f4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x2d52e843a583c68c2de44b2,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x4e870c1b47545ff0e391a1a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x15ecaeda146493a6b5d42b70,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x180db7051ee073ee68298c62,0x110010001112,[.raw 2 0x35f7f57 16 0x13e0130012f06013b0132012d020c08]⟩,⟨2,0xfe4ca3ac1b7001af54b5c8,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x3c1aaa7fdc9fabd062fd06c,0x1112010000011,[.raw 2 0x15f7ff5 14 0x135020c04013b01380137020608]⟩,⟨2,0x915243251b5b20aebcda248,0x10210101100,[.raw 2 0x3df775f 12 0x13202013c0133012d020c08]⟩,⟨2,0x10f14752488aeb39199e5dfc,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x2852351e72f6e7a5a3b1d9c,0x10210100100,[.raw 2 0x3df77df 27 0x139020f3e0f3c053b053505310f2d041d02180211020e14031417]⟩,⟨2,0x55353fdd267a9d95d466260,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩,⟨2,0x937571ffcf6a70716ec3870,0x1101001210011,[.raw 2 0x177ddf5 23 0x53e0f3b05350a300a2304130211020e020d1913013202]⟩,⟨2,0x2cbd4bd963c550c4712e60f8,0x110201010001,[.raw 2 0x35fddfd 18 0x13e013b01390138012d0a013c0133013106]⟩,⟨2,0x6a95656fb5f5e7b9cccbf7c,0x1101201010011,[.raw 2 0x177ddf5 12 0x13c0133012d020c08013202]⟩,⟨2,0x16a7b631c7ef4973b6f35676,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x3d55f5d6d8a70d611fc712e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x7307dd749be2575e81a2b8e,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1a1d280c1b0fd868d6b45c,0x110121001110,[.raw 2 0x35ddf57 10 0x13d02013b0137013606]⟩,⟨2,0x947797514b00af27a46ad5e,0x1001010101112,[.raw 2 0x1f77757 37 0x2d3e323c2d3b5a37193514341931022b4623021a180e1e036419013e013b01390138012d0a]⟩,⟨2,0xda88ed85a6b646172f0a242,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0137013606013d02]⟩,⟨2,0x452f154d978a86bb93c965c,0x1001001110012,[.raw 2 0x1f7d5f7 42 0x13b0207b63e12ae3a0f853827a137148f360cc03505ee3464320bdc30512b38280ee21f04b016419e1b]⟩,⟨2,0x1d6520efe31613bf0a31862,0x1001010120001,[.raw 2 0x1f777fd 19 0x13b0137013606013d013c0138012e0206020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5309.length) := [(0x4b7e507e7ee8acc602f9252,6,42),(0x1b3d97ce4812518fc2d51a94,14,14),(0xac3b91b1ee6acbc996d8968,14,47),(0x162106d1e8f25b2ec013d96,15,60),(0x10b535b80cf9454b8c6a745e,15,62),(0x14d67c246c02263ab7c07d8c,16,60),(0x2b83489a30c71c5b654c107e,17,48),(0x239ecfa6397d8159f172c156,17,60),(0x18af3bf43ff4a811b50a576c,18,25),(0x68d53f112289030a64c8ef96,18,56),(0x2871034d8e10c91943ca0e5a,20,55),(0x1cbef9cd6fa7149cb7cceb2,20,57),(0x17948e2a4c7e545b427a1194,21,57),(0x28e50ef41825c660113fc2cc,22,62),(0x8743d4f3fea71bcc73fc5e0,23,53),(0xcf4c790e170579cc4a81740,24,25),(0x403faf36739861ab596ab08,24,59),(0x14571fa00f4cc62ec322c0b0,24,60),(0xce1a0b706f569628788f528,25,25),(0x10570c90e9164d8f7e5e51e,25,40),(0x60f42f232458809f0c19e5b0,25,44),(0x4a7ed6714b193c2af6a69a64,26,60),(0x14f428d772cc64ce9c8a1412,26,62),(0x713876d514500069ef63dcc,27,59),(0x7f015b1d9a2f7784926bfa2,27,62),(0x4a48b13f1704198ec84b546,28,57),(0xc88074625474b34d3fc507a,28,62),(0x9affa30568627f3b2ab4bd4,29,29),(0x4ba73db2e4b78387ab1a4ad8,29,45),(0x38c80dbeb4a3fcb997c1778,29,57),(0x6631e3a5e73249fe54d02a0,30,60),(0xfd23e25422a9183a0e28eb8,31,35),(0x614077f41edff832aee4832,31,53),(0x6a63e36ef80ecb01aaa7e88,31,62),(0x52c9cd03c30f34206b55e130,32,36),(0x3c81ea55aa09e0af5a5e6c2a,32,48),(0x53374f0abe6cad2ab2abb898,32,55),(0x592a1d8c29f21d850ff12606,33,62),(0x709bbedd834a2522fceb59a,35,43),(0x17c3192cdf0dd4e4c0048fd,38,53),(0xfe02a3d754462aa698b4453,38,55),(0x4f70dcca99a8559ac8b2e82,38,59),(0x29715cbd6b899b21ff26eba,38,60),(0x11c4775ecbdb05508a706f15,38,62),(0x66c4a9fd1e915c0e2a9c4b,40,43),(0x1c20291f3fca4d348f3a12f,40,45),(0x2723d3c03594bb77df0ca1,40,55),(0x119de2c8faf068914d22145,40,57),(0x387fd55cab08853e0d6b5d,40,62),(0x4e82e473835f3d4a2b59c27,41,45),(0x132eb7983ffb07404bd5219,41,55),(0x4284d7fa763b1133df7e873,41,59),(0x27c8e40d57488019ac9dde2,42,47),(0x57cc4c19a27a71868c04206,42,56),(0x57b9256768379a61d15a329,42,59),(0xb17d97a4d822ae4ceca6425,42,60),(0x9ec8a7b5a48581d71c18736,42,62),(0x2808d286d8d1c1a6fe6910,43,43),(0x5640cab5eec64f1eecec37,43,44),(0x26148d7b6058f4fe01370f,43,50),(0x395b73dddaf6ce017a840ce,43,54),(0x1f74c5f0efb4b5c1ebd1e00,43,55),(0xa2be87cf1869ac192ebda,43,59),(0x7bf8e30b42bec0323601265,43,62),(0x6e9a710cd75fa1931b488bb4,45,59),(0x4d4068edca420f18a219e0c8,47,47),(0x8bc871d4bc129962bd23a5be,57,57),(0x8f95fe6bc36806945c2d6ce,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5309

namespace W113Vega13.C08.N5311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x88a858dd7a225ca443cda4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x14e8ed37032f9796963bdf0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x3db2da4742e773540cf9cae,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x18280232caf9721b2b9961e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x643927f2296646eede6434,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x2fefae45fa49d69ab46b3aa,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x36352bacaa1cee77e9f31fe,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x1a07eab216b8d46acd08610,0x10210100100,[.raw 2 0x3df77df 27 0x13902143f0f3c05370a35052c061d041902140211060e1e031917]⟩,⟨2,0x4d1bae6ab181f7f0dacb14,0x1101001210011,[.raw 2 0x177ddf5 27 0x53f0a3b05350530052e0a230219021302110210020e1417013202]⟩,⟨2,0xd09b4c56977b3b7d4f01424,0x110201010001,[.raw 2 0x35fddfd 19 0x13f0139012e06013d013c013b01350231020b]⟩,⟨2,0x2008bd8bd0221661053c3a,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x231f6e1b941a8bce438bdfe,0x110101021110,[.raw 2 0x35ddf57 19 0x13d013c0138012e0206020b013b0137013606]⟩,⟨2,0x25672fed443d921dae17c22,0x1002100110100,[.raw 2 0x1fdf5df 10 0x13e020c040133020304]⟩,⟨2,0x507ade3de6dc4e5ee7f00a,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x20a262bbfb417d3358f190c,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0xccc5bb1dd06fe0f564ceec,0x121010000011,[.raw 2 0x3777ff5 14 0x13502013b01380132020c02060a]⟩,⟨2,0x28317e6971712b740e5a176,0x112010000011,[.raw 2 0x35f7ff5 12 0x13502013b01380131020608]⟩,⟨2,0x9f07d012cf2898f07c37de,0x110011001211,[.raw 2 0x35f5f75 14 0x13f013d012f022308013e020c04]⟩,⟨2,0x248f2e7f7d87d206c77774,0x121010001011,[.raw 2 0x3777f75 16 0x135020304013b01390138020c02060a]⟩,⟨2,0x569a9f42ac5ebf1977e64ba,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0137013606013d02]⟩,⟨2,0xfce133e7c95203a578d56a,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x11f3b2a65688268f0ac24bc,0x1001010120001,[.raw 2 0x1f777fd 19 0x13b0137013606013d013c0138012e0206020b]⟩,⟨2,0x18220f47abb50f85190d0e4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x694aafd6ed8a37b216506a,0x1201000110001,[.raw 2 0x1f7f5fd 14 0x13f013e01350223020c0a013d02]⟩,⟨2,0x17f8194b49958ed00c2cc04,0x1101000210001,[.raw 2 0x177fdfd 18 0x13f013e01350223020c0a013d013b013206]⟩,⟨2,0xa934a47c096489e7a8237c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x2f3c5e7770541b6ac2d5646,0x1001010101112,[.raw 2 0x1f77757 33 0x233f233c053b283714350a2f3223021f06190a160c0e0a033719013f0139012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5311.length) := [(0x184d091de6ad92def38675c,3,40),(0x5ca61d085e3d729bbacf4ac,6,42),(0x12c5a1578d1885a6a8095f6a,13,53),(0x10352c52e76bcdfed2d60b94,13,63),(0x2d14c1afae28da8bf46a0f4,14,14),(0x317f6e40626a65f6965b90e,14,52),(0x9091011556be5e2f2cf82f8,14,53),(0x981c65661cea6f9eed00004,14,59),(0x114c027c2e2abd489b1cd286,14,63),(0x6712903218ba40341bfe10c,15,35),(0x7c445cea72ac1463ca1c07a,16,60),(0xfdcd00b22b52483d66c1178,17,60),(0xd0eab8cc7a9fdce0694dc06,18,56),(0x4d90ca67bbd71b10507d4e6,18,60),(0x6e71cf3b7cdd28afb3297cc,19,60),(0x1ab9a91ea8b773a9fbc2b54,20,20),(0x83920b45664f676dcf91b5c,21,63),(0x5e6cdb40e7a3fbec04cb9da,22,47),(0x62a16395ce7dfc2fb441a34,24,25),(0x17ab2dbf64d187b9d47eb34,24,35),(0x521020263c2982478ff8b3a,24,60),(0x548de31a5573513cef98d7c,25,25),(0x1a8c705720c78151c9a6108,25,29),(0x7f07242176882d35f07f3c,25,38),(0x15ddcc74e7ee6a0ef654d830,25,44),(0x391dee7d216d40abb691d04,25,60),(0x61af6a372f5046370433082,25,62),(0x2b1beebc862b29d24714de8,26,35),(0x1fa0d6b42d83034050ce7ae,26,60),(0x5ce1d25edaf587edd6bf400,27,59),(0x39468729262372954edaba4,28,63),(0xfd9c2e98e89d252ee88e88,29,29),(0xc8258b08da5c0125c107b84,29,45),(0x24973b0ca6cb66c213c0baa,29,59),(0x3ca8a07f96d015db4cfbba4,29,63),(0x68f09180d87cc47d7827fa0,30,32),(0xcfad0f3ec60e3187ff343c0,31,35),(0x7043f44c376ab95e8f5e0ea,31,53),(0x5fed5b11d6fd28934a02870,32,55),(0x1527e6b90f9c022558a5160,32,57),(0x5161fe9f0190843ae9e5bc4,32,63),(0xe6209b9a0ac30b3f4306e62,33,63),(0x216b1782b36cb4e2b254dfa,35,38),(0x75bc274a14d30b3b8041c8e,35,43),(0x26022685f30ac1e6e72446a,38,53),(0x35542e9f81c29ec2b820307,38,55),(0x209fea41dd7f34a8acde77b,38,59),(0x444930ea290f33c26265a2,38,60),(0x4a355a6e2638f6df37280cf,38,63),(0x85376667f4c7b7e9f8b51d,41,63),(0xd57c7aa4dec680379e2aa0,42,47),(0x1de7c2a2fc56f3517cc7082,42,56),(0x4a9abdf2763b3625da0559,43,44),(0x371d83d1f3aee9f3967aa29,43,53),(0x1250e6a0219ddcb94b72122,43,55),(0x1d97cad2fe8aea49afd200e,43,57),(0x202a70d60a67eb4fcaec777,43,59),(0x61b4124c614ac3dc1a97e4,43,62),(0x7eecc1f266934e42d897b09,43,63),(0x54452a8d5bc66d802b8d518,47,58),(0x111911cee8bc35c96721a42e,48,48),(0x2576d7c8594b2af2ac50744,50,50),(0x153313b656a51d46b98785d1,57,57),(0x2fcc83e6cfaab12577b5f43,58,58),(0x11acec6912a719ece521002,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5311

namespace W113Vega13.C08.N5313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x30e04ee56a24af68,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x27b3253cd1d7778,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0xe25c88d95fc370c,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13202013b020b04]⟩,⟨2,0xb36212c6d0fc4f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x145e856e0bd9aecc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xd72ae189d7660c,0x10210100100,[.raw 2 0x3df77df 19 0x13902013d013c013b0135022d040c0403020f]⟩,⟨2,0x156ae4e53078bdf4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x9ebdfb7d90396f8,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x430058cd7da0ee4,0x1101001210011,[.raw 2 0x177ddf5 8 0x13b020b04013202]⟩,⟨2,0xa29e217089361dc,0x110010001112,[.raw 2 0x35f7f57 21 0x240013d013c013b0135020b013b0132012d020c08]⟩,⟨2,0x809a2a08ac7e684,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1c8bae74e0afe9c,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x3411527e9c6ab4c4,0x110010001211,[.raw 2 0x35f7f75 19 0x240013d013c013b0135020b013e020c020606]⟩,⟨2,0x87b97c54b9ef6b4,0x110101021100,[.raw 2 0x35ddf5f 30 0x138020604323c19364b35012b012932220a1a321914180a160a1301c817]⟩,⟨2,0x1fbe977caf70f674,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x2293a839ac898690,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0137013606013d02]⟩,⟨2,0x563d06899335418,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x110fd51f5edea0c,0x1001010120011,[.raw 2 0x1f777f5 30 0x323c19364b35012b012932220a1a321914180a160a1301c8170138020604]⟩,⟨2,0x5043aa086c717c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x35745fe424d4994,0x1001010101102,[.raw 2 0x1f7775f 12 0x140013b013106012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5313.length) := [(0x9e98bae58f8bfa1c,3,13),(0xff4a31e439f79b0,3,15),(0x32f27113c0123698,3,24),(0xd9ccc10543b1a980,3,26),(0x8a33ee3abcaffc3c,3,27),(0x840eab02a229c2a4,3,31),(0x125d31fdac1b3676,3,38),(0xd8b239b7dc7d804,3,40),(0x6feeac98437810a,3,41),(0x3a287bf48deb250,3,42),(0xc24e9ccbe475058,3,43),(0x4c831b9c78012610,6,30),(0xc01d6e91126a2c74,6,53),(0x16ff1c1be9625048,6,61),(0x19832bebb84fc4ea8,6,63),(0x2aaa15c70bdf74a8,12,12),(0x6808916a8c215ce8,12,47),(0x10f0f06f549afdc0,24,56),(0xba005b30b15a08a0,24,59),(0x3d72d6d6251cd30,25,25),(0x9b73297ad112578,25,35),(0x31da929ecd592904,25,50),(0x2eeb37656e466c78,25,56),(0x92b68d9c71490dc4,25,59),(0x2dc5120c5753c5d8,25,62),(0x14050d20263fb1a0,29,29),(0x50e216a93bd00a10,29,45),(0x29a2f1e595598e70,30,55),(0x18850db34174add4,30,60),(0x4f9f51a394c06908,31,53),(0x39b40e8f94b285c,32,60),(0x21f5c35afd63e9ac0,35,36),(0x46d6125396ae54c,35,43),(0x592834cc8ddacb30,35,55),(0x11c937a1ea78338da,35,60),(0x14884930b7a60b968,36,36),(0xcf78aeda15b2fffc,36,50),(0x471cd2581116b2ec,36,53),(0x231ede0fe0f0adb3c,36,59),(0xeb0f8c2948b67800,36,64),(0x3dbc566f201f1bc,38,56),(0x316751a4fca01a2,40,56),(0x3dc5d9b49a2cc5,42,60),(0x448815777d688d6,43,44),(0xd2e2f7a3c6c9be,43,50),(0x8084cc507c780ac,43,53),(0xa030802ef7b31c4,43,54),(0x21631030dad36950,44,47),(0xf497c56a8afdefd4,44,56),(0x1fb2c0d85507c68a,44,57),(0xb488a3c10f486690,44,60),(0xa7883361e71b6f96,45,59),(0x57d5f5a1f2213e07,47,52),(0x1a3acb6803ec1c093,47,53),(0x71fb1e920654d3db,47,58),(0x471f27647afd3911,48,60),(0x11615ddd333700e39,50,50),(0x1030838059618bd9,50,57),(0x81e33d4205072a58,52,58),(0x12201f2b15a54c004,52,60),(0x16db23fa9124ddc0,53,58),(0x85e066382dae507e,53,59),(0xd33aa4990b9146d5,53,60),(0x435b5ef1e1214da2,54,59),(0x14c5e836954f2138,55,61),(0x87e61cdb1be9fce2,55,63),(0x9c60e139c4c49a14,57,60),(0x51950bc4ba726a7a,58,60),(0x1141dc80d85c1718a,58,61),(0x15f4dfd0fb6216a94,59,61),(0x7c1e8331594daa82,60,62),(0x2e1a6948b9884d4e,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5313

namespace W113Vega13.C08.N5314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3403d,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,92864,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,21778,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,79474,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,72716,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,723,0x1101001210011,[.raw 2 0x177ddf5 8 0x13b020b04013202]⟩,⟨2,0x2332d,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0137013606013d02]⟩,⟨2,0x1c868,0x110121001110,[.raw 2 0x35ddf57 10 0x13d02013b0137013606]⟩,⟨2,4042,0x1101201011011,[.raw 2 0x177dd75 19 0x13d013c013b0135022d040c0403020f013902]⟩,⟨2,0x1d218,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x18d8e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,30358,0x1121001011011,[.raw 2 0x177dd75 10 0x12e020c020306013902]⟩,⟨2,2885,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5314.length) := [(3250,0,0),(6991,0,1),(7005,0,2),(5969,0,3),(4514,0,4),(5634,0,5),(6775,0,6),(6048,0,7),(7438,0,8),(6153,0,9),(6880,0,10),(3976,0,11),(5388,0,12),(2973,1,1),(5824,1,2),(6054,1,3),(6113,1,4),(5539,1,5),(5674,1,6),(5887,1,7),(5713,1,8),(6802,1,9),(6917,1,10),(4287,1,11),(6311,1,12),(3027,2,2),(6022,2,3),(5847,2,4),(5325,2,5),(5990,2,6),(5727,2,7),(6025,2,8),(6484,2,9),(6599,2,10),(5333,2,11),(6281,2,12),(2999,3,3),(5920,3,4),(6017,3,5),(0x3795e1,3,6),(6028,3,7),(6026,3,8),(6047,3,9),(6050,3,10),(6064,3,11),(6037,3,12),(0x18f9a,3,17),(0x18ed4,3,23),(0x1639fa,3,24),(0xa9f59,3,26),(0x75a93,3,27),(0xbbeef,3,33),(0x19d96,3,41),(0x47e55,3,45),(0x6192a,3,46),(0xafe0b,3,48),(0x10b8ad,3,61),(3483,4,4),(7624,4,5),(5551,4,6),(6452,4,7),(5184,4,8),(5077,4,9),(4450,4,10),(7154,4,11),(5582,4,12),(3246,5,5),(4743,5,6),(6082,5,7),(4094,5,8),(5893,5,9),(4502,5,10),(7982,5,11),(6974,5,12),(3216,6,6),(5567,6,7),(6919,6,8),(6100,6,9),(6519,6,10),(6479,6,11),(6141,6,12),(0x6e853b,6,53),(26122,6,58),(0x646c2,6,59),(0x2b5688,6,64),(3013,7,7),(5318,7,8),(6211,7,9),(5840,7,10),(6194,7,11),(6382,7,12),(3886,8,8),(6341,8,9),(7420,8,10),(5480,8,11),(5818,8,12),(3266,9,9),(6711,9,10),(4605,9,11),(6073,9,12),(3374,10,10),(5482,10,11),(6468,10,12),(3760,11,11),(4700,11,12),(2828,12,12),(0x1fe94,12,43),(0xab1ac,12,47),(0x2217c6,12,59),(0xcbf94,12,60),(0x348f6,14,64),(0x25003,16,60),(0x1d27f,18,56),(0x307b7,24,59),(0x194cf,25,58),(0x4307e,25,59),(5073,30,56),(9542,31,56),(0x6ce2a6,35,36),(0x25b085,35,55),(0x142ea5,35,56),(0x22b81a,35,60),(0x7c8d5,36,50),(0x60ab4,36,55),(0x271175,36,56),(754,43,43),(39910,43,50),(43701,43,53),(3745,43,54),(3557,43,58),(32787,43,59),(43716,43,64),(0x7144e,44,60),(0x19e13,45,58),(79759,45,59),(0xc51ee,45,64),(0x1d7489,47,53),(0xdc594,47,58),(0x6559e,47,64),(0x7c00a,49,60),(0xfa606,50,60),(0x3fc9c,51,56),(0x7720e,52,55),(0x2a57e,53,55),(0x11eac6,53,56),(0x11e8e4,53,60),(0x5e318,53,61),(0x2468b,55,56),(0xb9308,55,57),(0x5ff3e,55,64),(97388,56,58),(0x15b38a,56,59),(0x1af431,58,60),(0x1bde71,58,61),(82064,58,64),(59303,59,61),(0x1384c1,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42953,![1,-3,0,0,2,-2,-4,0,-1,3,0,-1,3]),(366,![1,15,11,0,-19,-17,-4,3,11,4,-29,40,25]),(109,![30,30,12,0,-34,-39,10,-5,35,22,30,-40,6]),(0x2d11b,![0,1,2,0,-2,1,0,2,-4,0,1,-1,2]),(1088,![1,-12,14,0,-16,21,25,-7,21,-15,-8,-10,-40]),(50,![21,3,33,0,-25,4,-3,2,-16,11,12,-40,16]),(1272,![4,40,8,0,-19,-26,-5,1,13,11,-3,11,17]),(1323,![40,-23,-23,0,34,-37,-21,-16,-20,12,-1,22,24]),(1484,![9,-22,40,0,-18,0,-1,-2,-12,-5,15,-18,35]),(2077,![10,-29,4,0,-15,-24,31,-14,40,-17,15,25,-16]),(1875,![0,1,0,0,3,2,0,-3,3,-4,-4,0,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5314

namespace W113Vega13.C08.N5315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x28a89e513f77e066f6,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x9c15426d12225e0366,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x1f7f13885a007dab914,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c01370136020608013302]⟩,⟨2,0x19f97e59930a5548824,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x33c5f3ac863041a7938,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x669eeb4ef06948d1c2,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x9d37fd5121ce4586c2,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xb12894a589dfb586d2,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1c3e8356ba8bf165a32,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c04012e020304]⟩,⟨2,0xa058fffbc322cf7e10,0x1101000210011,[.raw 2 0x177fdf5 17 0x13d013c013b0135040b020b0132020604]⟩,⟨2,0x1314b2ce77d1b1982c4,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1ca0620576c26d25956,0x211010000011,[.raw 2 0x3d77ff5 10 0x135020130020c020606]⟩,⟨2,0xd1084305c523c90856,0x1112011000011,[.raw 2 0x15f5ff5 12 0x133020c04013b0138013706]⟩,⟨2,0x3542f2f3b8ca46a012,0x110100011002,[.raw 2 0x35dfd7f 29 0x13d01380133022402030a053c053b053a0a370a23021f0419040e0f11]⟩,⟨2,0x3de9ca67cd3fcab1a6,0x110200010001,[.raw 2 0x35ffdfd 18 0x13d01380133022408013c01330131020608]⟩,⟨2,0x26779e0ef5e30fca670,0x110201010001,[.raw 2 0x35fddfd 18 0x13d01380133022402060a013c0133013106]⟩,⟨2,0x6f2512e9a20b505c34,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x18f85f68c1d2ea52a9e,0x110110000112,[.raw 2 0x35d7fd7 27 0x143c14391435142d012b081f021b0a10080e2d13013d0206020306]⟩,⟨2,0xfb5b46892538193178,0x110110001112,[.raw 2 0x35d7f57 34 0x323841370196356434082b019a1f141d0e1c0e1b221a22185e10049719013d020604]⟩,⟨2,0x18632f10be62f01b696,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x14ccb0951c0c3f604,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x26c3e801680244241c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2bb595510d16f330de,0x1001000111002,[.raw 2 0x1f7f57f 29 0x13d020304193c0d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x55dcffa7ac712d308a,0x1001001111002,[.raw 2 0x1f7d57f 27 0x13d0206020306143c14391435142d012b081f021b0a10080e2d13]⟩,⟨2,0x4138a93b434333b5be,0x10210100100,[.raw 2 0x3df77df 14 0x13902013c0133012d020c02030a]⟩,⟨2,0x34f91f5363d29d058b4,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13d02022901260a210a1f421e0a1a0a160a1101a511]⟩,⟨2,0x152ff1872f77764d8e2,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13d0206047d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5315.length) := [(0xc7c590d19b872080920,3,13),(0x207abc5da46693f5efc,3,38),(0x1132657aa895645e9c2,3,40),(0x8b75107078f58a46fa,3,41),(0x4b56819d8bbecbb5816,3,43),(0x6d7a6fe5536d9e5b32,6,41),(0x63acef0cd149242646,6,42),(0xd4740f5a7152ad2156,12,43),(0x1d9be1a1c0c9f47c81c,13,25),(0x540347d3b52e2f0168c,13,53),(0x315c711986244a2044c,14,52),(0x46d6aa07c2cb880a7d6,14,58),(0x33ba6f741e771515aa,15,60),(0x6fa3d60d9a60369a24a,16,56),(0x93d582896149e401ac2,16,60),(0x11ffb84b9cce4f031e0,16,61),(0xd8b137a21210c43d18,17,60),(0x87612f39b15c71c6c02,18,56),(0x575f01a42ab55ed34c4,18,60),(0xd238976ebc2a49c3e6,18,61),(0x418eb1e9d3d90ed5ab2,19,56),(0x613dac41869f2fdb1fa,19,60),(0x675116ea1ccadfd47f8,20,55),(0x12e2470d53eab488310,20,60),(0x57c29d68ad66bcbfb6c,23,61),(0x429a9fa66213986ecd6,24,60),(0x12ca71046bd4c51b38c,25,25),(0x35c9982fac44d1af8c,25,38),(0x2290bde31dcd708c028,25,44),(0x16464246a77c9c835ea,25,54),(0x1341fc902d5675f0052,26,60),(0x25300bfdf48748b7142,28,60),(0x70f864bc5bb76979cc,29,31),(0x42e5c2ba860f0b46e2e,29,45),(0x554942522a6847048a,29,47),(0x2319007cd99c57100,29,51),(0x31a7d154f4478b47fe2,30,55),(0x9cddeab914f4986958,30,56),(0x1161939dfaebc96da0c,30,60),(0x2364f46d4b43751070a,30,61),(0x2e5bcc2ecbf6a1c572c,31,46),(0x418e4b4a24accf6f742,31,56),(0x231bac8666f8dd1015a4,32,36),(0x5591559c563702655dc,32,44),(0x246d21f99a776b7f952,32,55),(0xe4b16da8728741910e,33,45),(0x1a6e098735a818f988a,36,43),(0x8d64b1b14f92857ccb0,36,47),(0x24818e27507417f2be,40,61),(0x2c12fb2b2649edc5a9,42,60),(0x11e5af57e642e36613a,42,61),(0x2a0a8121ab6d8e2a39,43,44),(0x3f6c66a84916720767,43,45),(0x1d774a06c15483d59b0,43,61),(0x462fdc25f4dd544ebad,44,44),(0x9cff9e6195c395ae962,45,45),(0x4147c1341b975dd737d,45,59),(0x3233818ff8c3a3aabcd,46,53),(0x3f742cc9caa0c728334,47,58),(0x31419f49809da7c0db6,54,54),(0x3a5faa88260ae9edd5f,54,61),(0x169cf3916386ca83319,55,55),(0x23f8040f7bdabf5d5e9,55,57),(0xa6e1d5cb18d139478a9,57,57),(0x1f2ec6d8a8843335802,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5315

namespace W113Vega13.C08.N5318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x7be8bd13616410f974d883c,0x1001201111000,[.raw 2 0x1f7d57f 21 0x13e0214351430142f012b50240a1b0a10080e4111]⟩,⟨2,0x6521c0cdc033aa5fed02e3a,0x1002101111000,[.raw 2 0x1fdd57f 24 0x13e02193869353730372f012a0a200a1b141a200e01b913]⟩,⟨2,0x2138871abd11964077c68b2c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x26fa47df279120204664240e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xd2ca61fd2dbd22335ffeb2c,0x100100211100,[.raw 2 0x37dfd5f 12 0x13002013b01330132020c08]⟩,⟨2,0xf09876b27fcf53543c67760,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xcf318304f87d731ffc41cba,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x13b02553c1937193555326e30012a01280a200a1f0a1e0a162210140f028e1b]⟩,⟨2,0x16213418d3cb5243f17f493c,0x1001001110012,[.raw 2 0x1f7d5f7 34 0x13b026e3c323a4b3801f53701913678340a323c30052b0228621f1416101003b81b]⟩,⟨2,0x1e6eedeac65d53ac53ae2ce8,0x1001010120001,[.raw 2 0x1f777fd 14 0x13b013701360601380206020106]⟩,⟨2,0x6bbb8d42560af62eaf57bb2,0x1001010120011,[.raw 2 0x1f777f5 26 0x1963b019635062b01290a1a3c193c183c1002c5110138020604]⟩,⟨2,0x9b4518d3ed83fd9a8cd580a,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x78e610b85175dfb5c7b9c16,0x1001201111010,[.raw 2 0x1f7d577 38 0x13e02010401b43a019639053869375f3601d23578301e2d052b018c243a1f2018280e03ae1b]⟩,⟨2,0x614521dad49858ec3b59962,0x1101001210001,[.raw 2 0x177ddfd 12 0x13c013b0130020c08012702]⟩,⟨2,0x441dac4fc7e1d712d2d5bec,0x1001010121110,[.raw 2 0x1f77757 20 0x13d0130012f020c02010a013c013b0138022408]⟩,⟨2,0x9644f68db1c6a295c5b03d0,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x9386ba9f57db82bdeb43fc,0x110210000101,[.raw 2 0x35f7fdd 38 0x1b43a019639053869375f3601d23578301e2d052b018c243a1f2018280e03ae1b013e020104]⟩,⟨2,0x2e876f2147b049b93a46a4a8,0x110210000111,[.raw 2 0x35f7fd5 21 0x14351430142f012b50240a1b0a10080e4111013e02]⟩,⟨2,0x138cf35fc2c3d3d4d71945fc,0x112010000111,[.raw 2 0x35f7fd5 24 0x193869353730372f012a0a200a1b141a200e01b913013e02]⟩,⟨2,0x1533247feec27072ca78b446,0x110101020001,[.raw 2 0x35ddffd 20 0x13c013b0138022408013d0130012f020c02010a]⟩,⟨2,0x76d85e02003d7f963277602,0x110101021110,[.raw 2 0x35ddf57 14 0x1380206020106013b0137013606]⟩,⟨2,0xa621371515aaadc66d1b778,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xac0a88d59d1db59c9969364,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xc62143e6a9f47608be519da,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xfb74fe603056194c7a1d0c,0x1000120111110,[.raw 2 0x1fdf557 16 0x13d0130012f0224020c02010c013c02]⟩,⟨2,0x6de63bf84877f313015957e,0x110010200101,[.raw 2 0x35f7fdd 32 0x323c283a2d391e3719352d30042b01aa23061f04191a10100e7d19013e020104]⟩,⟨2,0x2aa37c468dae72ef5245f34,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104013d0134012d06]⟩,⟨2,0x10910d4258a2764845fb302,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5318.length) := [(0xbb42d41d1ade9b01a33f506,13,53),(0x156024a4d30320a430728508,14,14),(0x1ff61c11a4efb4f2fdfdab88,14,31),(0x5457c0f03a69e9cf609fd38a,14,53),(0xb87d020f8a24ec32ac09ed6,15,53),(0x261af803aaa453d5892b15a4,16,16),(0x3ed38be63f3d754e7d77c52,16,43),(0xac7902d0f62d37986859b50,17,59),(0x3b051dac6ea7d1b9ea58a3c,18,43),(0x1d315cccff8b2dcf2e193d94,18,47),(0xe003b89754d6bb7fc19c1bdc,18,56),(0x406f85dd9ae895fedb94cf08,18,62),(0x2be08b61053392a9a3a27d7e,19,59),(0x32b0be35a7f3a3d6e37d6e5c,20,53),(0x17b447ae48a4d88459b24ac0,20,61),(0x1dbe8e336ae83a630e6d71c0,22,36),(0x2783014a0d65ebd29eecdcc,22,53),(0x9184a6393cab793581c45b4,22,54),(0x4693e88959cd50b6fa7ff9c,22,61),(0x4c06da77ef3e6c106ced3a80,24,35),(0x1f23c55801ebd5326b94e588,24,61),(0x942bcf876c4d57695488050,25,25),(0x28be979bec4aa03ff668f26,25,43),(0x9a91d070b2fce7810bf3dcf2,25,55),(0x470f2126ec94a459f6daef30,26,52),(0x19fefab0688ef3b3a0f5c0c8,26,53),(0x1442a3afb8fdaba102044520,28,36),(0xf8e85de0da2f879eede671a,28,56),(0xc147dd7ed9fde06f812e07c,28,62),(0x106bb8102413477811d9082c,29,29),(0xec0c035b1a848dc87072bfc,29,33),(0x1e773f2b5ffe6c5d8ad5f572,29,58),(0x15c8d7461d9d932bc1cf441e,29,59),(0x2dc8a578ed0e3bde0c39129c,29,60),(0x15e2c4362202d3d23b42382,30,43),(0x128da134da636995181c5636,30,47),(0x112a1110161736dadcee08dc,30,56),(0x204d698968714e0253f7dcc0,31,31),(0x1fba05b5dc073d892f09924,31,43),(0xf38895836d11046206702e4,31,47),(0x3e993d9a57c5310cf2ce23c,31,51),(0x6f43ff2b6fcba240c09392d6,31,53),(0x56da6351352e23d1d9dffcc4,32,56),(0x924a6cbcd5d3101129f09fc,32,57),(0xff9ff77f48a828033b630c4,35,43),(0x4ea26ae1ac996a528a41972,36,40),(0x1ec0036b73e1583c6aeac2e2,36,43),(0x6cd036a059096ba92da3468,38,53),(0x93c0c91c9d0d298e72131,40,43),(0x3679d4f9261b13ba69199,40,47),(0xa3a429fcdb0931656c4f9bf,40,61),(0x1b460c246bfbbff41516fc2,40,62),(0x2986e7222f6977ab9b3983,41,62),(0x3e0d00d527dc61d3de21839,42,56),(0x61b0d1375d588b05cca2e76,42,61),(0x5b030d4530ebb82cd86a9b1,43,51),(0x1be5a47906fff9564abccc5c,43,53),(0xdbf99b7ce22631e4bed676f,43,54),(0x443287e3e4a3ad1c56cd1d3,43,60),(0x14ce716a7049964680cb1643,43,61),(0x88da9c5ec3bd7250da65263d,48,48),(0x12a1ae6080e806686883db921,50,57),(0x41d0f6525a290d08ae2f1a0,52,52),(0x8f7f861b641b864dff507b53,52,54),(0x2f7626971d28c2016c0f90b4,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5318

namespace W113Vega13.C08.N5319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1f16fc2d39d648cd4a,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013e02]⟩,⟨2,0x4db11f9297d720cd96,0x1001101111002,[.raw 2 0x1f5d57f 14 0x13d013b01340132012d0a013e02]⟩,⟨2,0xb7ad2bf00a85b62e3e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xaf294055d5ac84f694,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1814d65fb839cfcc32,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xb3704b5323c96a704e,0x1001010120001,[.raw 2 0x1f777fd 14 0x13b013701360601380206020106]⟩,⟨2,0x664cc90982eae19bb8,0x1001010120011,[.raw 2 0x1f777f5 26 0x1963b019635062b01290a1a3c193c183c1002c5110138020604]⟩,⟨2,0x459511a7cda436af9c,0x1001010101112,[.raw 2 0x1f77757 18 0x13e013b0131020308013c013b0138022408]⟩,⟨2,0x1021e44fd4a3e51796,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x13b02193e053c19370532053001280a200c103c11]⟩,⟨2,0x46d07796f168323252,0x1001001110012,[.raw 2 0x1f7d5f7 43 0x13b0201c83e058a3c02de3a048d380ed33709973607e83401963203f4301b2b162805ee1f018c161ac81b]⟩,⟨2,0x58d9de8cae82273c98,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x150dc1717d93b3f47c8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13e02012c020c04]⟩,⟨2,0x10e4d9c4bc9e2bacef8,0x110010000211,[.raw 2 0x35f7ff5 12 0x13e02013b01380131020608]⟩,⟨2,0x36f84e77cc22c88e,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x36f52c88e9295c5a46,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x5bd46b934f3eaf8994,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x76fbef4acd2a9da6e6,0x101201011001,[.raw 2 0x377dd7d 12 0x12d0203040139020c020106]⟩,⟨2,0x78afb7db111b04fc80,0x110101020001,[.raw 2 0x35ddffd 22 0x13c013b0138022408013e013d013b0138013102010c]⟩,⟨2,0x23fa60183c0007406e,0x110101020011,[.raw 2 0x35ddff5 16 0x12e022404013e013d013b013801310a]⟩,⟨2,0x7a245637169ef16382,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x20bad4b51cb19bc0fc,0x1101201011001,[.raw 2 0x177dd7d 12 0x13d0134012d060139020104]⟩,⟨2,0x11375998643bb7a662,0x1121001011011,[.raw 2 0x177dd75 10 0x13d0134012e06013902]⟩,⟨2,0x166e5465843b414cf6,0x110020000111,[.raw 2 0x35fffd5 27 0x13e02323d053105252824041f081d061804170414021302113c17]⟩,⟨2,0x612919e3f55707cce,0x1001121111000,[.raw 2 0x1f5d57f 27 0x323d053105252824041f081d061804170414021302113c17013e02]⟩,⟨2,0x2e76197fcea1329654,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13b0138013106013e020604]⟩,⟨2,0xf3662a7b6506c15e,0x1001120111000,[.raw 2 0x1f5f57f 18 0x13d013b01380135013102240c013e020604]⟩,⟨2,0x4656f412f1682c7844,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x9f031f14b0968f574a,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5319.length) := [(0x308d5a2b2f4af205a3c,1,20),(0x65f62a03ad3233a741c,1,22),(0x40b9b1b5aaa83afde28,3,13),(0x55b0dc2ad6b4bffbd1c,3,19),(0x470edcc400a5a41888,3,29),(0x39d98e16069d85fee8,3,33),(0xd0458ff1d28840700,3,41),(0x9874fa9a953bfdaaaa,3,43),(0xd943cee21a54f9c288,6,29),(0x3c377235a901e1d4ac,14,14),(0xad859009e9c549c16e,14,47),(0x6e9c5aa4b1ea65097c,16,59),(0x3b27d20ebe29a37357c,17,56),(0x4c6224f49740d402606,17,59),(0x44b2d7749df8328fef6,18,56),(0x19f2eb7e00e18b770b8,18,59),(0x1e87772c0e79413a6ee,19,59),(0x19ae7eba1f0a7a0b9e2,20,61),(0x29d846b0a73f1e1077c,22,36),(0x2ca4d610a2fe63339fc,22,61),(0x1ec3c0c7ad0576d8732,24,59),(0x6ba48fd87d3957e7aa,24,61),(0x35f7ed0167483f47e4,25,25),(0x274389e6fc4f7bcf150,25,62),(0x3e1c4c6d6d7d4b651e,26,61),(0x1474413b6cc4d883324,28,36),(0x16e2fc7468492ec6cf6,28,61),(0x177d2372ee3e14f3570,29,29),(0x10dd86b69247b629af2,29,58),(0x10243074f375defa3fe,29,59),(0x69daa7c5e8a6b8524a,29,60),(0x3c012a4ed3111ec9168,30,36),(0x3eaced1dd460f01cc0,31,31),(0xc22218b1e14d607eb6,31,60),(0x197cfbbbdf992cb0d04,32,36),(0x24bfcaf637c89da0fda,32,56),(0x685fb5ed71b65e88e2c,35,36),(0xfde011681d70cfac52,36,43),(0x853274424a8a4aa6cec,36,57),(0x2bd83f15a98f128bb16,39,55),(0x2c0e2e3224b4bc1a7c,40,61),(0x3638a5abe3ac43af1,41,61),(0x59a289064c11e38f68,42,61),(0x200f933ebf08e1df,43,43),(0xe9f1c4a3eb7d2a2d,43,48),(0x490f53d3df75789a9,43,52),(0xdc0661ec7b27e14d93,43,53),(0x32868ecd782a6ac248,43,54),(0xb0f4ef7c579705a551,43,61),(0x181030547cdf1a98fb2,45,47),(0x7b73ee8eedacd41b5cc,45,59),(0x645362ff96c6359fd6,47,53),(0x6254b261975e06f69ed,47,60),(0x2d96e731b8839ddf7fd,48,55),(0x100c5208747e2beb2f5,50,53),(0x41998a741cefd1b7856,52,52),(0x18ee4cd163caf04f4b3,52,53),(0x3ed43390cac6fff4d31,52,54),(0x1356046b8bafe681c72,52,62),(0x36aff8a3f049d3ee6d4,53,58),(0x5d7148ce8a704b78ab,55,55),(0x2b7672d9e20d760641a,56,59),(0x181030547cdf1a98fb2,57,57),(0x10ef03ac1af61cb1fb2,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5319

namespace W113Vega13.C08.N5322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,84499,0x110120001110,[.raw 2 0x35dff57 21 0x13e02193c193a1931022b0226322328190a177d11]⟩,⟨2,32234,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,85045,0x112011000011,[.raw 2 0x35f5ff5 10 0x13302013b0138013106]⟩,⟨2,86736,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,31782,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,86028,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,17410,0x1001010110002,[.raw 2 0x1f775ff 16 0x13b0137013606013f013d0137020608]⟩,⟨2,11408,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,5133,0x1101001210011,[.raw 2 0x177ddf5 23 0x53f053b053505300a23021904130211020e1413013202]⟩,⟨2,30993,0x1101001211001,[.raw 2 0x177dd7d 14 0x13f0131012d0223080139020104]⟩,⟨2,3163,0x1101201011011,[.raw 2 0x177dd75 12 0x13f0131012d020108013902]⟩,⟨2,34339,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13202053f053b053505300a23021904130211020e1413]⟩,⟨2,24532,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,82836,0x110101001112,[.raw 2 0x35ddf57 16 0x13f013d0137020608013b0137013606]⟩,⟨2,33060,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,95,0x101201011001,[.raw 2 0x377dd7d 14 0x13f0137012d060139020c020106]⟩,⟨2,36275,0x1101201011001,[.raw 2 0x177dd7d 12 0x13f0131012d060139020104]⟩,⟨2,0x2a103,0x110201010001,[.raw 2 0x35fddfd 12 0x13f0139012d060131020104]⟩,⟨2,9646,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b0137013606013e020604]⟩,⟨2,94982,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x193c193a1931022b0226322328190a177d11013e02]⟩,⟨2,37513,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5322.length) := [(4776,0,0),(9630,0,1),(9567,0,2),(9800,0,3),(9603,0,4),(9644,0,5),(9629,0,6),(9654,0,7),(9569,0,8),(9673,0,9),(9561,0,10),(9617,0,11),(9639,0,12),(4818,1,1),(9615,1,2),(9631,1,3),(9596,1,4),(9579,1,5),(9607,1,6),(9628,1,7),(9566,1,8),(9605,1,9),(9599,1,10),(9569,1,11),(9659,1,12),(0x507c0,1,59),(4796,2,2),(9640,2,3),(9631,2,4),(9610,2,5),(9623,2,6),(9629,2,7),(9575,2,8),(9618,2,9),(9596,2,10),(9584,2,11),(9586,2,12),(4511,3,3),(9584,3,4),(9442,3,5),(9494,3,6),(9417,3,7),(9655,3,8),(9464,3,9),(9724,3,10),(9735,3,11),(9492,3,12),(4783,4,4),(9564,4,5),(9584,4,6),(9580,4,7),(9637,4,8),(9599,4,9),(9625,4,10),(9666,4,11),(9569,4,12),(4792,5,5),(9572,5,6),(9583,5,7),(9610,5,8),(9563,5,9),(9628,5,10),(9623,5,11),(9564,5,12),(4798,6,6),(9552,6,7),(9680,6,8),(9586,6,9),(9616,6,10),(9680,6,11),(9579,6,12),(0x3c707,6,29),(0x7c023,6,51),(0x26a43,6,53),(0x192691,6,55),(0xb6d73,6,59),(2404,6,60),(0x14695d,6,61),(4783,7,7),(9574,7,8),(9541,7,9),(9655,7,10),(9623,7,11),(9575,7,12),(4802,8,8),(9622,8,9),(9565,8,10),(9602,8,11),(9613,8,12),(4793,9,9),(9620,9,10),(9620,9,11),(9592,9,12),(4788,10,10),(9536,10,11),(9644,10,12),(4779,11,11),(9630,11,12),(4786,12,12),(13093,12,43),(0x38c99,12,47),(0x45dcf9,12,55),(0x1a05d8,12,59),(0x6ce0d,12,61),(26431,14,20),(16408,14,29),(0x69666,14,63),(81381,15,63),(0x2530d,17,59),(0x1941e,17,61),(0x1e9e3,17,63),(0x21b56,18,63),(5643,24,63),(0x525a6,25,55),(0x82cec,25,56),(0x6ebe0,25,59),(0x1d19b,29,55),(29530,31,63),(0x31de5,33,63),(0x92365,35,36),(0xc27a2,35,56),(51840,36,55),(0x32d605,36,56),(0xd73a8,36,59),(0xfd060,36,60),(19557,40,63),(13479,43,44),(7550,43,53),(54671,43,59),(30545,43,60),(0x66e48,44,55),(0x312b3,44,62),(0x2b220,45,45),(0x559b1,45,59),(0x8b6c1,45,60),(0xddd9e,45,63),(0x781f1,47,58),(0xe56ed,47,60),(0xcc185,52,56),(0x1bf93,53,62),(0xdb61f,54,63),(0x33f29a,55,56),(0x3f5d4,55,57),(0x3e2f5,55,60),(0x21907,56,58),(0x8253c,56,59),(0x2ce32,56,60),(0x94c94,56,61),(0x11cdcb,56,63),(0x302bd,58,61),(0x486f5,58,63),(0x319e4,59,62),(0x37852,60,60),(0x233a6,60,62),(0x218a4,60,63),(0xfba54,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64144,![1,-2,-4,0,1,3,-1,1,0,-3,1,-2,-3]),(79389,![0,1,1,0,-3,0,4,-1,1,1,3,-2,-1]),(64160,![3,-4,1,0,0,-2,0,1,1,-1,0,-3,4]),(1619,![3,40,11,-5,-18,2,-32,30,-36,-5,27,-26,12]),(1099,![14,2,4,-40,-2,-10,-8,-13,5,-9,8,9,-7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5322

namespace W113Vega13.C08.N5324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,61009,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,7847,0x1101001210011,[.raw 2 0x177ddf5 8 0x13b020b04013202]⟩,⟨2,9068,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13f013b0138020c080133020304]⟩,⟨2,0x1e5c7,0x1001010110002,[.raw 2 0x1f775ff 14 0x13b0137013606013d0206020306]⟩,⟨2,0x18c08,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,3529,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13902013b020b020306]⟩,⟨2,54757,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13202013b020b04]⟩,⟨2,68313,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,14652,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c04012e020304]⟩,⟨2,0x193b9,0x110010000112,[.raw 2 0x35f7fd7 14 0x14002013b0132012d020c02030a]⟩,⟨2,0x21219,0x110010001211,[.raw 2 0x35f7f75 16 0x140020304013f013b0138020c02060a]⟩,⟨2,14011,0x110010001112,[.raw 2 0x35f7f57 14 0x140020304013b0132012d020c08]⟩,⟨2,0x2bf4d,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,12007,0x1001101111002,[.raw 2 0x1f5d57f 14 0x13b0132012d020c02030a014002]⟩,⟨2,390,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04014002]⟩,⟨2,10240,0x1001010100112,[.raw 2 0x1f777d7 18 0x140013b013106013c013b0138022402030a]⟩,⟨2,32238,0x10210100100,[.raw 2 0x3df77df 14 0x13902013e013b012d020c02030a]⟩,⟨2,15431,0x10210101100,[.raw 2 0x3df775f 12 0x13202013e013b012d020c08]⟩,⟨2,2653,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,49010,0x110201011001,[.raw 2 0x35fdd7d 20 0x13c013b0138022402030a013f013e013b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5324.length) := [(11301,0,0),(22231,0,1),(20969,0,2),(21555,0,3),(20924,0,4),(20526,0,5),(22255,0,6),(21886,0,7),(21705,0,8),(21914,0,9),(22342,0,10),(21607,0,11),(21400,0,12),(11205,1,1),(22152,1,2),(21552,1,3),(20653,1,4),(21491,1,5),(22538,1,6),(21857,1,7),(20652,1,8),(21255,1,9),(22443,1,10),(21476,1,11),(21317,1,12),(0x5ad66,1,45),(0x1311a5,1,55),(11150,2,2),(21577,2,3),(21169,2,4),(21809,2,5),(22256,2,6),(21679,2,7),(21106,2,8),(21869,2,9),(22031,2,10),(21452,2,11),(21405,2,12),(10790,3,3),(0x13d158,3,4),(21551,3,5),(21624,3,6),(21603,3,7),(21565,3,8),(21596,3,9),(21618,3,10),(21597,3,11),(0x115727,3,12),(0x73da0,3,13),(0x66f69,3,15),(0x25096,3,16),(0x68c07,3,33),(55127,3,38),(0x4d2ce,3,59),(11415,4,4),(21592,4,5),(20539,4,6),(21002,4,7),(22283,4,8),(21890,4,9),(20574,4,10),(22145,4,11),(22018,4,12),(11183,5,5),(21529,5,6),(21710,5,7),(21891,5,8),(21902,5,9),(21332,5,10),(21029,5,11),(21526,5,12),(11359,6,6),(21927,6,7),(20524,6,8),(21199,6,9),(22589,6,10),(21378,6,11),(21189,6,12),(0x386ae0,6,36),(0xc3b1c,6,45),(0x352a8,6,47),(0x1400c9,6,53),(0x7a696,6,55),(0xfac3b,6,60),(0xd3679,6,61),(10948,7,7),(21401,7,8),(21392,7,9),(21968,7,10),(21189,7,11),(21372,7,12),(11025,8,8),(21139,8,9),(20747,8,10),(21662,8,11),(21865,8,12),(10436,9,9),(21272,9,10),(21789,9,11),(21704,9,12),(11274,10,10),(21381,10,11),(21228,10,12),(11107,11,11),(21773,11,12),(0x9a30c,12,12),(10897,12,43),(0x196d30,12,47),(0x29869,12,49),(0x48ed63,12,56),(0x102835,12,58),(0x7c5840,12,59),(0x5965c,13,59),(26817,14,59),(45877,17,59),(13587,18,59),(0x72a36,19,59),(0x3a741,24,59),(0x54a0e,25,35),(0x4da20,25,58),(0x280f7,29,59),(0x18faa,31,59),(99661,35,35),(0x23f664,35,36),(0x1f855,35,43),(0x456b7,35,50),(0x9dc59,35,55),(12302,36,43),(0x11c14e,36,48),(0x1f5b8,36,50),(0x23f08,36,55),(0x176c0a,36,56),(0x5f41f,36,58),(0x70e94,36,63),(23058,43,53),(6685,43,60),(0x329a3,44,56),(0x24caf9,45,56),(0x24abe9,45,59),(0x619b4,47,51),(0x39040,47,58),(0x43b2a,47,62),(12867,48,56),(0x1b26a,49,59),(0x78ac1,52,56),(3755,53,58),(30377,56,56),(0x2b1a9,56,62),(0x4079c,58,60),(0x12b644,58,62),(0x1d83d,58,64),(0x18bb46,59,62),(0x645a3,61,62),(0x6cd3e,61,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(244,![24,-13,13,0,4,17,-13,-3,-26,-40,-8,5,2]),(2632,![40,-2,-29,0,4,-39,-5,-2,9,-2,4,17,3]),(1509,![15,-10,-27,0,-21,22,-8,22,27,-10,-2,-40,-8]),(290,![22,34,16,0,-39,-8,40,15,-28,-6,37,-10,-14]),(0x19348,![0,2,1,0,-2,0,-3,1,0,0,0,0,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5324

namespace W113Vega13.C08.N5325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x2aab9f44fa378c0ce438cd59a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x11736c76de66e87151c5a3ebc,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x455f7990158355501e3fffc4,0x100100121100,[.raw 2 0x37df75f 16 0x130020140013e013b0136012f02060c]⟩,⟨2,0xa3b26b69eb449cba74066658,0x1002101111000,[.raw 2 0x1fdd57f 24 0x14002193869353730372f012a0a200a1b141a200e01b913]⟩,⟨2,0x31bbfc04db9354f29a5244b6,0x1001101211000,[.raw 2 0x1f5dd7f 37 0x1400201963f01963d02c53501af3001af2f342b112a0baa2302841e02841001a00e0a9417]⟩,⟨2,0x23e0371e38777f2693ef68e2,0x1001010110002,[.raw 2 0x1f775ff 33 0x1940233f193b3c3619352831022b32230e190418041604127819013d0206020306]⟩,⟨2,0x5dbc4428ce3cb566c87da3fe,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0xa5d0f3bb7fff784053a2ae84,0x1001010210001,[.raw 2 0x1f77dfd 37 0x1940233f193b3c3619352831022b32230e1904180416041278190140013e013d022302060a]⟩,⟨2,0x25cfe6e2eca01d73e87f55e7a,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x1940233f193b3c3619352831022b32230e190418041604127819013e020604]⟩,⟨2,0x21e409c1549361c89cf7af74,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,0x1de97e5d3c23dee41ad90092,0x2100111100,[.raw 2 0x3fdf55f 12 0x13b01380137060133020c04]⟩,⟨2,0xc9ecfb51a4e3ba3b55f335ae,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x5fa4685c297d36607129a2ee,0x110101021100,[.raw 2 0x35ddf5f 26 0x13802060401963b019635062b01290a1a3c193c183c1002c511]⟩,⟨2,0x32f5cc45e13d46e43d828d4c,0x110101021110,[.raw 2 0x35ddf57 35 0x13e013b01380206081940233f193b3c3619352831022b32230e190418041604127819]⟩,⟨2,0x3a569229aece80a157efad2e,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xd427338a0500f47a8933164,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13f013b0138020c080133020304]⟩,⟨2,0xfda0c174095c8774b79f2aac,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x13b02553c1937193555326e30012a01280a200a1f0a1e0a162210140f028e1b]⟩,⟨2,0x28023d417125d37280170bbe,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xa62222ec9457dfd1ad5a2e7c,0x110101001112,[.raw 2 0x35ddf57 33 0x13d02060203061940233f193b3c3619352831022b32230e190418041604127819]⟩,⟨2,0x49a6118e93b8815f1cc99e96,0x210110001110,[.raw 2 0x3dd7f57 10 0x13e02012d0223020c06]⟩,⟨2,0x24403f3ad2515e7432c374afc,0x110210000111,[.raw 2 0x35f7fd5 11 0x193e012b012a1907014002]⟩,⟨2,0x9c8219807dd8ad5a1e11bae0,0x112010000111,[.raw 2 0x35f7fd5 24 0x193869353730372f012a0a200a1b141a200e01b913014002]⟩,⟨2,0x5916897bbbbf42a5fc7e6ef2,0x10110200110,[.raw 2 0x3dd7fd7 16 0x13e013b013906012d0223020c020308]⟩,⟨2,0x12ae2085ebd6f44c9ec8104a6,0x120101010001,[.raw 2 0x37dddfd 20 0x13c013b01380224080140013e012f0223020c0a]⟩,⟨2,0x1f3fd3f4dd5a93c338dd85da,0x1002100111110,[.raw 2 0x1fdf557 12 0x13e023b0138013108013c02]⟩,⟨2,0xc9e8ec1c793e8412047655bc,0x1001210100110,[.raw 2 0x1f777d7 20 0x13f013e013b020c08013c013b0138022402030a]⟩,⟨2,0x27d06cfc70dbc9c1a4c8f0b8,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x54cfa3b9d3c8acfe766c29c0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x35a901d46a64c4153000ff36,0x10210100110,[.raw 2 0x3df77d7 14 0x13e013b013906012d020c020306]⟩,⟨2,0x5839318dd763bdf872ac2452,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x10d14d1d7d49db637397d0e,0x1010210100110,[.raw 2 0x1df77d7 14 0x13e013b0139020c08012d020304]⟩,⟨2,0xa5e33d0550c43d67ae61998,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5325.length) := [(0x3ef5ce154078ee54a3b43d2e,3,41),(0x172e72ed8fc12e88b6d7ae6a0,3,43),(0x20fe130385a246e0aab0ada36,13,53),(0x1b81792c06f0508a2e2728a50,14,14),(0x3399bf680c79ba026b1cfb6e4,14,52),(0x31a4ba62ef160a57e2f7bd288,14,53),(0x3cea1e7d7f9503942d8915d8,16,22),(0x29ceef44066245980d6ff1fd8,16,26),(0x5c7b341a4e4835f674c70b0ca,16,56),(0xaaf2a3e10bd2e7c12a2a7860,16,62),(0xfbcfa639fcb119b7905705f6,17,61),(0x569a9becf49f08a69dc23cc68,17,64),(0xa928a6e4fd6b19d06274b6dc8,18,56),(0x27aecc74c7e80c8bc952a5138,19,59),(0x39588a1cf24736aafb38dc50,22,22),(0x1510a5cc2738913477db867a8,22,49),(0x13c640892483b020f789d7d5a,22,54),(0x2341a8f4576f2c199f0a18b84,22,62),(0xb37eaa2799b9ad6a772222c28,24,35),(0x4bf00dd73289036df922f6a4,25,28),(0x56a7d2be8d9ff2423b5a7788,25,29),(0x74bee5bdcdb5242c52e6696,25,40),(0x6941cf831546b4be996ec5c,25,41),(0x5c1ac8e1b9a090b0a1d92f72,25,42),(0x36bdee0c6f358203ff0ecda2,25,43),(0x12e1981ba5c272def0d7805d2,26,53),(0x54168193727148f141f7146,29,46),(0x15b272de52c1ef3cd217199f4,30,57),(0xeb2943c7fef3c1f87376bc40,31,31),(0x26595e8ec7cb98c86dee795a,31,53),(0x10bfd0e31dab78af0e65ee3c0,31,54),(0x17f3842cb1d3c1c2f4ddabc0a,31,60),(0x6eabb986cb73d37a6e30b4e2,31,62),(0x50d97b620be32d3220f15060,32,32),(0x4fbd266ffd62352a1612dccaa,32,56),(0x2155122eda338d1871864a12a,33,53),(0x3b4d9a414b2883905c88bf8e4,33,61),(0x3496863ed5963cb9ddb2f67c,35,41),(0x512f32798eed823c29347dc7,38,53),(0x7a390662f557122d50ef495a,38,61),(0x9d0b11ced40132d8c901e207,38,64),(0xff3dd75a9d81a82044771d7,40,56),(0x12e7f26de55d486a7d67ce10,40,62),(0xa2fffc06197890b16b744d09,40,64),(0x4c8b1f362fe4aa0f9d5e09a0,41,56),(0x6ee2199fb16e2caabf439cb9,42,56),(0x888207208d92335dd61a280e,42,62),(0x3765283afcaf188eb1f0a6eb,42,64),(0x4518d6264245442b0708e87,43,43),(0x45fbb826a2cd4fbc5575f9e9,43,44),(0x2e855bcba4b75bbb22420f4d,43,48),(0xacf308b3314049cf2f4c4819,43,53),(0xc829b64715cd3af30c717dc2,43,54),(0x3566291589543deb4bb8a6ce,43,59),(0xc8f3b77e75c9c07c4aaffbe0,43,64),(0x3f8317c461201cb482d87d8d3,48,48),(0x4091756498030a1ac363af239,50,50),(0x25d91451867f13cc4a21bd07d,54,54),(0x4cdf9ca42bb85d65f80a65dd0,57,57),(0x15b594e741e36d28e9f0306b,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5325

namespace W113Vega13.C08.N5326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x298dd,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,5280,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,20984,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x1ba88,0x1001010110002,[.raw 2 0x1f775ff 42 0x4a63e02ac3704bf3602933501e1310b2b012a04a62201e6190182180a160a120b9119013d0206020306]⟩,⟨2,20144,0x1001010111002,[.raw 2 0x1f7757f 34 0x1c83e4b3764367d353231062b0128322332193218281005bc0302f719013d020604]⟩,⟨2,4940,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,22269,0x101201011011,[.raw 2 0x377dd75 12 0x12d02030201060139020c04]⟩,⟨2,37021,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,24195,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13902013b020b020306]⟩,⟨2,95648,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x23269,0x112011000011,[.raw 2 0x35f5ff5 10 0x13302013b0138013106]⟩,⟨2,3874,0x110110000112,[.raw 2 0x35d7fd7 29 0x373d0a390a3814360f350a30101f0a1b10190a1808105a17013e020304]⟩,⟨2,39202,0x110110001112,[.raw 2 0x35d7f57 30 0x413701c8356434082b282101861f0e1c0e1b0e1a36185e10049717013e02]⟩,⟨2,29848,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013106013302]⟩,⟨2,22435,0x10110200110,[.raw 2 0x3dd7fd7 12 0x139020104013e020b020306]⟩,⟨2,11037,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013e020b04]⟩,⟨2,76127,0x110201010001,[.raw 2 0x35fddfd 17 0x13e013c0138012e0424020b0131020104]⟩,⟨2,24151,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1c948,0x1001001110002,[.raw 2 0x1f7d5ff 30 0x13e02413701c8356434082b282101861f0e1c0e1b0e1a36185e10049717]⟩,⟨2,18312,0x1001001111002,[.raw 2 0x1f7d57f 29 0x13e020304373d0a390a3814360f350a30101f0a1b10190a1808105a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5326.length) := [(1786,0,0),(4293,0,1),(2570,0,2),(4239,0,3),(5802,0,4),(5670,0,5),(3403,0,6),(4724,0,7),(2770,0,8),(2546,0,9),(4295,0,10),(5108,0,11),(3805,0,12),(0x184316,1,1),(4209,1,2),(4261,1,3),(4083,1,4),(4097,1,5),(4285,1,6),(4271,1,7),(4220,1,8),(4202,1,9),(4389,1,10),(4295,1,11),(4261,1,12),(40836,1,13),(0x4184d,1,14),(98159,1,17),(0x4623d,1,45),(2626,2,2),(0x1e79bd,2,3),(4466,2,4),(5353,2,5),(2849,2,6),(3669,2,7),(5085,2,8),(5131,2,9),(2755,2,10),(4354,2,11),(4770,2,12),(2099,3,3),(4192,3,4),(4214,3,5),(4237,3,6),(4247,3,7),(4220,3,8),(4225,3,9),(4274,3,10),(4234,3,11),(4229,3,12),(0x7b03b,3,15),(0xb852f,3,17),(0x7cc47,3,24),(0x1905ed,3,25),(45996,3,32),(0x984c7,3,33),(37243,3,43),(1714,4,4),(2462,4,5),(4619,4,6),(4066,4,7),(4063,4,8),(5069,4,9),(4951,4,10),(4148,4,11),(4821,4,12),(928,5,5),(6003,5,6),(4062,5,7),(5484,5,8),(5891,5,9),(4818,5,10),(3231,5,11),(4519,5,12),(1856,6,6),(6023,6,7),(2572,6,8),(2686,6,9),(5016,6,10),(3629,6,11),(4292,6,12),(0x19c78,6,29),(0x85983,6,46),(0x608da,6,47),(0x124c2c,6,53),(0x2af6c,6,60),(0x159b8c,6,61),(0x17be3c,6,62),(2263,7,7),(4609,7,8),(3380,7,9),(4806,7,10),(3575,7,11),(2917,7,12),(1973,8,8),(4854,8,9),(3515,8,10),(4019,8,11),(5509,8,12),(2187,9,9),(2621,9,10),(4563,9,11),(4274,9,12),(2402,10,10),(4443,10,11),(3135,10,12),(2518,11,11),(4658,11,12),(1637,12,12),(0x13b5f2,12,36),(0xdd5a0,12,47),(0xcf265,12,52),(0xe3af3,12,59),(0xe318a,12,61),(0x39834,14,36),(0x23324,14,53),(0x262d1,14,61),(10975,16,25),(5737,16,43),(0x29b40,16,55),(43401,17,36),(21774,17,59),(0x21098,20,25),(0x5a313,24,62),(0x2ed54,25,59),(0x532cf,25,61),(0x92cba,25,62),(0x299ac,32,62),(0x63e3a,35,36),(0x64838,35,45),(0xe00c4,36,48),(0x33f9b7,36,56),(0xe6661,36,62),(5168,43,44),(34957,43,53),(15197,43,61),(64785,44,47),(0x87fdf,44,56),(89370,44,62),(0x172428,45,59),(0x4b23d,45,61),(0x3162a,47,60),(0x4f085,48,55),(0x15259f,48,62),(0x1393a2,51,56),(0xe05ff,52,56),(0xda920,54,62),(67481,55,55),(0xeadc1,55,56),(0xad486,55,62),(0x1d5e1,56,58),(0xab3b1,56,59),(0x59ff0,56,61),(95222,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2856,![22,0,-15,0,-2,-40,18,-2,8,15,9,13,0]),(1941,![18,0,10,0,2,-40,26,-8,-9,8,3,26,9]),(257,![15,0,-22,0,-13,-1,40,30,-11,-23,30,-28,-18]),(470,![1,0,-5,0,-14,-4,-27,27,-33,10,18,0,40]),(468,![37,-2,18,0,-36,-40,33,-1,14,19,21,-24,1]),(1050,![34,3,-40,0,17,-30,2,3,-33,-20,25,35,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5326

namespace W113Vega13.C08.N5328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1bc94ebee267927d66e8,0x210010000111,[.raw 2 0x3df7fd5 14 0x13c0130012f020c08012c020c04]⟩,⟨2,0x101913c74224a87e76e8,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x5ad6923256792c69644,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x2d4ef5d9759a2900b48,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2d726dcfe75e9608d2c,0x110101021100,[.raw 2 0x35ddf5f 31 0x138020604053819350f30012b0a22021a16190218081402130210280c3c19]⟩,⟨2,0x2792a62ef131c5ea35f4,0x110201010011,[.raw 2 0x35fddf5 19 0x53c053805340a240220041d04190f0f013102]⟩,⟨2,0x1698baa0207b0a3e4734,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xd2a443ee4a6ed2d8ab0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xa28c6f8f3e631b322cc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x8a76e1372294d35fd8,0x101201011001,[.raw 2 0x377dd7d 12 0x12d0203040139020c020106]⟩,⟨2,0x2618f5dd1a63510fcf4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x132a8fa9599e9678a988,0x110100021100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x9edb4940e1402b6d820,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x2c88db0ece391690a80,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x1353d3a47a80a87ca650,0x110021000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x2b3f87fb284c2d270bc,0x110021001011,[.raw 2 0x35fdf75 19 0x13c02030405390538021904180213020e0a0d]⟩,⟨2,0x4ba90404f4956589ed0,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104012d020c020306]⟩,⟨2,0x2a23486f8d187498a0c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xbc4ba4b5f98f394c70,0x10010100112,[.raw 2 0x3df77d7 14 0x12f0224022306012d020c020306]⟩,⟨2,0x73b2b5821e17a45c570,0x10010101112,[.raw 2 0x3df7757 14 0x12f02240223020308012d020c04]⟩,⟨2,0x14206683fc3437b6a838,0x1001010120011,[.raw 2 0x1f777f5 31 0x53819350f30012b0a22021a16190218081402130210280c3c190138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5328.length) := [(0x23d957cd374f13ce6768,1,16),(0x424463c5f272f02181c0,1,19),(0x1de7005fbcc10bda39a8,1,26),(0x1d058d9d257a1375af8,3,14),(0x2c4598663c81f4bd0dd0,3,26),(0xabb5d7636e5f5670dad0,3,28),(0x9593c20a42b7d006ebc,3,41),(0xa8e88c8e4fde19cbe78,3,42),(0xa96edc479ff23a4ef6c,3,43),(0x422850c019dc760967c,12,43),(0x4c0b6056e2e0b1816338,13,52),(0x3e20e7d6d4329e893d62,13,60),(0x1978c30c2cf45b036ff0,16,36),(0xfefed877148c3803c6a,16,60),(0x66d23f7f26c517b8024,17,56),(0x1266eddb6e670f28b668,18,29),(0x2014ff4faf1ec68254c,18,43),(0x20f35a8d86f4143f3230,19,25),(0x2480d8fbc1578793c53c,20,47),(0x3d50ed2ba4c828e94544,20,52),(0x63088a63e1c7b32adb70,20,55),(0x235bc60f2399f3313210,20,58),(0x19ab22d92b80678532f6,20,60),(0x125924c2117822181f20,21,36),(0x9cbc0bdf5f1138c6dbc,21,56),(0x2684b73e85ac94309b22,21,60),(0x1b56fa155e1d8f3bd684,22,56),(0x1bf7815b974d3fc6ffe8,22,60),(0x1cf46cf27746cad7a520,24,25),(0x2d04767ff5f6390c170,24,43),(0x45a99e09dce48df4e9b8,24,49),(0x31c82f7d47dcb13581c,25,43),(0x598583753155cb299ff8,25,49),(0x688a95074d884ba5090,25,52),(0x7d996841a2ed6e12e48,25,53),(0x817039383e5d1c93d6ac,25,55),(0x463dd04edcc88e82c1a8,26,56),(0x70b645dfc3450a5703a0,26,60),(0x4a34968cc082b3c1e79a,27,60),(0x19f562ce43b88b04bd08,29,35),(0x4176ce76b111ad3a2330,29,45),(0x1e27249c807491a6b8,29,46),(0xc994266553ee395dc54,29,52),(0x25270407c03e9429a410,29,58),(0x2c5e4e93e68395cfa33e,30,60),(0x891562c13d2e5adab0,32,32),(0x21d2f29a2775974af9d8,32,48),(0x2275273e22ae3f9be7b0,32,58),(0x19d999ff5360c2bfc568,33,35),(0x1df42d5f0301771d8408,33,52),(0x47837513f086da4dcc7c,33,60),(0xa0124148a711e2575d0,36,43),(0x29bad014f88036d5692,38,55),(0x200ca0249469c5d4a6c,38,58),(0x16ec018b52427a44964a,39,48),(0x4a9512c7bf9cc0b852,40,58),(0x9cba4adbe972a2b41eb,41,60),(0x33b11d329e972bc022,42,56),(0x54ba6bb7843792c5bcc,43,44),(0xbc3744a8ff227f2bca,43,49),(0x48b99114e69fce9c548,43,53),(0x54b5d7d007fccb3ab92,43,54),(0x76880ce83827664f3ad,43,60),(0x382b7d73bec13ec97ba2,45,46),(0x70ea4d5566a9297e01f8,47,47),(0x3c73016e4c6d15e3cf72,48,56),(0xa6bfa03e08f96fcef66,54,55),(0x16c6791b7bc59113bb646,55,56),(0xa97de5d49f3b1d26c242,56,58),(0x375ebd0d26e9280a8294,57,57),(0x4672ceda0da076a7f54,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5328

namespace W113Vega13.C08.N5331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb882f2ec51e7f77c50,0x110201010011,[.raw 2 0x35fddf5 23 0x193e012b322402210a20161d0219021028015013013102]⟩,⟨2,0x89b3f1fb7a64303d36,0x110201010001,[.raw 2 0x35fddfd 12 0x13d0139012d060131020104]⟩,⟨2,0x4cf1134f2ed6e9af72,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x923e9e3f9e66d80214,0x210010000111,[.raw 2 0x3df7fd5 12 0x13e0130012f06012c020c04]⟩,⟨2,0x28cf4e8619ad5484a2,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xbcc99a465cce1a6708,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3688c79a5945a82a5c,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xb3fa1adbb1063d8fa,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x25d0cd7a03f9fb3ae2,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xb53af181b9cdda728,0x10110200110,[.raw 2 0x3dd7fd7 14 0x139020104013d0131012d022308]⟩,⟨2,0x83311daea0bc8db24a,0x110010000211,[.raw 2 0x35f7ff5 12 0x13e0130012f06013c020604]⟩,⟨2,0x54a94e6db732abf3c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0x5ac2e77453c2e15af0,0x10210100100,[.raw 2 0x3df77df 12 0x13902013d0131012d020108]⟩,⟨2,0x2df9f5d7588a09be34,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xa1c92901351d20e12,0x1101001211001,[.raw 2 0x177dd7d 14 0x13d0131012d0223080139020104]⟩,⟨2,0x24be6b66b6f62671ea,0x1010010101112,[.raw 2 0x1df7757 14 0x13d0131012f022402230a012d02]⟩,⟨2,0x7749c58466a93fc168,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0xde01d53fef59fd4c8,0x1001020110011,[.raw 2 0x1f7f5f5 24 0x1963c019635062b01290a1a78193c1002c50f013b020604]⟩,⟨2,0x10e611074fbf2bb584,0x1001021110011,[.raw 2 0x1f7d5f5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5331.length) := [(0x192dab0c62e14c8f9b0,1,20),(0x14217bbefa69699fd0c,1,25),(0x66edfa215cc3acd344,1,26),(0x3ce4336fac8285cbe8,1,30),(0xdaf77c940ef1912efc,3,29),(0xfc6690bc780d715774,6,29),(0x309b19e090b0e02e3a,6,42),(0xa39644fcee050cae08,13,55),(0x1c1dacb9232ee9613b6,14,62),(0x9d34fdac9c230b310,15,55),(0x2954cf5828a483fd70,16,36),(0x7b14b50fb2002b980,17,17),(0xa489677e3d3fed9280,17,60),(0x8951250a76a26bf530,18,61),(0x101671eada3323f115e,20,47),(0xf64a6774f28db174,20,52),(0x87dc9182739661bdcc,20,55),(0x2aa63be2fd9bdf9d6a8,20,62),(0x1051162a0a6139006a4,21,62),(0xaef8f3dc162f227d0c,22,56),(0x135fd019adbe64b5928,22,59),(0x7348a65da1cca2aeb8,24,25),(0x45174bc593dcc2634c,24,49),(0x1a5631e34e3a7df9b6,24,60),(0x167f3150859e00f894,25,29),(0xe5ca6a41f8cac1c26,25,43),(0x9a194025f203241fda,25,56),(0xbd8df0f292bae866ac,26,61),(0x15b19b2b158346f7906,27,61),(0x1a83ccf7b176cd4da00,27,62),(0x8dc58767ca61f0d4b2,28,61),(0x1c53c1204be4d07c432,29,45),(0x4289d7aced0c132a0a,29,47),(0x164f5a607702193beea,29,52),(0x8905d480aaf43f7b94,29,55),(0x25d44e0f2fe7e7a478,30,55),(0x14b33ff8268a629b10,31,47),(0x2a9481d6f0c4d00936,31,53),(0x43a2a7cbd31823ee6c,31,62),(0x1589ebe690f51cb1a26,32,55),(0xd56554ebb5b43117a4,33,35),(0x9091e87a2b1ec24bdc,33,61),(0xd0790aa4c403e35114,35,36),(0x72f3ebcd4d1690fdc,35,43),(0xccd0f96e444166fc8e,35,45),(0xf62e6a0405c0aa704a,35,56),(0x196915f3642f79679c4,36,53),(0x2ad6af6c800057fc18a,36,57),(0x5bb3245e85e1a910e7,38,55),(0x19ce5e5b496207e6c9,38,58),(0x1d3692fce14941dcba,40,61),(0x2bee9d7fe443de11ae,41,55),(0x7c6a2fa76c5147335,42,61),(0x32cc3f50a5a21b344,43,43),(0x44a76e638f2afa33c8,43,44),(0x1f3bf988e2f3cec0a3,43,50),(0x26fa5fa0f74920728d,43,53),(0x3072dd6da7efac0944,43,55),(0x10684216b63eecfe4e,43,57),(0xbfcbb6c3a382a06078,43,62),(0xcfc4ca763f469f938,44,58),(0x10a09a6227d23bfcc69,45,46),(0xe281e7e40f0f38ec8b,46,58),(0x260dadd668082927226,47,47),(0x5073c8fb7a5ec8e2fde,47,55),(0x11d4716dcda778d6dc3,48,48),(0x7a4c28e89dc2230770,49,56),(0xdabd4f685263a8a13c,50,50),(0xd5450f1df7e10950df,52,53),(0x2600e24cbb07b8667da,52,56),(0x22772d1b36ec641ab1c,55,57),(0x48adb5a777b0ae6a372,56,58),(0x141d4292d2a8cef8b51,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5331

namespace W113Vega13.C08.N5333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,19577,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x28b8a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,77153,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,72722,0x100100111200,[.raw 2 0x37df57f 12 0x13002013f012f012d020c08]⟩,⟨2,78922,0x210110001110,[.raw 2 0x3dd7f57 12 0x13b020104012d0223020c06]⟩,⟨2,0x4b054,0x120101010001,[.raw 2 0x37dddfd 14 0x13d0139012d06013f013c013506]⟩,⟨2,21257,0x1001210101110,[.raw 2 0x1f77757 12 0x131020104013d0139012d06]⟩,⟨2,0x25638,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,449,0x1101001211011,[.raw 2 0x177dd75 25 0x143d0f3705350534052d14230419021304110a011415013902]⟩,⟨2,44400,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,58296,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013b020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5333.length) := [(2290,0,0),(3336,0,1),(3904,0,2),(4446,0,3),(4478,0,4),(4289,0,5),(3916,0,6),(4125,0,7),(3982,0,8),(3720,0,9),(4009,0,10),(3920,0,11),(4159,0,12),(2739,1,1),(3970,1,2),(3696,1,3),(3272,1,4),(3467,1,5),(4998,1,6),(4311,1,7),(4700,1,8),(5162,1,9),(4643,1,10),(4376,1,11),(3605,1,12),(62027,1,44),(0x1a15b4,1,59),(2013,2,2),(4155,2,3),(4270,2,4),(4357,2,5),(4073,2,6),(4293,2,7),(3989,2,8),(3747,2,9),(4079,2,10),(3934,2,11),(3979,2,12),(2125,3,3),(4370,3,4),(4243,3,5),(3897,3,6),(4125,3,7),(3848,3,8),(3751,3,9),(3904,3,10),(3795,3,11),(4135,3,12),(47369,3,25),(2113,4,4),(4387,4,5),(3520,4,6),(3823,4,7),(3869,4,8),(3797,4,9),(3865,4,10),(4318,4,11),(4733,4,12),(2281,5,5),(3447,5,6),(3966,5,7),(3694,5,8),(3446,5,9),(3756,5,10),(4079,5,11),(4598,5,12),(2429,6,6),(4191,6,7),(4546,6,8),(4997,6,9),(4452,6,10),(4141,6,11),(3607,6,12),(0xa21ef,6,25),(68008,6,29),(0xb60d6,6,53),(0x1ea40,6,56),(68642,6,59),(2025,7,7),(4163,7,8),(4447,7,9),(4046,7,10),(4137,7,11),(4220,7,12),(2156,8,8),(4602,8,9),(4313,8,10),(4129,8,11),(3790,8,12),(2398,9,9),(4589,9,10),(4003,9,11),(3184,9,12),(2101,10,10),(4173,10,11),(3870,10,12),(2026,11,11),(3793,11,12),(926,11,61),(2020,12,12),(0x59684,12,31),(0xfb8e7,12,48),(0x1582fc,12,55),(43665,13,61),(0x1c7d8,14,59),(0x2fcb1,17,36),(0x21a86,17,59),(0x4eed0,17,61),(0x48c4c,22,63),(224,23,55),(0x286dc,24,55),(23960,25,25),(0x3bf38,25,35),(0x1a2eae,25,36),(4560,25,43),(0xe210c,25,45),(0x1cadb,25,48),(62168,25,59),(72926,25,61),(0x38e24,26,61),(70855,29,45),(23159,31,61),(0x620b4,31,63),(0x11e0b4,35,36),(0x1c0cf7,35,56),(0x1f15da,35,62),(1307,36,38),(0x1708cb,36,44),(0x874013,36,56),(0x8c402,36,62),(0x130f0d,36,63),(824,38,55),(5839,38,61),(49,40,43),(11369,43,44),(56551,43,53),(25011,43,61),(16047,43,63),(0x4f659,44,45),(0x1eae5e,44,55),(0x15f40a,44,61),(0x27d509,45,56),(0xa1d9a,45,59),(0x845c4,45,61),(0x20109,45,62),(0x45d4a,46,59),(0x4cb49,47,53),(0x39d91,47,58),(0x10e5b3,47,59),(0x8caa2,47,63),(0x3a038,51,56),(0x7eca1,51,61),(0x25773,52,63),(0x9af81,54,55),(0xfa9ac,54,61),(0x25267,54,63),(25519,55,57),(0x215e6,55,59),(82410,58,62),(0x42a50,58,63),(0xf3057,59,59),(0x65d0a,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11169,![4,-3,3,1,-2,-1,-1,-3,-1,2,2,-3,2]),(128,![2,32,-7,0,-23,-31,39,10,21,40,16,-7,-25]),(985,![10,-8,26,-1,-11,-16,-4,-8,4,11,-12,4,40]),(24090,![2,-4,0,2,2,2,-2,0,-1,-3,-1,-2,0]),(385,![24,-40,2,20,21,17,-16,4,-15,-30,-14,-22,5]),(20171,![4,1,1,-2,-2,-2,-3,1,-2,0,3,-2,-2]),(443,![2,-18,-25,1,39,14,2,21,-6,-40,2,-29,-33]),(9,![1,5,-8,0,2,19,-40,-6,12,-26,-10,3,32]),(18369,![4,-1,3,0,-1,0,-4,-4,-2,1,4,-4,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5333

namespace W113Vega13.C08.N5335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xae588f7c4b1ea66c86fc4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xc31cc86d8b944f5caa6a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3423c171f827fe72ab232,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x1341174fe5671c2eb90758,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x87ecc0fbd0d0c144dd88a,0x110101021100,[.raw 2 0x35ddf5f 24 0x13802060401963c019635062b01290a1a78193c1002c50f]⟩,⟨2,0xc8e14a79b9b9a560ed3c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x687af3f48a5e6a067b70e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xf4c39fb84642ffd2ba22,0x1121001011011,[.raw 2 0x177dd75 8 0x13d020904013902]⟩,⟨2,0xb5e0ddf49fc1d0568adca,0x110201010001,[.raw 2 0x35fddfd 12 0x13d0139012d060131020104]⟩,⟨2,0xe23ae5e6146487c421a70,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x88b519269bc6778916a6,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x592bb5e5b09ec255975a0,0x121001010011,[.raw 2 0x377ddf5 10 0x12e02013d0139013106]⟩,⟨2,0x1fef5122545e922310eca,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x46097adef5259de9341e,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0xb8afe885b707943cea18,0x10210100100,[.raw 2 0x3df77df 23 0x139020a40053f021d021902140211020e140314010f13]⟩,⟨2,0x426f46631a0e37c0558a6,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x78f17a44900e081f79156,0x1001010101112,[.raw 2 0x1f77757 18 0x1400131012f022302010a013d0139012d06]⟩,⟨2,0x332df1d3a2619c65da516,0x1101000210001,[.raw 2 0x177fdfd 12 0x13f0223020c060127020604]⟩,⟨2,0x5f01efe18aaa2300b05e0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x100ff65438db959cef1b2,0x1101001211001,[.raw 2 0x177dd7d 14 0x13d0131012d0223080139020104]⟩,⟨2,0x58d9170685f4559e9c608,0x112010000011,[.raw 2 0x35f7ff5 8 0x13502013c020604]⟩,⟨2,0x780c2b488c05b6a09e1e,0x1001010101102,[.raw 2 0x1f7775f 14 0x1400131012f022308012e022404]⟩,⟨2,0x265fae3d46d3116fb9a18,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013b020104]⟩,⟨2,0x1cc8258864391f82c2020,0x1001020110011,[.raw 2 0x1f7f5f5 24 0x1963c019635062b01290a1a78193c1002c50f013b020604]⟩,⟨2,0x27ef5245d0cfe0f21295a,0x1001021110011,[.raw 2 0x1f7d5f5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5335.length) := [(0x109e0f306ec3705dd4adbc,1,17),(0x1d5096230cc1a851c61328,6,29),(0x5df37c26b42ecf1945b02,6,42),(0x1b536c9b41903c318ecd84,13,53),(0x2d234575d7240206c36a4a,13,64),(0x6e94c798d3a4cee447630,14,14),(0xbc1c8701f17a83fc3603a,14,64),(0x2f5727b093d99c8bdd4098,15,64),(0x1bb2380e5c491301a7b43a,17,64),(0x70c6ca248d722534c5aba,18,56),(0x550952cb383e8e4eb54e4,18,62),(0xa87a4fb993fd731595c,20,20),(0xbf08aa98dd6cb72fafdfc,20,55),(0xbac5861a040ebb356a3fa,22,61),(0xb58cfd55899c570293980,24,25),(0xd1ff147e1b3204865deb4,25,25),(0x9faa3720a3430dd43cfe,25,43),(0x47ce8874c58e031bfd20fc,25,44),(0xf672f38bc57d9146e931e,25,48),(0x1977465ae6620e8fac342a,25,53),(0xcb20cd2ada34230dcbd36,25,56),(0x9f1ffb68b02bcc6de838,25,59),(0x4eb7526bcb03f42686c24,26,61),(0x7722408bc77af47618f16,26,64),(0x5270f2a8d351b31cd7458,29,29),(0x1684d469c39e0bc9a1d1c2,29,45),(0x2b3f31483d9d5c4fc0caa,29,57),(0x2bc59999050b0ba958f3fc,29,64),(0x1002cfeb1d159f6172834,30,30),(0x113b17ceb12f01d873edc,30,44),(0x19f618af1c6ad09aa0bda,30,48),(0x1bb44710366bea7eb41d60,30,59),(0x8b4ebf65503c9a8a1ca6,30,61),(0xcad2b3070ca4bfc994556,31,51),(0x1789e06a8a849189ba4742,31,61),(0xa5115907a82e19fbd4c62,32,64),(0x1959aa1d3d4e97c4df5990,33,35),(0x7788c074d2c9b96f77b46,33,51),(0x41c9968f9d49598cb6f96,33,64),(0x5d536ecfe3c137b1f1770,35,38),(0xd3945f2099b3e91dc9482,35,43),(0x1529925558dd6b684b8be4,35,56),(0x7eeea40c8111c15f7eef8,38,55),(0x2e7c4cdeba8b3ea3b5389,38,64),(0x7b04371109be24b98906,40,47),(0x3a2d6d2338acccd8989c,40,61),(0x3c04bbd9e1c9814f3176e,42,47),(0x4f40749fb5b4987d1a53,42,56),(0x2f692bd33460496a77a6b,42,61),(0x1286a46429905d64501,43,44),(0x7b5776e438f92699bb62,43,50),(0x3f412c3f070bf639ab9c6,43,51),(0x2407114ace4d713757ef5,43,53),(0x24652d2b97e015e0aea4c,43,55),(0xc815015b34d8f37a048a,43,57),(0xa6f28dde416cafd0c8d09,43,64),(0xde36ffdb75e79896910a,44,44),(0xfe616a38683c212aeb7fb,47,58),(0x58b898eb61ab38fad4a1e5,48,48),(0x13c44204a0aef8faee264d,50,50),(0xb713ff87183a605794d57,50,62),(0x18948536a46429d30a4902,51,51),(0x8242479b76e602502cb6b6,53,56),(0x2627a786dfd0e10eed285,53,61),(0x2467c1908c50bc4fdd2739,55,61),(0x2434593ddd4d1602882732,57,57),(0x17ba7843258113514b2ec,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5335

namespace W113Vega13.C08.N5337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,27394,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x1feab,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x21e2d,0x210110001110,[.raw 2 0x3dd7f57 14 0x141013b013506012d0223020c06]⟩,⟨2,0x201ea,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,49365,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,18498,0x110120001100,[.raw 2 0x35dff5f 26 0x13b02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,12127,0x1101001210011,[.raw 2 0x177ddf5 23 0x541053f053d05351423021904130211020e1413013202]⟩,⟨2,59738,0x1101021010011,[.raw 2 0x177ddf5 21 0x541053f053d0a3b053506190211020e0a11013202]⟩,⟨2,0x2fefb,0x120101010001,[.raw 2 0x37dddfd 14 0x13d0139012d060140013d013106]⟩,⟨2,28204,0x1101001211011,[.raw 2 0x177dd75 25 0xf41053f053d0f351423021904120211020e14031415013902]⟩,⟨2,0x27716,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,45679,0x1021010100110,[.raw 2 0x1f777d7 12 0x140020c04013d0132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5337.length) := [(670,0,0),(1126,0,1),(1071,0,2),(1573,0,3),(2491,0,4),(1572,0,5),(1426,0,6),(831,0,7),(1665,0,8),(2210,0,9),(749,0,10),(2149,0,11),(1205,0,12),(1189,1,1),(2177,1,2),(1555,1,3),(1043,1,4),(516,1,5),(1952,1,6),(1791,1,7),(2065,1,8),(2242,1,9),(833,1,10),(2507,1,11),(2139,1,12),(969,2,2),(1530,2,3),(1325,2,4),(652,2,5),(1894,2,6),(1690,2,7),(2036,2,8),(2254,2,9),(836,2,10),(2520,2,11),(1899,2,12),(763,3,3),(1557,3,4),(1531,3,5),(1550,3,6),(1554,3,7),(1551,3,8),(1546,3,9),(1532,3,10),(1552,3,11),(1531,3,12),(0x1d2a6,3,18),(0x1594b3,3,35),(87984,3,38),(810,4,4),(2577,4,5),(595,4,6),(1020,4,7),(825,4,8),(1097,4,9),(2281,4,10),(321,4,11),(1531,4,12),(1095,5,5),(1571,5,6),(1347,5,7),(1262,5,8),(1302,5,9),(1592,5,10),(1318,5,11),(634,5,12),(1048,6,6),(2594,6,7),(1537,6,8),(500,6,9),(2705,6,10),(885,6,11),(1612,6,12),(0x2060d,6,29),(0x1811db,6,36),(0x58d22,6,45),(0x1a3b7f,6,51),(0x2691de,6,53),(0x11f2cb,6,55),(0x1840f8,6,65),(1360,7,7),(1887,7,8),(650,7,9),(2270,7,10),(1464,7,11),(1324,7,12),(796,8,8),(1444,8,9),(1828,8,10),(1435,8,11),(2001,8,12),(1254,9,9),(902,9,10),(1689,9,11),(2644,9,12),(825,10,10),(1840,10,11),(465,10,12),(589,11,11),(2669,11,12),(0x78b1d,11,61),(981,12,12),(0x2c6a1,12,31),(11504,12,43),(70684,14,59),(0x3922a,15,61),(60859,17,36),(55291,17,61),(0x212aa,18,65),(0x64be4,20,55),(34442,21,55),(0x1f33d,24,36),(33781,25,31),(0x1c772e,25,36),(11194,25,43),(0x25940,25,47),(0x24bc2,25,48),(0x2d8c1,25,53),(0x4aad6,25,55),(0x1a705,25,59),(0x963fe,25,61),(0x501d6,25,63),(0x26ac8,25,65),(83781,26,61),(23483,27,61),(54046,28,61),(0x65142,31,59),(0x60cc7,31,61),(0x1a00c,32,55),(0x2ea63,33,61),(70839,35,43),(0xd5a34,35,47),(0xe8c3c,35,55),(0xaf8ac,35,59),(0x39d9d,35,63),(0x2b295b,35,65),(3099,36,38),(0x59c072,36,56),(0x1cdc4c,36,62),(0x5a701,36,64),(0x40f93,36,65),(0x2f3fa,37,55),(56160,43,44),(29803,43,59),(0x22ead,44,61),(0xe94af,44,63),(0x2256d,45,61),(0x23518,47,51),(0xfc4cd,47,53),(0xc23e1,47,58),(0x22688,47,59),(0x1d148,48,59),(0xa15c5,49,65),(0x8f1bb,50,55),(0x14e6c4,51,65),(0x34bc8,52,59),(0xacf82,53,59),(0x3c9cf,55,65),(0x93d7a,56,63),(0x2eb2d,57,63),(0x9b75e,58,65),(0x27b06,59,59),(0xb73b8,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(472,![2,39,34,0,-28,-35,-9,-8,13,36,-30,28,40]),(36613,![2,-2,2,0,-2,1,-1,0,0,-2,1,-2,4]),(275,![20,-15,-11,0,25,14,-34,-40,-12,26,-21,0,1]),(134,![21,3,30,0,-19,-28,18,14,9,2,-40,13,31]),(1076,![29,18,23,0,-39,14,-25,3,-16,-19,35,-40,27]),(12636,![1,-1,-2,0,3,0,-4,2,0,-3,-2,-1,2]),(781,![40,-12,-23,0,-10,-30,-17,31,-33,40,6,4,-26])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5337

namespace W113Vega13.C08.N5338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1c016,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x27457,0x110120001110,[.raw 2 0x35dff57 25 0x13b0201041941193a1931022b0226322328190a1732067d13]⟩,⟨2,13233,0x110121001110,[.raw 2 0x35ddf57 35 0x13b020602010619410a3f193c053919360a321931012b1e230a221a190212140c5a1b]⟩,⟨2,0x27455,0x120101010001,[.raw 2 0x37dddfd 14 0x13d0139012d060140013d013106]⟩,⟨2,890,0x1101001211011,[.raw 2 0x177dd75 25 0x53f053d0a340533052c14230619041114030a011415013902]⟩,⟨2,22124,0x1101001211001,[.raw 2 0x177dd7d 25 0x541053f053d053a14230419021204111e0314130140022404]⟩,⟨2,13281,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,36318,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,3332,0x1101000211001,[.raw 2 0x177fd7d 16 0x13f013d013102230801400224020606]⟩,⟨2,27067,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013c02]⟩,⟨2,9930,0x1101001210001,[.raw 2 0x177ddfd 23 0x5410a3f053d0a3a052c1e23061904110a0c1913012702]⟩,⟨2,0x234f9,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,11697,0x110211000011,[.raw 2 0x35f5ff5 8 0x133022404013c02]⟩,⟨2,27428,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0x1d8ce,0x110201010001,[.raw 2 0x35fddfd 12 0x13d0139012d060131020104]⟩,⟨2,90913,0x1001020110001,[.raw 2 0x1f7f5fd 35 0x19410a3f193c053919360a321931012b1e230a221a190212140c5a1b013b0206020106]⟩,⟨2,15551,0x1201000110001,[.raw 2 0x1f7f5fd 14 0x13f0223020c06013b0206020106]⟩,⟨2,26147,0x1201001110001,[.raw 2 0x1f7d5fd 25 0x5410a3f053d0a3a052c1e23061904110a0c1913013b020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5338.length) := [(3484,0,0),(6194,0,1),(7084,0,2),(6594,0,3),(6504,0,4),(6239,0,5),(6645,0,6),(6841,0,7),(6295,0,8),(6965,0,9),(6062,0,10),(6641,0,11),(7695,0,12),(3859,1,1),(5510,1,2),(6288,1,3),(6856,1,4),(7183,1,5),(6636,1,6),(6363,1,7),(7143,1,8),(6003,1,9),(7648,1,10),(6463,1,11),(4501,1,12),(0x3682c,1,14),(0x98fc8,1,17),(0x6b0ec,1,35),(0x15913a,1,58),(0x2616ff,1,59),(0x2acf34,1,64),(402,1,65),(3080,2,2),(6908,2,3),(7106,2,4),(7289,2,5),(6608,2,6),(6913,2,7),(6148,2,8),(5528,2,9),(7212,2,10),(5415,2,11),(6083,2,12),(3500,3,3),(6510,3,4),(6677,3,5),(6604,3,6),(6641,3,7),(6420,3,8),(6698,3,9),(6518,3,10),(6545,3,11),(6973,3,12),(0x1550a5,3,44),(0x18d844,3,56),(0x119aa6,3,59),(3230,4,4),(6201,4,5),(6611,4,6),(6487,4,7),(6681,4,8),(7237,4,9),(5992,4,10),(7175,4,11),(7459,4,12),(3045,5,5),(6584,5,6),(6318,5,7),(6858,5,8),(7536,5,9),(5995,5,10),(7600,5,11),(7474,5,12),(3303,6,6),(6598,6,7),(6635,6,8),(6605,6,9),(6610,6,10),(6637,6,11),(6583,6,12),(0x254e1,6,14),(0x59773,6,23),(0x2755c,6,29),(0x5b579,6,31),(94729,6,45),(0x54dc1,6,51),(38751,6,58),(0x80959,6,65),(3372,7,7),(6432,7,8),(6852,7,9),(6341,7,10),(6740,7,11),(7210,7,12),(3516,8,8),(6337,8,9),(7066,8,10),(6653,8,11),(5670,8,12),(2675,9,9),(7620,9,10),(5321,9,11),(5048,9,12),(3107,10,10),(7745,10,11),(7189,10,12),(2750,11,11),(4620,11,12),(3154,12,12),(0x99e28,12,47),(0x4809a3,12,55),(0xb2e9c,12,58),(0x2ccb8,13,61),(24907,14,47),(42771,14,58),(76040,14,61),(0x7a176,19,61),(9011,20,48),(4701,25,25),(0x9c643,25,36),(15981,25,43),(52441,25,47),(48097,25,55),(0x82c9b,25,62),(0x6340a,25,63),(0x30087,26,61),(0x1dd19,27,61),(94347,31,61),(0x23a55,35,47),(0x1c486a,35,56),(18519,35,60),(0x8f102,35,62),(0xccf19,36,44),(0x46c8d7,36,56),(45181,36,62),(0x1ab1a5,36,64),(6716,40,61),(29563,43,61),(81973,44,55),(0x7fb6d,44,62),(0x73195,44,63),(0x3800c,45,45),(0xa0615,45,59),(0x3ff4d,47,58),(0x12a008,47,65),(0x9d9de,51,59),(0x42cce,52,56),(0xa7818,52,59),(0x96deb,54,61),(0x1787e0,55,56),(0x5f81b,55,57),(0x614a6,55,64),(0xf4b1b,56,58),(0x14aefd,56,63),(0x1f5e3,56,65),(0x18dec,61,63),(83390,61,65),(0x70b1f,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(176,![13,-24,-28,4,17,26,0,10,-12,-37,27,-40,-39]),(168,![19,-40,16,6,8,-4,0,8,-16,-6,-17,-14,37]),(83562,![1,1,4,0,-2,0,0,-2,-2,1,3,-2,0]),(745,![1,5,19,-2,-16,-9,0,-3,11,6,7,-12,40]),(827,![21,-40,-2,23,-6,11,0,22,-34,-10,13,-32,7]),(280,![24,-3,-17,-40,-5,-24,0,18,1,0,5,-2,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5338

namespace W113Vega13.C08.N5341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x10dc3fb7f19277215ac,0x20110100100,[.raw 2 0x3fd77df 12 0x13902013f012e012c020c08]⟩,⟨2,0x31718bf71ea1462f150,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x3977b862dfe878477c,0x1020110100100,[.raw 2 0x1fd77df 12 0x139020c04013f012e012c06]⟩,⟨2,0xfee9aacc2e4b5a9ce0,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x30d42ffcf85afb7274c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x4e840d14364a347de0,0x10210100110,[.raw 2 0x3df77d7 14 0x139020104013f012d012c020c08]⟩,⟨2,0xe530686ad6aca79222,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xef9ee983b4b74c363a,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x7c53d487eb585b6eb6,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0x3f6ad7db78c619e73c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0xa5a55ca8dd1b0911d6,0x112010000011,[.raw 2 0x35f7ff5 8 0x13502013c020604]⟩,⟨2,0x22e8d66b2d40ddfe360,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x248ac30b4023a3e2550,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1cf8aefc21e2f203e8e,0x1010210100100,[.raw 2 0x1df77df 14 0x139020c04013f012d012c020108]⟩,⟨2,0x11dd0196b2b0157bf00,0x1010210101110,[.raw 2 0x1df7757 17 0x53f0a2402200219041402100f0d012d02]⟩,⟨2,0x73d5e50cfe7ebd1bf2,0x210110001110,[.raw 2 0x3dd7f57 12 0x13b020104012d0223020c06]⟩,⟨2,0x54cfb4967ccfd974d9a,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x50cfb16132167549fa,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x19e3d4cff33b0ece280,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x4e0241cec6f3dd5f86,0x1000110121100,[.raw 2 0x1fd775f 21 0x53f053b05300a240220041904180a0c0f11012e02]⟩,⟨2,0x14b6367616a03b0019e,0x1101001211001,[.raw 2 0x177dd7d 16 0x13f012d012c0223020c0a0139020104]⟩,⟨2,0x1012f3a21252f60950,0x1001010100102,[.raw 2 0x1f777df 20 0x13f013d012d0223020c0a013f012e012c022408]⟩,⟨2,0x22f07a4f68c65c692aa,0x1001010101102,[.raw 2 0x1f7775f 14 0x13f0131012d022308012e022404]⟩,⟨2,0x11000267b12d6d9618c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3d9ecf70b238766e698,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x7687aed80167b4baf0,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013b020104]⟩,⟨2,0x1625353d463e2d463f2,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x19088cdaeeb1be69412,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x1aa6eae902b268c0516,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x849f6cb8392b536260,0x1020010001111,[.raw 2 0x1ff7f55 12 0x13f020139012e012c020c08]⟩,⟨2,0x17322b19acab48ddc32,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5341.length) := [(0x15c9a8d809ec5f03e34,1,14),(0x13b9187c4c02e414555c,1,20),(0x2560e027bc92a39df14,1,29),(0x9b294b768a57e1c96c,3,40),(0x15cdb23447b5320dcfc,6,32),(0x22b3b1ab0572553409e,6,38),(0x1473978084386c6e6e0,12,17),(0xf49b56aedd520f5a936,13,63),(0x1dbfd6aea1c1b07249a,16,63),(0x37fd584726cff92e120,17,17),(0x4548f4bb131a9ef876c,20,25),(0x842b93ec760d3dcbf2,20,44),(0xcb514a5b73378d6a590,20,55),(0xb234e742cc8a1aaaa,21,59),(0x8d9bf0f05311c2f038,22,25),(0x171baa9346519608e974,22,59),(0x2f1bdff5effdc6cd12,23,44),(0x195e74cb0496e4e96114,24,35),(0x48bf43171d9fc038870,25,25),(0x21462f080b23ebf78d94,25,35),(0x3bad3aaeeb1a9f9f1c,25,38),(0x550812a4686a83a59c,25,43),(0x6b33033512ed8d87fd2,25,47),(0x326d191b27ae843c9e6,25,50),(0xe4c1dfbc161663aae4c,25,55),(0xa18e4ab517a6a8ce7ac,26,63),(0x747b19fb8473a1264d2,27,63),(0x1631192d0459cab2dfc,29,29),(0x12ada77277d769112640,29,45),(0x519e9b64bcd33e024c2,29,51),(0x12112a0945495aa67f68,31,35),(0x48d5a1d7b7a2264e5d0,31,63),(0x34415ccdb699db154e8,32,36),(0x65a078ebbd7cd000f58,32,44),(0xb61465ea71409501150,32,59),(0x1af26f5a168f2172414,32,61),(0x196132ea01497fa7452,35,43),(0x7d958ed3a9b85faab18,35,59),(0x15846f275dd6eff4fb6,36,43),(0x800242d2bff741c88d5,37,61),(0x7176507b589482d619,38,44),(0x11d11a9152dbe12d16,38,61),(0x9491d168ea618ef60,40,45),(0x6fb080d9167aa7f139,40,63),(0xfe9bf537c1d74d7043,41,63),(0x12a2ad144d410b1df43,42,63),(0x2d3fb4eed97977ebfff,43,44),(0x551a34bf7080f79dca,43,53),(0xc8b67171dbcc718e45,43,54),(0x106b523839561a8aea8,43,59),(0x11cfa6e70b282e876ab,43,63),(0xedb0f4528cc65974da,45,46),(0x6632d56f77fe42fce59,45,53),(0xc5e13dd3db732b5da9c,46,51),(0x2b982ce1ef57935944b,48,56),(0x8a7c3fb5b1e75bcbb01,50,50),(0xfd2719b649aa424f22e,51,51),(0x2e38eb7c13b44fad9a9,52,52),(0x2b70bf043947a47d954,52,53),(0x5113eb2f9726d0d187c,57,57),(0x5cd95ff4ebf2bec45ea,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5341

namespace W113Vega13.C08.N5343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x45e34ebc825679f1ea4ac,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x1b562c91d012fbb5f3fca,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x2a3de7965b746dbb383cc,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x59b8ce3edc206115ac2dc,0x110201010001,[.raw 2 0x35fddfd 14 0x1400139012e020c080131020104]⟩,⟨2,0x1f2d76940d15fc4cf8634,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x444e128f5966bdade7770,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xad5c5d751f558323cda4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xd9d9c50bcb83be67b0aa,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1db0071d2be9ff56d63b4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x4d09a9ba6d39653b3b056,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xfed6cfbb0a5f5e4cfecc,0x1110100021100,[.raw 2 0x15dff5f 32 0x138020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0x26ba39e483d5f63fd00a,0x110101011200,[.raw 2 0x35ddd7f 18 0x1380206040140013d012f0223040c02010c]⟩,⟨2,0x1f4517ff0d288fcfd8f94,0x102101110000,[.raw 2 0x37dd5ff 10 0x13f02012f020c020306]⟩,⟨2,0x60ce9df9f4599d21b66c4,0x100101011002,[.raw 2 0x37ddd7f 32 0x140023c3c2336462f192e012b022a012946220a1a181634150413181001fa1b]⟩,⟨2,0x4f22f7b83f7e13b260ea,0x100201011001,[.raw 2 0x37fdd7d 17 0x1400205390538021904140213020e0a0d]⟩,⟨2,0x3bdab4c0fa360cfd1243e,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xcdc69fa269bf5f0375f0,0x10120101100,[.raw 2 0x3ddf75f 23 0x132020540053b0538053506190211020e0a0c0a010a13]⟩,⟨2,0xe89e4d3d778161fcec90,0x10110200110,[.raw 2 0x3dd7fd7 14 0x139020104012d0223020c020308]⟩,⟨2,0x13ef3ddf44990fabc5928,0x1001210100100,[.raw 2 0x1f777df 12 0x13d020c04012e0224020306]⟩,⟨2,0xa3edd89d96805eed5b02,0x2110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x3716ec9224e3cf4acc12,0x101000211001,[.raw 2 0x377fd7d 18 0x140013c01350223080139020c0206020108]⟩,⟨2,0x3fed73ead74307ccce3e,0x1101000211001,[.raw 2 0x177fd7d 18 0x140013c01350223020c0a01390206020106]⟩,⟨2,0x31f65c26d2030d143a704,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104012d020c020306]⟩,⟨2,0x117365dfd83d20642d9f6,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0xa0d42974d12e735f772,0x1110020010001,[.raw 2 0x15ffdfd 10 0x1360201370206020106]⟩,⟨2,0x19fe600d8e4e0a55ec74,0x10111200110,[.raw 2 0x3dd5fd7 18 0x13902060201060140013c01350223020c0a]⟩,⟨2,0x3285950acfb6a3c98fec6,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x19d036bbf770fbf9e0b02,0x200101011001,[.raw 2 0x3fddd7d 27 0x14002053f053d0a3805351423021902140210040e140c0a010f17]⟩,⟨2,0xf585ff0c145ad3f620b0,0x112010000011,[.raw 2 0x35f7ff5 8 0x13502013c020604]⟩,⟨2,0x10f9f5eca1c4018e22cbc,0x1010120011,[.raw 2 0x3f777f5 35 0x5400a3d0a3c0a3805371e350530052c012b0f27142312191e01321b0138020c020606]⟩,⟨2,0xcdd2728760f04045b38a,0x210010000101,[.raw 2 0x3df7fdd 10 0x13e02012c020c020106]⟩,⟨2,0x2178dc1dfbd0d60295252,0x110020000101,[.raw 2 0x35fffdd 23 0x13e020540053b0538052c061904140a0c0a060a010a13]⟩,⟨2,0x31b820b7b9b0fbe7dd8b4,0x1001010100211,[.raw 2 0x1f777f5 18 0x140013d012f0223040c02010c0138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5343.length) := [(0x254e26dc3dca1854764ea,3,38),(0x71532d1b0e6f9fcea2e6,3,41),(0x261a41f8c9290bd3479cc,6,41),(0x20a38403e7aa553b2d5be,6,42),(0xa0e4dc9a933aa18c60d8,12,40),(0x791b7daf05210c80824d2,12,43),(0x3c398d59c3d112caf7868,13,14),(0x8cb020469ecb4edb6c6fa,13,53),(0x326e4a76819f3884f30a4,14,14),(0x233c7afdba92d3b87e7c8,14,46),(0x35aebd8d04211b9569d34,14,51),(0x5f2753a1c79c9b67f40fa,14,52),(0x4fcb46d90dc523852d31e,14,53),(0x5014e345d522dd7d5e85e,14,58),(0x1a501c20edec01196e1b8,16,16),(0x1639aca3b88e5fe1901a0,16,32),(0x3f8a2e9ce36c3a78937a,16,43),(0x10e53f5e48d81d59caed9e,16,56),(0x14dcba758bd106816e824,17,17),(0x1d20800b2daefce9fcedc,17,32),(0x76f82c6103c11282778ca,17,63),(0x226a46447fc0bd4920ec8,18,25),(0xf787cff355bbab279d27a,18,56),(0x1e0a67992838299903f88,19,64),(0x184e7a9cf7cd0c3471da8,20,25),(0x30120699001469f251804,21,57),(0x76dc15314be1dad631a74,24,25),(0x69d09a210697fd49f805e,24,44),(0x664830541c9d5ca0cea28,25,25),(0x1d084f8df0a69c6d3f8a,25,40),(0x131f9699f86c0e27fc614,25,44),(0x428d3995f8ed06119e18c,25,61),(0x435b1875dfec8c2c07100,25,63),(0x5b35d852c08a5ce10eade,26,64),(0x3a871c5cedbb822cdfa74,29,29),(0xd6291b7e5f154370c97e,29,47),(0x4a69320012cec3164914c,30,30),(0x6724982b7407dc7cfa734,30,56),(0x5e9f0dc70ad18b8f906e0,31,35),(0xb86a10c0ca890890fdfd0,32,48),(0x8a1ad4b1c2de5158b90c0,33,53),(0x1d83ff7d7cc57a1c9cb05c,33,64),(0x2c98a00772df68a33ec9a,35,42),(0xab0533bd9c11249451b64,35,43),(0x29bc003087f25d235e301,38,64),(0x3ea5555e751e9fda5780,40,47),(0x7181855a93bc6f32c151,40,56),(0x302b7075b27645bd146c8,41,64),(0xdb263b52264354fa8f,42,47),(0x16cc33c0afe77fe341f42,42,56),(0x20075e43a9937530d128,43,51),(0x2c28638c1011b37d45d30,43,53),(0x17021bf2f085349814810,43,59),(0x187c0bd8db366f3af98ab,43,63),(0x4a38750f7dd42056b9ec2,43,64),(0x48b88c62dea39eb28da59,47,51),(0x1b1e6c7d672f3da4344ee6,57,57),(0xed293e7322e30e9c5d83f,58,58),(0x8f9910f75273eb7097fc4,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5343

namespace W113Vega13.C08.N5345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9b5f8a3cd45f8f836b3c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x15aa603d8c7e4ac5e54e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x393850c275b42a41dd3e,0x110100021100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x166f8bdef6b100f3e1b8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x5d1055a03d401682a7b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x795991f9afd5190c608,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x991731bc2be3f0a78d30,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x2b92f46eaae7d732282,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x1e0ed64cf7924b2d29d4,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3872ed62e0111338db2a,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xb0fb1188362ed9f53e,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x31101cff67c98cc9c5ec,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020140020304]⟩,⟨2,0x17b606de5c538275320c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x18626c198901098ca19c,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0xc20cce6feb9c8f0cc40,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x54f8ee2278b54aad9f30,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x10ef40d3a0088a0afd3a,0x1002101111100,[.raw 2 0x1fdd55f 8 0x13c020604013502]⟩,⟨2,0x126d868862f783615820,0x1012010101110,[.raw 2 0x1df7757 8 0x140020304012d02]⟩,⟨2,0x547cb5c6e79d1bec73b8,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x812a00e4766fbb50d2c,0x1001011120011,[.raw 2 0x1f757f5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5345.length) := [(0x1ec936d694f17c2ad6fc,1,19),(0x101e65e76c785b2346814,1,29),(0x149a2b68f990f1dd734c8,1,30),(0xf53660236018361b1d28,1,52),(0x2582165a97cf99da9ca88,1,53),(0x28fbd28adb797932638f8,3,32),(0x37141cc750ec0e58358,3,38),(0x2fc0756d0ddc15ef55fe,3,40),(0x227ef9c387dab79c7570,6,32),(0xc1a6cc6419f15e994028,6,37),(0x3d8bcde7ee2eea9e24c,6,42),(0x12cc6578d24884ce0d11c,6,63),(0x1aa1cdd174aaaff5642ba,14,65),(0x53970edc884b59b2b418,16,36),(0x215d07d8d49cd00ff64a,16,65),(0x46117e45e4d7eea0ab42,17,60),(0x280962691a247d9bae52,20,47),(0x18ea4a2e1da943863c760,20,65),(0x10355b3672f798d0a84e4,21,61),(0x9a1341b6c51831179954,22,56),(0x93810110604e4602c324,22,65),(0xfa62293a860f2ccd1f4,25,25),(0x664b1f87a93b219afa0c,25,36),(0x210b8b90c459347e21fc,25,43),(0x69bc09e05138b3ad3336,25,52),(0x22d93326c773f6601f260,25,55),(0x619948c0b2a38071fba8,25,61),(0x86239c7409708d98e8da,25,65),(0x1e8a1966a6ee2f7ef986,26,65),(0x11afc173c51a981502e8,29,29),(0xe963636e3d73bf5c20da,29,45),(0x29ff0b3303f0e31a7afe,29,47),(0xcc1ac64500f5426d5620,29,52),(0x38cce97f041c31f66d7c,29,58),(0x602a0558c2e8e57534dc,29,65),(0x9ca7197c9bfd8f8e1ea0,30,36),(0xa4a3ef59246f324e01c2,31,65),(0x7c8696e131d1d1164f04,33,63),(0x5c903908c1f3955507ca,33,65),(0x43491f654f5f56bb74e74,35,36),(0x235d4a250359956e3108,35,43),(0x7a5ebb13e67b4793cfe6,35,44),(0x3c29e231eee6329317ce0,35,56),(0x68eec8524810ace57a48,36,43),(0x4b1be73ed7a92322579,38,55),(0x193f3876df18bd0891fd,42,65),(0xeb91e48aed3e15a7c,43,43),(0xd122622c517a3c1b003,43,44),(0x3ba48f3990ab2ce37e9,43,48),(0x3f7a048dcefd931b38f1,43,53),(0x31b8cfea1b8c5a8e3190,43,56),(0x45a38bf2363ad109da3,43,57),(0x149f87f057a1487585f3,43,63),(0x626d081d604377835025,43,65),(0xda1e7e547e53ffec1f15,44,44),(0x6902b36ee3ce19348ca9,46,55),(0x16ed283447926ebbf2341,47,47),(0x3e8abb232b12a0b9452b,47,53),(0x1a1bc927529933f870add,47,65),(0x3c3706b532bcf2e97f58,48,48),(0x18ac653a7fcee1039f3b1,50,50),(0x6a50b9e0bbf2e0c7607a,52,56),(0x170cd41ce2a85230f4d77,53,55),(0x7b8342a1e016cccf9ab2,54,55),(0x686682b04e5bf1471b249,55,56),(0x1480db6badcdca7b4fd33,55,57),(0x1925c1be113ded2723b28,55,64),(0x53d2f721877855eaa7808,56,58),(0x8292fe9385683367afa7,56,60),(0x11c0440dd123f553fb1ec,57,61),(0x1a3394e44fc76cbae5178,58,63),(0x14d0fa7d5efa821d5ef82,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5345

namespace W113Vega13.C08.N5347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x579f6b891962ad12a232,0x10210100100,[.raw 2 0x3df77df 12 0x13902012d020c0203020108]⟩,⟨2,0x5dce02b62262fa578182,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0xe723985a8ae22cb2ea96,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x9f17c25311299358b064,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xd2589bd850ec45a9d88,0x10120101100,[.raw 2 0x3ddf75f 14 0x1320201420136012d020302010a]⟩,⟨2,0x590c9a6db96004c90c42,0x1012010100110,[.raw 2 0x1df77d7 8 0x14002012d020304]⟩,⟨2,0x107a18dcc7100cc9a302,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1accfc2301b2e14ee66,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x169d644d9531ffecf2e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x808b65cf0583618a6e16,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x10cad19aa9646d22471b4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x18cd6cf7f6444ebb2a1c,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0xfc6aeba3bee4a49f0e6,0x1100101110200,[.raw 2 0x17dd5ff 18 0x1420138012d02240223020c0c012f020304]⟩,⟨2,0x422fb6c014966c7c7c36,0x110101021100,[.raw 2 0x35ddf5f 24 0x13802060401963c019635062b01290a1a78193c1002c50f]⟩,⟨2,0x7b92949b2c9d8a72799c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x38566e3f7be825a8ae4a,0x110100010201,[.raw 2 0x35dfdfd 13 0x1938012b012a19070142020304]⟩,⟨2,0x2709fb12ed6127bd6ea2,0x1001010100211,[.raw 2 0x1f777f5 31 0x3c420a3e193d1935323419310a30022b1e230e19081604135f190138020604]⟩,⟨2,0x2812204cdd5eebea7d18,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304014002]⟩,⟨2,0xe02695203d587380c608,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060141020c020606]⟩,⟨2,0x5728a3e649ec7280b538,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5347.length) := [(0x2a7e1171ce6e23b032b4,1,43),(0x1f7bf4ff4e61b6d31fa44,3,22),(0x9b2381669cae7e271eee,3,38),(0xec7cdd7ddec113bd17a,3,40),(0x85168f3cbe64e48f9ac2,3,41),(0x59a9591d4f7d699efc62,3,42),(0xed587d4b8dca2b5c330c,3,43),(0x1ce4ab29cf3e89be3db40,6,62),(0x7611e2f3d2b160754e3a,13,52),(0x461200bef3d0eae80e42,13,62),(0x38cc24e97794a5704378,16,36),(0x196e9b6343daeeeec458,16,43),(0x329c463c4efaa50b9ec28,16,66),(0x3d525a05db3d7ae55f6c8,17,56),(0xdacc66c4408bf4d8ad04,18,36),(0x19dee597ec516d39c20f6,21,66),(0x2afbe398b74d194e90768,22,36),(0x4cb32bd56b25c9f937884,22,59),(0x1df64b2cd67983f171916,22,66),(0x1c2140c4bf630974d6000,23,35),(0x16dedfbef9c38e1c7d838,24,35),(0x4937d433301bf487fa0,25,35),(0x24dfc5cf0ffa701430fe,25,43),(0xf46040f141904e08b40,25,48),(0x18545ac229a6858cc2568,25,61),(0x1467abda48cf98a10f4c0,25,62),(0xc8cb0963aa820323c392,25,65),(0x172439c67cb29e9fc26b6,29,52),(0x5b1431d515c9217545e2,31,46),(0x155a8fc3eb40c46e0628,31,62),(0x41c5a10a313fb6ddb8044,32,36),(0x1a2a7a5d0fe1dac2e5af6,32,59),(0x1c041802aae249c54de5a,32,66),(0x130366db47dafa3b3c874,33,53),(0x22bbe0d790b9537c0e67c,34,36),(0x12515c3dda43ff3e2393e,35,43),(0xa9ba638c01648715acbec,35,55),(0xa9335dcfce0e37fe66a86,35,59),(0x86e1746328cb3ee984772,35,66),(0x2df02f676d97cb87528c,36,42),(0xb0185c555d76a6eed28a,36,43),(0x6de0cda6c8a0badf4d47e,36,48),(0x31177923ce71e9e276cfe,36,65),(0x9f1544fef14af918742,40,66),(0x12fd29ce22f121142ab2,41,66),(0x73372f70474a77a53f0,42,66),(0x1ebc0904797e98cbdfe,43,48),(0x4bb94692caadf9d96a20,43,53),(0xf9fbbb844145c3cc15c,43,54),(0x3d88f7ac4a4e73339a89,43,56),(0xa0b6e6353f5c274a5ee9,44,65),(0xa5a160e45fd31b140453,45,56),(0x2ec71859be9adbc3e6969,46,58),(0x14ea8238ed65b6a3c31ba,47,52),(0x43b2148fde0b8928d171f,47,53),(0x2b54e61c5809e7feee23,47,54),(0x1b1ea32b96ef6e77ce15c,47,58),(0x68a133934d2be9ea5a7d,48,48),(0x2873efbe8981ba3724918,50,50),(0x16bccb9efa8202d5a2467,50,62),(0x1d6ddd81885e05e33e76f,52,52),(0x4a94210683ca593a7430,52,53),(0x161b6fd96e9409794047a,54,59),(0xd206c779cfdaec5906e4,54,62),(0xb6df69930530fda5513d,56,56),(0x2a66dfbe8e1f0492d16e6,56,59),(0x35e1feea0770b33679150,57,57),(0x112b0cdc160451723e032,58,58),(0x1cee755c6229707b04f98,60,60),(0x9bc1c79652ce6e93b6bf,60,65),(0x38e96a654bb27793081d8,63,65),(0xadb6840c5de8401b89df,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5347

namespace W113Vega13.C08.N5350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,24031,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201440135012d0223020c0a]⟩,⟨2,0x36824,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201440143013506]⟩,⟨2,0x26daf,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1c71a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,1011,0x100101110200,[.raw 2 0x37dd5ff 14 0x144013f013e06012f020c020306]⟩,⟨2,35180,0x10210100100,[.raw 2 0x3df77df 14 0x1390201440135012d020c02030a]⟩,⟨2,28690,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,27104,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,19635,0x1101001210011,[.raw 2 0x177ddf5 14 0x1440135012d0223020c0a013202]⟩,⟨2,894,0x1101001211001,[.raw 2 0x177dd7d 16 0x12d0223020c02030801440139013506]⟩,⟨2,39801,0x1021010100110,[.raw 2 0x1f777d7 8 0x140020142020604]⟩,⟨2,0x2e07f,0x110010001211,[.raw 2 0x35f7f75 16 0x144013e013502030801440143013d06]⟩,⟨2,0x1e9e0,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,10779,0x1201101111000,[.raw 2 0x1f5d57f 12 0x12c020c040144013e013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5350.length) := [(8612,0,0),(16868,0,1),(17322,0,2),(16821,0,3),(16617,0,4),(16745,0,5),(16999,0,6),(16422,0,7),(16650,0,8),(17171,0,9),(16553,0,10),(17228,0,11),(17189,0,12),(8450,1,1),(16910,1,2),(16850,1,3),(16803,1,4),(16805,1,5),(16933,1,6),(16908,1,7),(16838,1,8),(16837,1,9),(16917,1,10),(16862,1,11),(16907,1,12),(0x36c16,1,45),(0xc77a3,1,47),(0x1980f3,1,58),(9011,2,2),(16888,2,3),(16068,2,4),(16583,2,5),(17114,2,6),(16216,2,7),(16453,2,8),(17291,2,9),(16573,2,10),(17482,2,11),(17533,2,12),(8433,3,3),(16765,3,4),(16851,3,5),(16855,3,6),(16901,3,7),(16873,3,8),(16853,3,9),(16910,3,10),(16893,3,11),(16853,3,12),(0x9dce5,3,24),(0x7394a,3,25),(0xa3d9e,3,26),(0x945a1,3,30),(0x5f39b,3,32),(0x253d74,3,46),(0x32d67e,3,54),(0x12bee3,3,56),(0x11e10e,3,64),(8729,4,4),(17092,4,5),(16644,4,6),(17229,4,7),(17114,4,8),(16656,4,9),(16951,4,10),(16480,4,11),(16426,4,12),(8517,5,5),(16538,5,6),(16869,5,7),(17054,5,8),(16849,5,9),(16814,5,10),(16741,5,11),(16662,5,12),(0xbee59,6,6),(17177,6,7),(16540,6,8),(16648,6,9),(17145,6,10),(16790,6,11),(17040,6,12),(48172,6,31),(9216,6,51),(8854,7,7),(16946,7,8),(16307,7,9),(17417,7,10),(16222,7,11),(16553,7,12),(8559,8,8),(16800,8,9),(16876,8,10),(16697,8,11),(16597,8,12),(8601,9,9),(16520,9,10),(17219,9,11),(17064,9,12),(8628,10,10),(16501,10,11),(16736,10,12),(8701,11,11),(17159,11,12),(8623,12,12),(0x150bde,12,47),(26718,15,68),(0x61daa,16,68),(49578,20,59),(48241,20,61),(2486,25,29),(2469,25,32),(0xbb069,25,35),(9905,25,43),(0x26e29,25,44),(0x3ca0a,25,56),(24467,25,65),(18001,25,66),(20243,28,68),(0x2dcdc,29,59),(57665,29,62),(0x300de,29,68),(0x1deb7,30,68),(0x28181,32,68),(0x95c67,34,68),(0x44046d,35,36),(0x1b7c8,35,43),(0x9de20,35,47),(0x12c713,35,50),(0x30769a,35,55),(0x1012c5,35,59),(0x188510,35,62),(0x283b3,36,43),(0x181e73,36,47),(0x6b46c,36,56),(85958,36,65),(0x4e9f6,37,68),(2647,42,68),(14277,43,53),(22069,43,63),(123,43,66),(0x369e2,44,44),(0xaffc8,44,56),(0x29e15,44,65),(0x72ab7,44,68),(0xe01dd,45,46),(0x94782,47,51),(0x1c4fd,47,52),(0x82d18,47,53),(53444,48,66),(0xcd2d9,50,55),(0x41344,50,59),(0x6f525,50,61),(0x81c36,51,62),(65998,52,62),(0x2a4e4,53,68),(0xa2844,56,66),(43843,57,61),(0x8234a,58,59),(0x35f50,58,62),(0x4873b,59,65),(0x9fc25,59,66),(0x6f99e,59,67),(0x8e283,61,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(584,![21,0,40,0,-25,-8,2,-31,-13,20,-17,26,22]),(0x1a474,![2,0,0,0,4,-2,0,-1,-2,-3,-1,2,-1]),(624,![1,5,15,0,-15,-18,40,26,-19,-16,22,-10,13])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5350

namespace W113Vega13.C08.N5352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x15c116eaf5268e74e0,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x1a7065d9a8fad5260,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x103cef987e074c45c8,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060145013c012d06]⟩,⟨2,0x44d3869bb42b59988,0x110120001100,[.raw 2 0x35dff5f 26 0x13b02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x17cea8292927d3ca4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2ec3f90e3c2bafa30,0x1012010001111,[.raw 2 0x1df7f55 10 0x12f020c020306013f02]⟩,⟨2,0x293d8b4dacf951654,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x8ca22af5815ade3d4,0x20110100100,[.raw 2 0x3fd77df 10 0x1390201430203020106]⟩,⟨2,0x35f6713e26252e384,0x1020110101100,[.raw 2 0x1fd775f 10 0x1450142013106012e02]⟩,⟨2,0xcaeac4ec8033a97c,0x10110200110,[.raw 2 0x3dd7fd7 14 0x139020104012d0223020c020308]⟩,⟨2,0xab2fa44fe8a5ee4,0x110010000201,[.raw 2 0x35f7ffd 10 0x13e02013c0206020106]⟩,⟨2,0xdb3fa2c1a7f0a16cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x25cc19ac9a1b7eff0,0x1001210100110,[.raw 2 0x1f777d7 12 0x13d020c0201060142020604]⟩,⟨2,0x4661fb8942c06d094,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x4195e697f626a27ac,0x120101010011,[.raw 2 0x37dddf5 14 0x12e02240401450144013c020308]⟩,⟨2,0xab1d61ef0eb3c6ad0,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x82f4de9c99b3a2b6c,0x120101011011,[.raw 2 0x37ddd75 14 0x142020602010601450144013c06]⟩,⟨2,0xdb9cf6b225660db80,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x6c725b3920a0c38,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1f7df97ebf655a2dc,0x1121001011011,[.raw 2 0x177dd75 10 0x1430203020106013902]⟩,⟨2,0x136207f5cdf6cd3c,0x1001101110210,[.raw 2 0x1f5d5f7 14 0x145013c012d020108013e020304]⟩,⟨2,0x1ee990c2d8946dd44,0x10210100100,[.raw 2 0x3df77df 12 0x13902012d020c0203020108]⟩,⟨2,0x72d6cec20b87ad3b4,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104012d020c020306]⟩,⟨2,0x3143d07a654861af4,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x5a67405f591636e4,0x1010210101100,[.raw 2 0x1df775f 12 0x1450142013106012d020104]⟩,⟨2,0x25c29fb3559a0dcfc,0x1001100110210,[.raw 2 0x1f5f5f7 14 0x141020c020106013e0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5352.length) := [(0x21b4896397d677e8,3,27),(0x1f7a0df8122a7464a0,3,30),(0x1441352bd997841ee0,3,38),(0x7c3f73e9156820760,3,41),(0x15baca580aa9b4822c,3,43),(0x5714dd80d31542252c,12,52),(0xc8636be3b41227c94,13,56),(0x6edf6935ad5f0e2b4,16,52),(0x197cfc458e8a0c8794,16,55),(0x15fca68bd87f19782c,16,65),(0x975dd5a1cc4220ba4,17,52),(0x1cc2ab580eca8254f4,20,53),(0x15d3ce7cba26eda41c,20,59),(0xcb95306d09ebb2400,20,69),(0x17bf0e8517b97ea00,22,53),(0x15c9209c5be5801178,22,59),(0x289d61f26e395e0c6,23,69),(0x1eb7f654fbac7d3c9a,24,69),(0x2a6de9148e34630d0,25,33),(0x199d35f2e0cf2bb558,25,35),(0x14307a5189511f4b0,25,39),(0x55b9d04b502722770,25,43),(0x2c194ec88f713e01cc,25,47),(0x8bedefae2f38b032c,25,52),(0x167faef50edee5bdbc,25,57),(0xf7c871dfcd783b850,25,65),(0xdbb5188844f16989e,25,69),(0x12a8feb4fe16bbdc48,26,36),(0x5ceb6d3f2a2965106,26,69),(0x10c6b82071f34fe4d4,27,69),(0x35ef97f4fd875acbc,29,44),(0x33a13e3c9d91c22ae4,29,45),(0x19120151996d5c7b58,30,69),(0x5d7f54c39c74291264,31,53),(0xff597760da51efbc0,31,56),(0x5a2d9684f501d69e8c,31,69),(0x91a463c29e1d734980,32,36),(0xbb945cde867301c04,32,44),(0x312e7206ee30743fc8,33,56),(0x12826b1f4100d5088,33,59),(0xc72dd1a7a0fa0c760,35,43),(0x1884eaf2bad8facd24,36,43),(0x311ad4b12c909ebc70,36,65),(0xaf0da574110d0aa6,38,56),(0x5ee0ebc2f0fa1b916,39,39),(0x2b047121771f9ba5c,41,69),(0x220b6234c926fc341,42,69),(0x4c25d4263050e7c2e,43,44),(0x8e22c2816dd0c99b8,43,53),(0xa511dd6338145be7a,43,59),(0x309b78ad4f0bd5dd0,43,66),(0x1a9165ecfc330e988,43,68),(0x49444496c7bd7fedd,43,69),(0x7864d903cebcfe8130,44,65),(0x179f8ed94f71033ec0,45,56),(0x2485d7cf58a3d50ca8,47,68),(0x13c79b223e6fc39cb8,48,48),(0x7dac478a10108dcd6,50,50),(0x4b7c67c5005f2770c8,50,55),(0x15cfa47cbeac9a5b16,50,68),(0x18f6729c425e1d36a2,52,53),(0x13c79b223e6fc39cb8,55,68),(0x60ef382fbf0a3ea04,56,59),(0x20f4f7d2cc4a2c6568,58,68),(0x325e6f99fd6dacf198,61,69),(0x377873f11a0fcb352,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5352

namespace W113Vega13.C08.N5354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4236fc3400,0x100100111200,[.raw 2 0x37df57f 15 0x1300201460140013a012f0206020b]⟩,⟨2,0x1aad9ad980,0x100100121100,[.raw 2 0x37df75f 17 0x130020246014301400139012e0224020d]⟩,⟨2,0x1c16388aa0,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x74f9c5d00,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x69111a20,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xcb0a03c0,0x10120101100,[.raw 2 0x3ddf75f 14 0x132020146013f013e020c02010a]⟩,⟨2,0x667b588380,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x3d4610de0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x8a2bcae20,0x101201011001,[.raw 2 0x377dd7d 10 0x1450206040140022404]⟩,⟨2,0x15a3cadbc0,0x1101201011001,[.raw 2 0x177dd7d 17 0x1460145013a012c020c020b0139020104]⟩,⟨2,0x35d3b2d760,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x2b7eaab7e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x4f0bdb9ae0,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x2806c10f00,0x1001020110001,[.raw 2 0x1f7f5fd 35 0x1e440542193c0a39143619310530012b14230a221a190212140c551b013b0206020106]⟩,⟨2,0x33fe3a34e0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x113f51d60,0x1011011000211,[.raw 2 0x1d75ff5 15 0x1460140013a012f0206020b013002]⟩,⟨2,0x778b00160,0x110120001110,[.raw 2 0x35dff57 19 0x13b0201040543053e05320619021702110f0d]⟩,⟨2,0x249242da0,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x1c5ad9fa60,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060141020c020606]⟩,⟨2,0x1454894aa0,0x110011001211,[.raw 2 0x35f5f75 14 0x13e020602030201080141020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5354.length) := [(0x23a393904c0,1,1),(0x472a7fcd0a0,1,52),(0x4d62ac42020,1,61),(0x1984fd86240,3,24),(0x29f08507040,3,25),(0x1cbf61a720,3,38),(0x12e9ef3480,3,56),(0x38de8c8dba0,3,59),(0x542977e41c0,3,64),(0x4acda55bb40,6,6),(0x56d26f4040,6,20),(0x10c098b8740,6,65),(0x223ac213a00,12,48),(0x12a8454650,12,56),(0x2c116be6de0,12,60),(0xcf0a3f73a0,12,65),(0x24cff578c00,12,69),(0x796f70b6e0,14,52),(0xa6f55db640,14,58),(0x110f91ef342,16,70),(0xdf7c0e5d74,18,70),(0x1beccd0fc0,20,61),(0x5b655083c0,22,59),(0x1ba3bb6fd4,22,70),(0x4bddbf0800,24,36),(0x45b9cb2700,25,25),(0xcf3bb26280,25,36),(0x312730c80,25,43),(0x23a0a15fe0,25,55),(0x14d7fcb340,25,68),(0x1f4911ed20,25,69),(0x25227dd1f0,26,70),(0x13be1bb4e,33,70),(0x1c09755ba00,35,36),(0xad8068640,35,43),(0x61f752302e0,35,48),(0x1255a2df2a0,35,56),(0x785b30095c0,35,57),(0x565136e6e00,35,59),(0x4211b59e2ec,35,70),(0x1275794db60,36,44),(0x2547be660a0,36,50),(0x80d92c41a60,36,56),(0x2a0d5bbaa80,36,57),(0x719867c0a0,36,64),(0x1a9636820,43,54),(0x47962070,43,68),(0x61a82ba20,43,69),(0xa7484114b,43,70),(0x238ba7ffba8,44,56),(0xc0ca238a30,44,65),(0x21b9ef61272,46,70),(0x15463ee120,47,62),(0x1ff4fc9b5d0,47,68),(0x2fdebd2d70,48,48),(0xd4b603b110,49,61),(0x1b527a45f0,52,59),(0x222315a96a,52,70),(0x85372332c0,53,58),(0x18328e7e049,53,70),(0x89c4d69cac,54,70),(0x48e54ec040,55,61),(0x12a98629490,55,64),(0x9529c19c38,56,58),(0x1016a626080,56,66),(0x296c5d89cb8,56,69),(0x336999a420,58,59),(0x211b326720,58,68),(0xbf7e68f153,62,70),(0x30173bce40,63,65),(0x3c327e8a01,66,70),(0x622d736100,67,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5354

namespace W113Vega13.C08.N5356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x66d0696966478ed0e8,0x110200011001,[.raw 2 0x35ffd7d 17 0x1420201470140013d013104060201020d]⟩,⟨2,0x288fa15f986a17e23e2,0x110201011001,[.raw 2 0x35fdd7d 17 0x14202060401470140013d01310201020b]⟩,⟨2,0x167faf60a03380c7c66,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x95ee5a6f6b02e9204a,0x1121001010011,[.raw 2 0x177ddf5 8 0x143020104013202]⟩,⟨2,0xa97ceea95575029588,0x200100110100,[.raw 2 0x3fdf5df 16 0x1470141013b0223080133020c020306]⟩,⟨2,0x1b9040b19922c231d76,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xa936fd80c870626a72,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x9f2260b4b17df48406,0x1101021010011,[.raw 2 0x177ddf5 21 0x547053b0538053506190211020e0a030a11013202]⟩,⟨2,0x2a1cc21ea372d8f68c0,0x100100110200,[.raw 2 0x37df5ff 18 0x1470141013b022308012f020c0206020308]⟩,⟨2,0xd358d05b2d6b04d3e,0x110101000112,[.raw 2 0x35ddfd7 38 0x1470146012f020602030a19441942143c19362d31012b32231e190418021602120196036919]⟩,⟨2,0x5d3739554558d5d8f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x860c5b84ecdf14541a,0x20110100100,[.raw 2 0x3fd77df 10 0x1390201430203020106]⟩,⟨2,0x89ed83e92f5d558b72,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xacf965e4a13c34a28c,0x1001010100112,[.raw 2 0x1f777d7 14 0x1470131012f0223080142020604]⟩,⟨2,0x103f03e7ae4850ef5f4,0x10210100100,[.raw 2 0x3df77df 21 0x139020a470545021d021902140211020e1e030f11]⟩,⟨2,0x55bf48d95c08652d0,0x102101011001,[.raw 2 0x37ddd7d 8 0x145020604014002]⟩,⟨2,0x26052378af71d47f60,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c0401450206020106]⟩,⟨2,0xae5f27eb95b1c1e14,0x1010210100110,[.raw 2 0x1df77d7 17 0x147014001390127020c020b0145020604]⟩,⟨2,0xe49ee8029ddcec30e4,0x1101000210001,[.raw 2 0x177fdfd 14 0x1470144013c0223080127020604]⟩,⟨2,0x16ee3e5758a9452f72,0x1101000211001,[.raw 2 0x177fd7d 14 0x1450223020c0601390206020106]⟩,⟨2,0x257713c1972f94562be,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5356.length) := [(0x4084ac5b635c1b0b958,3,13),(0x22b3a39e7755b708038,3,26),(0x871b802c338ea0fcd6c,3,27),(0x1d53f9c49bf3d1d44c,3,38),(0x1a3b5b5cff9123b0dea,3,41),(0x224cf91ef4d57bf124c,3,43),(0x3be76e8cc9381fc5a3c,6,29),(0x22aff9cefe804eb9f9c,6,31),(0x681064262ea6dce74,6,40),(0x4b728fc4cc15d350f74,13,71),(0x6b0af0489a253cba24,14,14),(0x15643cbce47e8a0b1f2,14,58),(0x9aead2310df54a4502,15,71),(0x10d3d74179d6b933ce6,16,65),(0x1bb97571c6f5b698a88,17,35),(0x1ca61a6fb2061036ce4,17,70),(0x29177bb95a5be65bd44,18,56),(0x1d205e67d808e03fa10,19,71),(0x540e61eb6215a00898,20,20),(0x9a8f0b288563c5ec2a,20,55),(0xa97d5b21cbd707ea6c,21,70),(0x3a2955b8f8a13cc86a,25,43),(0x8e40001f3bd4abc0e0,25,55),(0x11b557299f8920594ee,25,57),(0x7b64b12a87c0d85bbb2,25,61),(0xb08a846ee3a8fecf9ae,25,63),(0x10dd8691438a19ea69a,25,65),(0x1c07ffb6c3b648b4658,26,71),(0x2a1e1696bdcc77609d6,29,45),(0x1a48de8bad2000de3a6,29,68),(0x1044e62474266e1eccc,29,71),(0x3cb91242559e46177bc,31,35),(0xe9d5e5341b00bd5f7a,31,47),(0x2673e931d65803a6946,31,51),(0x5c3888acf77fe052e,31,62),(0x6cf60e2e279b299e922,32,61),(0x6af309b3f7571006d2c,33,70),(0x5e44bc30eb71aae10cc,33,71),(0x3533c0f42e3ff0aec6e,35,43),(0x17430f828d5cf639c0c,36,43),(0xab18e8b0f552d6f913,38,71),(0xb417094e179780198,40,65),(0x94a6a85b6e19632c9,41,71),(0x1ebcad5db376fd16e7,42,71),(0x1ce6956b2b1764bca,43,43),(0x1c416383239d90303a,43,44),(0x7b85a7f01c0b85881d,43,59),(0x140bad0c80b8924abba,43,68),(0x1858a95cecf51641e09,43,71),(0xe5cb12a1c4370629ca9,44,56),(0x33e10adfd92cf1289cd,44,65),(0xbdd67a8472ae2a1129,46,58),(0x20da2a575f4f46e0369,47,52),(0x3e40f0082e17b1355cf,47,58),(0x99f7ee8dafb51698808,47,68),(0x69d224d863c827217d2,48,48),(0x161aa5fcdd4a1e5f622,50,50),(0x5b09ca9507c402f9e65,50,57),(0x1cd8d765fdc0a4dd6b8,51,58),(0x45e1b749e3b237b4,54,55),(0x848ea6404ac45748ed0,55,56),(0xc19ee5fbd94e113a1d5,55,64),(0x5664ee8207ef5ebcfbc,56,69),(0x60ece3f01c6ef1d2507,57,57),(0x44162b5af9ec82ab8cb,58,68),(0x4c3f1f121a0c26a8f1c,58,70),(0x1ecac8d924bae9f16b3,62,62),(0x1903cba7e4c4c65ed8,63,65),(0x60810b0be36a36e4698,64,71),(0x4dbde6495ef598b24e9,65,71),(0x58f6b3774b4bd14cd82,67,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5356

namespace W113Vega13.C08.N5359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x3fc45402fd50b7885340e5c,0x120100011001,[.raw 2 0x37dfd7d 8 0x142020140020604]⟩,⟨2,0xa00d8b7f5d2b56e190727e0,0x110120001110,[.raw 2 0x35dff57 30 0x13b02010432471944193e323a1936012b01260a205a191e17141101e117]⟩,⟨2,0x2b9a134f204856820130218,0x110121001110,[.raw 2 0x35ddf57 30 0x13b020602010632491946324419421931022b022832233c19281801af15]⟩,⟨2,0x164b08cda7875b6f4de06a86,0x110200011001,[.raw 2 0x35ffd7d 12 0x14202013d020c0206020108]⟩,⟨2,0x11cc3ebf5b8df8829bd8127a,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x4372f73bf3a33c348e8e9ac,0x210110001110,[.raw 2 0x3dd7f57 23 0x13b02010405490543053f053e0a230419041202111411]⟩,⟨2,0x40ea9b53cecfe72440f4394,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x500397fceb6acc29e240328,0x110100021011,[.raw 2 0x35dff75 25 0x1420201040549054705410a3b0538081902110a0c14060a13]⟩,⟨2,0x8484f6316051d8ac0405db8,0x1010210100110,[.raw 2 0x1df77d7 10 0x140022404012d020304]⟩,⟨2,0xca7d623a96a294db4add684,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xd07b5e9fb8fb062b219a2a8,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2ef4efd9e67eb4123e93cc2,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0x51e1cb7c2880f032d38a258,0x110210001100,[.raw 2 0x35f7f5f 23 0x13b02054905410a24021d0419021402120a060a030a13]⟩,⟨2,0x11619128e612545b00ac4354,0x110100200100,[.raw 2 0x35dffdf 29 0x1460201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0xe2b05089cf2741d5028318,0x100101210100,[.raw 2 0x37ddddf 40 0xf490a410a3f0f3b0f300a2402200819320619130a49054405420532052c061904140a0614030a13]⟩,⟨2,0xf1ee3d7925e0982fd04ea8,0x1010211100110,[.raw 2 0x1df57d7 10 0x1400224020606014502]⟩,⟨2,0x12a4305648e6fb62395281a,0x20111101100,[.raw 2 0x3fd575f 27 0x1320206040a490548054405430a38021d061902140a0c14030f15]⟩,⟨2,0x407d1b457f62648df5d32ba,0x1020111101100,[.raw 2 0x1fd575f 25 0x132020c0206060a490548054705440a38041d061914030f11]⟩,⟨2,0x6b0a3192257bbb48581d732,0x121000010011,[.raw 2 0x377fdf5 25 0xa490548054705440a38041d061914030f110132020c020606]⟩,⟨2,0x99913f752c8d7029dd6b7b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xb066dd6c28500898deb41a,0x111000021011,[.raw 2 0x357ff75 38 0xa490548054705440a38041d061932030f110549053b053905380a2406190218021114060a13]⟩,⟨2,0xd3d4f62485fc52e048488c,0x1010110201110,[.raw 2 0x1dd7f57 10 0x127020c04012d022304]⟩,⟨2,0xde5870553a108bba67c040,0x1110100021110,[.raw 2 0x15dff57 31 0x138020c0201060a471944053e19370a2d012b0e20021f1e19021728064617]⟩,⟨2,0xa229f7e52aab3d2809f5b70,0x112010000011,[.raw 2 0x35f7ff5 8 0x13502013c020604]⟩,⟨2,0xae8ad0399b9d1ced62c5ce,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013c02]⟩,⟨2,0x13da43ebe78edbc970713aa,0x1110010020011,[.raw 2 0x15f7ff5 23 0x5490542053b053806190210020d0a0f01410206020306]⟩,⟨2,0x590b304efde3bbd7baec154,0x1001010210001,[.raw 2 0x1f77dfd 32 0x32491946324419421931022b022832233c19281801af150149012c0127020608]⟩,⟨2,0x14f76c3c9e7804e879b59d52,0x1001010211001,[.raw 2 0x1f77d7d 39 0x14492d4719452d4232364631012b322338190a1802160a1201be0301aa1b0149013f0127020608]⟩,⟨2,0x4e92013008db639c7338f5e,0x1001011210001,[.raw 2 0x1f75dfd 32 0x32471944193e323a1936012b01260a205a191e17141101e1170149012c012706]⟩,⟨2,0x70357ff9f9090833a5dfc2,0x1001011210011,[.raw 2 0x1f75df5 27 0x1290521051e0a1a2019051705150511050d691301490132012c06]⟩,⟨2,0x1043e0c56f362fe17ba74032,0x1012010100110,[.raw 2 0x1df77d7 8 0x14002012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5359.length) := [(0x13d12a30eca7761dd66aba24,3,38),(0x4416022991dfc1f30f8a564,3,41),(0x10761c67eee1b8b94d4baf6,3,43),(0x14aae8b94e3761dd8e21f836,6,41),(0x85aaac531f63a2bbbd81384,13,68),(0x11d0eb818d64d54a6c28bef0,13,73),(0x1d6978569d5676c0b749272a,14,47),(0x21c9162ddd2797587cbe277a,15,73),(0x167300b4036cd71a73ac1abc,17,17),(0x113f0491a645d96d39e996d2,17,72),(0x364e6123ebe3da0442ea2b8,18,43),(0x1bea3d41fe048536fe09d3c2,20,61),(0x1a9c67b122697e76d3f87720,21,25),(0x7d7b3f92f135be7144626ea,21,61),(0x607e585469d5bd57f906b754,22,59),(0x76e160ffd3ded4fc00dc022,22,68),(0x30900117e21bbce90c512140,23,25),(0x108054e62a5c9cf0a54eae78,25,25),(0x2ba16376cad8501825ae16,25,43),(0x27663a35835629454b4cc12,25,61),(0x487071dfb84406f7629b3ce8,26,73),(0x955c25e792a58e144631dec,27,73),(0xfdad3015fbbe3009f60d468,28,59),(0x13350bc3a0d28bbb5c1373dc,29,29),(0x1f09638f050f0ef1c4ccd4a6,29,51),(0x5b96920ec4b00964d1d3684,30,30),(0x106116c7548feee565a0f16e,30,59),(0x2cbe862fc435fb1209e5061c,31,56),(0x1ecfe023a9e5e35db48d628e,31,73),(0xd2fa4f292f42604d58ce6d6,32,45),(0x4257ff36e0feb2ee9a9ee12,32,48),(0x101c0121f7e6a658720522d0,32,59),(0xfb1d3b37da909d0ca6b7812,32,63),(0x18be4c73c4a4b88b71c230b6,33,59),(0x2a467a5accbf1d6cad7d1ea6,33,73),(0x771061c586ac76f19240e66,35,43),(0xfc2d59ade46bbe1a3d47f94,36,38),(0x1f815185b2238d89246bfa2,36,40),(0xfd9da3c59631c89af6f15d7,38,55),(0x94423bfb08de1bf73717527,38,73),(0x4091be80121f9d63f04a75c,40,45),(0x1e6c01887d70173f83b4ef2,40,57),(0x2a7b642ebd7c7399fb6808,40,58),(0x2d27fac7355138460badef9,40,59),(0xbed894ef36c758a316dd2d,40,67),(0xa0eaa09af5f0fed73ca1fc,40,68),(0x1e8a88df10ad03fc42cfcae,41,44),(0x6da76b369212dd443811d8b,41,55),(0x96fb33689827f6c6470548b,41,59),(0x1c067fbe8fb4c6cd12c8fd2,41,69),(0x112fe028f25f424f95737de7,41,73),(0x718074c930bc029e9a5d379,42,56),(0x4538543b2891caf344bfa6c,42,71),(0x58a7a679a6d917dce721913,42,73),(0x5d6bf31580d2648828606a,43,43),(0x84d03031e39ce00b917f85,43,44),(0x6c90c24b0ff88634dd3fe9d,43,55),(0x60fe87bdd38a22f77d83960,43,69),(0x3c8e5992653830632f03522,43,71),(0x437b37bb6a44c0fc2b2181a,43,73),(0x294dabc63c36b34f0015f3cf,72,72)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5359

namespace W113Vega13.C08.N5364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x316567c460119ab44fa936,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x14828a32d1d4f25f079b7a,0x210010001111,[.raw 2 0x3df7f55 12 0x13e0203020106013f020c04]⟩,⟨2,0x37b5eb86ca436346c8b766,0x110020000111,[.raw 2 0x35fffd5 25 0x13e0201040a4d0a4905310a24021902170213021102101913]⟩,⟨2,0x18d66257d950eedfc8cc12,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x22ad962ebf56a1012b185c,0x100100121110,[.raw 2 0x37df757 13 0x130020104194d012b012a1907]⟩,⟨2,0x196e6f218cc285673283a,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x14dabf13fdf0a72a0cfae,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xa13ec20f6c14a691d91ea,0x110120001100,[.raw 2 0x35dff5f 26 0x13b02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x100896e7da0a84c7ba2084,0x110120001110,[.raw 2 0x35dff57 34 0x13b020104194d01964701af3e01963a1939062b0b2602c0193c1746120a1106a017]⟩,⟨2,0x15c74e33c0b8562c719b0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x624d53b50ef1b128b6c46,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080139020104]⟩,⟨2,0xf3fe2711f7dd86e2b5f7e,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013b020104]⟩,⟨2,0x5d596bd05f45ae2d474d0,0x201001110001,[.raw 2 0x3f7d5fd 12 0x12d022304013b020c020106]⟩,⟨2,0x6318441668f4a06a1e65c,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104012d020c020306]⟩,⟨2,0x23f2b294c5546ba751380,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x20ab2965717a2c3eed03e,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x8330afa832b51a67649c0,0x1010210100110,[.raw 2 0x1df77d7 10 0x140022404012d020304]⟩,⟨2,0x8bd793fefa91dc321f0a,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13902012d0223020c020302010a]⟩,⟨2,0x68610a05df9d829eb9c,0x10110200110,[.raw 2 0x3dd7fd7 14 0x139020104012d0223020c020308]⟩,⟨2,0x8d41294557a91f7b1dc6e,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x166416b9bff6b981b2f86,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x3c818ccb949216c7beacae,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0xa9cb2007e031791613596,0x110100021100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x9aa350bca472a5d2a54cb2,0x1001020110001,[.raw 2 0x1f7f5fd 37 0x144d3c4a2d461944553601b431052b282350225e19041802160a1202c01b013b0206020106]⟩,⟨2,0xd16f7788b08e1df502558,0x1001020110011,[.raw 2 0x1f7f5f5 32 0x2848194419360f34022b0e1a3419061806160e1404130a1001a519013b020604]⟩,⟨2,0x551c5247fe3b0aad4486a,0x11011000211,[.raw 2 0x3d75ff5 10 0x12f0206040130020c04]⟩,⟨2,0x234dc1a763a176b71402ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3044e37797655d1cbeda4,0x110101020001,[.raw 2 0x35ddffd 23 0x14a0224020606014d014b013101300223020c0401020f]⟩,⟨2,0x76b19b612f8e42c6292f6,0x110101020011,[.raw 2 0x35ddff5 19 0x12e022404014d014b013101300223020c020d]⟩,⟨2,0x1b68b7c5794a2534f86ee,0x2100111100,[.raw 2 0x3fdf55f 10 0x1410203040133020c04]⟩,⟨2,0x881c63ce68b428698bf56,0x10010201111,[.raw 2 0x3df7f55 14 0x12f02240223020308013f020c04]⟩,⟨2,0x82b4e5f5f82cb0b5f41f7a,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x66ff1d29fbd11fc2ac616,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040147020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5364.length) := [(0x10e7dc13911a9ad9887a5e,1,38),(0x11dad4fb1c7dd602feb9a4,1,40),(0x47b6065ae665388532a740,1,42),(0xb49c45d67e497e36ad78b8,13,52),(0xc406c7ede3e6e6b3e9f8a,13,69),(0x102507f8397b98959da210,14,14),(0x14f704ebb53b489019c0a0,14,31),(0xc962f2d1911e113ecadf2e,14,53),(0x93c178f98595b571f4c20,16,20),(0x95aa8dbccb04856f97eec,16,47),(0x3c4bb8d8648a6efbf7881c,16,52),(0xc9cb35d686865d62415aa,16,61),(0x4bc2929754df5f9acae48,17,17),(0x465106cfe13bac5a760dc0,17,19),(0x58fbcee01bc6a2f5c6c216,17,76),(0x6877fe27f103de9352e7e4,18,69),(0x7431072c3855afdce8a45c,18,77),(0x38f9b95290766b2254a15a,19,72),(0x44ba07be565acba34e59fa,20,61),(0x8f3ce82fbfa4f2db2d034,21,61),(0x2031cb3e1d0b52b22274cc,22,59),(0x4f1ffc9938d074b729b3e8,22,77),(0xf070177198e97befc054d6,23,77),(0x15c77c994d1b76a485d480,24,25),(0x29e5e7668ddefc3d85272c,24,35),(0x728c2a24467ad1b1c2e78c,24,70),(0x35fd474a9d5101e69fd8e8,25,25),(0xfb1fdd55661227da81850,25,43),(0x9440911cf160b0c13b5c8,25,65),(0x475914259ffbb5d70eccb8,28,77),(0x6a100bcfa6ac9a71b352c,29,29),(0x1163364384e64291102a0,29,32),(0x210adc7975a35c8c3ecac8,29,44),(0x1307c44ac966ea5b6870dc,29,63),(0x3077f31f5a7ba75a53a768,30,47),(0x4d49ca6418a3127e5a66,30,58),(0x761bd7a7d3e767196b3a8,30,65),(0x114bc6f12f50f8f4782d9c,31,31),(0x3e4fd32548c92a5a9347c6,31,52),(0x3ba987de38aee3386b673e,31,62),(0x437dd2078adc08e85384d0,31,68),(0x23099a6979748e5b83a150,32,45),(0x14dd9ce35ae2b6b19c0e2e,32,63),(0xb12bfbdb1d8499b44b97a,33,58),(0x1aa7de466a8c06397d73e,36,38),(0x7b822bc13fd0662f34fc4,36,41),(0x76d27a3f65cc1e6eaba9c,38,70),(0x489fd38895ed2aca6d59a,40,77),(0xac7c503ac79dfeb33838d,41,70),(0x17e7c2451c29621413a59,42,70),(0x24d0f00441b089aef7fcc2,42,77),(0x6e389d747dd613e52ed19,43,45),(0x173f637792434edf358dc1,43,54),(0x14e33cd9c36d38b7c8fb4d,43,66),(0xd5b809931551c1721c89d,43,67),(0x2257581f5f1b8543773af1,43,72),(0x85dfcb0a3c0b98b9d383b,43,76),(0x1e648c0186e70ce22066d8,43,77),(0x57cb6b2e10ad353144c2cc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5364

namespace W113Vega13.C08.N5367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x56b360be46e2adb2e258e,0x110201010001,[.raw 2 0x35fddfd 16 0x14f014a0139020608014f0140013706]⟩,⟨2,0xfe10744b2730f17673ef8,0x110201011001,[.raw 2 0x35fdd7d 12 0x142020604014f0140013d06]⟩,⟨2,0x5586e654c8076ad2557a0,0x110200010001,[.raw 2 0x35ffdfd 16 0x14f014a013906014f01400137020608]⟩,⟨2,0x4932f412bb97942d2793a,0x1121001011011,[.raw 2 0x177dd75 15 0x14f01430140012e0403020b013902]⟩,⟨2,0xde4608f4b05212f42d1fc,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3440451851c30e43a904,0x110101021110,[.raw 2 0x35ddf57 33 0x1380206020106144a0f4605440a4219363231012b14231e190418021602125a19]⟩,⟨2,0x1e6bce142f7870e8c0c634,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x150a2be7a5d9cde6df152c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2f66fd4c832dfd0708d50,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0x1418f7c9b19067e90ff8,0x1101201011001,[.raw 2 0x177dd7d 12 0x14f01430137060139020104]⟩,⟨2,0x3a525c0b97b206b149068,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304014f0140013906]⟩,⟨2,0x18f8c783bef7fc06e7ad72,0x110010001211,[.raw 2 0x35f7f75 16 0x14f013b012f0223080141020c020606]⟩,⟨2,0x171c3445b7085379b6886,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020140020304]⟩,⟨2,0xbf139e13a410490bdf0b8,0x120101010001,[.raw 2 0x37dddfd 14 0x14f014a01390206080140020304]⟩,⟨2,0xb65faa3ec2bcdbdf615a,0x110101000112,[.raw 2 0x35ddfd7 38 0x14f0146012f0206080f4a0a470a451942053c23364631012b3223221902160212019603731b]⟩,⟨2,0xa387041d4cfca2f9209fa,0x1101021010011,[.raw 2 0x177ddf5 19 0x54f053b0538053506190211020e0a0f013202]⟩,⟨2,0x88d543b2588d3a6637552,0x1101000210011,[.raw 2 0x177fdf5 16 0x24f01440141014002230a0132020604]⟩,⟨2,0x1124f0220a1dc3c0977ea,0x1001010101112,[.raw 2 0x1f77757 18 0x14f0131012f022308014f014a0139020608]⟩,⟨2,0x1f8f18b397606571d4ef8,0x110100200100,[.raw 2 0x35dffdf 33 0x146024b4f1949322c0128032614210a1f0a1e141a761932160a0d02a20302c01b]⟩,⟨2,0x56fe78056cee15c17a92,0x110100201100,[.raw 2 0x35dff5f 25 0x14602030401290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x6df4317cbb9224cb8875e,0x1001010100112,[.raw 2 0x1f777d7 16 0x14f013d012f0223020c0a0142020604]⟩,⟨2,0x583e2803c22e54d4eb8c2,0x20110101100,[.raw 2 0x3fd775f 13 0x13202014f01430140012e0209]⟩,⟨2,0x67c2875dc6a7a5ed4b8ee,0x10210100100,[.raw 2 0x3df77df 21 0x139020a4f0545021d021902140211020e0a030f11]⟩,⟨2,0x34536354ff1dc1d594524,0x1010210100110,[.raw 2 0x1df77d7 12 0x14f0140013906012d020304]⟩,⟨2,0x53db05f710530cf5471bc,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5367.length) := [(0x21dd7af792c9614237fbc4,13,79),(0x15de18eb0828bc94838fd2,14,47),(0x26c7fe1c35c45cb8a12562,14,51),(0x4c091dfe366d43a52425e,14,52),(0x86b74689128a36f9e38a2,14,70),(0x1117d8c33abb121caf0f58,17,79),(0x3994849fe503fbf3e7a0e8,18,56),(0x3b6dace7e2ef6b5546edc,20,20),(0x330998391470a8bbc3d74,20,68),(0x5e1806f6bc5beed770556,23,74),(0x10df31113ef21794a3912,24,72),(0x4e8a086ee7ec70ac6e258,25,25),(0x3dff9afb3f7ba8184322a,25,43),(0xd1d6e7e7d93a0b3b4f0e2,25,44),(0x2c102795ea51deb3752958,25,55),(0x6221a67fb0aadfd1436f6e,25,63),(0xc94a05f57b7a00f29f19e,25,65),(0x1bd7754f3999102931bb54,26,35),(0x122f369309eb67dc2c4bc6,26,70),(0x475ff9a95386550c5cc922,26,79),(0x21aeadb59641c67c6badf2,27,79),(0x2b4bb4836e7410c928e2c,29,29),(0x6fc7565a1a811f2315dcc,29,45),(0x1c77d58a8c87b0f9231baa,29,68),(0x14b7c1ae41b4bfa3b2655c,29,79),(0x11e422d68d4fbdc42f60f4,31,35),(0x5ddd258b1ad339a1aff32,31,46),(0x4c714ae93ae3da545ed00,31,51),(0x6df0e246774a34ff6a4ac,32,32),(0x6bcb1480fce906906a088,32,48),(0x41c599db5a65db1569d642,32,61),(0x1b7e192d11e7d0f11a9910,32,79),(0x9bed7df7fc43c9199c816,33,62),(0x172d6924fafbfcc9e7402a,33,68),(0x4007e34c20280d47c50ac6,33,70),(0x16b3e65ea49b7f4e025932,33,79),(0x16e6262e8247e55dd4fe64,35,43),(0x5a20e07f7fc3c700483b64,35,77),(0x69ec0a738ed94a6bc2167,38,79),(0x79a76a1cbbefc76d51d68,40,71),(0xa419a981cc4631f638657,41,79),(0xbfc9c0bd1ddd41ff14c6,42,71),(0x5f5a6cf080cbfdee0d3,43,43),(0x7597ce049b3cd862b97e2,43,50),(0x41ba3279e57a80485c389,43,59),(0xef8a60af598162aa1ac0d,43,68),(0x11b327d592b68960c46abc,43,79),(0x817d4f7d8fdebdebe098c5,44,56),(0x9eb93e01fb587c034fc20,44,65),(0x2dd55307567bc78a93cd68,45,46),(0x1dccda9f8b795b3da2f2c7,46,58),(0x1cdce45f6a70727cc34c6b,47,51),(0x1b617b475800711dfe56a2,47,52),(0x6aec380c78726e28b32f,47,53),(0x25fafd28d2f777cfc97144,47,68),(0x2c00c095a697561cf1532d,48,48),(0x45c7bae312bd4f906fedb0,50,57),(0x24d58ee9b4fa1465e6bce8,51,58),(0xeb21a651eba6e59511536,55,56),(0x97ed02fcee709adf3f3a6e,55,64),(0x16007f313ebbc1409e6e62,56,69),(0x2e5aa6e499fe39e193a130,57,57),(0x27aa4e7a79dca80ae33340,61,64),(0x22130b39e2b9ebf94fea6a,65,72),(0x43e2f3473dd74409acc83,67,68),(0x35d26b103cc62ee17ad6e0,73,73),(0x1aa08920b5862365991479,78,79)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5367

namespace W113Vega13.C08.N5370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x2580734f985edb2d852,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3c5e239e41c0581c8,0x200101111100,[.raw 2 0x3fdd55f 12 0x13002060401510144013406]⟩,⟨2,0x1b91686e217a06ae092,0x1200100110100,[.raw 2 0x1fdf5df 8 0x14c020133020304]⟩,⟨2,0x7df667ca7db857e020,0x100100111200,[.raw 2 0x37df57f 12 0x130020151013a012f020308]⟩,⟨2,0x226685c4bf9da1ea4e,0x1100100110200,[.raw 2 0x17df5ff 10 0x14c02012f0206020306]⟩,⟨2,0x31f7fc21c24750f0d22,0x1100101110200,[.raw 2 0x17dd5ff 12 0x151013a013006012f020304]⟩,⟨2,0xecbf7eb89cb226ab8c,0x201100111000,[.raw 2 0x3f5f57f 18 0x151014601450203080151013e0134020608]⟩,⟨2,0xb9802037c8f2ac2c02a,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x352ba6d6768a1635bf8,0x110201010001,[.raw 2 0x35fddfd 14 0x14a022402060601510137013406]⟩,⟨2,0x7122473730a922a662,0x110201011001,[.raw 2 0x35fdd7d 12 0x1420206040151013d013406]⟩,⟨2,0x138c1122b43c1a29a52,0x1100110200,[.raw 2 0x3f5f5ff 14 0x141020151013e0134020602030a]⟩,⟨2,0x3da50c63e8322de94,0x1020110001,[.raw 2 0x3f7f5fd 43 0x19494b48019647324602934419390196373232019630112b022801d2190a1805a31b0151013b0134020608]⟩,⟨2,0x93bc4e300fcb23e40d9,0x1001020110001,[.raw 2 0x1f7f5fd 35 0xf4619440a42143c19361e31012b14231e190418021602125a1901510150013b020308]⟩,⟨2,0x32a51e30bc89159df59,0x1001020111001,[.raw 2 0x1f7f57d 36 0xa470a450f441942143c23363731012b3223221902160212019603731b01510150013b06]⟩,⟨2,0x2fc33ef5b833325096b,0x1001010120001,[.raw 2 0x1f777fd 35 0xf4619440a42143c19361e31012b14231e190418021602125a19015101500138020308]⟩,⟨2,0x19e759e35e3f5db177,0x1001010121001,[.raw 2 0x1f7777d 36 0xa470a450f441942143c23363731012b3223221902160212019603731b01510150013806]⟩,⟨2,0x64734c85bf7ebdffd6,0x1001010121100,[.raw 2 0x1f7775f 16 0x151013e013c02030801510150014206]⟩,⟨2,0xecdcf83652174ffcf4,0x1001010121110,[.raw 2 0x1f77757 23 0x251014b013c013b013402230203020f014a0224020606]⟩,⟨2,0x54e8713eb8aff7feb0,0x1001120111000,[.raw 2 0x1f5f57f 16 0x151014201310601510150013e020308]⟩,⟨2,0x17a4d21daeb4872ce98,0x11010001211,[.raw 2 0x3d77f75 12 0x12f0203040151013a013006]⟩,⟨2,0x2f48e2a0ff1c9836ba6,0x110020000111,[.raw 2 0x35fffd5 10 0x13e0201040149020c04]⟩,⟨2,0x4d58b55926692c01aa,0x110020001111,[.raw 2 0x35fff55 23 0x13e0203020106055101490242023a01390231012d040f]⟩,⟨2,0x7612c119d57d111e36,0x1110020000111,[.raw 2 0x15fffd5 10 0x151013e013406014902]⟩,⟨2,0x57387565b5ef18afa9c,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0xcd62d9249ad6b452a8,0x12010001111,[.raw 2 0x3df7f55 10 0x12f020304013f020c04]⟩,⟨2,0x495d68bb7920abb96a,0x210010001111,[.raw 2 0x3df7f55 12 0x13e0203020106013f020c04]⟩,⟨2,0x1291bb9755b2b761284,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1d7217fb5ef57fb8196,0x1210010000111,[.raw 2 0x1df7fd5 10 0x151013e013406012c02]⟩,⟨2,0xb3ea9c4e831ed78b97,0x20110100100,[.raw 2 0x3fd77df 15 0x13902015101430134012e0403020b]⟩,⟨2,0x354ef9c8303f69c3a09,0x20110101100,[.raw 2 0x3fd775f 13 0x13202015101430134012e0209]⟩,⟨2,0x133171395a24a0b16bc,0x10210100100,[.raw 2 0x3df77df 12 0x1390201510134012d020308]⟩,⟨2,0xd3b101f9a7b958b215,0x12010100110,[.raw 2 0x3df77d7 21 0x15101470146012f0201020b01510145013a020308]⟩,⟨2,0x2a47a058a5a16f895a,0x10210101100,[.raw 2 0x3df775f 10 0x1320201510134012d06]⟩,⟨2,0x99a0c3d834663a5e91,0x12010101110,[.raw 2 0x3df7757 12 0x14702010401510145013a06]⟩,⟨2,0x7bea17b76d7c3447d0,0x10120101100,[.raw 2 0x3ddf75f 14 0x132020251013e0134012d02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5370.length) := [(0xaf1923e08f30db6880,3,41),(0x2f1687cad6acf1cd30b,3,42),(0x147896e184afa6d719a,3,43),(0x8d8c72dcf20d28cd046,12,43),(0x22690697b140eec29c,14,14),(0x1bf98b9cd5458869cea,14,51),(0x1f883d8d4ed9d06da266,14,52),(0x2d198221daabe23b08a,16,52),(0x4194a4219302fd75fb0,16,59),(0xe346f53a683a43a9f4,17,17),(0x547a76b1df42364d4a,17,65),(0x19cb1020f5db9d5c54c,17,72),(0x1aa6a8a5719706bc36b2,17,81),(0x1f2143589d72778c4ee4,18,56),(0x6f00b64401c544d5cd0,18,74),(0x36049640a7a6c9a7174,20,20),(0x31f55313717d16349f8,20,70),(0xabbb6e7379aa8f4fe6e,21,59),(0xa3b5ff1d91e02226632,22,59),(0x8f448bab34b381c31f8,22,81),(0xd1dc639a1336147a6c,23,74),(0x43d2a2eb83d1ac79508,24,35),(0x96ba612cdcf7683c692,24,70),(0x5714792073340a1ad2c,24,81),(0x6514c7d3186161ea408,25,59),(0x61e24b383c8980759dc,25,68),(0x85d3e50c2e40609d926,26,81),(0xd82ae8acc36ed861f0,27,81),(0x151bd063ac2330e5d1c,28,81),(0x1717c22ab95359d1e90,29,29),(0x1eb1027440320642da6,29,45),(0x54840b587dacb7b656c,29,58),(0xe72edf7f78603f6b70,30,80),(0x3aba4c0a8374d663c30,31,51),(0x76ca14b2f023e8ba40,31,62),(0x62602e148dd8d32d516,31,68),(0x11c9e323fb4b606364a4,32,36),(0x7adddb9f0da1c439386,33,70),(0xd01eee4720c170eb6,38,81),(0xf1d0961521826aa76,40,81),(0x60e861a8f85c6fe98a1,42,81),(0x135022b40d6c14e1e3,43,43),(0x7ab5d5a43c05ffa4ba,43,58),(0x2d7b123a6db86fcf0e1,43,66),(0x495ff3c4db47a1b81c,43,67),(0x1def747d9dc10ab6c9d,43,69),(0x8b5f430347085220f97,43,81),(0x1d1b3b1dee159104ab11,45,46),(0x7216ba9429750b7f699,45,67),(0x2a6c87fcbdcc370c80f0,47,68),(0x21ce7d38319a9ff67dc,52,72),(0x11375dd14bdb2ea316b,54,54),(0x801fc800017171145f9,56,70),(0x1da13ad020ddd3c89a51,56,77),(0x24a3c4f1c55318e8ae8b,62,62),(0x1826c3e269f45a43f8a8,65,70),(0xbb1ab9e2ecfc23da839,72,72)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5370

namespace W113Vega13.C08.N5372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x39b5659057a21915487864,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x17904047231cc29d54f1cc0,0x110200010001,[.raw 2 0x35ffdfd 12 0x14a02240401310206020106]⟩,⟨2,0x1924656fbd4a1a9d998a3c,0x110200010011,[.raw 2 0x35ffdf5 12 0x14a02240201060131020604]⟩,⟨2,0x11445667031fe13a02cdf34,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xeebb04a8ff6a35a81aa988,0x110100021110,[.raw 2 0x35dff57 32 0x13802010405521e470a43233e193a012b022602203e1912170812021101a019]⟩,⟨2,0x136b3ce663caa4f9b313db8,0x1001010120100,[.raw 2 0x1f777df 21 0x55205470a3806190218020e0a0d012e0224020306]⟩,⟨2,0x22794e0cf618e919dddb34,0x1001010121100,[.raw 2 0x1f7775f 21 0x55205470a3806190218020e14030a0f012e022404]⟩,⟨2,0x2adaef91b927b74cbe0738,0x1010210100110,[.raw 2 0x1df77d7 10 0x140022404012d020304]⟩,⟨2,0x43869c4eac2faea3e626c4,0x110100011200,[.raw 2 0x35dfd7f 25 0x138020a520550054b0537021f081906150211020e1e031915]⟩,⟨2,0x52d7ccbc038190ca2aa36c,0x1001011120100,[.raw 2 0x1f757df 21 0x55205470a3806190218020e14060a0f0142020104]⟩,⟨2,0x172edb2fa9cafdbf263f2c,0x1001011121100,[.raw 2 0x1f7575f 25 0x55205470a3806190218020e140614030a11014a0224020106]⟩,⟨2,0x604d09f434509908184558,0x210100011100,[.raw 2 0x3ddfd5f 19 0x1380205520535021e04190212020e0a030a0f]⟩,⟨2,0x1885a131e4fe79d55ecd1d4,0x1021010100110,[.raw 2 0x1f777d7 8 0x140020142020604]⟩,⟨2,0x12aca7063cf9b24ee2658fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3f8afb86a916d4a4ca3160,0x1200100110100,[.raw 2 0x1fdf5df 8 0x14c020133020304]⟩,⟨2,0x144864eb9e875fa8be3950,0x1200100111100,[.raw 2 0x1fdf55f 19 0x14521438012b08190a110a1028032d0f013302]⟩,⟨2,0x2a21ce2449e5bdb3a47959e,0x110100200100,[.raw 2 0x35dffdf 29 0x1460201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0x12c2ebfcaf72acdea2df12,0x110100200110,[.raw 2 0x35dffd7 41 0x146020104195201964701964302933e7d3a062b0b2601fa2303861901dc173211320611ca0309e21b]⟩,⟨2,0xb67b37ba06f98e4e35f10,0x112001011011,[.raw 2 0x35fdd75 10 0x12e020304013d020c04]⟩,⟨2,0x428d157a03d0e307cbf05c,0x1112001010011,[.raw 2 0x15fddf5 8 0x12e020c04013702]⟩,⟨2,0x6f84f9edbcab642c7c6c60,0x121000010011,[.raw 2 0x377fdf5 12 0x14a0201040132020c020606]⟩,⟨2,0x85523726aef6d3849f54b0,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x3d454eb6ae74c2e2ed0bc,0x111000021011,[.raw 2 0x357ff75 25 0x14a020302010605520a3805320a2406190218020e14060a11]⟩,⟨2,0x409a63ef8211cd871b2f6c,0x111001021011,[.raw 2 0x357df75 21 0x12e02030405520a3805320a2406190218020e0a0f]⟩,⟨2,0x1d77b5642d6d0fd7b1b2110,0x1000120110100,[.raw 2 0x1fdf5df 21 0x5520a3805320a2406190218020e0a0f0133020304]⟩,⟨2,0x4b193906a9584e49452e4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x4c78e3853efd555133ae8,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0xa6abcc40e260a2152858d4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5372.length) := [(0x1ca0cd191fe4743cf0fc8fc,3,38),(0x4962865aa4e2a95736abcc,3,42),(0x16444043889ebcb93300812,6,40),(0x2d4d9136494852bfae47d8,13,13),(0xa3c2f5ddbbe9fcd9120eec,13,68),(0x1f220271ff33f6cdfbe1048,14,14),(0x1e925a5d081af557ddb6714,14,54),(0x2b3557293e14a551a3542cc,15,82),(0x161a8bd8f344c0e46159a0,16,33),(0x2e218883ce1287f85090a8,16,47),(0x18932fd2eb29beb900df6c0,17,25),(0x3da464b80420208ca0be40,18,43),(0x300febe70562035fb97a08,20,82),(0x813c0c29b07f26a2342560,21,31),(0x27337b843b090660fe19b0,22,47),(0xe542d824bb0151e5566418,22,62),(0x3b6fe3ddde4ae5e558f35c,22,82),(0x1f310801af5a6212c0d23a0,23,25),(0x19752c7653b1259f3cd078,23,43),(0x12648ae3b6dc44573c98cd8,24,24),(0x320a868033e61c749119968,24,25),(0x31f833551a919a7c574f4d0,25,25),(0x15f09a7c9f641560284c9a0,25,27),(0x3d8f67b57b2863733546d8,25,38),(0x352fa081d576b4850206c8,25,43),(0x1d967b0dce92122f9663874,25,69),(0x6e90800eb8eec51b260003c,26,82),(0x228bf71262367d86dc4f3e0,29,29),(0x38693000a1301947d4af4,29,40),(0x214e78cc97f478a5d39398,29,44),(0x1a04398b139df4648435040,30,31),(0x3a7b6381bd06ac926c0fec,30,43),(0x539bdf98e8cfed98be32e0,30,57),(0x8037022bd87c12a00d5614,30,61),(0x11286f2f8ddf93515bcc6c0,31,32),(0x1fe5d4eb9b637d303a4e40,31,43),(0xa0c14846a9b0ed8b2ac50,32,33),(0x86a12e4f167e2021dd365c,32,65),(0x180fe08870aff0e7553e6dc,32,82),(0x6613e0dda41b784de7f3c0,33,33),(0x72efa77bb2a1a6ad54cf760,33,82),(0x11bfe5212027caa44b3d520,36,38),(0xb21d56efec7dab66fc8414,38,55),(0x725013019003ff5d478228,38,59),(0x361a05cd58da12d5bce0ba,38,73),(0x15a4bfdbae4449756617b98,38,82),(0x663bc63059dcc578e445b4,39,42),(0x47a698a7e1e2f21607831,40,46),(0x596c0c47178787f6603f70,40,47),(0x5bfcba121fbcb05da7a936,40,56),(0x572b211c1303b73b6630cd,40,74),(0x588e87ddcf5e2b5de7a24a,41,56),(0xaeb061c17550c1eeb00d8,41,59),(0xda074249095f464947727c,41,82),(0x74a4cabcef7ff7107d088,42,59),(0x5c760a99f908718be876ee,42,71),(0xc53a7e2819665a91f675cc,42,82),(0x6a2062c08426afb86a810,43,43),(0x9d3748d022776d0fcffd60,43,59),(0x63d3f4a50ee8cb861b54ca,43,66),(0xca0da40bfa78982dd3c32,43,73),(0xb08cdd4c2a8823b9b2c7e8,43,82),(0xaabed2a1a599b73a32d142,44,44),(0xa2191c9331316c2d7556a4,63,73)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5372

namespace W113Vega13.C08.N5374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x10367943e81e336506a8469a,0x110201010001,[.raw 2 0x35fddfd 12 0x14a02240206060131020104]⟩,⟨2,0xf9c466e8a5e8b22258b166,0x110100020001,[.raw 2 0x35dfffd 16 0x14a0224040153014b0147040c02060a]⟩,⟨2,0x1373d69b5aae7789c43e28f4,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x21b1633bdae0ee5bee314bc2,0x110100021100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xdbe19d703108ff02d069050,0x110100001112,[.raw 2 0x35dff57 32 0x15301510134012f0209054f054705430a3e053a053602201019081704112d15]⟩,⟨2,0x6938b3f4922f229b17cf1da,0x110101001112,[.raw 2 0x35ddf57 31 0x150020304144a0f4605440a4219363231012b14231e190418021602125a19]⟩,⟨2,0xe2ec82bc073d99055cb28f6,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x2d45c95f1c3b37792c75e66,0x200100110100,[.raw 2 0x3fdf5df 17 0x153014c0141013e02090133020c020306]⟩,⟨2,0x27e99f4c84974a3b98b44db2,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x9a51821453251ee5729bed0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304014002]⟩,⟨2,0x727a4a25d6a66c52b97cf04,0x1102101011001,[.raw 2 0x17ddd7d 17 0x12d020c0203060153014f0140012f0209]⟩,⟨2,0x3928aa0a76a02a4a1ebf54e,0x100100110200,[.raw 2 0x37df5ff 19 0x153014c0141013e0209012f020c0206020308]⟩,⟨2,0xc37e8a6b391b31889f457b4,0x1100100110200,[.raw 2 0x17df5ff 10 0x14c02012f0206020306]⟩,⟨2,0x1e2633cd585d25cf5caf0b8,0x1100101110200,[.raw 2 0x17dd5ff 10 0x14c020604012f020304]⟩,⟨2,0x5cedd601676e730ad522402,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020140020304]⟩,⟨2,0x17d710539e39c3edb02de74,0x112001010001,[.raw 2 0x35fddfd 10 0x14a0206040131020104]⟩,⟨2,0xb6daf5f28f1f79d7b6330,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0x74a91cc7bf61b39e8fadb6,0x1101001210001,[.raw 2 0x177ddfd 23 0x553054a054505440a3a1423061904110a0c1413012702]⟩,⟨2,0x3fe9e82f528cd9bd0ab4d72,0x102101110000,[.raw 2 0x37dd5ff 10 0x13f02012f020c020306]⟩,⟨2,0x15db5c343747619146dd9134,0x110020000111,[.raw 2 0x35fffd5 10 0x13e0201040149020c04]⟩,⟨2,0x113e4fc67bf30cd034ce58ac,0x210010000111,[.raw 2 0x3df7fd5 12 0x13e02010401530143013106]⟩,⟨2,0xad33715b9e061fd1d41427c,0x210010001111,[.raw 2 0x3df7f55 12 0x13e0203020106013f020c04]⟩,⟨2,0xf79c4854cad80c79d68774,0x1210010001111,[.raw 2 0x1df7f55 12 0x13e020c0203020108013f02]⟩,⟨2,0x6f1f1ad1f487a0a757004e2,0x2110101100,[.raw 2 0x3fd775f 8 0x137020143020104]⟩,⟨2,0x5284890683cded8a255cda,0x1001210100110,[.raw 2 0x1f777d7 12 0x13d020c0201060142020604]⟩,⟨2,0x709e04794ab9c127b5e4906,0x1001210101110,[.raw 2 0x1f77757 12 0x131020104014a0224020606]⟩,⟨2,0x4846bbd8ff2da2a094030d4,0x10120101100,[.raw 2 0x3ddf75f 19 0x1320205530545053b05380619040e0a0c0a0f]⟩,⟨2,0x64d4941b29fef2ee1fc4268,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x50bba1780627f5eaff29782,0x1021010101110,[.raw 2 0x1f77757 12 0x140020304014a0224020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5374.length) := [(0xdb8781f5198eafdb3292e24,3,40),(0x70c8bdd4798c27dd11cc820,3,41),(0x7d099a1ac03b520d8aca8b6,6,40),(0x9d35b9d04a31e7b55396784,6,41),(0x4b71a521f55a2f24dbdb6b6,12,38),(0x11ded97f6e36bdfed827619e,12,43),(0x48d8c6d1c4fcdf964caa2e48,13,59),(0x243805eced9f310873ae2e4,13,68),(0x20cfe5c675f076e6eca6b664,14,14),(0xd350610f45db92846646978,14,52),(0x3ae5cfce663f64fee960da04,14,53),(0x1822623a95533cc65d9a1fbc,16,59),(0x150d746da3944b86169361a0,16,62),(0x2ac3be3171c0fd3a15722740,17,56),(0x1aee9197d6a5e1d87e65efcc,17,83),(0x7784c9ec1fa3f3404d3010,18,43),(0x1240c716836c908904bb4ba6,18,56),(0x145205dd6abcc6a38ad5f628,19,56),(0x330d1943216eebe3a0b7ba14,19,83),(0x9d74301a2d35f65ce419f68,20,79),(0x66b60acc97caa5698c0f784,21,57),(0x23588b1ff30d48b036af49d8,21,58),(0x135223d71306c5602b9a644,22,59),(0x2e62c49d3a9439107e2aa29a,22,81),(0xed8c13bfe58550a2ee7d024,23,79),(0x20977108cb3d49ff629fecb0,25,25),(0x301855d3dcf709a5cd43be,25,40),(0x344cd0a5c588bb2ba3852ea,25,43),(0xdfd09cd6638b411c803ba9c,25,68),(0x4b8704e32e03710dc4384d0,26,59),(0xa01129b35789a1869697760,26,70),(0x384b8f6301f521ff58e3f56c,26,83),(0x21fca83a08a83f4de220c12a,27,83),(0x98bb04800fdc80b0409e7b0,29,29),(0x2f355b791cb9114911157cb2,29,45),(0x11886fffbd626e5a6c40811c,29,67),(0x207f367ec872a4485d3eda12,30,83),(0x46cc99593c64d04e2e987f26,31,59),(0x10bf892d40fe3e7981032862,32,65),(0x5b8ed9f7b825693789657a70,32,81),(0x48d27c3fd90a23842427b74,33,58),(0x5b01100f59f25558e3c411f8,33,59),(0x89dc0f0becdc5b4e62af4dc,33,81),(0x40d0cc1081d0ec09a7e851a6,33,83),(0x3043e1958cabb98430c7eac,35,43),(0x5e463c23e132fd20f428bb0,36,38),(0x59489994a66d0b90893af1c,38,81),(0xa9ce22876689a56a5d3817e,38,83),(0x5e6472344533f0f68f20928,42,56),(0xac379753b121ea6092110e7,42,83),(0x9717162b27d2e31120c90,43,43),(0x13b2df5d54f44b57941944b,43,50),(0x8bc0122eac6d2d69756547a,43,54),(0x79968969efafdd0570c2d76,43,58),(0x4186866ca8649f07e7a6c1,43,67),(0x168409f5da440665cfb26a21,43,68),(0x200f1671e0135ec7601a1f27,43,83),(0x1822613b0103304c1f7270c4,45,67),(0x196a707acd8a4cea04a73fbc,50,50),(0x39f99cf747ee86e2605bda61,57,57),(0x51fc06e222662effc7445a56,61,79),(0x87b820d51f7dd76e0fe6122,68,82),(0x13c90f51d7d68022c38a0e24,78,83)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5374

namespace W113Vega13.C08.N5378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1e490923f3c5d3ad88e71218,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x52cd997b7e3ae143e12b634,0x200100110110,[.raw 2 0x3fdf5d7 12 0x14e020144020c0206020308]⟩,⟨2,0xe5484178cc1560e72feff10,0x100100110210,[.raw 2 0x37df5f7 10 0x14e0201530206020306]⟩,⟨2,0x920917a5a418fc0f814554,0x1100100110200,[.raw 2 0x17df5ff 10 0x14c02012f0206020306]⟩,⟨2,0x1b040609f3d5b0490a508254,0x210010000101,[.raw 2 0x3df7fdd 10 0x13e02012c020c020106]⟩,⟨2,0x8b0c2518d469db39a995d40,0x100100211100,[.raw 2 0x37dfd5f 29 0x13002235614431e341933052e1e231619081604150c14041264065519]⟩,⟨2,0xcaf21eae2e538e63c0a83a4,0x100101211110,[.raw 2 0x37ddd57 29 0x130020602010623560f5305460f440f430a2308190e1608121e0c4115]⟩,⟨2,0xd9163d659bdc0da9bde7e58,0x110020001101,[.raw 2 0x35fff5d 29 0x13e020304055605540549053b052d0619021402110a0c0a061e010f17]⟩,⟨2,0x30d6b815377dab7a63c6468,0x110020001111,[.raw 2 0x35fff55 29 0x13e0203020106055605540549053b052d0619021402110a0c0a060f15]⟩,⟨2,0x61c7f0f3662a6a6c537b598,0x110021001111,[.raw 2 0x35fdf55 35 0x13e0206020302010814560a550a5405490f4805450a3b0e190a180411020d1e0c3719]⟩,⟨2,0x6ec36ac391cfc357f9c5ce8,0x1110020001101,[.raw 2 0x15fff5d 31 0x13e020c0203060a560a54054b19490a3f0a3d053b021d08191e065a012d17]⟩,⟨2,0x102871bd4a759356d6a40528,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0xd4101bbda989e3c98ecc59c,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x200698d8a4ee6e47e51a22c,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x747950a6d712c93b060f080,0x11011000211,[.raw 2 0x3d75ff5 10 0x12f0206040130020c04]⟩,⟨2,0xc6b8b961800e9683a63c610,0x1012010000101,[.raw 2 0x1df7fdd 8 0x15302012c020104]⟩,⟨2,0x8b9ded34d08c12f50fffce8,0x2100110100,[.raw 2 0x3fdf5df 10 0x141020133020c020306]⟩,⟨2,0x4e4a1aaf817414c5b567ce0,0x2100111100,[.raw 2 0x3fdf55f 10 0x1410203040133020c04]⟩,⟨2,0x5313e845a0e19df8281d724,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0x3f2d7344907d62a2873eaa8,0x1002100111110,[.raw 2 0x1fdf557 10 0x13c0201040144020604]⟩,⟨2,0x11d72fabdf0653e8166a41d0,0x1100110200,[.raw 2 0x3f5f5ff 14 0x14102013e020c0206020302010a]⟩,⟨2,0x2b649164a947c0e41147478,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x141020c04013e02060203020108]⟩,⟨2,0x650f5cdf5c1b2f77f7d57d4,0x1120111010,[.raw 2 0x3f5f577 31 0xf560552054b0a490f480545053b0419061832033c012817013e020c020606]⟩,⟨2,0x1da06e7dc22eca63f10a68,0x1001120110010,[.raw 2 0x1f5f5f7 29 0x5560555055405490a48053b06190418140c28011915013e0206020306]⟩,⟨2,0x2c35abc550187d93e9dcfb0,0x1001120111010,[.raw 2 0x1f5f577 27 0xa5605490548054502190618020d1e0c1e0332011915013e020604]⟩,⟨2,0x496a4cad9136b1f59f54e04,0x11010200001,[.raw 2 0x3d77ffd 35 0x32562851054d0f4a2d4719440a2e021d1c1906160615081264190130020c0206020108]⟩,⟨2,0x10e60f03d145be7c800d3640,0x11010200011,[.raw 2 0x3d77ff5 27 0xa56054d05470535052e021d041904160a0314130130020c020606]⟩,⟨2,0x2b7480f1e2b308bcb1533bc,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x604bffd91ec31ff18934ec,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c04012e020304]⟩,⟨2,0x3a43fb44a6a2be7b8f90508,0x1001210100110,[.raw 2 0x1f777d7 12 0x13d020c0201060142020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5378.length) := [(0x8d03e290f33a449df3de80c,1,38),(0x14634620082aabd57e35eebc,3,38),(0x17c1f8292c87d099c7c71894,3,40),(0x196d07c6a7b8273b223d4008,3,41),(0xb626df8badd0a94e72867a0,3,42),(0x3189b44bbdf2357f9e86894,12,42),(0x2414608836621232feb48e4c,13,83),(0x2b68b6aa0956d6a11aa398f0,14,14),(0x3c4b228f479eefaf41f3dcc,16,43),(0x290f22af321626a7a4e1598c,16,56),(0x354e061b749640a544449dbc,16,81),(0x1c1a93912d9b527799f5efd8,17,17),(0x20c17d62c63be4836d5275bc,17,65),(0xc1daaf0776bee72282e4948,17,76),(0xcf16666655c6cfdf3cf9a,19,43),(0x15c6227816f9fa71331a25b8,20,25),(0x33f499718124842d25d804,20,43),(0x293293eb25b2ce50d970908,20,71),(0x5cc33bd8bac8a185e3dbf1c4,20,86),(0x522eaf42515fdd0ce0b47470,21,86),(0x70935e626e72e73da2c5d6,22,43),(0x52c88a9c19a4bf2f98962404,22,47),(0xc5eb3a68a368f8962bff0f8,23,25),(0x1c0e37055007ff8c10372e68,23,86),(0x3196363a20cd123ee468477c,24,60),(0x1247d2868af71efb5608028c,24,65),(0x7dedf5420a08e3d59e05358,25,25),(0x26c2858295265593d95eebc8,25,29),(0x2da5b0cc6d66f87672a7f3e,25,43),(0xd7ebd6637d8e28fd73c166c,25,60),(0x1677f576f727a305bd22af18,25,85),(0x53c2ef183bb36334dfd4ec,26,47),(0x1f9ba882837499d1a486f9b4,26,60),(0x72114fadcf26e6f3a9b8a38,26,83),(0x2e86fd7e6001b7b9f32467cc,26,86),(0x20156b47e73fd49123efbc24,27,86),(0x7f15dafae8d930458132c5c,28,86),(0x1546b186514b3154da958860,29,29),(0x189064012e3f33107b7ae10,29,43),(0xf1aa88268fec38d493ddf00,29,45),(0x5c16e0f575dded8f3a32cb8,30,86),(0xe6340fbddc6af9ec0ef2034,31,47),(0x1eebc895a8e384b55e301690,31,81),(0x6278f6e6224f19762838ce8,31,83),(0xffc9ca775af81cea67dac50,32,65),(0x4f87b9deb825295eea8c3128,33,86),(0x18caf791dd5545e5e5e32226,38,86),(0xdf7501d139b0e874678df8,40,43),(0xb5309b8de1141ca719f35c,40,52),(0xd0de03b1eb0d4866804f8,41,43),(0x1e1b157ae83d4ce824038fc,41,60),(0x10e1b5a52e14fdeaca8ba4,42,52),(0x1d1282c4ea105ea2fd489c,42,84),(0xfaaff5807d82e0b8f0d383c,42,86),(0x351ea10bb464c599516091d,43,46),(0x3c18d14528004bd27717641,43,53),(0x169f25368e84ef6d4b2ebd6,43,72),(0x1c7f3874aeafc524328ce976,43,86),(0x130c408195b8c71fcf47438,58,58),(0x284be6e34a2fdc3b6402ed18,65,72),(0x6866e405ab658c93942d856a,69,74),(0x1b196e8f852cc0ce28b54d02,74,74)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5378

namespace W113Vega13.C08.N5380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x34f721854defbdd6,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0xf9503a99229884,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xe8cd4486e78e856,0x20110101100,[.raw 2 0x3fd775f 8 0x132020143020104]⟩,⟨2,0x243989f7dd0b7b2,0x110100201110,[.raw 2 0x35dff57 29 0x1460203020106054f054705430a3e053a053602201019081704112d15]⟩,⟨2,0x50393439a6a9e9a0,0x110200010001,[.raw 2 0x35ffdfd 12 0x14a02240401310206020106]⟩,⟨2,0x3b9d191af1ca6a4,0x110201011001,[.raw 2 0x35fdd7d 12 0x142020604013d020c020106]⟩,⟨2,0x307da6c83814444,0x1110200011001,[.raw 2 0x15ffd7d 12 0x142020c04013d0206020106]⟩,⟨2,0x69078628bf07ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1acc3e1f1fd8e686,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x795da7487ccd7c4,0x100101111200,[.raw 2 0x37dd57f 23 0xf570541052c14240a20041906110a062311012f020c04]⟩,⟨2,0x128ce5fd8a88cbe8,0x1121001010011,[.raw 2 0x177ddf5 8 0x143020104013202]⟩,⟨2,0x1bb5784bde5a90a,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x3bd7d0c705a5322,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x8c61c6871b030be,0x10211100110,[.raw 2 0x3df57d7 12 0x13902060201060145020c04]⟩,⟨2,0xbcfe184ee98bffc,0x21010100110,[.raw 2 0x3f777d7 12 0x14f0201040142020c020606]⟩,⟨2,0x2d2e055572bcaa6,0x1021010100110,[.raw 2 0x1f777d7 8 0x140020142020604]⟩,⟨2,0x5f8eeab89731686,0x1021010101110,[.raw 2 0x1f77757 12 0x140020304014a0224020606]⟩,⟨2,0x7664261434e964e,0x101020010011,[.raw 2 0x377fdf5 25 0xa57054b054a0a4805450a3b0619040d19110132020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5380.length) := [(0xe5078cd0a51fc080,1,17),(0x1ad6726e50c773e8,3,38),(0x2319c4e2317fb7f4,3,43),(0x3373f5e29f65880c,6,28),(0x1023c9d8087835c2c,6,32),(0x8869fb91dd6fbe0,6,40),(0x122431689c34e2a8,6,43),(0x23de0b8fd5c73c20,12,38),(0x54f6c1e963c623de,12,43),(0x5120b3315f75aa16,13,87),(0x9e8d5d4036e9278,14,87),(0x48697e505064e580,15,87),(0x7ed0625ddf47284,17,17),(0x79d04c7aca31cc,17,25),(0xe24729483501b96,17,56),(0x1bb3c6faece6f514,17,64),(0x4d7210ea40b3188e,17,72),(0x238c78410a038432,17,84),(0x83c745edf6aa9cc,19,56),(0xd88c847357c86e0,19,84),(0x5cdb1fda4f5358,20,84),(0x1b8dbdb9b93eff42,23,70),(0x2fb3689b9c41e726,24,44),(0x9d5f31aa5e43df6,25,43),(0x124fa245f65a16eb4,25,44),(0x7f6a750f15dc42b2,25,59),(0x152142015f064dd8,25,63),(0x145b72159f7c5bc44,25,79),(0x30bc1d380810ab36,25,84),(0x42c5a7c4ad99c556,26,87),(0x573b82379d612a76,29,74),(0x452860754c5bb3f2,30,87),(0xacc21cb3908e0e2,31,70),(0x39a993080348d92,32,44),(0xb83e94988521170,32,49),(0x9251014325c4cbd6,32,59),(0x668c811943c3b6aa,32,63),(0x885e036a5a443834,32,87),(0x1ac4d3cb8568cc08,35,43),(0x1e0eec2c3f69515ca,35,49),(0x7c8a681c421daf42,35,61),(0xbf8bb3c6888c908,36,43),(0x147b88d46efb218,38,87),(0x6e3cc6705627f83,41,87),(0x121cc4fbee85bd9,43,43),(0x10a8d7384c71368e,43,44),(0x9a7cfc36f75d1cd,43,59),(0x10a325d1f257560a,43,70),(0xdd86961b722b514,43,87),(0x35111dc750fadef5,44,60),(0x3370a69661378993,44,71),(0xcf26affd5638be4b,45,56),(0x650eb78301b7d0c2,49,56),(0x4e6607589813159e,49,71),(0x277c601d27e0ffcc,49,84),(0xfbc9179b7c9d7336,50,59),(0xf6dede84d6165ea3,50,70),(0x273c35d059da40ea,55,56),(0x32570d53aad00955,56,61),(0x83317896afd85c75,56,63),(0x1cc4b550521b8af3,58,67),(0x21c011ffeff58ce5,58,70),(0x35481ed09d45933b,58,74),(0x146e394cf6de1d6cc,59,71),(0x20527bb5b18ddd3,62,87),(0x35111dc750fadef5,67,67),(0x2b102d0521d0d9bc,67,81),(0x214b630870535d84,68,71),(0x3461b0440e31eafa,70,83),(0x113f67f3af09f9ba,73,84),(0x15c46292fbb4625d7,74,81),(0x708cb71fc261652a,74,87),(0x1df63aecd2284408,79,87),(0x36d9dab9542730f,81,81)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5380

namespace W113Vega13.C08.N5386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x43bf0aa36278a6bddce2be,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x5b4c6277519c5f3f20a276,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x17eb221b83746fb548293a,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x29968b97516f3a6181704e,0x100100111200,[.raw 2 0x37df57f 21 0x130020f5c055605550543021904140211020e1411]⟩,⟨2,0x698f7b9b59883478436a28,0x1100100110200,[.raw 2 0x17df5ff 27 0x14c022d5c14560a550f47054505330f2c021d0219061432032d17]⟩,⟨2,0xcff41412660bc786edf81a,0x10210100100,[.raw 2 0x3df77df 12 0x139020145020c0206020108]⟩,⟨2,0x10fbb5e3f8c5358145c328,0x100100121100,[.raw 2 0x37df75f 27 0x13002145c0a5705560a5514542852021d0e1904140a0d320c5517]⟩,⟨2,0x221c5f6dd698e5e415dda2,0x1100100120100,[.raw 2 0x17df7df 6 0x14c02015202]⟩,⟨2,0x21f54aff97fc0b525d52e,0x110010000201,[.raw 2 0x35f7ffd 10 0x13e02013c0206020106]⟩,⟨2,0x6cb2cd446a034ea928b86c,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x3364eac278a5d29a292c26,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13e020c020106015c013c012c06]⟩,⟨2,0xe9bd55841f6c7ef5aa7c28,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x20e91b05719ca47acc7fbe,0x211011000001,[.raw 2 0x3d75ffd 12 0x144020604014e020c020306]⟩,⟨2,0x5c81def42f40ec7dc554c0,0x1020110101110,[.raw 2 0x1fd7757 15 0x127020c04015c014a0143012c0209]⟩,⟨2,0x6329b8cb4132ba306196e2,0x1101001211001,[.raw 2 0x177dd7d 31 0x1450223020c020608145c055a05540f480a460f3919270a24061904143715]⟩,⟨2,0xc6419bb7927793aeef722,0x12010100100,[.raw 2 0x3df77df 12 0x14f020145020c0206020108]⟩,⟨2,0x3e40372cf444338cb3d982,0x1011011020011,[.raw 2 0x1d75ff5 27 0x145c0a5705560a5514542852021d0e1904140a0d320c5517013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5386.length) := [(0x221e211ad7385cf75c014c,1,38),(0x54a8b6c29eda3fadc1910,1,42),(0x5411bbd9a3df4ad5c789bc,3,38),(0x1ce710231e1c910e939426,3,40),(0xda2e0b2f88b383639f04be,3,42),(0x9daf74831ac6b3627bd1b4,3,43),(0x1479517057d4726ab6424a,12,43),(0x35c0162afc7f0f9a0c457a,13,92),(0x72c996e509a6b1a9ff3836,14,74),(0x31da82107846c1ec528d14,16,20),(0x2178fbc6db12586100d82c,16,25),(0x2e7e06826e731dc3e268c4,16,43),(0x673dc0063d59b49fd9c00,16,92),(0x481c9e3c7c50fdd153799c,17,17),(0x485824baf7928d938afe50,17,60),(0xb3eb416985148a8858fa38,17,65),(0x106ac90592b979e834b25c6,17,72),(0x20744c02610475ba48bdae,19,65),(0x7e7d04f50335d1f56a040c,20,20),(0x13a83d047f10762428830d8,20,25),(0x10363925e5d5f94b9e6ca4,21,72),(0x42e43fa7499d84e91dbcae,23,72),(0x390b97eff7321e48f3553c0,24,35),(0x6bf2cf80a8320ef06ad7da,24,72),(0x5900b281c3ff9c213ac684,25,43),(0x85167be17b568feaf4381a,25,59),(0x7709e1a4ac29805a4d486c,25,70),(0x4dcd32687459e41e484349e,25,79),(0x2760a172a10df0a37ef656,25,84),(0xbffd48f74b9c54302ad93c,26,92),(0x176f63c53504ad49b3ba99e,27,92),(0x5cc34fa88754df14485db0,29,29),(0xcdae4271f47f599d4ac5e,29,60),(0x454a4ee2ed5a084025514c,29,69),(0x91373e995dac3ae0c27b4c,29,74),(0x26e71a61f579488810588c,30,92),(0x49552a39e87dc7bdfaa45e,31,72),(0x948cbc5ab72738b6f07cb4,31,74),(0x2dca42a1aebefe1d65ab52,32,72),(0x233af17fec6b7f0f28fa72,33,72),(0x1628c10331e2d3093997ae,36,43),(0x3559105b2d673f0982c9302,36,70),(0x564b47106b58c02aeee250,38,92),(0x4000c375e81322a00c3747,41,92),(0x7003b26219ba2930aa46,43,43),(0x6dc39efe8f710009d34892,43,59),(0x11556dff757e559bdc5cd6,43,68),(0x8f455afdef0f70574f49f,43,85),(0x5559d554dbd54a07c66ae8,44,65),(0x26a8609983b631cc06265cd,45,74),(0x503859f3548e7407a2505b,46,69),(0x20633dc235dc3e059be23c8,50,50),(0xf4c77897c0a564ca6f8134,52,69),(0x1aea6fd5ad6a990e29255a2,53,92),(0x409ee3da0ae9777a1863146,56,56),(0x535daec5d929e7a8ff2eaf,56,87),(0x37cb8129d83bd36f1ee0e7,58,72),(0x5289e922da43e9ab3a52af5,59,64),(0x8e6d48b16b1448c0d83cd82,59,71),(0x2d6c4b4a56370cb4ac36603,60,87),(0x50860605264f8c50b0aec47,61,70),(0x3ed79ea641a737cf76e0369,64,90),(0x101f11b0074248d7317462c,65,87),(0xd241a04380c74d76043bd,67,69),(0xfdcd5d50308f44652ada4f,68,85),(0x181652df2a3eff95ac4f726,69,74),(0x15e1cc9bb4e9ace529dce10,69,87),(0x2392cd59b9b020874f80e4c,70,89),(0x182df176b8609a7840d7509,71,90),(0x8a0ed4d9de59ba8903e30,72,92),(0x4b23b2e94a8ff6bfd71fa9,74,89),(0x65e1803afc207d21d2eb15,77,77),(0x10ca075ce4bd2f9ff28d962,84,84),(0xa9164f8b4ac8a9b39c0d0,85,85),(0x2b3e5902593cd95b4a2a6f,86,86)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5386

namespace W113Vega13.C08.N5389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5bbf9,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,32604,0x200101110100,[.raw 2 0x3fdd5df 18 0x15e0141013e040608015e01530133020308]⟩,⟨2,0x3c9b3,0x120100011001,[.raw 2 0x37dfd7d 8 0x142020140020604]⟩,⟨2,0x1ef09,0x120100010001,[.raw 2 0x37dfdfd 12 0x14a02240401400206020306]⟩,⟨2,72470,0x110100021110,[.raw 2 0x35dff57 27 0x138020104054f054705430a3e053a053602201019081704112d15]⟩,⟨2,14126,0x110101020110,[.raw 2 0x35ddfd7 29 0x158020104055e055c0f4705440f361431012b0c19021604123c033217]⟩,⟨2,33875,0x100100111200,[.raw 2 0x37df57f 10 0x1300201530206020106]⟩,⟨2,21284,0x1011011201011,[.raw 2 0x1d75f75 20 0x15502230206020302010a015e0141013e020608]⟩,⟨2,31953,0x1001010120110,[.raw 2 0x1f777d7 8 0x15d020142020604]⟩,⟨2,7499,0x1001010121110,[.raw 2 0x1f77757 12 0x15d020304014a0224020606]⟩,⟨2,35419,0x1021011100110,[.raw 2 0x1f757d7 8 0x140020604014202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5389.length) := [(3308,0,0),(7706,0,1),(7042,0,2),(6623,0,3),(5152,0,4),(5491,0,5),(6591,0,6),(6916,0,7),(7168,0,8),(7494,0,9),(5893,0,10),(7272,0,11),(7536,0,12),(2433,1,1),(7748,1,2),(6499,1,3),(6334,1,4),(6845,1,5),(6547,1,6),(7480,1,7),(5502,1,8),(5238,1,9),(4811,1,10),(7260,1,11),(8456,1,12),(3697,2,2),(6471,2,3),(5462,2,4),(5801,2,5),(6439,2,6),(6820,2,7),(6808,2,8),(7054,2,9),(5529,2,10),(7062,2,11),(7444,2,12),(3252,3,3),(6665,3,4),(6512,3,5),(6506,3,6),(6511,3,7),(6505,3,8),(6485,3,9),(6486,3,10),(6505,3,11),(6503,3,12),(66646,3,27),(83716,3,40),(0x3d0f0d,3,59),(0x49981,3,76),(3642,4,4),(6815,4,5),(6571,4,6),(5722,4,7),(6968,4,8),(7106,4,9),(8417,4,10),(5830,4,11),(5342,4,12),(3388,5,5),(6508,5,6),(5637,5,7),(7207,5,8),(7265,5,9),(8194,5,10),(5559,5,11),(5859,5,12),(3278,6,6),(6499,6,7),(6513,6,8),(6553,6,9),(6542,6,10),(6523,6,11),(6537,6,12),(0x6c66a,6,29),(0x1f9f3,6,38),(7635,6,41),(0x3eff7,6,43),(0x7316b,6,66),(0xdb654,6,69),(48127,6,89),(0x6855b,6,90),(0x1f2c44,6,91),(3532,7,7),(6824,7,8),(7278,7,9),(5617,7,10),(7220,7,11),(7230,7,12),(2912,8,8),(5350,8,9),(5919,8,10),(6594,8,11),(6600,8,12),(2473,9,9),(5257,9,10),(6964,9,11),(6590,9,12),(4183,10,10),(5099,10,11),(4819,10,12),(3729,11,11),(7416,11,12),(3234,12,12),(0x3154ed,12,68),(23653,14,59),(42553,15,55),(0x935c7,15,94),(59036,17,25),(0x7d9b8,17,36),(0x2e2c0,17,55),(0x27ccb,17,81),(0x295c3,24,61),(0x79ec3,24,94),(8198,25,43),(0x1d346,25,58),(0x7cd70,25,59),(0x9eb2c,25,61),(0x44272,25,69),(0x7dd43,25,81),(0x5bb75,31,59),(0x70662,32,94),(0x537a2,33,94),(0x393d51,35,55),(0x187a57,35,81),(4769,36,43),(0x35fb9,36,56),(0x3f395d,36,65),(3156,43,43),(0x1992b,43,68),(2835,43,85),(88048,43,94),(0x40bed,45,60),(0x53b8c,45,65),(40900,45,87),(0xb5a8d,45,94),(0x1eb49,48,94),(0x5630d,54,55),(0x34ae3,55,56),(0x24d07,55,59),(0x13c399,55,88),(0x22f0c,55,94),(0xe73df,56,81),(0x76645,57,94),(0x34c41,59,68),(0x19bc63,59,80),(0x674d5,59,81),(0x1d138f,59,85),(0x10d46a,59,94),(0x5b741,60,68),(0x1f9690,61,71),(0x4b279,61,86),(41079,61,93),(0x10a8b5,68,75),(0x1f3137,68,88),(0xef56f,69,71),(0x71da6,69,87),(85084,73,94),(0x1250eb,74,94),(0x74a3b,75,81),(0xd64ed,75,94),(0x20e511,79,81),(0xf5441,81,86),(0x113783,81,88)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![15,37,28,0,-26,-26,0,15,0,14,-40,28,17]),(220,![16,-40,11,0,12,24,0,9,-25,-38,-16,3,7]),(524,![22,6,10,0,-32,-17,0,18,8,6,-31,19,40]),(551,![9,25,40,0,-26,20,0,-30,7,-27,17,-24,9]),(1604,![1,-40,-9,0,34,26,0,1,-16,-34,8,-17,-20]),(441,![4,31,6,0,3,4,0,-1,-6,-9,-8,2,-40]),(1688,![2,-7,-40,0,32,-37,0,14,1,21,-3,21,-16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5389

namespace W113Vega13.C08.N5391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,64571,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,22733,0x1200100110100,[.raw 2 0x1fdf5df 8 0x14c020133020304]⟩,⟨2,55748,0x1200100111100,[.raw 2 0x1fdf55f 8 0x14c020304013302]⟩,⟨2,46703,0x100100111200,[.raw 2 0x37df57f 10 0x13002015e020c020106]⟩,⟨2,62418,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,13422,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e020c020106012c02]⟩,⟨2,3559,0x1100100110200,[.raw 2 0x17df5ff 10 0x14c02015e0203020106]⟩,⟨2,21439,0x1100101110200,[.raw 2 0x17dd5ff 10 0x14c020604012f020304]⟩,⟨2,78614,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060141020c020606]⟩,⟨2,71029,0x1001010120001,[.raw 2 0x1f777fd 29 0xa5c0a4f054605440f361431012b0e1902160212321501580203020106]⟩,⟨2,0x196a7,0x1001020110001,[.raw 2 0x1f7f5fd 27 0xa5c0a4f054605440f361431012b0e19021602123215015f020304]⟩,⟨2,6922,0x11011021011,[.raw 2 0x3d75f75 6 0x15202014c02]⟩,⟨2,32231,0x1011010200011,[.raw 2 0x1d77ff5 12 0x15502230201060130020604]⟩,⟨2,0x2b790,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,18192,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,93419,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x1b8ab,0x110201011001,[.raw 2 0x35fdd7d 12 0x142020604013d020c020106]⟩,⟨2,6602,0x110100200110,[.raw 2 0x35dffd7 21 0x146020104055e05360a230419041702111e03140f]⟩,⟨2,7419,0x1010210100110,[.raw 2 0x1df77d7 10 0x140022404012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5391.length) := [(3168,0,0),(6197,0,1),(6195,0,2),(6173,0,3),(6325,0,4),(6019,0,5),(6147,0,6),(5848,0,7),(6064,0,8),(6318,0,9),(5944,0,10),(6527,0,11),(6233,0,12),(0x1ea29b,1,1),(6170,1,2),(6148,1,3),(6192,1,4),(6158,1,5),(6152,1,6),(6177,1,7),(6153,1,8),(6165,1,9),(6177,1,10),(6142,1,11),(6222,1,12),(0x8f6ae,1,14),(0x138720,1,49),(0x28b1f,1,53),(0x110814,1,61),(0x864ea,1,69),(0x1f197d,1,80),(0x12da31,1,85),(3125,2,2),(6180,2,3),(5880,2,4),(6002,2,5),(6181,2,6),(6299,2,7),(6085,2,8),(6355,2,9),(6375,2,10),(6200,2,11),(6164,2,12),(3087,3,3),(6167,3,4),(6167,3,5),(6203,3,6),(6141,3,7),(6186,3,8),(6171,3,9),(6165,3,10),(6182,3,11),(6130,3,12),(0x4179f,3,14),(0x36bd4,3,15),(0x25bd8,3,54),(0xf0c59,3,63),(0x6a3d7,3,78),(24789,3,86),(0xe3a3f,3,93),(3317,4,4),(6560,4,5),(6148,4,6),(6411,4,7),(6213,4,8),(5257,4,9),(5961,4,10),(5890,4,11),(6192,4,12),(3133,5,5),(6179,5,6),(6011,5,7),(6427,5,8),(6101,5,9),(5935,5,10),(6166,5,11),(6140,5,12),(3083,6,6),(6176,6,7),(6163,6,8),(6181,6,9),(6169,6,10),(6174,6,11),(6169,6,12),(0xbcae0,6,14),(0x43ca7,6,29),(0x30309,6,58),(0x9adf9,6,65),(0x15ee28,6,69),(0xcccb4,6,80),(0x55de6,6,81),(57539,6,86),(0x16ca69,6,91),(2732,7,7),(6416,7,8),(7022,7,9),(5900,7,10),(6509,7,11),(6227,7,12),(3147,8,8),(5802,8,9),(6216,8,10),(5841,8,11),(6151,8,12),(3075,9,9),(6884,9,10),(5719,9,11),(6155,9,12),(3092,10,10),(6409,10,11),(6151,10,12),(3061,11,11),(6156,11,12),(3085,12,12),(0x1ece8,12,14),(0x2bc42,12,17),(0x119bae,12,61),(0xfc2f6,12,79),(0x11b3c0,12,84),(0x15a155,12,86),(21239,25,25),(0x6a16c,25,36),(1849,25,43),(0x64519,25,48),(0x3d2b2,25,54),(67196,25,56),(0x31dff,25,62),(0x20003,25,86),(73045,25,89),(0x34fa18,35,36),(0x245bf,35,55),(0xb2934,35,59),(0x184fff,35,61),(0x98c8b,35,83),(0xb5d3e,36,65),(42094,36,74),(0xa4187,36,79),(0x349a3,36,83),(0xb3a7a,36,87),(2541,43,63),(9052,43,92),(0x2f9ae,44,65),(62099,44,88),(0x189eb,45,88),(0x1b3e8,56,63),(0x73e74,56,77),(0xf6039,56,92),(0x39162,58,59),(0x19906f,59,81),(0x217e0,59,83),(0x5c581,61,87),(0x4fe41,63,65),(0x28855,65,68),(0xde933,68,75),(0x52d5a,68,94),(0x9dcf0,77,91)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16398,![1,0,-3,0,1,-4,0,0,2,3,1,0,0]),(89,![40,0,-1,0,3,-18,0,-8,-26,-24,0,27,0]),(932,![2,0,2,0,-37,-9,0,40,-10,-2,21,-5,0]),(4503,![37,0,-22,0,14,-40,0,-14,-6,-5,17,18,0]),(1083,![1,0,-13,0,40,18,0,-16,12,-30,-22,-4,0]),(557,![20,0,-3,0,-11,10,0,30,-16,-40,18,-22,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5391

namespace W113Vega13.C08.N5392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,7293,0x1011210011,[.raw 2 0x3f75df5 31 0x194d464b64474b2c042b141f301e1e1d081c01921902d4150146020c020306]⟩,⟨2,9436,0x11011021011,[.raw 2 0x3d75f75 6 0x15202014c02]⟩,⟨2,90575,0x1001010210011,[.raw 2 0x1f77df5 37 0x1965f01965d0196550196480196350c2b072901821a01f019781008b31501460206020306]⟩,⟨2,49243,0x1001010110002,[.raw 2 0x1f775ff 36 0x1af5f324f324c7d44193e193d4b36072b042a0328018c1950181e1004bf1b0150020304]⟩,⟨2,34599,0x1001011210001,[.raw 2 0x1f75dfd 42 0x2ac5f01965e01964f05d53e02ac3a0b2b2e263c20089a1902a217321501aa1216d41901460203020106]⟩,⟨2,78454,0x1001011210011,[.raw 2 0x1f75df5 26 0x1956032901260a210a1e141a4e190a170a1501f5130146020304]⟩,⟨2,13887,0x1100110200,[.raw 2 0x3f5f5ff 14 0x14102013e020c0206020302010a]⟩,⟨2,88141,0x1100111200,[.raw 2 0x3f5f57f 14 0x141020304013e020c0206020108]⟩,⟨2,0x1ebf7,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c02013e0206020106]⟩,⟨2,15626,0x101200011001,[.raw 2 0x377fd7d 10 0x1450201400224020606]⟩,⟨2,5779,0x1101200010001,[.raw 2 0x177fdfd 12 0x15f015a012d060127020604]⟩,⟨2,17720,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,53344,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c0203060139020104]⟩,⟨2,1916,0x20110100110,[.raw 2 0x3fd77d7 10 0x1390201040143020304]⟩,⟨2,0x1e815,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,63596,0x20110101110,[.raw 2 0x3fd7757 6 0x12702014302]⟩,⟨2,70871,0x20111101100,[.raw 2 0x3fd575f 12 0x132020604015f015a012e06]⟩,⟨2,60902,0x210010000101,[.raw 2 0x3df7fdd 10 0x13e02012c020c020106]⟩,⟨2,87728,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5392.length) := [(7708,0,0),(16129,0,1),(16300,0,2),(16042,0,3),(16048,0,4),(16865,0,5),(16083,0,6),(15979,0,7),(15913,0,8),(15911,0,9),(16169,0,10),(15945,0,11),(16057,0,12),(8062,1,1),(16017,1,2),(16019,1,3),(16043,1,4),(16018,1,5),(16124,1,6),(16116,1,7),(16011,1,8),(16097,1,9),(16068,1,10),(16042,1,11),(16064,1,12),(22501,1,37),(0x8f318,1,49),(0x1f021,1,83),(0xab674,1,92),(7981,2,2),(16064,2,3),(16058,2,4),(15935,2,5),(16051,2,6),(16115,2,7),(16040,2,8),(16068,2,9),(16011,2,10),(16089,2,11),(16093,2,12),(8037,3,3),(16098,3,4),(16073,3,5),(16031,3,6),(16081,3,7),(16048,3,8),(16040,3,9),(16059,3,10),(16065,3,11),(16049,3,12),(0x560b9,3,57),(0xf0628,3,64),(0xa668d,3,84),(8000,4,4),(16177,4,5),(16067,4,6),(16133,4,7),(15991,4,8),(15977,4,9),(16061,4,10),(16049,4,11),(16057,4,12),(0x1e0084,4,95),(7409,5,5),(16036,5,6),(16018,5,7),(16465,5,8),(16431,5,9),(15906,5,10),(16182,5,11),(16022,5,12),(8045,6,6),(16066,6,7),(16063,6,8),(16085,6,9),(16072,6,10),(16042,6,11),(16058,6,12),(21891,6,40),(7942,7,7),(16171,7,8),(16225,7,9),(16096,7,10),(16082,7,11),(16074,7,12),(7938,8,8),(15877,8,9),(16073,8,10),(16047,8,11),(16068,8,12),(7935,9,9),(16075,9,10),(16043,9,11),(16040,9,12),(8039,10,10),(16076,10,11),(16062,10,12),(8024,11,11),(16082,11,12),(8018,12,12),(5674,12,75),(0x44657,12,86),(0x1d41b,14,90),(41697,15,95),(31980,17,65),(0x1db59,17,88),(93900,17,91),(0x461db,19,95),(3017,20,20),(0x70f62,20,56),(0x3e1d7,22,59),(0x20371,22,90),(0x825b0,23,95),(0x3c62d,24,70),(0x270d2,24,95),(0x50e31,25,39),(0x51748,25,47),(33724,25,49),(55321,25,52),(0x7245b,25,64),(0x48b51,25,77),(0x8c7dc,25,80),(0x41514,25,94),(0x4bcc4,26,95),(69497,27,95),(0x38cd1,29,88),(0xf3333,30,36),(0x2e03d,30,61),(0x1cae2,31,59),(0x1b2d0,33,95),(0xd7c2a,35,49),(0x11957b,35,55),(0x3215c2,35,59),(0xad368,36,36),(0xd810d,36,48),(0x39d0f,36,57),(42681,38,95),(39439,41,95),(0x68882,44,65),(0x3eaf4,44,88),(30884,47,87),(0x228d6,47,92),(0x3dcd7,49,78),(0x191a5,49,93),(0x7569a,55,79),(0x333f0,56,56),(0x2ffc3,56,60),(0xe9059,57,59),(0x19906,58,59),(0x43c4e,59,62),(0x45ffc,59,77),(0x62515,59,80),(0x1d67e,65,72),(0x6800b,65,87),(0x216b5,75,92),(0x3f80d,81,90),(0x7bd56,81,91),(0x54a04,83,90),(0x3e678,87,88),(0x28fab,87,94)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28ce2,![3,0,-1,0,0,-4,0,0,1,1,0,0,0]),(1725,![27,0,-6,0,4,-40,0,-2,11,12,-4,4,0]),(893,![31,0,-22,0,-20,5,0,40,-28,-27,-5,3,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5392

namespace W113Vega13.C08.N5393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xb91a04324b7c6e1e14bdc,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13e020c02010601410206020306]⟩,⟨2,0x300eb00e73df6cbe89d642,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a5d055c055a054005330419040e020d0a031413]⟩,⟨2,0x6e541bf2e132c7cfe110a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x9fafffa6f63231f7992b2,0x100100211100,[.raw 2 0x37dfd5f 19 0x13002055d0557053304190216021502100f0f]⟩,⟨2,0x3cb0dff42b5002bd716f4,0x1011011020011,[.raw 2 0x1d75ff5 17 0x55d0a540a5206190214020e0f0d013002]⟩,⟨2,0x23d4d254f02fb2438f89c,0x1100100210100,[.raw 2 0x17dfddf 31 0x14c02325d05560f520a481e47052e052c02210c1e021d1a190e160414461b]⟩,⟨2,0x2017310880b47ff289974e,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x31ccf0d8eea0716e0d1ba,0x210010001101,[.raw 2 0x3df7f5d 25 0x13e0203040a5d055a055405480540052c0619041114010f13]⟩,⟨2,0x4b9f2d88d4362847d1dd8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2fcc051ae51d4ed9d6cb8,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x2c407590cd13d50a4c0dfa,0x110201010001,[.raw 2 0x35fddfd 15 0x195d1958012b012932090131020104]⟩,⟨2,0x1138c415da62d7c137b744,0x100100121100,[.raw 2 0x37df75f 17 0x13002055d0a540a5206190214020e0f0d]⟩,⟨2,0x350336f7806a132b3c08e,0x1100100121100,[.raw 2 0x17df75f 25 0x130020c04055d055b055a05581452054f052f021d08191e13]⟩,⟨2,0x1514612f6bdf290fd5428c,0x110101020100,[.raw 2 0x35ddfdf 21 0x15802055c0a420535061a0a19021402101e031e11]⟩,⟨2,0xcb172d443a9364fe3f734,0x112001010001,[.raw 2 0x35fddfd 27 0xf5d0f580556144a0a470543052e052c0819020e28150131020104]⟩,⟨2,0x81729fbc5407af10c3742,0x110101020110,[.raw 2 0x35ddfd7 21 0x1580201040a5d055c05470536041a041902180f0f]⟩,⟨2,0x1884bb7460e1e35f617c84,0x110100021110,[.raw 2 0x35dff57 34 0x1380201040a5d0a530a4f193e0a3a012b022614232e190e1702150612041101821b]⟩,⟨2,0x3b6ecca5e9f5953dab10c,0x1110100021110,[.raw 2 0x15dff57 40 0x138020c0201067d5d7d5905a34702933e7d3d01963704a62d0b2b062801dc203c1f05c6190bdc19]⟩,⟨2,0x181ae1deaa15d39f898a20,0x1101021010001,[.raw 2 0x177ddfd 19 0x55d0556055405440a3b081902110a0f012702]⟩,⟨2,0x4100520c7dceb18b3c1e4,0x200100111110,[.raw 2 0x3fdf557 27 0x14e0203040a5d055a054705440543053b06190211020e0a0c0f15]⟩,⟨2,0xb513846d56f9809fc4a60,0x110100010002,[.raw 2 0x35dfdff 44 0x6e5d465b145a1e5719553c480f46053923361935072b021d0e1001e61b015d014b01310223020c020602010e]⟩,⟨2,0xbbf541ff913c4779cdb00,0x110100000112,[.raw 2 0x35dffd7 41 0x15d0154014d012f0201020b04bf5d19561953193e012b1526642301b41a028e19281801fa03058a17]⟩,⟨2,0x5ff54de1a1f52072c18f0,0x110101000112,[.raw 2 0x35ddfd7 19 0x150020a5d055c05470536041a041902180f0f]⟩,⟨2,0x150ca1976591c1abdcaae6,0x112010000001,[.raw 2 0x35f7ffd 10 0x14402013c0206020106]⟩,⟨2,0x860f0507e0d4bb519a60a,0x21011010011,[.raw 2 0x3f75df5 29 0x55d055b055a05581452054f052f021d08191e13015d01400130020c08]⟩,⟨2,0x83d7b0e8df7d04b21e9a2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x643a79eb66add5252c6ba,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5ff9261da15da3aa34636,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0xa2c14b0d3cd33d3fbebce,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x19053d2a0833a374ee920,0x1012010001111,[.raw 2 0x1df7f55 10 0x12f020c020306013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5393.length) := [(0xd764ad24b4c083c724f94,3,40),(0x1b6fc29d3e46c03bbcd82c,13,14),(0x47bb63d735c6d45380d33a,13,69),(0x189ab53cc87bdcb0fb1974,13,86),(0x811b49e3c46bfc94ecbf4,14,14),(0x10ae24463498d5055cd7dc,14,31),(0xad67aeb6d1913495c1aaa,14,52),(0xedc612ca5d01a703c0e00,14,54),(0x13786efa4cbf76054a02dc,14,90),(0x168900950e4d53c1d7b338,16,16),(0x169ecf0198b7db05898288,16,33),(0x33b1bf693cf40bdc93622,16,43),(0x10a7c3abea1ab78f194132,16,84),(0x16cd7b571d9766f256faf8,17,17),(0x27be2a3874e6ea5a1e9770,17,19),(0x66e81d9eaf4b1544b0188c,20,57),(0x68c1b0d58b962453a478f2,22,93),(0xb7d0b27f10326dfa228ac,23,25),(0x173d93bc5371456f2c3454,24,24),(0x1da535f29d626cb93d3db0,24,25),(0x19da5039516162379a7670,25,25),(0xbe598527530e39231027a,25,40),(0x3e5ba7c22d1b211321538,25,41),(0x7ccfd4341d01374deee48,25,43),(0x11d4d82f6ea55a32917420,29,29),(0xbf0b420798c5cfd697bf8,29,31),(0x141586d05669ca1faaf88c,29,86),(0x131c447263958dbefa00ac,30,32),(0x32ef31f7e778e0bb3a24e,30,70),(0xd983e392a65279e30f24c,31,33),(0x5573715cd65308fc8255f8,31,53),(0x1062d7f56e0a77a0b6bf4,31,90),(0x1bc72ec77874a9963f54c,32,32),(0x4e1568153dfe1e6ab8f1dc,32,77),(0x4bfea6c8c5f642f703667c,33,93),(0xa102df82ff8994d723284,35,43),(0xded71b8d717e1cc4e7597,38,59),(0x67c63249338a4f3ed907c,38,72),(0xe30484db210536b4bc71,38,90),(0x1b30e63b8bc081c78dd305,38,93),(0x49d9a5aeac014b700b6fe,39,42),(0xa90c259d794acc40d9faf,40,56),(0x186f7319dcdbde15f29f7,40,75),(0xe64b7a9207fda2d7b2e53,40,93),(0x6016b9383a848af70ae20,41,75),(0xaacc444b81b272dbb4e59,41,93),(0x1ee3aa252bcf166720347,42,56),(0x300e0b4566c3893773ed7,42,64),(0x5ef986756e86665c7b780,42,71),(0x6d386fe6d5a5029e16491,42,90),(0xbf91cfda7e8aeac1055ad,42,91),(0x10d224cb051c36032c7888,42,93),(0x4138ebf833b2757d6f045,43,48),(0x102dd884126a1a937a4a85,43,51),(0x4ad6335b7da91ee4df19a,43,54),(0xeee9ae92b7661fbfa18d5,43,59),(0xf9063c5af6d2ed3fcde0,43,62),(0x79401db01c55119cbe9,43,68),(0x4b56826b23a8a4b865ee2,43,72),(0x124f62166e1dfd67046a3f,43,76),(0x9742bbac6c6e846c0bb77,43,92),(0x229e6e091cf67001695147,43,93)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5393

namespace W113Vega13.C08.N5394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3388be057758dc3418de96,0x200100111100,[.raw 2 0x3fdf55f 13 0x13002015b015a014301330209]⟩,⟨2,0x1f5ed093b6df7925c945d8,0x100100211100,[.raw 2 0x37dfd5f 19 0x13002035b01570150014001390136012e030f]⟩,⟨2,0x124190994f712be0a12f04,0x100101111200,[.raw 2 0x37dd57f 14 0x15b0158013006015b0154012f06]⟩,⟨2,0x783219df69390ff3d287e,0x1001010110002,[.raw 2 0x1f775ff 31 0x145b144a1946054419361431012b16190c18021602125017015b0150013806]⟩,⟨2,0x311bd2a12b34cb691347e,0x1001010111002,[.raw 2 0x1f7757f 30 0x3c25b01964a019642019636062b012802ac230a1a01b41804f113015002]⟩,⟨2,0x53677adbb7b795c8131f4e,0x1001010210001,[.raw 2 0x1f77dfd 35 0x145b144a1946054419361431012b16190c18021602125017025b01580146013802010a]⟩,⟨2,0x18c5fe02b52cadfbb8272,0x1001010210011,[.raw 2 0x1f77df5 35 0x1965502ac48019636062b012901821a01f0193c163c10079d13025b01580146013808]⟩,⟨2,0x6aa954049342767e18e64,0x1001011210011,[.raw 2 0x1f75df5 28 0x1956032901260a210a1e141a4e190a170a1501f513015b0146013806]⟩,⟨2,0x1802938d2c16465ae61c2,0x1001010101112,[.raw 2 0x1f77757 21 0x15b014b013401310223020b015b0158014a022408]⟩,⟨2,0x812d4b8bd8865cf97025a,0x11010201011,[.raw 2 0x3d77f75 14 0x15b014a012706015b0158014c06]⟩,⟨2,0x4dc6612edac6ebfe844ac,0x2100111100,[.raw 2 0x3fdf55f 17 0x15b0141013806015b015a014301330209]⟩,⟨2,0x17dd065fb91aa388f5ae6,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013302]⟩,⟨2,0x6a642b18dd8efc6286fb4,0x2110100110,[.raw 2 0x3fd77d7 12 0x13d020104015b0143013806]⟩,⟨2,0x100f05a3c3354a78ccabfa,0x20110101100,[.raw 2 0x3fd775f 10 0x13202015b0154012e06]⟩,⟨2,0x640072759945af761962,0x2110101110,[.raw 2 0x3fd7757 8 0x137020104014302]⟩,⟨2,0x2408fd9a7a235ccf06fad6,0x210010000111,[.raw 2 0x3df7fd5 12 0x13e020104015b0154012c06]⟩,⟨2,0x1951d30e2e7225d652f3fa,0x10210101100,[.raw 2 0x3df775f 12 0x13202015b0154012d020108]⟩,⟨2,0x5c7d3be4cebf7cc32c65e,0x10210101110,[.raw 2 0x3df7757 10 0x12702015b0154012d06]⟩,⟨2,0xa7ee0d78ef51e877bdc36,0x11010001211,[.raw 2 0x3d77f75 14 0x15b0138012f06015b0158014c06]⟩,⟨2,0xdfd7bef7d9cb2af0c7b4e,0x211011000011,[.raw 2 0x3d75ff5 10 0x13302015b0154013006]⟩,⟨2,0x15b4c604b9d40cc644ab66,0x120101010001,[.raw 2 0x37dddfd 16 0x15b0158014a022408015b0140013806]⟩,⟨2,0x46ef0bf2cb0a66b8af8fba,0x110201010001,[.raw 2 0x35fddfd 14 0x15b0158014a0224080131020104]⟩,⟨2,0xb0c1305254259414960f6,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1d86342e5d505c67578076,0x110010000211,[.raw 2 0x35f7ff5 12 0x13e020104015b0158013c06]⟩,⟨2,0x5ed9381c49b6a12ca3194,0x110010001211,[.raw 2 0x35f7f75 18 0x15b013e0138020108025b01580154014108]⟩,⟨2,0x57e20e280ac4c4d02ae0c,0x110101010002,[.raw 2 0x35dddff 21 0x15b0158014a022408015b014b013401310223020b]⟩,⟨2,0xa984181c2f84d5cad50b8,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1821b5b060fc4a5f49360,0x1020110101100,[.raw 2 0x1fd775f 10 0x15b0154013206012e02]⟩,⟨2,0xd9318c5f3c224d5baefdc,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5394.length) := [(0x5efc2a6de9dce062a5acf6,13,52),(0x2019f06238f85d40299964,13,58),(0x2523959210d5b33392d5a0,13,81),(0x37e78df917171c8cca2e0,14,14),(0x1a66e24524319a9454ff88,14,51),(0x13541e7e3965cc42026438,14,68),(0x57f5588291fd448d281de,14,90),(0x5ee29c303368d80005acf8,16,56),(0xf8df190a7fb62793afb90,17,17),(0x35ce91f47ec864967f7430,17,56),(0x9d397206943d3d74f968c,17,60),(0x1508ecbde29ddb89f8557c,17,72),(0x668c4663b7c9f0b2f45af8,17,84),(0xdf26c3653fdb6d3484c04,18,25),(0xdbcd5bba69f6e41b972244,18,56),(0x78f5d6f9df515e2fe4488,20,20),(0x1f819263db207f7ffe61ae,20,90),(0x3f320ed3a04d719f57cf4a,21,59),(0x2a11d97bc53bb713f0aaf8,22,36),(0x2dd4c14560169a88dbb486,22,59),(0x954dfd4f1046406509ce24,22,91),(0x8e1b79227e8f6c0296fcd2,24,70),(0x1fc440d8d379e66595df58,24,91),(0x4662be9cb9e1094ac30ce,25,43),(0x15d61cbe7f28b468856e76,25,60),(0xa4baccd75aef3777269ba,25,69),(0x1abfd125e8c30c3263ecda,25,77),(0x67462edcf6723e20dc427e,26,91),(0x526502fd884d0a3f5a7b62,27,91),(0x1c81e108bcc3d5d44caa4c,29,29),(0x438db47f79a793118799f0,30,56),(0x26cee788458f15de12d648,31,59),(0xc75a1e141866648a546c00,32,36),(0x31880f4e0ac2fa8d78a0e8,32,65),(0x1deaeefb3591d0ce7ebc52,36,43),(0x247adb3d4f6306b654b5d8,38,91),(0x14caddde07c2b3bbdc7f1,40,91),(0xdfc03cd5bba620b289259,41,91),(0xd9a393f3e3dcb39fc788,42,91),(0x6a3077db40bf09e6d5e2,43,43),(0x7b5c4aaa1d0656b260060,43,54),(0x1f379042a99e31a0bfa39,43,58),(0xcb6792765c4c396e260d9,43,68),(0x23589d28f2fbf6ac3bda2,43,70),(0x140b8ab0968f5ddacc5093,43,74),(0x254e92639f978566bd791d,43,91),(0x6937a5db43900c24de7b57,45,46),(0x3f744209e8e181d0113fca,45,67),(0x45ffae3804708ec854e73,45,74),(0x60915f7f1784b347a61cb7,47,59),(0x89449a97e36bd19756afbe,47,68),(0x957d0e677249e8b53366f6,47,90),(0x5b98de926d9d26658e5b7e,48,48),(0x1529fe05c31c65b2d6b22df,54,81),(0x55c4deecd87a18ea4370c9,57,57),(0x1667d44ada941457e025e6,58,82),(0x92d8ec38ecb06b71db159,58,88),(0x8b406fce2ffa407f446f1c,59,71),(0x64288dd6ed548c49fa4f3e,60,72),(0x47c9c68ef2b6ef3993631b,61,71),(0x1ea846bb69063172b95cbd,62,62),(0x1bf7cca8f4e4231c09b013,78,78),(0x5aa98a77086d6b760563cb,83,85)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5394

namespace W113Vega13.C08.N5395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xd87f22c901cb28b3b2,0x100100111200,[.raw 2 0x37df57f 10 0x1300201530206020106]⟩,⟨2,0xced0fb609589267e90,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x238af33880f7fd0166e,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x1bbc42ecc7547f7e8,0x1201101111000,[.raw 2 0x1f5d57f 10 0x12c020c04013e020104]⟩,⟨2,0x2f04273920c64fef6c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x36978a07513b70e3ae,0x2100110100,[.raw 2 0x3fdf5df 10 0x141020133020c020306]⟩,⟨2,0xbafb4cee1aa5f7dfe,0x2100111100,[.raw 2 0x3fdf55f 19 0x15a0141013c013801370201030d0133020c04]⟩,⟨2,0x605529b0f8c211b282,0x2100111110,[.raw 2 0x3fdf557 21 0x15a0141013c013801370801030d0144020c020606]⟩,⟨2,0xa12eb72298fbc98640,0x1101110012,[.raw 2 0x3f5d5f7 31 0xf5a0a5005480541053714240221041d0819041402131e17013e020c020306]⟩,⟨2,0x1d33d71d05be9412ffe,0x1001010110002,[.raw 2 0x1f775ff 32 0x285a1455284c05462d441936012b261914180a1602120810018c190150020304]⟩,⟨2,0x125eaf3aaab87a282a6,0x1001010110012,[.raw 2 0x1f775f7 40 0x1965502ac48019636062b012901821a01f0193c163c10079d13025a0150023b013a01340206030d]⟩,⟨2,0x2efb023fc37798f6a0e,0x1010210001,[.raw 2 0x3f77dfd 43 0x195a7d4801e1470390447d3d643701963201fa30182b042802ac190a1807e8190146020c0206020302010a]⟩,⟨2,0x1e109a5512b2d7a7142,0x1010210011,[.raw 2 0x3f77df5 36 0x55a054b64483247323773350f30082b4127101e121a5a1902c5190146020c0206020308]⟩,⟨2,0xf3bafc38facdea67d0,0x1001010210001,[.raw 2 0x1f77dfd 36 0x285a1455284c05462d441936012b261914180a1602120810018c19014602060203020108]⟩,⟨2,0x881812547fcf2c0600,0x1001010210011,[.raw 2 0x1f77df5 33 0x1965502ac48019636062b012901821a01f0193c163c10079d1301460206020306]⟩,⟨2,0x423b9c954538fb9d200,0x1100111200,[.raw 2 0x3f5f57f 23 0x15a0141013c013801370201030d013e020c0206020108]⟩,⟨2,0x12514e56eb4c67cdbca,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c02013e0206020106]⟩,⟨2,0x1b71caa380df0df4a8,0x11011021011,[.raw 2 0x3d75f75 6 0x15202014c02]⟩,⟨2,0x59e9766919043796ca,0x20110101100,[.raw 2 0x3fd775f 8 0x132020143020104]⟩,⟨2,0x55b92c2b8a412cbfb30,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x3388d332bc331818852,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1fe99bb2ad846c323e4,0x210110001100,[.raw 2 0x3dd7f5f 12 0x13b02012d0223020c020108]⟩,⟨2,0x1ebd85805d20ccf680c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x1b72003c3707d89c168,0x210110001110,[.raw 2 0x3dd7f57 12 0x13b020104012d0223020c06]⟩,⟨2,0x241f6314590d2a64798,0x120101010001,[.raw 2 0x37dddfd 19 0x15a015801440143012e0624030d0140020304]⟩,⟨2,0x5ab1c16a9d2de012726,0x121001010001,[.raw 2 0x377ddfd 17 0x15a015801440143012e030b0127020c04]⟩,⟨2,0xbc40afa6cb1e63e0c4,0x121001011001,[.raw 2 0x377dd7d 17 0x15a0143013b012e0203020b0140022404]⟩,⟨2,0x1f9a43f4246f5a31452,0x110201010001,[.raw 2 0x35fddfd 19 0x15a015801440143012e0624030d0131020104]⟩,⟨2,0x9ee2e0eb51978a3194,0x112001010001,[.raw 2 0x35fddfd 17 0x15a015801440143012e030b0131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5395.length) := [(0xf975c80864ad6b9c76,1,38),(0x4910f06d3c409224c3e,3,43),(0x503c679ff2cf2ab6340,12,38),(0x3968d7d29199290ff4a,12,43),(0x3de72380d4f19fd5492,13,52),(0x8227cf5c85c9ae0a04,14,51),(0x1a0e0a78d09cd9d073ec,16,36),(0x9146f23e73d5351bf58,16,59),(0x51069b20fb2daf6420,17,17),(0x84ab7374201c18d0234,17,84),(0x72be3d0940d75d401e0,17,88),(0x59fe33e5e3f92adc284,18,56),(0x2d116fbb78956360484,18,84),(0x97e5c8e116fe534b5e2,19,84),(0x1c616c4978bfb385a704,19,90),(0x3f0974994a1e8769c4,20,20),(0x6c85b40ab23f6468504,20,61),(0xd0a24d8205cecc045ae,21,59),(0x9c210597cf33826056a,24,70),(0x11cd9922182ca3cb5c1e,24,90),(0x221e1ba63ad9804356,25,43),(0x44d039cef215472f0e6,25,47),(0x490e4a17af3303938c,25,52),(0x5212b80262e6c2cc99a,25,53),(0x85bf80bff7f1d8efb8,25,62),(0x15d450d8cc6db486d402,25,77),(0x77943c508f9df7d3230,26,90),(0x28cedbad41ec0fe05ca,27,90),(0x2e0e5b435a26d1464a6,28,90),(0x1193b6bb09cc72450b4,29,29),(0x30a969ec518378bc930,29,45),(0x6a9f4ca445b631b1b48,29,88),(0x724b9a79587ee1e7ec0,29,90),(0x12f98b960e6e81dd58fc,30,59),(0x220539040c19876f052,31,59),(0x116995950a27ab4e31f8,32,36),(0x42fcc1aa8f0c5c38970,36,43),(0x4ad2b66ea525f3cdc32,38,90),(0x45ab15bbcd2de4dfe3,41,90),(0xca70a4e364015aece0,43,59),(0x1fc9c898385656529e8,43,68),(0x19d0260286a382a9a1,43,69),(0x2a56ac5b57ca07e1652,43,90),(0xb9ab48ecf61c502e6,45,86),(0xe5e3a9051dbdb374cff,45,88),(0xbaeae0520550a85e359,47,68),(0x7a2ddc53f86c0f1a7c4,48,48),(0x90ca6f31b0e3116e9f,52,63),(0x33e713b40f24393b340,53,75),(0x30dc37328869d57889b,56,63),(0xb9ebb7c33eab153722e,56,69),(0x9b0cecba5927b73f822,56,72),(0x1886f0478730861ba66a,59,62),(0x4f54d07e95af4d3078e,60,72),(0xda105499be43050f2f0,65,72),(0x103f1d7f972a7e07e820,69,74),(0x74157683d40d6e7165,69,84),(0x8702395c08fbbb80fb9,69,86),(0x95b933677bc277fb334,72,84),(0x1eae1f8f317441b0a1a,72,86),(0x98e681ee0d1970ed0b8,72,90),(0x9574939b6599dc0ad88,84,84),(0x3cd3c46765e456ebb7c,85,85)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5395

namespace W113Vega13.C08.N5396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x43d38de8e46d6666799ddf2,0x110120001100,[.raw 2 0x35dff5f 24 0x13b021956032901260a210a1e141a4e190a170a1501f513]⟩,⟨2,0x170efbd3b06f74ef7a4c0ec,0x110120001110,[.raw 2 0x35dff57 27 0x13b020104054f054705430a3e053a053602201019081704112d15]⟩,⟨2,0x4a1956a2254d52e6a4f95ae,0x210110001110,[.raw 2 0x3dd7f57 12 0x13b020104012d0223020c06]⟩,⟨2,0x3ee2965364832991b979be6,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3b91144bad65c553c6c9422,0x1010210001,[.raw 2 0x3f77dfd 53 0x324f4b48644719460293440196376432019630192c112b022801d2190a1805a31b0159013b0134012c02240223020c040602010213]⟩,⟨2,0x18ca93cecac7568cf89a426,0x1010211001,[.raw 2 0x3f77d7d 35 0x5490f470f450f4405370a320a30012b0a23101902103c0332190146020c0206020108]⟩,⟨2,0x389917333f0a34f64907a6,0x100100121100,[.raw 2 0x37df75f 23 0x13002055905550a540f52021f0619020d0a0c0a061913]⟩,⟨2,0x190c16969fc0e390908b178,0x1001010210001,[.raw 2 0x1f77dfd 41 0x6459324601af447d3601c83119300d2b0328642301aa193c181e12141004f11b014602060203020108]⟩,⟨2,0x2c1516b67b72dd420c9772a,0x1001010110002,[.raw 2 0x1f775ff 37 0x6459324601af447d3601c83119300d2b0328642301aa193c181e12141004f11b0150020304]⟩,⟨2,0x23bc1da4dc0749c784d5c4e,0x1001010111002,[.raw 2 0x1f7757f 34 0x14593747374537426e36019631032b6e235819061806160e1202f20302b61b015002]⟩,⟨2,0x41249ae4eae0a3a3ea0f608,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x8f3d4ee0a2aa3ab4c25a32,0x110010000102,[.raw 2 0x35f7fdf 25 0x13e020a5905450a2402210219041702130a0614030a010f15]⟩,⟨2,0xa3eebaf2ab451cbbaec618,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x2c11d1946ea6e37afc5f8c0,0x1001020110001,[.raw 2 0x1f7f5fd 39 0x6459324601af447d3601c83119300d2b0328642301aa193c181e12141004f11b013b0206020106]⟩,⟨2,0x1c40b312fa8c62db66188dc,0x110020000111,[.raw 2 0x35fffd5 10 0x13e0201040149020c04]⟩,⟨2,0x9f9b557ff1bd31d4c46f7e,0x110021000111,[.raw 2 0x35fdfd5 31 0x13e02060201060a590549054505420f3b052c0a2408190218140c0a030f17]⟩,⟨2,0x1e50308da95eaaa8ac0bcb4,0x10110200100,[.raw 2 0x3dd7fdf 14 0x1390201450223020c020602010a]⟩,⟨2,0xfabee59d060f48c4153ef2,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c04012e020304]⟩,⟨2,0x4cc4f1049042a7767b27b78,0x110100200100,[.raw 2 0x35dffdf 27 0x146020a560f520220021e021a1219041702160412061028033717]⟩,⟨2,0x1ad462c54a43cac11bb7236,0x1100100120100,[.raw 2 0x17df7df 6 0x14c02015202]⟩,⟨2,0x38a3eab41fb0cfb1a891bc,0x1021010100110,[.raw 2 0x1f777d7 8 0x140020142020604]⟩,⟨2,0x9743a8415a7a4992124a10,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,0x36efc55d1170593a0c66c50,0x1001210100110,[.raw 2 0x1f777d7 12 0x13d020c0201060142020604]⟩,⟨2,0xa74dcda344664bbaf917e6,0x1001201110001,[.raw 2 0x1f7d5fd 32 0x5a59055705500541193a412d012b5a240820141926170c12019619013b020104]⟩,⟨2,0x1056ac9a3dd3c77915b21fa,0x1100110200,[.raw 2 0x3f5f5ff 14 0x14102013e020c0206020302010a]⟩,⟨2,0x2d1a7053ef34f69d9a0a88,0x1001120110000,[.raw 2 0x1f5f5ff 31 0x19590a550a540a45233b0536192c2824181906182815013e02060203020108]⟩,⟨2,0x1719185ea0d119fda015380,0x1001120111000,[.raw 2 0x1f5f57f 31 0xa590549054505420f3b052c0a2408190218140c0a030f17013e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5396.length) := [(0x59994346a531635c61ffe14,3,38),(0x2f7b5ab0b931e68e5e6158e,3,40),(0x1d544551b9c3bd445caeeaa,3,42),(0x3ca832b36ddcb7b1d001af0,6,40),(0x85fd069c2345fb881f704e,13,58),(0x6e419d8622a832e2f2b6228,14,14),(0x3598690b414f3169a62cec,16,24),(0xcc7c2ba2a8c521d5d971b0,16,26),(0x1987f56038daf1faa23f68,16,43),(0x42734193eeab1b97ba1e16c,17,17),(0x835a1fb78978f509abf9dc4,17,72),(0x1d51b947ac0a7506922b46,17,84),(0x62a42c50a3052dbbfb52f7e,17,89),(0x33a6f43b8287a94d46a658,18,43),(0x3d4f5be75381188dee14d0,18,74),(0x9f4112cb57a515974a430dc,18,84),(0x3b5e27514e3b8b93553bf0,20,30),(0x1bd83630ceaddda2ecd76ec,20,31),(0x211548979979c753857818,20,43),(0x644e53805f55d0a63459998,21,25),(0x886c9295b248c460da1de80,22,24),(0xb49e71a6d906ad6b8e00b2,22,59),(0xddf232d7c2a4567afad8064,23,25),(0x3bf102917b3154b3b9cb8a2,23,87),(0x85865fcf63932ffb53052c,24,32),(0x2069df3dd98f7ff3698f434,24,50),(0x2d95d4491f49e8b364048f4,25,25),(0xb268ca7d2088abc5c97c276,26,89),(0x1be846cea1a94c8b4d68a40,28,45),(0x2298790301acc71d7705140,28,69),(0xde0326db926297161b9d0c,29,31),(0x75545a924314da87d8c104,29,33),(0x618c46f2a3b19871eeb091c,29,45),(0x1e630c725c00d6baa387aa0,30,57),(0xacac5d24de257ce0afb2e8,30,85),(0x11c410c4ef50a8cca9c888e,31,47),(0x23cee1e16fe08593579f986,31,85),(0xad0cec7cf9871fc2615e14,32,65),(0x4d99480de1532ea229a869a,32,88),(0xba19e4795812795b97c90,33,33),(0x972a932d0bc9c680b85f706,33,84),(0x6f0f52fc6c08753f0d0b618,36,38),(0x701d4e2c978ef9daa18a3a,36,41),(0x1a1dc8ab940b58cd9da4c8b,38,44),(0xb3f7855be72aa4142bb969,38,50),(0x4f0ea3e286395f7a9481e6d,38,89),(0x279170b595d61be08ca14f,40,43),(0x6f07032fd234f4fd631b75,40,45),(0x37551c1d138f321470deaf7,40,59),(0xbf28b48284dd703d7090de,40,73),(0x14aee0410eddbdc70a417ed,41,45),(0x16dd648bc908fddae63b6d,41,55),(0x6bed874b43a1239ce89b9b,41,69),(0xdd21c221345588f047069f,41,81),(0x63c9d109913e8594ba42af7,41,89),(0xc175f219a5bb55a99e9744,42,56),(0x391c391cf9bcc2bd51e7576,42,59),(0x4609efe25ae53010ece6c5,42,69),(0x4038ee515d30b5f38eae3c,42,89),(0x60c0c5d50b2c62ad7529e,43,43),(0x709b6eca9d35be2a6a0a44,43,66),(0x149185f50522bdd9c0ffded,43,69),(0xc1091836625091ac279c23,43,70),(0xcf434dcc4bacfc1c1629a,43,81),(0x189fb539d86777252654ba6,43,89)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5396

namespace W113Vega13.C08.N5397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,23308,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x39b0f,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x2e082,0x110200010001,[.raw 2 0x35ffdfd 12 0x14a02240401310206020106]⟩,⟨2,53046,0x110201010001,[.raw 2 0x35fddfd 12 0x14a02240206060131020104]⟩,⟨2,0x22821,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,1601,0x20111101100,[.raw 2 0x3fd575f 12 0x13202060401580154012e06]⟩,⟨2,33224,0x1001210101110,[.raw 2 0x1f77757 12 0x131020104014a0224020606]⟩,⟨2,83653,0x11011021011,[.raw 2 0x3d75f75 6 0x15202014c02]⟩,⟨2,0x2cbfd,0x1001010110002,[.raw 2 0x1f775ff 39 0x4f15801fa5302f74f058a4c7d4a0293447d361f2b1a2803d61901d2180a161198190150020304]⟩,⟨2,55680,0x1011010200011,[.raw 2 0x1d77ff5 21 0x35801570150014001390136012e030f0130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5397.length) := [(6964,0,0),(14608,0,1),(14714,0,2),(14414,0,3),(14437,0,4),(14795,0,5),(14498,0,6),(14452,0,7),(14579,0,8),(14793,0,9),(14401,0,10),(14311,0,11),(14521,0,12),(6642,1,1),(14476,1,2),(14494,1,3),(14613,1,4),(15223,1,5),(14466,1,6),(14574,1,7),(13883,1,8),(14031,1,9),(14277,1,10),(14629,1,11),(14543,1,12),(0x66b24,1,45),(0xa7d5c,1,58),(0x174a44,1,59),(0x1452a8,1,68),(59174,1,83),(7064,2,2),(14516,2,3),(14498,2,4),(14584,2,5),(14461,2,6),(14514,2,7),(14709,2,8),(14050,2,9),(14598,2,10),(14341,2,11),(14416,2,12),(7267,3,3),(14418,3,4),(14488,3,5),(14451,3,6),(14490,3,7),(14492,3,8),(14503,3,9),(14480,3,10),(14489,3,11),(14492,3,12),(0x7cf00,3,35),(0x33fa93,3,36),(43804,3,43),(0x315992,3,59),(0x32b1b,3,63),(0x1adb6,3,68),(0x45b80,3,87),(7245,4,4),(14410,4,5),(14515,4,6),(14447,4,7),(14549,4,8),(14584,4,9),(14503,4,10),(14485,4,11),(14466,4,12),(6734,5,5),(14483,5,6),(14409,5,7),(14512,5,8),(14963,5,9),(14595,5,10),(14733,5,11),(14434,5,12),(7238,6,6),(14472,6,7),(14472,6,8),(14479,6,9),(14474,6,10),(14482,6,11),(14503,6,12),(0x238a4e,6,39),(43223,6,41),(0x8f9d3,6,47),(0x73c15,6,51),(0x11ebbe,6,53),(0x7275f,6,57),(0x10bf0d,6,77),(7228,7,7),(14523,7,8),(14533,7,9),(14517,7,10),(14481,7,11),(14459,7,12),(6957,8,8),(14630,8,9),(14281,8,10),(14808,8,11),(14603,8,12),(6844,9,9),(14557,9,10),(14287,9,11),(14394,9,12),(7207,10,10),(14545,10,11),(14541,10,12),(7104,11,11),(14459,11,12),(7211,12,12),(0x6daa8,12,80),(0x5ebd1,14,59),(0xc0b68,15,88),(0x31bd2,17,17),(87139,17,25),(0x3910e,17,36),(0x4f75e,17,59),(63483,20,59),(0x1b733,25,45),(0x9649f,25,63),(43998,25,70),(0x4156b,25,81),(0x3f3f1,25,88),(83780,26,88),(8929,29,43),(87118,29,45),(0x32b29,29,59),(98422,29,83),(0x5c339,34,88),(0x2bf54b,35,36),(0x210157,35,56),(0x2d1369,35,65),(10485,36,43),(0x3b94bd,36,56),(0x2093c3,36,65),(0x11b5d4,36,70),(0x3b639,36,74),(8409,41,88),(720,43,56),(40570,43,70),(11800,43,81),(88779,45,45),(0x296a1,45,84),(41626,46,59),(0x2c049,47,68),(70006,48,65),(51883,49,70),(0x10ed31,55,70),(0x1b5660,56,63),(0x2d862,57,88),(0x18a97,58,84),(0xd3fdb,59,70),(0x89c9a,59,71),(0x442ba,61,70),(0x691db,63,65),(0x30b2a,65,76),(0xbb114,65,88),(0x46b12,67,81),(0x2e52b,74,75),(0xaf269,74,81),(46983,77,84),(0x10d631,78,88),(0x59222,79,88),(0x9f499,80,84),(63844,80,85),(0x36b6c,81,85),(0xd33c0,82,88)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3201,![0,40,5,0,-4,-34,0,-4,13,22,6,1,-2]),(24943,![4,-1,-1,0,0,-3,0,0,-1,-1,0,2,0]),(2709,![40,-9,-13,0,3,-25,0,3,-15,-12,3,17,-1]),(8978,![2,3,4,0,-3,2,0,-3,-4,-3,4,-1,-1]),(347,![12,20,-34,0,1,11,0,1,39,-40,15,-26,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5397

namespace W113Vega13.C08.N5398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x428e6,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,9712,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x4ad92,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,45621,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,25454,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c04012e020304]⟩,⟨2,69124,0x120100011001,[.raw 2 0x37dfd7d 8 0x142020140020604]⟩,⟨2,60609,0x110101021110,[.raw 2 0x35ddf57 33 0x13802060201060f4619440a42143c19361e31012b14231e190418021602125a19]⟩,⟨2,397,0x1110101020110,[.raw 2 0x15ddfd7 42 0x15402060201067d5501fa470390457d447d374b360293320c2b02280196230284191410058a0306871b]⟩,⟨2,31702,0x110100200110,[.raw 2 0x35dffd7 27 0x14602010405550a470543053e053a05360a190817021132032315]⟩,⟨2,0x191ee,0x200101110100,[.raw 2 0x3fdd5df 33 0x14550554054c053f0a3d053b0a3a05390a2d0a240420061923190135020c020306]⟩,⟨2,3307,0x1200101110100,[.raw 2 0x1fdd5df 10 0x14c0206040135020304]⟩,⟨2,7892,0x100100110200,[.raw 2 0x37df5ff 37 0x28551454194c05481e460f450544053f1e3d0a3b012b1e2408195a1b012f020c0206020308]⟩,⟨2,64095,0x100101110200,[.raw 2 0x37dd5ff 33 0x14550554054c053f0a3d053b0a3a05390a2d0a24042006192319012f020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5398.length) := [(1808,0,0),(3853,0,1),(3634,0,2),(4153,0,3),(4681,0,4),(3588,0,5),(4119,0,6),(4309,0,7),(4276,0,8),(4758,0,9),(3562,0,10),(4796,0,11),(4099,0,12),(2101,1,1),(3843,1,2),(4102,1,3),(4498,1,4),(3415,1,5),(4114,1,6),(4428,1,7),(4271,1,8),(4741,1,9),(3415,1,10),(4757,1,11),(4092,1,12),(0x1458a8,1,58),(0x202bd1,1,59),(0x96998,1,81),(1790,2,2),(4079,2,3),(4793,2,4),(3426,2,5),(4067,2,6),(4441,2,7),(4258,2,8),(4848,2,9),(3382,2,10),(4922,2,11),(4077,2,12),(2036,3,3),(4099,3,4),(4060,3,5),(4080,3,6),(4094,3,7),(4094,3,8),(4089,3,9),(4113,3,10),(4089,3,11),(4100,3,12),(0x1c4df,3,14),(42900,3,38),(1480,3,40),(0x1eed37,3,49),(0x29e7b0,3,62),(0xef272,3,67),(0xe2403,3,68),(1563,4,4),(4989,4,5),(4066,4,6),(3642,4,7),(3839,4,8),(3121,4,9),(5053,4,10),(2985,4,11),(4142,4,12),(1860,5,5),(4095,5,6),(4365,5,7),(4150,5,8),(4662,5,9),(3546,5,10),(4824,5,11),(4073,5,12),(2027,6,6),(4106,6,7),(4089,6,8),(4101,6,9),(4123,6,10),(4085,6,11),(4100,6,12),(0x27e24,6,14),(83381,6,37),(0x7b084,6,45),(1919,7,7),(4099,7,8),(3757,7,9),(4513,7,10),(3639,7,11),(4072,7,12),(2042,8,8),(3968,8,9),(4170,8,10),(3944,8,11),(4103,8,12),(1632,9,9),(4788,9,10),(3172,9,11),(4095,9,12),(1682,10,10),(4976,10,11),(4095,10,12),(1486,11,11),(4103,11,12),(2037,12,12),(0x3381e,12,15),(0x9484c,12,31),(22415,12,43),(0x24c1d4,12,83),(0xa0b2b,12,84),(0x31768,14,85),(0x5e8cc,15,85),(0x1ea3fe,17,36),(0x2f923,18,59),(0x4bce2,18,85),(0x70f6a,20,58),(0x3b4b1,20,61),(0x6d426,20,81),(79136,22,49),(78628,24,81),(0x33aba,25,61),(0x6d90b,25,69),(76396,25,83),(0x33c03,26,85),(0x561a2,27,85),(24044,28,85),(0x8687b,29,59),(0xb0f0b,35,55),(0x43d255,35,61),(0x40c4e,36,43),(0x1218ae,36,59),(0x17c642,36,63),(0x378ba2,36,68),(0x1172b2,36,70),(0x2727e1,36,79),(9427,42,85),(55246,43,85),(0x9df16,44,59),(0xca44e,45,65),(0x1d5959,45,67),(0x5a6dc,45,82),(0x81889,49,49),(0x2f415,49,71),(0xa87f4,51,59),(29957,52,59),(0x98bad,55,60),(0xc974c,55,70),(0x28d81,56,69),(87293,58,60),(0x3c71e,58,75),(0xa9257,58,83),(0x88034,58,84),(0x47e89,59,70),(0x40ccd,60,69),(0x26631,61,65),(81198,61,70),(0x20fb5,67,69),(0x47e56,68,75),(0x3c59ed,68,83),(0x162273,68,85),(0x1e235,69,71),(0xcc66f,69,74),(76405,69,82),(0x7b023,69,83),(0x32d6c,74,85),(0xd58ac,81,85),(0xa2833,83,85)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1146,![1,40,13,0,-16,-23,0,0,12,19,-10,7,0]),(1310,![24,-40,-7,0,11,17,0,24,-22,-33,-14,-2,0]),(626,![24,21,29,0,-38,28,0,-17,-6,-35,33,-40,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5398

namespace W113Vega13.C08.N5399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x678d0736daf5f42,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x8844d6fc6d6932,0x1100100210100,[.raw 2 0x17dfddf 8 0x14c020154020a04]⟩,⟨2,0x14208a1588cf44,0x1100100211100,[.raw 2 0x17dfd5f 19 0x14c0203040254014301400139012e0224020d]⟩,⟨2,0xb085e95ed1bd0a,0x2100111100,[.raw 2 0x3fdf55f 15 0x1540141013c013802090133020c04]⟩,⟨2,0x10d761b8000abd4,0x100100111200,[.raw 2 0x37df57f 10 0x1300201530206020106]⟩,⟨2,0x110adaef1e6a50c,0x100101111200,[.raw 2 0x37dd57f 10 0x1300206040153020104]⟩,⟨2,0xa95e5882397de2,0x1100100120100,[.raw 2 0x17df7df 6 0x14c02015202]⟩,⟨2,0x15b5102dfa06eb0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c02013e0206020106]⟩,⟨2,0x3ad3d1c315bf50c,0x1010210001,[.raw 2 0x3f77dfd 44 0x32544b48019647194602934464396437019630192c112b022801be191e1805a31b0146020c0206020302010a]⟩,⟨2,0x3dcd254f421688,0x1001010210001,[.raw 2 0x1f77dfd 35 0xf4619440a42143c19361e31012b14231e190418021602125a19014602060203020108]⟩,⟨2,0x6bd52be88f6a234,0x1001010110002,[.raw 2 0x1f775ff 31 0xf4619440a42143c19361e31012b14231e190418021602125a190150020304]⟩,⟨2,0x8305d8671d9e2c2,0x110201010001,[.raw 2 0x35fddfd 12 0x14a02240206060131020104]⟩,⟨2,0x5b45369ae98454,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xad6c4ed7f18e9a,0x110201011011,[.raw 2 0x35fdd75 12 0x12e0224020306013d020c04]⟩,⟨2,0x28a0d82a1341438,0x1110201011001,[.raw 2 0x15fdd7d 12 0x1430224020306013d020104]⟩,⟨2,0x19b291d951a4598,0x20110101100,[.raw 2 0x3fd775f 8 0x132020143020104]⟩,⟨2,0x22f750c1d83183e,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x203483e3c5aedfc,0x11010001211,[.raw 2 0x3d77f75 10 0x12f020304014c020604]⟩,⟨2,0x681d301d402a740,0x211011000011,[.raw 2 0x3d75ff5 8 0x13302014c020304]⟩,⟨2,0x16cb2a30e109eb8,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x8c9e9c4d595f16,0x110120001110,[.raw 2 0x35dff57 27 0x13b020104054f054705430a3e053a053602201019081704112d15]⟩,⟨2,0x4ade456313c5a8,0x110101001112,[.raw 2 0x35ddf57 31 0x1500203040f4619440a42143c19361e31012b14231e190418021602125a19]⟩,⟨2,0x3408dc8bc41b70,0x110121001110,[.raw 2 0x35ddf57 33 0x13b02060201060f4619440a42143c19361e31012b14231e190418021602125a19]⟩,⟨2,0x25e68f160fa59c8,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5399.length) := [(0x364ec7c652d92c8,1,14),(0x1fd79e9cc6ae8104,1,29),(0x2689107af7488172,1,69),(0xb1f069bf96a4cb0,6,14),(0x37a5a5350b516ff4,6,69),(0x4ad49fd8dd8bfbc6,6,81),(0x1d1016731769bcc,12,15),(0x198e11601ac85770,12,26),(0x48728e92e075022,12,38),(0x1e96c3fc07a5d68,12,41),(0xa1f73ae93d14492,12,43),(0x14aec2725d14af0,13,84),(0x2fc8a796945b25c,14,29),(0x9db4b76ea5106d0,14,80),(0xaf4b7d15608ad98,17,56),(0x12ce74e9cd6d099a,18,56),(0x80129301ddce5e0,20,59),(0xb3969c8f271f6d8,24,70),(0xc75a79e35f52466,25,69),(0x1b40900e8c83c42c,25,70),(0x93a6c4375119b0e,25,76),(0xd9d2b9b59d3d284,25,84),(0xc04862b65bc45f4,26,84),(0xc901c0b52b7ff14,27,84),(0x25a1ba45b2abef4,28,84),(0x7e0a7a58000199a,29,45),(0x6b4335ec03ff482,29,59),(0x14385063c0c04c,29,75),(0x3435eda1817d83d4,32,36),(0x352d377d2ab1210,35,36),(0xbfa162e7ebda4c,35,43),(0x1f366ff13af90a88,35,48),(0x1fa0b089d44b2d86,35,76),(0x4ef287fd439a786,36,43),(0x6e9a39ad7a66cfa,36,48),(0x348223623e53bcf,38,84),(0x1cee87f9682e939,41,84),(0xa49ecbdee2307,43,43),(0xa04e03234b36ff,43,58),(0x44b9c60963a5777,43,74),(0x5086c08dc8dab21,43,84),(0x2033aae66527c4ab,45,46),(0x56dccfa9831b825,47,51),(0xdb2569be9e5843b,47,59),(0x7a2f33d6085c1c3,48,48),(0xeb7dd059289d89e,48,56),(0x1fb2c954cd57dab5,50,70),(0x7663ffc1b7b9ade,51,83),(0x2b7fae414789f69d,53,59),(0x748c87d5ab95024,53,84),(0x98934e9e3b8efdb,54,81),(0x80d1a4aac448506,56,70),(0x209356d5c22c914a,56,77),(0xb849e882d7252e8,56,81),(0x100a07811ce31a7a,58,62),(0xd507b0acfc30f16,58,67),(0x21b8df4011e8cbe,58,83),(0x401be05654090c4,59,68),(0x1ad1ab825b59d2d6,59,74),(0xf74c6c3d9405f19,59,81),(0xa45c5276c037b56,60,63),(0x103c85bbf121cd37,63,65),(0x9733ec315e87f81,65,65),(0xd311e3f0f9e4ce2,68,83),(0x104efa564e40e996,71,84),(0x3c7fbdac58df321,75,84),(0x102f4f083e39f920,79,84),(0x18656554cc2fa59,84,84)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5399

namespace W113Vega13.C08.N5400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x4b565251d4f7a299c95bc6,0x100101111210,[.raw 2 0x37dd577 14 0x14e02060203060150013a012f06]⟩,⟨2,0x3889087feb5dc5b693d338,0x1001010101102,[.raw 2 0x1f7775f 18 0x250014d013a012f020602030c012e022404]⟩,⟨2,0x135d2c6bcdd0f304751f9a,0x102100111000,[.raw 2 0x37df57f 21 0x150014801460145012c0203030d012f020c020606]⟩,⟨2,0x256254e56acb848f9633a0,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x4188637dab6bc49210025a,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x3d91b8a2f6aa92f0d7f864,0x201100111000,[.raw 2 0x3f5f57f 23 0x150014801460145012c0203030d013e020c0206020108]⟩,⟨2,0x20e2687988bc46ac6b59520,0x1001020110001,[.raw 2 0x1f7f5fd 15 0x1950012b012a1907013b0206020106]⟩,⟨2,0x58f32bef7fd3f37346d8d6,0x1001010120001,[.raw 2 0x1f777fd 15 0x1950012b012a190701380206020106]⟩,⟨2,0x247063a69e4406c1976936,0x1001010121100,[.raw 2 0x1f7775f 10 0x150020204012e022404]⟩,⟨2,0x87735e43de5725672fcda0,0x1001011120011,[.raw 2 0x1f757f5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0xcd7e115cf5a1e0c040216e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3ff3edc28ee3f2f418b250,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf50052d0a24021d02180217021402101411013e0206020106]⟩,⟨2,0x1404736fc313d7ea33f716,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x5f45874cbdffefca835da4,0x20110101110,[.raw 2 0x3fd7757 6 0x12702014302]⟩,⟨2,0x50c67a5ea3b055230bf95a,0x21010101110,[.raw 2 0x3f77757 10 0x1470201040143022404]⟩,⟨2,0x1d6d1fb1906f54fbd909be,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x17d5b3cb467ebd6d0146362,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x4997e29fc3f23f1ac33274,0x12010001111,[.raw 2 0x3df7f55 10 0x12f020304013f020c04]⟩,⟨2,0xe5ad63b9af3a9136ad1d8,0x210010001111,[.raw 2 0x3df7f55 12 0x13e0203020106013f020c04]⟩,⟨2,0x3123edd83a0cf0344bcc3c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x87e46eac2c7d404da8e3c,0x10211100110,[.raw 2 0x3df57d7 14 0x139020602010601500134012d06]⟩,⟨2,0x4956b5e4cc61283d07718,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020140020304]⟩,⟨2,0x1f027c46e6dc01607aa1f00,0x120101010001,[.raw 2 0x37dddfd 12 0x14a02240206060140020304]⟩,⟨2,0x53b728ebe27abfbed69152,0x101200011001,[.raw 2 0x377fd7d 10 0x1450201400224020606]⟩,⟨2,0x1e5674d6738aa0579913de,0x110020000101,[.raw 2 0x35fffdd 10 0x13e020149020c020106]⟩,⟨2,0x2ffe347bc9b369b0ce1056,0x110200010001,[.raw 2 0x35ffdfd 12 0x14a02240401310206020106]⟩,⟨2,0x1685fd3e9dd54ed8450016,0x110021000101,[.raw 2 0x35fdfdd 23 0x13e0206040f500a24021f021d02180214021314010f11]⟩,⟨2,0x2f5a112ef5dac12b1a940e,0x110021000111,[.raw 2 0x35fdfd5 25 0x13e02060201060f50052d0a24021d02180217021402101411]⟩,⟨2,0x2f6e2250850eb3029a1c02,0x110021001111,[.raw 2 0x35fdf55 29 0x13e020602030201081450054c0a3d053a1424041d02190214020d1413]⟩,⟨2,0x2319c5ede2019bee6a11b2,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040150020204]⟩,⟨2,0xd7b15c7da1799c66628c4,0x110101021110,[.raw 2 0x35ddf57 15 0x13802060201061950012b012a1907]⟩,⟨2,0x6d2af17793f61326e95be6,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x115555d691100aa4cf58b6,0x1001210100100,[.raw 2 0x1f777df 12 0x13d020c04012e0224020306]⟩,⟨2,0x3a57ec8fd1b20da7040bfe,0x1021010101110,[.raw 2 0x1f77757 12 0x140020304014a0224020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5400.length) := [(0x87dee8bc93668eeb61ed5a,1,38),(0x1b0f55ed1d6277a2f532296,1,42),(0x1b71e950ba3eb664b1ac50e,1,43),(0x43f857b6f2c8bddbd371c,3,40),(0x6cb748503cf0745b8ab582,6,40),(0x94f47f23081ae9757884b0,6,42),(0x1722095103998f66208d54,12,43),(0xbb09955519c67cbb6ddf04,13,52),(0x14c0df1389957ea22a1be7c,13,58),(0x77f378fb39a609364145d0,14,14),(0x84a3a36725a20bdb361868,14,25),(0x8c6e431bc8952063b33bbc,14,47),(0x309aff3b4d9ecf712efaa08,14,52),(0x4219688c3f6b3750b943a8,14,53),(0x96b020a9ad47746103abc,14,62),(0x9ae6b2fcb40ff45f49cf30,17,17),(0x598bc52290a5defc36dbe74,18,56),(0xb1db9dbc2dd2006130b878,18,80),(0xadcd2b04ff7847fda63dd8,20,20),(0x39e6f458e6e2b3cd6d10b0a,22,59),(0x2804ca4dd36d62d2098552,23,80),(0x121f8a1bd00a5411bb24b80,24,35),(0x3c2433e24f15979cd1cd402,24,70),(0xb3a4706b1045c10c16c1f8,24,80),(0x6ecf6859c68efd3fbf2060,25,45),(0x54b60c2e19a2020a195d36,25,56),(0x6fb35598bf6d392a845e94,25,61),(0x6c5bff56b4fb045841b81c,25,65),(0xd53ec01ad9fd9a6cffc76a,25,69),(0x3c580072cb068357fbf0f50,25,75),(0x5fd59000ac2c67a3ebff5d8,26,80),(0x16b2476fbd2ef2397ab5b32,28,80),(0x5578b5e87ca22dc80d9fd8,29,29),(0x24d5cf960919d10f10cd8de,29,45),(0x3c930415209493dd4bfdca,30,59),(0x763c1a5935a663700a477e,30,70),(0x38122dd8df145b081e0ca60,31,62),(0xaad0fc6fe4d6a41bdaffbc,32,36),(0x1ff8f02dbe1c300a59ccac,36,38),(0x13d8d6d34e4060dce352a62,36,43),(0x1f80e4187cb1278e0a4350,38,70),(0x5472c9fcb78d13f5910c83,40,80),(0x13e0de49bb4b795cee04f5,41,58),(0xf5cae6ca531f61bbdf0499,42,80),(0x64178fecd35a0312c339,43,43),(0x3501f6e00e4367ec9f29d8,43,45),(0x40f218d36dece48d16cf4c,43,56),(0xa0b863eede55aded9a288a,43,67),(0xf9032ae6104a1318f513f3,43,80),(0x2fa6647a22d73bc64aa74fe,45,46),(0x51eac3d195af1c1ed937827,47,68),(0x629ba266d121438c67da9e,51,68),(0x1e21a1066d5406452b8c6e4,56,77),(0x5ee9de68de59f4db09a78e,61,64),(0xb0fbfee816d96d4e5560f,61,79),(0x3740f4e0bbcc754d5b79808,62,62),(0x5d2c8ad3c44d75ad42162c9,65,70),(0x1d2657ae7a361210146a808,67,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5400

namespace W113Vega13.C08.N5401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2410944b44169cc0bc8b7d0,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x2b54e0cbcab944e1447489a,0x100100211100,[.raw 2 0x37dfd5f 31 0x13002234e144605340a230220041e0a1d1619041606150214021308103c1b]⟩,⟨2,0x22b8d8e18d19398f92e820,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x4448f1c81f295eea46c5c0,0x200100111110,[.raw 2 0x3fdf557 12 0x130020104014e014c013306]⟩,⟨2,0x24fecfc7110021b7cc3090a,0x100100121110,[.raw 2 0x37df757 36 0x13002010401e14e324119404b3a4b3901af38022b02260a210a1d6e190a183c0d02c51b]⟩,⟨2,0x13997e26be30c5d1b1075ec,0x110020000101,[.raw 2 0x35fffdd 10 0x13e020149020c020106]⟩,⟨2,0x19be9cef718f4cd30b9d5a4,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x190e43f8f33f3bde6ef2ca,0x1210010000101,[.raw 2 0x1df7fdd 10 0x13e020c04012c020104]⟩,⟨2,0x65ee44f04bdfb4474c9d06,0x1211011000001,[.raw 2 0x1d75ffd 12 0x14e014c0133060130020104]⟩,⟨2,0x12761dd00ec6c50d0f6932,0x210010001101,[.raw 2 0x3df7f5d 12 0x13e0203040148020c020606]⟩,⟨2,0x857b4a1226b70c6bba2db0,0x110010001112,[.raw 2 0x35f7f57 39 0x13e020302010602a24e144d284601be41503c373a032b028e2426204c1906146c13061203a41b]⟩,⟨2,0x6f6fbe96a827a7f8cc183a,0x1021011001001,[.raw 2 0x1f75f7d 29 0x14e02194c28481e4641401e38022b16210a200a1e0a1d121910107819]⟩,⟨2,0x88c7f7907872b7b776a7c2,0x1001010210001,[.raw 2 0x1f77dfd 38 0x414e3c4c0f4a19465044042b0a2346224a192818061608120e1001f51b014602060203020108]⟩,⟨2,0xa22af5f7d721c0ad9d3f24,0x1001010210011,[.raw 2 0x1f77df5 34 0x2848194419360f34022b0e1a3419061806160e1404130a1001a51901460206020306]⟩,⟨2,0x8cee98289af0ae02e39766,0x1001010120011,[.raw 2 0x1f777f5 32 0x2848194419360f34022b0e1a3419061806160e1404130a1001a5190138020604]⟩,⟨2,0x4163ab02f43479b7c7028e,0x1010120011,[.raw 2 0x3f777f5 39 0x54d0a4b01af485f47553701be3514300e2b69271c1e1c1a019c191e0304ab1b0138020c020606]⟩,⟨2,0x19e3b3d26112d16240a71a,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13e020c02010601410206020306]⟩,⟨2,0x11eb6b32e5751029e6ab34,0x112011001001,[.raw 2 0x35f5f7d 19 0x14e013e0133012c0203020b0141020c020106]⟩,⟨2,0x37f7633df3a49833465e40,0x211011000001,[.raw 2 0x3d75ffd 17 0x14e013f013e01330209014c0203020106]⟩,⟨2,0x20247e98477c21e3f70cdc,0x211011000011,[.raw 2 0x3d75ff5 8 0x13302014c020304]⟩,⟨2,0x3fc7defaff32e8b5ab20be,0x11011020001,[.raw 2 0x3d75ffd 31 0x194e0a4b053f053e053b0a390f38052e0420041d0c191e17014c0203020106]⟩,⟨2,0x1aaf3b98b545bbd02c9992,0x1101001211001,[.raw 2 0x177dd7d 14 0x1450223020c0206080139020104]⟩,⟨2,0x5a72f3bb0a48a87464f618,0x1101001211011,[.raw 2 0x177dd75 14 0x1450223020c020602010a013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5401.length) := [(0xf33f8a076ee5e736bf7f8e,1,38),(0x8b152c94a34d6e79e93e48,1,40),(0x161541e8f86a191122ab89c,1,41),(0x14de8c5b42f241d181bf0a0,1,42),(0xc8de618b9ecf97e410c0e6,14,52),(0x4a5856be9a6a81621797f6,14,53),(0x32fa9614887a673244640f6,14,69),(0x24d294441484d6c26188aaa,14,77),(0xbdf3ae21120f28cf31e79c,16,24),(0x5fcd830f24ca3b89eb44bc,16,43),(0x1820f7474d8320b0f0871ea,16,52),(0x15e857d1ec249e5bf5792f2,16,59),(0x4534ac7209ca68be7212678,17,72),(0x3926942508a4d29f7a1fa06,17,76),(0x5f60f966899b534005d9eb2,18,56),(0x26d233ac05183a94c747c84,20,25),(0x436b8f27d650367d127c9a0,20,39),(0x8be07348ade8c87c6c25ba,20,55),(0x1b7512bfc70874119169034,21,25),(0x1d1f13948d53404bd781b96,21,78),(0x1edf65b882b254ea601fdc4,22,36),(0x2f80ef861f8e1bf2abb1296,22,59),(0x2e53fa351cdad829d54fbc,23,25),(0x140b447e430e77769db91fe,23,78),(0x366a127c5d8df6b8cef9f4,25,29),(0xb2fe26c6931dc0d21ee13e,25,43),(0x645c589e1e3cddacfe644f6,25,57),(0x39752f28ef23fe25270a0a0,25,65),(0x5374b9ceaa224a73d231b52,25,78),(0x3dc1b0d7d1ede620de62eee,26,78),(0x11e9c28f260211d203a3f0,29,29),(0x334555061f59400693b1b0,30,43),(0xed3f664408ffbfc0ec1c3c,30,56),(0x247a904a94439bca9159422,30,65),(0xe8b8a8e0cc7bef7665ddba,31,53),(0x21ee87bbdc2da5532f9161a,31,62),(0x538dbe209614db87abc674,31,68),(0x15cd2e7fb8beb201ef98318,32,32),(0x1043a919c59f08f34d3358,35,43),(0x6c83c8758e7118615ed5b0,36,38),(0x14ef00565ae64d9d012d960,36,40),(0xcf3fa937832475b94df5dc,36,42),(0x16ccfd8f659f5e959c981a6,36,43),(0x3e88411b2bfa3fa24fcbf5,38,56),(0x83c3ea4a7788cbca6fc17,38,65),(0x117318a1216d75416216d29,38,70),(0x5409c71a639cf151c0e040,38,72),(0x1a9f3ed44688683a580efb0,38,78),(0x2c0e609656a85dc6154079,40,56),(0x98c84c5fc2cdc1c62ce6cb,40,65),(0x11e95eab60b87171bbe06f2,40,78),(0x1403514d3996f34b60f4cc,41,70),(0xde66cb8fb17f93dbb32ca2,41,78),(0xbb41d866af88f62dc6a208,42,72),(0xb95a978c07758c046f502d,42,78),(0x25690a4cb12563b15f4d69,43,44),(0x8a25bf89f318af7a4cbbbe,43,54),(0xa201faa2b27d716248c80e,43,66),(0x84fa64745f7d8bb8630edd,43,68),(0x5aecb8e5ba3d169ccdb61d,43,70),(0x1d665308211245bd48c038e,43,72),(0x1a898c53a23a08461139269,43,78),(0xb1fccb9f4a11a59493b1f0b,47,59),(0x619d585921586093004abdc,52,62),(0x2edf69e3cb10821ef320e01,54,77),(0x7dbd1cd043e423c23fa1a57,57,57),(0x15173357af9a57778beb856,61,61),(0x1a73400cbb854b6346fce8,62,62),(0x426373bd9a4994ebefdcc5,62,77)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5401

namespace W113Vega13.C08.N5402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xc1329843d04bad186143e,0x100100211100,[.raw 2 0x37dfd5f 41 0x130020dbd4c09974605d54303c23a02933404290b286e2009881902841502a2146e1203901016891b]⟩,⟨2,0x659d1286c70a8875ae6d0,0x1110010000211,[.raw 2 0x15f7ff5 19 0x13e020c020106014c0141013c01300406020b]⟩,⟨2,0x8a4755408843e2f2fde54,0x1110010001211,[.raw 2 0x15f7f75 14 0x13e020c02030201080141020604]⟩,⟨2,0x969da576786092686d712,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x41478254b73c7dc3b879c,0x100100121100,[.raw 2 0x37df75f 17 0x13002054c053a0a3806190214020d0a0d]⟩,⟨2,0x142627f334e83e9a06205c,0x1100100121100,[.raw 2 0x17df75f 27 0x130020c043c4c1e394138192f01260a210c1d3019020e0a0d7315]⟩,⟨2,0x341b3b93f6af9e5e2c7ce,0x1110010000112,[.raw 2 0x15f7fd7 37 0x13e020c02010601914c19463741233c143a05373230012b5a2402210a201c192612018c1b]⟩,⟨2,0xb9d99f216d6ebd0ab084,0x110010001102,[.raw 2 0x35f7f5f 29 0x13e020304144c0a461e3c0a3a05341e240220041d1019081314012d17]⟩,⟨2,0x6ae5e92c7df3a3f35efc8,0x110010001112,[.raw 2 0x35f7f57 29 0x13e02030201060a4c054605430a41053c053a1424061904120a0c1415]⟩,⟨2,0x1ce700d3dcc79b0304d42,0x210010000101,[.raw 2 0x3df7fdd 10 0x13e02012c020c020106]⟩,⟨2,0x14e3b384851b76d37dab98,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020104012c020c04]⟩,⟨2,0x5320507f7f7f63f3baea2,0x110020000101,[.raw 2 0x35fffdd 10 0x13e020149020c020106]⟩,⟨2,0x6d4ef5c4f89ff8adae032,0x21011001011,[.raw 2 0x3f75f75 25 0x14c0205460540053c053a0a38053602200419021302100f15]⟩,⟨2,0x38be899dd77cb5946feac,0x1021011001011,[.raw 2 0x1f75f75 32 0x14c020c04194802934601fa4119400b2b012a0a216e205a10140f640d04bf17]⟩,⟨2,0x243a66d3b6d4bccfa8e48,0x1010110002,[.raw 2 0x3f775ff 38 0x4b480196471946029344323d64376432019630192c112b022801d2190a1805a31b0134020604]⟩,⟨2,0xc382d24998854bd35d58,0x1001010110002,[.raw 2 0x1f775ff 35 0xf4619440a42143c19361e31012b14231e190418021602125a19014c013a0130020108]⟩,⟨2,0x629cc27500619be286e04,0x11011020001,[.raw 2 0x3d75ffd 37 0x1af4c64433241193e4b3b193a4b397d38192d022b02266419320601e11b0130020c020106]⟩,⟨2,0x3588898c336be25406604,0x1011011020001,[.raw 2 0x1d75ffd 25 0xa4c0a43053b053a05390a38081902180a0c0f130130020104]⟩,⟨2,0x5f58bc73322649cbd3fe,0x211011000001,[.raw 2 0x3d75ffd 12 0x1440206040130020c020106]⟩,⟨2,0x1e1f02f84126185396ea0,0x1010210001,[.raw 2 0x3f77dfd 44 0x4b480196471946029344323d64376432019630192c112b022801d2190a1805a31b0146020c0206020302010a]⟩,⟨2,0x51ccdb73bef19e548b900,0x1010210011,[.raw 2 0x3f77df5 39 0x54c054b7d483c4741370187350f300a2b4b270a23141e161a6c19038b1b0146020c0206020308]⟩,⟨2,0xa185d08c1ecd3e969142,0x1001010210011,[.raw 2 0x1f77df5 34 0x2848194419360f34022b0e1a3419061806160e1404130a1001a51901460206020306]⟩,⟨2,0xda4a65de4c7f3a9df804,0x12010000101,[.raw 2 0x3df7fdd 16 0x14c0141013e020c08012c020c020106]⟩,⟨2,0x3d770a49c1cd3625acdf8,0x101001211001,[.raw 2 0x377dd7d 12 0x12d02230203060140022404]⟩,⟨2,0x8f9fbe00160aa685fe4e,0x1201110001,[.raw 2 0x3f7d5fd 35 0x414c19463c410a3f053d143a052d012b3c2406201619021312125f1b013b020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5402.length) := [(0x7b8c4bdb24c2902bf59fc,1,42),(0x19ead0837d726d95c756fa,12,38),(0x2f2a72c07871d35f69006,12,40),(0x122a6eda84804836f2c7d2,12,43),(0x12c9da305b4a404e5c4a02,14,45),(0x1a92d6a8f160ef294331ee,14,52),(0x2c76f362ba8e6d5142cb0,14,53),(0x65b431da8e09fd2d919e0,14,69),(0xc4c7d64e13a4620879f44,16,20),(0x42c25222457df442a5e0e,16,43),(0x2f34981ddf00b31829f12,16,52),(0x66abb00a3c943c5fb52a0,16,59),(0x1d6484b32ccab2d5dde530,16,61),(0x379d35803bbd22d3f2e1de,17,72),(0x126e9f9d2f5d8dc3543616,18,56),(0x27b9e94f1f3876e588fce8,20,25),(0x2ce4aeb532117c6671e0e4,20,39),(0x166449d402c99590c39dc8,21,25),(0x19c553e6327145deb1d06,21,76),(0x18c14dbef5cc8b4f0dd210,22,36),(0x131d7957a83cda63409e48,22,59),(0x1a4903fa64fef0347be5f0,22,76),(0x7c1ef5da53c71a1c91548,25,25),(0xed7b8a1f8ea89726f7aa0,25,29),(0x9fb6fdc482ca4c650fc,25,40),(0x23d3a569c8a3e3367a12,25,41),(0x3449ee5971bcfd94f6b52,25,43),(0x2c33559e08fc118c002288,25,57),(0xad3f7fd96e8d2b546eb38,26,36),(0x266b9fc126e23acb794378,29,72),(0x4bb9259ba957a4fc422d14,30,56),(0xef49db48c474e045cfb4,30,65),(0x1be9960db75d2b2006538e,30,70),(0xf8f800ba5923b110f5128,31,53),(0xdc7a90c51efe4812789f4,31,59),(0x1dd3a629d65e8a9003e0e2,31,76),(0x692819c456fcb026bbba4,32,32),(0x8fdf9e36ef97bd34f54b6,33,72),(0x63dae74dda8a033168ec2,36,38),(0xc6b70000e24cc94bc4654,36,41),(0x66283588a177d71d433b4,36,42),(0xde187a502981eca88e330,36,43),(0x257940e8054700c9775be,38,65),(0x834799e399672c8171cfe,38,70),(0xb42285ce95337b9f8c744,38,76),(0x44ffb2cbe67a35fac324,40,43),(0x1727a898fa6413445101e,40,56),(0x3dac79a008ab4f86af8f1,40,65),(0xbdd8ab08cfac16bea447,40,70),(0x5302fb8a3cabef79f8c8c,40,76),(0x33b3ff2fc7812ac17f08f,41,70),(0x111cafdfcb3e5fcc9d097a,41,76),(0x14e42597dffc9d6d8f41f,42,70),(0x1e82a65d0c34d528185be,42,72),(0x20d388ac4e5b93379da74,43,44),(0x7ce5eeddbf3c26c5c258f,43,54),(0x15afff65647d8969ca2b6,43,66),(0x62f762a95ab03092d0b4f,43,70),(0x9e3de40a142c0b62c194e,43,72),(0xbfcb3a0f8fbf22017f2f5,43,76),(0x154b739a9fc43489612b6f,47,53),(0x7dfe3bbf5d7395a06b7311,47,59),(0x3ba08baefad46e0f8cccc,50,50),(0x3be2a0a6ec7521ed9c721,57,57),(0x3347fda59056008eea4a5,61,61),(0x10e4be7ee6c818b9b744ff,61,62),(0x2a9ee31fee66d98f93edb2,68,75)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5402

namespace W113Vega13.C08.N5403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4c588fb14645c5f1daa8544,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x919c968c494b484c86e7db4,0x110020000101,[.raw 2 0x35fffdd 10 0x13e020149020c020106]⟩,⟨2,0x835470e4bb1b99a1bd218c0,0x210010000111,[.raw 2 0x3df7fd5 27 0x13e020104144b054905480a45041902180a11040d0a030a012815]⟩,⟨2,0x168863e0875e0b24c6a1c8d6,0x200100111100,[.raw 2 0x3fdf55f 21 0x130020a4b0545053b052f0419040e020d0a010f11]⟩,⟨2,0xb7ea1f3c708fd210007b030,0x210010001111,[.raw 2 0x3df7f55 12 0x13e0203020106013f020c04]⟩,⟨2,0x7cc82bdc76398afb13209fe,0x100100211100,[.raw 2 0x37dfd5f 37 0x13002048d4b03db33122b0129022819270a1f141d01e6191e1601e61501be140a0d08fe1b]⟩,⟨2,0xae48bc4465bcb7759c879d6,0x110100021100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x3a8451a85164663bf0fcaac,0x110100021110,[.raw 2 0x35dff57 30 0x138020104194b19471944323e193a032b03265a191e170a15141101fa17]⟩,⟨2,0x7203235fdbcac36d0271bc0,0x110101021110,[.raw 2 0x35ddf57 33 0x13802060201060a4b0a4a0f460f440f361431012b041a16190818021602124619]⟩,⟨2,0x66d2fecaec32594558114d6,0x1002100110100,[.raw 2 0x1fdf5df 10 0x141020c040133020304]⟩,⟨2,0x3e557afea64cccb0962d2b2,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x141020c04013e02060203020108]⟩,⟨2,0x185c077a8ebf1e9b8ef1fae,0x1100120100,[.raw 2 0x3f5f7df 23 0x14102054b053b0538053602210619020e14030a010a13]⟩,⟨2,0x17603e6fe9928dcc466e9e6,0x1002100110110,[.raw 2 0x1fdf5d7 14 0x141020c02010601440206020306]⟩,⟨2,0x16fd54e17ca54c3573813f6,0x1002100111110,[.raw 2 0x1fdf557 10 0x13c0201040144020604]⟩,⟨2,0x10331b2661e0df9f7f8d91ca,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040147020c04]⟩,⟨2,0x29d1cc1ae8e27b747d75466,0x112011000001,[.raw 2 0x35f5ffd 10 0x144020604013c020104]⟩,⟨2,0x13c432ccbc4ba1599bc3a62,0x1001120111000,[.raw 2 0x1f5f57f 23 0x54b0545053b05380619021802140a0f013e0206020106]⟩,⟨2,0x241a2bceb4f10a5805d47b0,0x1001120110000,[.raw 2 0x1f5f5ff 29 0x24b01450241033b0138012f0219040c02010213013e02060203020108]⟩,⟨2,0x2ebcbaa59d3cc9b49792dde,0x1001100110210,[.raw 2 0x1f5f5f7 14 0x141020c020106013e0206020306]⟩,⟨2,0x99f742c2768a70eedb974a,0x1100120110,[.raw 2 0x3f5f7d7 12 0x14102010401360206020306]⟩,⟨2,0x192c2c4266d5e6cac3af432,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc0217b3a9bfbeb72a65e040,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x12024a90e0c5e43ab3beec14,0x110201010001,[.raw 2 0x35fddfd 31 0x144b0a3e0a3b053a05390f38052d012b0a240a1d08191e062d190131020104]⟩,⟨2,0x449de297869fca1502accec,0x1010110002,[.raw 2 0x3f775ff 42 0x324b194902f74805ee4709974402f73d02f73702f73205ee304d2b0c28078e190a1817d11b0134020604]⟩,⟨2,0x120978c319bc03ee487da7d2,0x1001010210011,[.raw 2 0x1f77df5 36 0x2848193619350f34022b041a341910181016041404130a1001a519014b0130012f020608]⟩,⟨2,0x4b4ac95f1287ca1f2da496,0x1101001210011,[.raw 2 0x177ddf5 25 0x54b054a05340530052d0a2306190211020e14010f15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5403.length) := [(0x3b58987aa10ca0db318ca08,1,40),(0x60e07a7861138039726523c,3,38),(0xc1e5aaced2e654e6e7d2cd2,3,40),(0x2016a3ed648e3a4557b6094,3,42),(0x30a9a40eddbd0e695387648,6,41),(0x2baebfd93a45ece68428fc8,13,31),(0xa61d54665f261aee473d32,13,52),(0x9cfd09998595f3456bfeba8,13,58),(0x3a1aa6e87af08ba36670ceb8,13,69),(0x12143b4bd13a8e182acd83fc,14,14),(0x4fcb776eba3d99d3ff626ae,14,68),(0x3a8dbdd7829933ca2745db4,15,69),(0x1822102151baaf2a0dcba62,16,52),(0x7add14188c80d168d115fac,17,17),(0x2d3c9fe0a41859d56210c5ec,17,56),(0x1544787fea5a81a8b132f9b6,17,72),(0x2b346563a422da7c323a872,19,65),(0x452699ba496ed8a42206c40,20,61),(0x136bfe225f0b4a8d5bd49b70,22,59),(0x1fbb665a12a1b4bc71ed6c28,23,25),(0x4db014a17ce35420bb11adc,23,75),(0x22e414a93534a1883bcd4bd0,24,65),(0x478679d6a08f292b4677400,25,29),(0x1907aa7bce8899da95ed0ec,25,42),(0x44e2561a7c55fafefad4b94,25,43),(0x16909d3e7d87bffaa82f56bc,26,69),(0x1196c3ca7b4c2ba699464132,26,75),(0x161e92ecf9ad534813712744,28,75),(0x236607411f73e7e101fa0e4,29,29),(0x2bf2308cfa3c8bab5885240,29,33),(0xbba2513857155dc22bba99c,29,45),(0x1287b57953a0fe98ec029b8,30,43),(0x11381e72d93a2bbf69de7596,31,54),(0x185234c4052fa680c3cdcb70,31,57),(0x2325fc86b5571e281170f53c,31,59),(0x98c1bbce133fa5d2e169a14,32,36),(0xec5368a62917f4b12d2da6,32,45),(0x1616088c90175fc313965fca,32,55),(0x1d80b74b6d7b68ce8f0ace9a,32,65),(0x535263391507cba618d8bba,32,69),(0xf550ae750ef520b358c1616,33,56),(0x22e7f9a4ecfd5a3bb49a938a,33,75),(0xa60bc49debae8a55ad32cf8,36,38),(0x116632af85907199ba8b558,36,41),(0x23eef0b19af4e5a26cd7cce,36,43),(0x3aeca547a47e532e4e91f99,38,55),(0x539d56ccc79b0cb2a220bbf,38,69),(0x119efb51607c98ef7c9b73c6,38,75),(0xfa8870ec81e3e783bb210,40,43),(0x597e4bce0eac30368972ce9,40,47),(0x1f3fd1a6b6924208327460c,41,65),(0x1de298c1e12cc9ae5d6a813,41,75),(0x72f5ce6a74c41adeaa99330,42,56),(0x341bd68993eb34fdcc0d51f,42,75),(0x5329d49be2f843d8a92c6f,43,43),(0x211ade5d481bccd54288c65,43,48),(0x4b90dca8aec38759ef28759,43,54),(0x72b9994940372574cf44b7a,43,59),(0x54e57bfac9c47036c561e44,43,63),(0x87778cf013b68344b8d742b,43,69),(0x29b5a7a4684e6bba366b99d,43,72),(0x23ef2d9bcb2b7550dc3f00,43,73),(0xfdb4c573f1582a8de8bc3fa,43,75),(0x2f4363728d6b6fdb0e536e94,55,57),(0x160528a6d3d65b232fe655f4,57,61),(0x11880aeea9ef77b2f8fb24e0,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5403

namespace W113Vega13.C08.N5404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x146cafbf26b02b38320658,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002014a0143013506]⟩,⟨2,0x32ec4ab1b948e5f13a978,0x1001210100110,[.raw 2 0x1f777d7 17 0x14a0148013d012f040c020b0142020604]⟩,⟨2,0x64ccc35d0605826f69722,0x20110100100,[.raw 2 0x3fd77df 10 0x13902012e020c020306]⟩,⟨2,0x66372fff4f01212c5e9b8,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x173ce96fb96d630e30242,0x110100200100,[.raw 2 0x35dffdf 23 0x14602194a192c01280a210a1a20190a160a0d6e036913]⟩,⟨2,0x747dfca72a8267235292e,0x10210100100,[.raw 2 0x3df77df 12 0x13902014a0145012e020c08]⟩,⟨2,0x10917e89e10f530fcb12,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04014a0145012e06]⟩,⟨2,0x101712010dc2be2fc7047e,0x100100111200,[.raw 2 0x37df57f 10 0x13002014a0143012f06]⟩,⟨2,0x5941a4ee6b006890cc40,0x1002110100100,[.raw 2 0x1fd77df 10 0x13d020c04012e020304]⟩,⟨2,0x1fb80cba66517eec3ca92,0x1010210100110,[.raw 2 0x1df77d7 10 0x1400224040145020604]⟩,⟨2,0x5e446e6948aff54cf51e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xc0faafef0158a8762e78c,0x110201011001,[.raw 2 0x35fdd7d 17 0x142020604014a0148013d012f040c020b]⟩,⟨2,0x299fb8e1e73db54f0949e,0x1021010100110,[.raw 2 0x1f777d7 8 0x140020142020604]⟩,⟨2,0x25636a0a78da80688a36c,0x1012010100110,[.raw 2 0x1df77d7 8 0x140020145020604]⟩,⟨2,0x27a3661eab7990db5a16,0x1012010101110,[.raw 2 0x1df7757 8 0x140020304012d02]⟩,⟨2,0xb439cd7812c38c7e8ad4,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040147020c04]⟩,⟨2,0x48361eadb537906ba0268,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0xd1d3ac75031de9f9fca4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xe5e29142e1acb50a6230e,0x110010001211,[.raw 2 0x35f7f75 14 0x13e0203020106014a0143014106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5404.length) := [(0x771be536c9062a1d29930,3,15),(0x1e198095b508c8ba3cc6c8,3,24),(0xa50a64874027466cb3812,3,38),(0x521026271802c311efa0,3,42),(0x16a73d4a557fd66e931b88,14,52),(0x168af9a535c6f3c2027ae,14,58),(0x1cd0cbe76e5343106a134,16,65),(0x352a58359fcbed99aed64,16,71),(0x312b95634960f10b05216,18,56),(0x60182c4dd91eef5ce343c,18,65),(0x1eca957e94b4cf36ccdfc,20,69),(0x4d29bfb7f32c862e343d8,20,72),(0xf440f166fa991be304328,20,74),(0x23cef661c1deed431807e2,21,68),(0xc1fb98d8cee497c8252d6,21,70),(0x136bc985dc3fc89e18c51c,22,74),(0xee9832a0a8740e1d8578,23,70),(0x1b8eb04d07fe603a91bd04,24,35),(0x37cf7293e01016188844,25,43),(0xfe4388132715cb7bb11aa,25,59),(0xfcdd01f41cdd0c506cb48,25,61),(0x1cc430c23d96c7193c9b90,25,63),(0x1f09cafdfdff554512355c,25,65),(0x139d35f4c126a8119b1fa,25,72),(0x10698cd3ad8f6fce4eb7d6,25,73),(0x289919e50a5983b0fc2be8,26,74),(0x1a3a758ea063bd3f3f948,29,29),(0x1b492b14acfd764ff7969e,31,46),(0x34af77916882cf43faca4,32,45),(0x209548ca7d03725acd58a,32,61),(0x14802e25db9a60521f2316,32,69),(0x32aae058fc6467b38f01c8,32,70),(0x5408608d39b985bdabf966,32,74),(0x758c868454548df602d66,33,68),(0xc50635a88750174dfbe56,33,70),(0x1b82ab5d847326449a44a4,35,43),(0x5a51c310c86c9a4b1ec0a4,35,55),(0x1c3b875dcd23e203b6e0dc,35,61),(0xbf84a0b0b82ba8b20e45c,36,43),(0x451fe68c390780926ccb9,40,56),(0x290146fbd9679c36716d,40,65),(0xe36bc8e259a42921daa5,40,71),(0x38403894c8426e4ba4d93,41,74),(0x2cb1dce393b1e92e67d05,42,74),(0x3593aa15d7bb7311bbf,43,43),(0x1a9470ae45f2e1d62fe36,43,44),(0x3b224494f5b82bc4dc2ba,43,51),(0x8fdacb84d4a66d284baf,43,59),(0x90a935b063e494dd0f1cd,43,66),(0x1a6507d00d78ecb991029,43,68),(0x5da0b76ac11ef99d0c329,43,74),(0x1571f1084807fbd67fae70,45,46),(0x1a0096521a50cd06d4f48b,45,67),(0x18d8378d093e8807f3f827,47,52),(0xa7f6af4a6bb37f834f258,47,58),(0x228cc6f35697f68c309eec,47,68),(0x12e3c48d1edb0cd0e9315c,50,61),(0x37e81dbc9a9da31b3960e3,50,71),(0x49c0e85084ec106973c7af,55,70),(0x1e0a775a1ed2cc43bb9739,56,69),(0x46430ef701afcd9ffdd574,56,72),(0x2c674289ec7b264ec51566,57,74),(0xbd1dbd5ed21663ba92a65,58,58),(0x4fcdb5b7ab07229a666fd,59,71),(0x4cb8cb431d0ba0fd3226cc,60,72),(0xc5c29d47428d9eb9818f9,61,66),(0x1555404088054f004676d,63,66),(0x9fe9f30f42a07863f682e,65,66),(0x6de5f41cd2891fd40dd81,65,74),(0x192107f332d8e72e9fbd3d,66,69),(0xe4b6f3b877c4dcfb1bdc0,66,72),(0x32af75d14d21b61eaab1,68,71),(0x25a0ad44f0eac0da5828a,72,72)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5404

namespace W113Vega13.C08.N5405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd1cac92f3779f95aa66,0x20110101100,[.raw 2 0x3fd775f 8 0x132020143020104]⟩,⟨2,0x12f62377baf8a4734a22,0x100100111200,[.raw 2 0x37df57f 19 0x130020a480541021d02190214040e0a010f0f]⟩,⟨2,0x15029f26d8db28357ec,0x20110100100,[.raw 2 0x3fd77df 10 0x1390201430203020106]⟩,⟨2,0xdfe5d14031467acb0c,0x110120001100,[.raw 2 0x35dff5f 26 0x13b02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x174c396cbe4a69653a,0x1010210101110,[.raw 2 0x1df7757 21 0x548053814240a230219061402100a011411012d02]⟩,⟨2,0xa59875a7ed0fb37d8e4,0x10210100100,[.raw 2 0x3df77df 12 0x13902012d020c0203020108]⟩,⟨2,0x2886294ba28d81dc168,0x10210100110,[.raw 2 0x3df77d7 12 0x139020104012d020c020306]⟩,⟨2,0x9c2ac004c7101b97b16,0x110010000201,[.raw 2 0x35f7ffd 10 0x13e02013c0206020106]⟩,⟨2,0x414e2daf27adc0ed152,0x110010000211,[.raw 2 0x35f7ff5 10 0x13e020104013c020604]⟩,⟨2,0x4c122de896df7de2540,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060141020c020606]⟩,⟨2,0xe8d295d5a06def4c3c,0x1001210100110,[.raw 2 0x1f777d7 19 0x13d020c02010601480142012e012c0224020b]⟩,⟨2,0x606f3afc31b70c3064,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x21104c293e77f1c4cd0,0x1011011000201,[.raw 2 0x1d75ffd 23 0x14480a4305410a3d021d02190214040e19110130020104]⟩,⟨2,0x16337f1332587c1250e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2ee51f2abd4bf6c74c,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080139020104]⟩,⟨2,0x1475e3b97215106ce32,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1590503768935a1df2a,0x1011011020001,[.raw 2 0x1d75ffd 23 0xa480544053f0a38021d061902140a0c0a110130020104]⟩,⟨2,0x1d448664e2f3cb7d2c0,0x1011011020011,[.raw 2 0x1d75ff5 17 0x5480538021d04190214020d0a0d013002]⟩,⟨2,0x1c8709e1e636fbfae4,0x110011000201,[.raw 2 0x35f5ffd 10 0x13e020604013c020104]⟩,⟨2,0xbf1b12d9292661ae30,0x1121001010011,[.raw 2 0x177ddf5 8 0x143020104013202]⟩,⟨2,0x8d611308e918c4fac54,0x120101010011,[.raw 2 0x37dddf5 10 0x12e0224040147020c04]⟩,⟨2,0x128689728f9923ee526,0x1001010101102,[.raw 2 0x1f7775f 18 0x1480145013d0223020c02010c012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5405.length) := [(0x8280452d612d12bed00,1,14),(0x1ea8f88988bbbc444ea,1,38),(0x651690120be763935b6,1,42),(0x43ca9c5fa4d0b098f80c,3,30),(0x7b9a0226f34d7bd81c8,3,38),(0x87044f408e0a352d53c,3,43),(0x1e79448c517bce6e42e6,12,65),(0x4d377781bd4debf1166,14,70),(0x110fefdc93e0b1555dd0,16,65),(0x2010eb13e035f655f8c,17,17),(0x753635a113951a19574,17,65),(0x12b16471f47596a82f6a,20,55),(0x1268920e90fe6affd92a,20,59),(0x2a69e72133303921a8c,20,72),(0x218265b592fd2798910,25,43),(0xa801d5f11063af0f3c2,25,44),(0xce4c4858e3e8726da88,25,48),(0x1ce14b2e90d338ebf8fc,25,50),(0x54b14253cd7373bab08,25,55),(0xdaa248b237a97a0bbc0,25,56),(0x275e2825f1a3ccfe3c58,25,57),(0x634d0d3406fd6533bd4,25,59),(0x1e17bd250dd4def2a00c,25,71),(0x13f63009c88f90f6a546,27,72),(0xab25bab6dd9768af314,28,72),(0x3bc3592fce355f192cc,29,29),(0x2beeca0ce95a63cbc26,29,45),(0xe5204514e4d9787b39a,29,59),(0xf7d1446a2c7b0e16048,29,63),(0x99eed6173c98e227c30,30,71),(0x25661df670ab5097e7b0,31,35),(0xbf67eecb09565036bbe,31,70),(0x1e9cc6c5a00532aa3538,32,36),(0x1472c9b3d9e07ebbfc0a,32,56),(0x14dc5dc7bacc43453f4a,32,59),(0x8b95902341cd164ef3a,35,43),(0x7cd0566162a9956034a6,35,55),(0x9cd09072172ba4198dc,36,43),(0x26f9d1a7ee31a53ac9a6,36,56),(0x469e36c0c784510d5c5e,36,57),(0x547909ab9c0f410a3b0,36,66),(0x8d1947bc9e0f5e828244,36,71),(0x84f4ecc9fc94aa9159,38,72),(0x3e248fb2dea1b8ca2fd,42,72),(0x666cfb5dde544dc54,43,43),(0x2cbdf94d1fa448a71dd,43,48),(0x471f847a4f38ad5f3c6,43,59),(0x29831518544ed2330eb,43,68),(0x4673abab78715d66cc9c,44,65),(0x1ac94b4d9907f2e5f9bf,45,46),(0x4c41a46495cfe8760211,47,53),(0x20fdc86354b5547392d8,49,70),(0xcb0bd95e8448a4e4fea,52,52),(0x231d81676cd621cb482c,52,69),(0x16ddaca9314e9d0786f1,53,70),(0x13982fa7c064378bb238,53,72),(0x2fea7f75b49f73b3a2c3,55,71),(0x225270f09104d7e9ddc2,56,56),(0x19f834c5861ad7451d64,59,60),(0xe53a4c014b9fdd329e3,59,66),(0x2f032e86794962382dac,59,70),(0x16e424a7d10f2ab06711,59,71),(0x3830bbebc2e4549483ae,61,70),(0x1cc7d314f01779d579d1,63,65),(0x2c307a6f8906f95adca8,67,69),(0x11e3859973dff46d6cce,68,69),(0x2b54ef7dfb8abd73890e,68,72),(0x23245136ff8dbf49d6f,69,69),(0x4d1167314bf51d56bcb,69,72),(0x2ad05c6561c6c4963125,71,72)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5405

namespace W113Vega13.C08.N5406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xe40fe447567df54bd932,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xc772dc81b63cd76b0e74,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x1092a7e3178e49877fe8e,0x10210100100,[.raw 2 0x3df77df 12 0x13902012d020c0203020108]⟩,⟨2,0x21be79c859461dc7270e,0x1010210100100,[.raw 2 0x1df77df 12 0x139020c04012d0203020106]⟩,⟨2,0x1720b81cd440ad9a64224,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1068b33a4c61d7ddb7f6,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x2a4fc442c6081a996bc6,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0xa86faf815f2ecd61cbc4,0x2110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xbc0fc16322995601652,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1ca190ae936427f736904,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x16d19368efb52a38626e,0x1211100110,[.raw 2 0x3f757d7 25 0xf430541053f053d021d02190214040e1e0614130142020c04]⟩,⟨2,0x8ca0751d674ed6ff72bc,0x1012010100110,[.raw 2 0x1df77d7 8 0x14002012d020304]⟩,⟨2,0x32c2d9420e98c6cf6456,0x110201011001,[.raw 2 0x35fdd7d 27 0x14202060414430a41053f053d0535021d02190214040e3c0c1915]⟩,⟨2,0x2284de9c9959ead9d6,0x110100021001,[.raw 2 0x35dff7d 19 0x14202054305400a3806190211020e0a060a0f]⟩,⟨2,0x12a9dabf48e388051c378,0x110101011002,[.raw 2 0x35ddd7f 16 0x1420206040143012f012d0223040c0a]⟩,⟨2,0x9016312962ac46f1ce3e,0x1110201011001,[.raw 2 0x15fdd7d 29 0x142020c02060614430a41053f053d0535021d02190214040e0a0c1915]⟩,⟨2,0x4d2cb8a4085d203dfc84,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x429423b3fb5b50b574aa,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x54aed685ee9595dd5eb6,0x1001011120011,[.raw 2 0x1f757f5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0x4fac035173e8c6abee7c,0x120101011001,[.raw 2 0x37ddd7d 8 0x142020604014002]⟩,⟨2,0x1f2c38e755b482e1849c,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x3583b1fcc0c7026f92fc,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x110e165e78b4a6e905d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x13c102bfb951ede576316,0x110010001211,[.raw 2 0x35f7f75 14 0x13e02030201060141020c020606]⟩,⟨2,0x7cba4b3c96e455ade900,0x1110010001211,[.raw 2 0x15f7f75 14 0x13e020c02030201080141020604]⟩,⟨2,0x69413ec85668b777a258,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x1d3ea377ae1c72135d44,0x11011000211,[.raw 2 0x3d75ff5 10 0x12f0206040130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5406.length) := [(0x30092ae97e398a97e8d4c,3,27),(0xe8464cfe340b0b0b1e38,3,38),(0xd3f7d08936bcabcb8656,3,40),(0xfd3dcb3d85353b55761a,3,41),(0x1dd982d31e0feb933fec,3,42),(0xf33f26f0483348df3854,3,43),(0x11bc2d77eb194f5e03b18,6,41),(0x72cf0c060050ee337f0c,12,42),(0x162cfa66464cadb418bc8,12,43),(0x515d38cfcfff0ced0906c,14,35),(0x10799e56201d1cd581fa8,17,35),(0x4bd0b5b60dd1b166a3050,18,56),(0x1dccd553b60311f4590ec,19,67),(0xb85ee675ae5b09bff0aa,20,49),(0x850124fa9c08b6a670b0,20,55),(0x2bc25d2b6827d97591a3c,21,58),(0x30a5598f1eba764439c22,21,62),(0x63436022b7c6f6a5fc0a,22,59),(0x432fa4ca7bb5f11469424,22,67),(0x4a060b87a3575de58c91c,23,35),(0x61fa5717eab78d922cc80,24,35),(0x10bb47471cdcec20e8f90,25,25),(0xecc24513704e63ee64,25,43),(0x3ffc163ecc2321c5c9a88,25,61),(0x2b9912faeead0232e7174,25,63),(0x4019da0786c85d92f240c,26,67),(0x7aeedcf2423d2ceb3a54,29,29),(0x42975a2cdd1e11fecc396,29,45),(0x9f399ee647e0909f02ce,30,56),(0x1b6aa280003a9d7a842d8,31,46),(0x20cf4734ef082f97c6a0,31,56),(0x62d3c2a02ad53589ed5a,31,62),(0x27e4f04178416f1c1ec2,31,66),(0x16e69434ccbd50ec99d80,32,58),(0xcd92841a80376a7ce7ca,32,59),(0x40bdfa1f1cfa08a7d3930,32,63),(0xa85b4b4bedd011c0f3428,32,67),(0x39ceba29c0f8b1757e30,35,38),(0x1a63adeade5248e238a08,35,43),(0x11f1816f908a18b15081a,36,43),(0x25614ea249a9dd107408,38,67),(0x9e468c290ae3f9e0ee8,40,56),(0x3f781d0e968f1f7c466b,41,67),(0x40604ae58cdd9f680c55,42,67),(0x5a7e7b24a2bd5a5c75b9,43,44),(0x6e0d23baf89e3ae30d02,43,53),(0x5ffe8c752c7cc69f46a9,43,54),(0x327793a26b7e6acf62c6,43,66),(0x3ddc62d35f841f65148a,43,67),(0x444b20f88e243d0a77766,44,56),(0xc3a5aba11fa6f643ef13,44,65),(0xd51caf2f847d935bceb,45,66),(0xe92821326eb5b5c0acf85,47,51),(0xb53068db7ba86b7e6f3a,47,53),(0x630e83bb5042da2d0d9e9,50,50),(0xb64f959fe333da1b02e2,50,55),(0xccc76c5ab1fd8ae7d331,52,52),(0x43319636fadff6011f13,52,58),(0x5b369fc696054660b272,54,62),(0x232964386367c40ab39e3,57,57),(0x9f09b8af6b12dab23f9f,58,58),(0x2b8bfa20c9bcdf0fe146e,60,63),(0x1563f15cc3f36fe778d40,62,62),(0x159bfb1eb891ef64f84e4,63,65),(0x1fc6bbe1ac4fad1de06ce,65,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5406

namespace W113Vega13.C08.N5408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f74d,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,8877,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,96096,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,96369,0x110101021100,[.raw 2 0x35ddf5f 24 0x13802060401963c019635062b01290a1a78193c1002c50f]⟩,⟨2,23833,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,20732,0x1101001211011,[.raw 2 0x177dd75 14 0x13f013e012d022302030a013902]⟩,⟨2,38839,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x33a4d,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13f02012c02]⟩,⟨2,0x1c377,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x12d0223020c06013b020104]⟩,⟨2,21263,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,84932,0x10210100100,[.raw 2 0x3df77df 12 0x13902013f013e012d020308]⟩,⟨2,4777,0x10210101100,[.raw 2 0x3df775f 10 0x13202013f013e012d06]⟩,⟨2,17256,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5408.length) := [(1192,0,0),(2623,0,1),(2481,0,2),(2483,0,3),(2503,0,4),(2631,0,5),(2631,0,6),(2457,0,7),(2456,0,8),(2328,0,9),(2501,0,10),(2487,0,11),(2347,0,12),(1153,1,1),(2474,1,2),(2471,1,3),(2486,1,4),(2210,1,5),(2242,1,6),(2488,1,7),(2565,1,8),(2763,1,9),(2364,1,10),(2508,1,11),(2736,1,12),(0x98dd6,1,58),(1262,2,2),(2472,2,3),(2450,2,4),(2648,2,5),(2744,2,6),(2380,2,7),(2441,2,8),(2435,2,9),(2600,2,10),(2440,2,11),(2258,2,12),(1243,3,3),(2488,3,4),(2512,3,5),(2494,3,6),(2495,3,7),(2481,3,8),(2486,3,9),(2479,3,10),(2484,3,11),(2519,3,12),(0x2b52d,3,13),(0x565d9,3,20),(0x10d1ec,3,24),(0x9d640,3,29),(39145,3,47),(0xc773f,3,52),(0x6fdb1,3,53),(0x6da5a,3,54),(0x106263,3,56),(0x12df02,3,59),(0x102518,3,63),(1233,4,4),(2334,4,5),(2364,4,6),(2498,4,7),(2565,4,8),(2623,4,9),(2380,4,10),(2514,4,11),(2586,4,12),(1263,5,5),(2978,5,6),(2092,5,7),(2585,5,8),(2663,5,9),(2672,5,10),(2446,5,11),(2008,5,12),(1892,6,6),(1676,6,7),(2413,6,8),(2323,6,9),(3034,6,10),(2354,6,11),(1190,6,12),(73526,6,49),(0x983ea,6,52),(0x378978,6,53),(0x2c59f9,6,59),(83284,6,61),(1456,7,7),(2545,7,8),(2745,7,9),(2160,7,10),(2550,7,11),(3328,7,12),(1211,8,8),(2328,8,9),(2475,8,10),(2459,8,11),(2526,8,12),(989,9,9),(2523,9,10),(2485,9,11),(2474,9,12),(1361,10,10),(2426,10,11),(1986,10,12),(1247,11,11),(2600,11,12),(0x271cf1,12,12),(0x47cb63,12,36),(0x22a823,12,47),(0x95713,12,58),(51318,14,58),(0x321da,18,47),(0x5974b,18,62),(0x14b636,25,36),(45226,25,58),(0x295bd,28,62),(33002,29,45),(0x97bbb,29,62),(0x2e519,31,62),(55005,32,62),(0x5c161,33,62),(0x4aeed,35,43),(0x1ba64,35,47),(0xd13d4,35,57),(0x596f5e,35,59),(0x76cdf,35,61),(0x68b96d,35,62),(0x2e786,36,43),(0x1eec0f,36,47),(0x2a82f4,36,56),(0x75c74b,36,59),(0x23497a,36,62),(886,40,43),(40306,43,44),(28519,43,45),(13664,43,51),(69237,43,53),(21791,43,54),(9742,43,58),(76333,43,62),(0x6c9ac,44,56),(0x6426e,45,53),(0x113fb5,45,56),(0x8c59c,45,58),(70477,46,55),(0x16d72e,46,59),(0x2f4d3,47,50),(0x132135,47,53),(0x1a48e1,47,59),(0x76b64,48,56),(54974,49,58),(0x6e2f9,50,59),(0x46d59,53,56),(0x55524,54,55),(0x691d4,55,62),(0x8ed7f,56,56),(0x551a4,56,59),(0xa7663,57,61),(0x3743f,58,59),(0x29a1f,58,62),(0x16c8a5,61,62),(0x5492a,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31a23,![0,1,-1,0,1,-1,-4,2,0,0,-2,0,4]),(635,![2,-7,8,0,-5,15,40,-24,-1,-3,17,-3,-39]),(627,![16,-26,4,0,-10,-24,1,-17,14,40,-5,1,5]),(0x23732,![2,4,-2,0,-1,-3,2,0,1,-1,1,2,1]),(67450,![3,-1,1,0,-2,1,1,1,2,-2,0,-4,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5408

namespace W113Vega13.C08.N5409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x1712a9f87512b2002139d786,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x451abd0a1d96fd409ff466,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x135d6a643fa9053ccf55c7cc,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2338a0d2dbaab01111f4d4e,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x8420d57d441651a4fcbbc34,0x1001101121000,[.raw 2 0x1f5d77f 29 0x13f020c041938053605350a300a2f012b061e0a190410080e0a011e17]⟩,⟨2,0xc12f3bffcb68964a2f7090c,0x2101111000,[.raw 2 0x3fdd57f 19 0x13f020f3c1435012b021402110810100e280f]⟩,⟨2,0xa8aa6c329590dd71c7b002,0x102100111000,[.raw 2 0x37df57f 16 0x13f01350130020c08012f020c020606]⟩,⟨2,0x17c306001485cd09361988e,0x1010210001,[.raw 2 0x3f77dfd 47 0x3a93f048d3d03db3702f73604f13532323230302b04280426089a2301fa1914180d8b1b013e013b013a022302010a]⟩,⟨2,0x1f6d18b513bd1f951e5e7e2,0x1001010210001,[.raw 2 0x1f77dfd 37 0x193f233d0a3c2d3619351931022b3223121904160412500c6919013f013b013a022304010a]⟩,⟨2,0x8590bb2e1e58d6d08a3441a,0x1001020110001,[.raw 2 0x1f7f5fd 33 0x193f233d0a3c2d3619351931022b3223121904160412500c6919013b0206020106]⟩,⟨2,0x543e71076fdd4046fd98404,0x1001010120011,[.raw 2 0x1f777f5 24 0x1963c019635062b01290a1a78193c1002c50f0138020604]⟩,⟨2,0x12d1ca28af88f73c8190438,0x1001021110001,[.raw 2 0x1f7d5fd 27 0x193f193a19371936012b012632231e190a170a0e6415013b020104]⟩,⟨2,0x8a493dfae2724487b935c,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0x45091a39cc84fe15f335b2e,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080139020104]⟩,⟨2,0xf2cc150f0d81f133a2c62c,0x1210111010,[.raw 2 0x3f77577 27 0xa3f413e323b2d351e300a2f012b1427021e141906184117013a02]⟩,⟨2,0xadfe632da4bf7a8cfb68ca,0x1210101110,[.raw 2 0x3f77757 19 0x137020104013f013e023a0236012e0224030d]⟩,⟨2,0x4800c2a74018192d0744982,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x600a24c92029d1858356d16,0x110100021100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x71763077961dd944f2b0474,0x110101021100,[.raw 2 0x35ddf5f 24 0x13802060401963c019635062b01290a1a78193c1002c50f]⟩,⟨2,0x96abd9181f05f59c0c06c6,0x1110101021110,[.raw 2 0x15ddf57 45 0x138020c020602010803a93f048d3d03db3702f73604f13532323230302b04280426089a2301fa1914180d8b1b]⟩,⟨2,0x206d6149c9f3626ab517f20,0x110210000101,[.raw 2 0x35f7fdd 11 0x193b012b012a1907013e02]⟩,⟨2,0xd64eca1604a6459deadc3c4,0x110210000111,[.raw 2 0x35f7fd5 27 0x193d0f350f300f2f022b3c240a1f0a1d1410100e5015013f020c04]⟩,⟨2,0xc652ac78160ca7e42a4888e,0x110120001100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3631c17572d49afa4e9cf62,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x34e277b50abe64bd2bbfd92,0x1112010000111,[.raw 2 0x15f7fd5 19 0xf3c1435012b021402110810100e280f013f02]⟩,⟨2,0x25ecd5288e8960fc7cd6fc2,0x1001021110011,[.raw 2 0x1f7d5f5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x452c3fa8b0ca947bed98364,0x1001201110011,[.raw 2 0x1f7d5f5 11 0x193e012b012a1907013b02]⟩,⟨2,0x5a0c235c5c9316a1728066,0x120110001100,[.raw 2 0x37d7f5f 21 0x13b02013f043e023a0236032f012e022406230311]⟩,⟨2,0x4aa3c032d9e96354313cbda,0x120101010011,[.raw 2 0x37dddf5 16 0x12e022404013f013b012f0223040c0a]⟩,⟨2,0x2aa5bea1ca9d811a4ba2f10,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xd111bde6d58e3f2b67e1a6,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x191bd125ef83c9e9b7a1d2e,0x1010210100110,[.raw 2 0x1df77d7 12 0x139020c020106012d020304]⟩,⟨2,0x813377b66c30a2f6f8f2c6c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5409.length) := [(0xdca0ad2bb350e26315e8ac,3,40),(0x600078bf2bbb7edab1d54be,3,41),(0x570d54f866979457c9144a0,3,43),(0x18fb24610158c93eecb3712,6,41),(0x2824371baf40f050abdaa04,6,42),(0x112c410109d129c1061cd1a8,13,53),(0x12a00176ac16a07e84c4abe,13,54),(0xa691cffabae5993a981d58c,14,14),(0x3ef8fa493eadcfebe6aa28a0,14,53),(0xc1d122f63074a389517cfea,14,54),(0x3bf2d6f05a1f4ae1ebcb0f3e,14,58),(0x19a5e41f7893f0c060934b18,16,16),(0x5946bcc8bb361ed5a56a828,16,22),(0x427b50a916fde59668c7ec4,16,26),(0x2e3adbb0460042ee99ee542,16,43),(0x1d54c9ad11ccc6fcc9f5ceb4,16,56),(0x14b4172ba89d5a7af052dc0,17,17),(0x2fceaf2e688d13d340583b0,18,43),(0x49650d54a952671f58b4b5be,18,56),(0x14e4ad34a56366a9f0e3a7ee,18,62),(0xe59f7ab636fa42cf818025c,20,35),(0x12f29c57ac33a7f3561159c,22,22),(0x29682e57513ab4f5e0a5b80,22,26),(0x62d2cd2e74ca536bffb8ba30,24,35),(0x26e6549e4875aca498e1cd8,25,25),(0x1a7702481089ff3298149a2,25,40),(0x5eee59e01589918dce7026,25,41),(0xcdb87d7eda57d730fd6922,25,43),(0x159264b746eb29ec23f60ec6,26,53),(0xf545173b0644334e86f3cde,28,56),(0x6eb52132096fa8a8397d062,28,63),(0x723508ce03259c707e80fc,29,33),(0xeb5c84a9294b89acabd3dc,30,43),(0x74e445105651c3b813d378a,30,47),(0x1c30f50e4585f6dc7a474c8,30,53),(0x9d99030996b8542d97ae99c,31,31),(0x9e9a072da60f870c38bb546,31,53),(0x8c8e33636c526a77c063746,31,59),(0x4469c18f0aa4e9031a150ae0,32,56),(0xbf158bbba9e81236fd10622,33,52),(0x1c81946e2a777a62e4b1a52c,33,53),(0x4428c6e62bac69bb2d96ba1,38,52),(0x449629b4d41699dc3ae1fce,38,63),(0x15757671d532933c50ccd2,40,43),(0xe287b36c27081091d147d6,40,56),(0x2d8827e137964a36890294a,40,59),(0xb3e50505173caa2c3d816e,40,63),(0x22de326db2ab419d1e96e0a,41,56),(0x2aed9822bcddbb06579e3e1,41,63),(0x27c58dc5273e21b712a5dd0,42,56),(0x7649a997db6aa75aed37ff,42,59),(0x4db535cf48156e6ef7e5099,42,63),(0x33152cb8cbdc68b1c36459,43,43),(0x1f577627e86f477c759fb82,43,44),(0x4ac1caa725a3d479598f5ae,43,53),(0x3a64e2a40d451e03db8f771,43,54),(0x229683736c895ebeb484a54,43,62),(0x260451d9817f77e776a718c8,50,50),(0x336ce728ff2b5ecfc18f2058,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5409

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5409 : AffineWireTree.Solves t5409 goal := N5409.conclusion
theorem solve5408 : AffineWireTree.Solves t5408 goal := N5408.conclusion
theorem solve5407 : AffineWireTree.Solves t5407 goal := AffineWireTree.combine t5407 l5407 goal solve5408 solve5409
theorem solve5406 : AffineWireTree.Solves t5406 goal := N5406.conclusion
theorem solve5405 : AffineWireTree.Solves t5405 goal := N5405.conclusion
theorem solve5404 : AffineWireTree.Solves t5404 goal := N5404.conclusion
theorem solve5403 : AffineWireTree.Solves t5403 goal := N5403.conclusion
theorem solve5402 : AffineWireTree.Solves t5402 goal := N5402.conclusion
theorem solve5401 : AffineWireTree.Solves t5401 goal := N5401.conclusion
theorem solve5400 : AffineWireTree.Solves t5400 goal := N5400.conclusion
theorem solve5399 : AffineWireTree.Solves t5399 goal := N5399.conclusion
theorem solve5398 : AffineWireTree.Solves t5398 goal := N5398.conclusion
theorem solve5397 : AffineWireTree.Solves t5397 goal := N5397.conclusion
theorem solve5396 : AffineWireTree.Solves t5396 goal := N5396.conclusion
theorem solve5395 : AffineWireTree.Solves t5395 goal := N5395.conclusion
theorem solve5394 : AffineWireTree.Solves t5394 goal := N5394.conclusion
theorem solve5393 : AffineWireTree.Solves t5393 goal := N5393.conclusion
theorem solve5392 : AffineWireTree.Solves t5392 goal := N5392.conclusion
theorem solve5391 : AffineWireTree.Solves t5391 goal := N5391.conclusion
theorem solve5390 : AffineWireTree.Solves t5390 goal := AffineWireTree.combine t5390 l5390 goal solve5391 solve5392
theorem solve5389 : AffineWireTree.Solves t5389 goal := N5389.conclusion
theorem solve5388 : AffineWireTree.Solves t5388 goal := AffineWireTree.combine t5388 l5388 goal solve5389 solve5390
theorem solve5387 : AffineWireTree.Solves t5387 goal := AffineWireTree.combine t5387 l5387 goal solve5388 solve5393
theorem solve5386 : AffineWireTree.Solves t5386 goal := N5386.conclusion
theorem solve5385 : AffineWireTree.Solves t5385 goal := AffineWireTree.combine t5385 l5385 goal solve5386 solve5387
theorem solve5384 : AffineWireTree.Solves t5384 goal := AffineWireTree.combine t5384 l5384 goal solve5385 solve5394
theorem solve5383 : AffineWireTree.Solves t5383 goal := AffineWireTree.combine t5383 l5383 goal solve5384 solve5395
theorem solve5382 : AffineWireTree.Solves t5382 goal := AffineWireTree.combine t5382 l5382 goal solve5383 solve5396
theorem solve5381 : AffineWireTree.Solves t5381 goal := AffineWireTree.combine t5381 l5381 goal solve5382 solve5397
theorem solve5380 : AffineWireTree.Solves t5380 goal := N5380.conclusion
theorem solve5379 : AffineWireTree.Solves t5379 goal := AffineWireTree.combine t5379 l5379 goal solve5380 solve5381
theorem solve5378 : AffineWireTree.Solves t5378 goal := N5378.conclusion
theorem solve5377 : AffineWireTree.Solves t5377 goal := AffineWireTree.combine t5377 l5377 goal solve5378 solve5379
theorem solve5376 : AffineWireTree.Solves t5376 goal := AffineWireTree.combine t5376 l5376 goal solve5377 solve5398
theorem solve5375 : AffineWireTree.Solves t5375 goal := AffineWireTree.combine t5375 l5375 goal solve5376 solve5399
theorem solve5374 : AffineWireTree.Solves t5374 goal := N5374.conclusion
theorem solve5373 : AffineWireTree.Solves t5373 goal := AffineWireTree.combine t5373 l5373 goal solve5374 solve5375
theorem solve5372 : AffineWireTree.Solves t5372 goal := N5372.conclusion
theorem solve5371 : AffineWireTree.Solves t5371 goal := AffineWireTree.combine t5371 l5371 goal solve5372 solve5373
theorem solve5370 : AffineWireTree.Solves t5370 goal := N5370.conclusion
theorem solve5369 : AffineWireTree.Solves t5369 goal := AffineWireTree.combine t5369 l5369 goal solve5370 solve5371
theorem solve5368 : AffineWireTree.Solves t5368 goal := AffineWireTree.combine t5368 l5368 goal solve5369 solve5400
theorem solve5367 : AffineWireTree.Solves t5367 goal := N5367.conclusion
theorem solve5366 : AffineWireTree.Solves t5366 goal := AffineWireTree.combine t5366 l5366 goal solve5367 solve5368
theorem solve5365 : AffineWireTree.Solves t5365 goal := AffineWireTree.combine t5365 l5365 goal solve5366 solve5401
theorem solve5364 : AffineWireTree.Solves t5364 goal := N5364.conclusion
theorem solve5363 : AffineWireTree.Solves t5363 goal := AffineWireTree.combine t5363 l5363 goal solve5364 solve5365
theorem solve5362 : AffineWireTree.Solves t5362 goal := AffineWireTree.combine t5362 l5362 goal solve5363 solve5402
theorem solve5361 : AffineWireTree.Solves t5361 goal := AffineWireTree.combine t5361 l5361 goal solve5362 solve5403
theorem solve5360 : AffineWireTree.Solves t5360 goal := AffineWireTree.combine t5360 l5360 goal solve5361 solve5404
theorem solve5359 : AffineWireTree.Solves t5359 goal := N5359.conclusion
theorem solve5358 : AffineWireTree.Solves t5358 goal := AffineWireTree.combine t5358 l5358 goal solve5359 solve5360
theorem solve5357 : AffineWireTree.Solves t5357 goal := AffineWireTree.combine t5357 l5357 goal solve5358 solve5405
theorem solve5356 : AffineWireTree.Solves t5356 goal := N5356.conclusion
theorem solve5355 : AffineWireTree.Solves t5355 goal := AffineWireTree.combine t5355 l5355 goal solve5356 solve5357
theorem solve5354 : AffineWireTree.Solves t5354 goal := N5354.conclusion
theorem solve5353 : AffineWireTree.Solves t5353 goal := AffineWireTree.combine t5353 l5353 goal solve5354 solve5355
theorem solve5352 : AffineWireTree.Solves t5352 goal := N5352.conclusion
theorem solve5351 : AffineWireTree.Solves t5351 goal := AffineWireTree.combine t5351 l5351 goal solve5352 solve5353
theorem solve5350 : AffineWireTree.Solves t5350 goal := N5350.conclusion
theorem solve5349 : AffineWireTree.Solves t5349 goal := AffineWireTree.combine t5349 l5349 goal solve5350 solve5351
theorem solve5348 : AffineWireTree.Solves t5348 goal := AffineWireTree.combine t5348 l5348 goal solve5349 solve5406
theorem solve5347 : AffineWireTree.Solves t5347 goal := N5347.conclusion
theorem solve5346 : AffineWireTree.Solves t5346 goal := AffineWireTree.combine t5346 l5346 goal solve5347 solve5348
theorem solve5345 : AffineWireTree.Solves t5345 goal := N5345.conclusion
theorem solve5344 : AffineWireTree.Solves t5344 goal := AffineWireTree.combine t5344 l5344 goal solve5345 solve5346
theorem solve5343 : AffineWireTree.Solves t5343 goal := N5343.conclusion
theorem solve5342 : AffineWireTree.Solves t5342 goal := AffineWireTree.combine t5342 l5342 goal solve5343 solve5344
theorem solve5341 : AffineWireTree.Solves t5341 goal := N5341.conclusion
theorem solve5340 : AffineWireTree.Solves t5340 goal := AffineWireTree.combine t5340 l5340 goal solve5341 solve5342
theorem solve5339 : AffineWireTree.Solves t5339 goal := AffineWireTree.combine t5339 l5339 goal solve5340 solve5407
theorem solve5338 : AffineWireTree.Solves t5338 goal := N5338.conclusion
theorem solve5337 : AffineWireTree.Solves t5337 goal := N5337.conclusion
theorem solve5336 : AffineWireTree.Solves t5336 goal := AffineWireTree.combine t5336 l5336 goal solve5337 solve5338
theorem solve5335 : AffineWireTree.Solves t5335 goal := N5335.conclusion
theorem solve5334 : AffineWireTree.Solves t5334 goal := AffineWireTree.combine t5334 l5334 goal solve5335 solve5336
theorem solve5333 : AffineWireTree.Solves t5333 goal := N5333.conclusion
theorem solve5332 : AffineWireTree.Solves t5332 goal := AffineWireTree.combine t5332 l5332 goal solve5333 solve5334
theorem solve5331 : AffineWireTree.Solves t5331 goal := N5331.conclusion
theorem solve5330 : AffineWireTree.Solves t5330 goal := AffineWireTree.combine t5330 l5330 goal solve5331 solve5332
theorem solve5329 : AffineWireTree.Solves t5329 goal := AffineWireTree.combine t5329 l5329 goal solve5330 solve5339
theorem solve5328 : AffineWireTree.Solves t5328 goal := N5328.conclusion
theorem solve5327 : AffineWireTree.Solves t5327 goal := AffineWireTree.combine t5327 l5327 goal solve5328 solve5329
theorem solve5326 : AffineWireTree.Solves t5326 goal := N5326.conclusion
theorem solve5325 : AffineWireTree.Solves t5325 goal := N5325.conclusion
theorem solve5324 : AffineWireTree.Solves t5324 goal := N5324.conclusion
theorem solve5323 : AffineWireTree.Solves t5323 goal := AffineWireTree.combine t5323 l5323 goal solve5324 solve5325
theorem solve5322 : AffineWireTree.Solves t5322 goal := N5322.conclusion
theorem solve5321 : AffineWireTree.Solves t5321 goal := AffineWireTree.combine t5321 l5321 goal solve5322 solve5323
theorem solve5320 : AffineWireTree.Solves t5320 goal := AffineWireTree.combine t5320 l5320 goal solve5321 solve5326
theorem solve5319 : AffineWireTree.Solves t5319 goal := N5319.conclusion
theorem solve5318 : AffineWireTree.Solves t5318 goal := N5318.conclusion
theorem solve5317 : AffineWireTree.Solves t5317 goal := AffineWireTree.combine t5317 l5317 goal solve5318 solve5319
theorem solve5316 : AffineWireTree.Solves t5316 goal := AffineWireTree.combine t5316 l5316 goal solve5317 solve5320
theorem solve5315 : AffineWireTree.Solves t5315 goal := N5315.conclusion
theorem solve5314 : AffineWireTree.Solves t5314 goal := N5314.conclusion
theorem solve5313 : AffineWireTree.Solves t5313 goal := N5313.conclusion
theorem solve5312 : AffineWireTree.Solves t5312 goal := AffineWireTree.combine t5312 l5312 goal solve5313 solve5314
theorem solve5311 : AffineWireTree.Solves t5311 goal := N5311.conclusion
theorem solve5310 : AffineWireTree.Solves t5310 goal := AffineWireTree.combine t5310 l5310 goal solve5311 solve5312
theorem solve5309 : AffineWireTree.Solves t5309 goal := N5309.conclusion
theorem solve5308 : AffineWireTree.Solves t5308 goal := AffineWireTree.combine t5308 l5308 goal solve5309 solve5310
theorem solve5307 : AffineWireTree.Solves t5307 goal := AffineWireTree.combine t5307 l5307 goal solve5308 solve5315
theorem solve5306 : AffineWireTree.Solves t5306 goal := AffineWireTree.combine t5306 l5306 goal solve5307 solve5316
theorem solve5305 : AffineWireTree.Solves t5305 goal := AffineWireTree.combine t5305 l5305 goal solve5306 solve5327
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
    · change decide (11 / 50 ≤ pairMass w 2) = false
      rw [pair2]
      exact decide_eq_false (not_le.mpr h2)
    · change decide (11 / 50 ≤ pairMass w 3) = false
      rw [pair3]
      exact decide_eq_false (not_le.mpr low3)
    · change decide (11 / 50 ≤ pairMass w 4) = false
      rw [pair4]
      exact decide_eq_false (not_le.mpr low4)
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v4607 : Valid t4607 x := by
      refine push_valid 38 t3355 ⟨negLinear l3355, true⟩ x v3355 ?_
      change 0 < evalLinear (negLinear l3355) x
      rw [evalLinear_neg, e3355]
      exact neg_pos.mpr (hneg 6520 (by decide))
    have e4607 : evalLinear l4607 x = signedMass w 2364 := eval_mask w 2364 l4607 (by decide +kernel)
    have v4608 : Valid t4608 x := by
      refine push_valid 38 t4607 ⟨l4607, false⟩ x v4607 ?_
      change 0 ≤ evalLinear l4607 x
      rw [e4607]
      exact hpos 2364 (by decide)
    have e4608 : evalLinear l4608 x = signedMass w 3155 := eval_mask w 3155 l4608 (by decide +kernel)
    have v4650 : Valid t4650 x := by
      refine push_valid 38 t4608 ⟨negLinear l4608, true⟩ x v4608 ?_
      change 0 < evalLinear (negLinear l4608) x
      rw [evalLinear_neg, e4608]
      exact neg_pos.mpr (hneg 3155 (by decide))
    have e4650 : evalLinear l4650 x = signedMass w 6739 := eval_mask w 6739 l4650 (by decide +kernel)
    have v5114 : Valid t5114 x := by
      refine push_valid 38 t4650 ⟨negLinear l4650, true⟩ x v4650 ?_
      change 0 < evalLinear (negLinear l4650) x
      rw [evalLinear_neg, e4650]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e5114 : evalLinear l5114 x = signedMass w 4412 := eval_mask w 4412 l5114 (by decide +kernel)
    have v5118 : Valid t5118 x := by
      refine push_valid 38 t5114 ⟨negLinear l5114, true⟩ x v5114 ?_
      change 0 < evalLinear (negLinear l5114) x
      rw [evalLinear_neg, e5114]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e5118 : evalLinear l5118 x = signedMass w 752 := eval_mask w 752 l5118 (by decide +kernel)
    have v5142 : Valid t5142 x := by
      refine push_valid 38 t5118 ⟨negLinear l5118, true⟩ x v5118 ?_
      change 0 < evalLinear (negLinear l5118) x
      rw [evalLinear_neg, e5118]
      exact neg_pos.mpr (hneg 752 (by decide))
    have e5142 : evalLinear l5142 x = signedMass w 4476 := eval_mask w 4476 l5142 (by decide +kernel)
    have v5156 : Valid t5156 x := by
      refine push_valid 38 t5142 ⟨negLinear l5142, true⟩ x v5142 ?_
      change 0 < evalLinear (negLinear l5142) x
      rw [evalLinear_neg, e5142]
      exact neg_pos.mpr (hneg 4476 (by decide))
    have e5156 : evalLinear l5156 x = signedMass w 7313 := eval_mask w 7313 l5156 (by decide +kernel)
    have v5157 : Valid t5157 x := by
      refine push_valid 38 t5156 ⟨l5156, false⟩ x v5156 ?_
      change 0 ≤ evalLinear l5156 x
      rw [e5156]
      exact hpos 7313 (by decide)
    have e5157 : evalLinear l5157 x = signedMass w 7251 := eval_mask w 7251 l5157 (by decide +kernel)
    have v5289 : Valid t5289 x := by
      refine push_valid 38 t5157 ⟨negLinear l5157, true⟩ x v5157 ?_
      change 0 < evalLinear (negLinear l5157) x
      rw [evalLinear_neg, e5157]
      exact neg_pos.mpr (hneg 7251 (by decide))
    have e5289 : evalLinear l5289 x = signedMass w 3356 := eval_mask w 3356 l5289 (by decide +kernel)
    have v5290 : Valid t5290 x := by
      refine push_valid 38 t5289 ⟨l5289, false⟩ x v5289 ?_
      change 0 ≤ evalLinear l5289 x
      rw [e5289]
      exact hpos 3356 (by decide)
    have e5290 : evalLinear l5290 x = signedMass w 6747 := eval_mask w 6747 l5290 (by decide +kernel)
    have v5304 : Valid t5304 x := by
      refine push_valid 38 t5290 ⟨negLinear l5290, true⟩ x v5290 ?_
      change 0 < evalLinear (negLinear l5290) x
      rw [evalLinear_neg, e5290]
      exact neg_pos.mpr (hneg 6747 (by decide))
    have e5304 : evalLinear l5304 x = signedMass w 7493 := eval_mask w 7493 l5304 (by decide +kernel)
    have v5305 : Valid t5305 x := by
      refine push_valid 38 t5304 ⟨l5304, false⟩ x v5304 ?_
      change 0 ≤ evalLinear l5304 x
      rw [e5304]
      exact hpos 7493 (by decide)
    exact solve5305 x (fun j => hw.nonneg _) (weights_mass w hw) v5305
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
