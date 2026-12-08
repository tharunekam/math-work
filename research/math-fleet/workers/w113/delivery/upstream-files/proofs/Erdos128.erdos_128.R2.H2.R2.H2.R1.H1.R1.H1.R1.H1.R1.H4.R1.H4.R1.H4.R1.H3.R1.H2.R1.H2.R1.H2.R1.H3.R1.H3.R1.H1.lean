import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17626 := AffineClosure.positive t17625 l17625
def l17626 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t17627 := AffineClosure.positive t17626 l17626
def l17627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17653 := AffineClosure.negative t17627 l17627
def l17653 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17654 := AffineClosure.positive t17653 l17653
def l17654 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t17700 := AffineClosure.negative t17654 l17654
def l17700 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17732 := AffineClosure.negative t17700 l17700
def l17732 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t17766 := AffineClosure.negative t17732 l17732
def l17766 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17778 := AffineClosure.negative t17766 l17766
def l17778 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t17832 := AffineClosure.negative t17778 l17778
def l17832 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17833 := AffineClosure.positive t17832 l17832
def l17833 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t17834 := AffineClosure.positive t17833 l17833
def l17834 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t17835 := AffineClosure.positive t17834 l17834
def l17835 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t17836 := AffineClosure.positive t17835 l17835
def l17836 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1,1]
def t17837 := AffineClosure.positive t17836 l17836
def t17838 := AffineClosure.negative t17836 l17836
def l17838 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17839 := AffineClosure.positive t17838 l17838
def l17839 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t17840 := AffineClosure.positive t17839 l17839
def t17841 := AffineClosure.negative t17839 l17839
def l17841 : Linear 13 := ![1,1,1,1,1,-1,-1,1,-1,-1,1,1,1]
def t17842 := AffineClosure.positive t17841 l17841
def l17842 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17843 := AffineClosure.positive t17842 l17842
def t17844 := AffineClosure.negative t17842 l17842
def l17844 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17845 := AffineClosure.positive t17844 l17844
def t17846 := AffineClosure.negative t17844 l17844
def l17846 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17847 := AffineClosure.positive t17846 l17846
def l17847 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17848 := AffineClosure.positive t17847 l17847
def t17849 := AffineClosure.negative t17847 l17847
def t17850 := AffineClosure.negative t17846 l17846
def t17851 := AffineClosure.negative t17841 l17841
def t17852 := AffineClosure.negative t17838 l17838
def t17853 := AffineClosure.negative t17835 l17835
def l17853 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17854 := AffineClosure.positive t17853 l17853
def t17855 := AffineClosure.negative t17853 l17853
def l17855 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t17856 := AffineClosure.positive t17855 l17855
def t17857 := AffineClosure.negative t17855 l17855
def l17857 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t17858 := AffineClosure.positive t17857 l17857
def t17859 := AffineClosure.negative t17857 l17857
def l17859 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t17860 := AffineClosure.positive t17859 l17859
def t17861 := AffineClosure.negative t17859 l17859
def t17862 := AffineClosure.negative t17834 l17834
def l17862 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17863 := AffineClosure.positive t17862 l17862
def l17863 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17864 := AffineClosure.positive t17863 l17863
def t17865 := AffineClosure.negative t17863 l17863
def t17866 := AffineClosure.negative t17862 l17862
def l17866 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t17867 := AffineClosure.positive t17866 l17866
def l17867 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17868 := AffineClosure.positive t17867 l17867
def l17868 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17869 := AffineClosure.positive t17868 l17868
def l17869 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17870 := AffineClosure.positive t17869 l17869
def l17870 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17871 := AffineClosure.positive t17870 l17870
def l17871 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,-1]
def t17872 := AffineClosure.positive t17871 l17871
def l17872 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17873 := AffineClosure.positive t17872 l17872
def t17874 := AffineClosure.negative t17872 l17872
def t17875 := AffineClosure.negative t17871 l17871
def l17875 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17876 := AffineClosure.positive t17875 l17875
def t17877 := AffineClosure.negative t17875 l17875
def t17878 := AffineClosure.negative t17870 l17870
def t17879 := AffineClosure.negative t17869 l17869
def l17879 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t17880 := AffineClosure.positive t17879 l17879
def t17881 := AffineClosure.negative t17879 l17879
def t17882 := AffineClosure.negative t17868 l17868
def t17883 := AffineClosure.negative t17867 l17867
def t17884 := AffineClosure.negative t17866 l17866
def l17884 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t17885 := AffineClosure.positive t17884 l17884
def l17885 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17886 := AffineClosure.positive t17885 l17885
def t17887 := AffineClosure.negative t17885 l17885
def l17887 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17888 := AffineClosure.positive t17887 l17887
def t17889 := AffineClosure.negative t17887 l17887
def l17889 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17890 := AffineClosure.positive t17889 l17889
def l17890 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t17891 := AffineClosure.positive t17890 l17890
def l17891 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t17892 := AffineClosure.positive t17891 l17891
def t17893 := AffineClosure.negative t17891 l17891
def l17893 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17894 := AffineClosure.positive t17893 l17893
def t17895 := AffineClosure.negative t17893 l17893
def t17896 := AffineClosure.negative t17890 l17890
def l17896 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t17897 := AffineClosure.positive t17896 l17896
def t17898 := AffineClosure.negative t17896 l17896
def t17899 := AffineClosure.negative t17889 l17889
def t17900 := AffineClosure.negative t17884 l17884
def l17900 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17901 := AffineClosure.positive t17900 l17900
def l17901 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t17902 := AffineClosure.positive t17901 l17901
def t17903 := AffineClosure.negative t17901 l17901
def t17904 := AffineClosure.negative t17900 l17900
end W113Vega13.C00

namespace W113Vega13.C00.N17837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,24820,0x1112001000011,[.raw 2 0x15fdff5 25 0x13f020b04053d0a390a36052e02210220021d021c0c181e13]⟩,⟨2,14185,0x1021001000011,[.raw 2 0x1f7dff5 23 0x13f02053d0a390a36052e02210220021d021c0c0f1e13]⟩,⟨2,95862,0x11012000011,[.raw 2 0x3d77ff5 16 0x13f0139013606013a012f012c020c08]⟩,⟨2,0x25de6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x28ba1,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,34478,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a012f012d020c08013702]⟩,⟨2,0x1a9ad,0x2110111100,[.raw 2 0x3fd755f 25 0x53d0a390a36052e02210220021d021c0c181e13013f020b04]⟩,⟨2,72535,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13902013f01380136012c0223020c020b02010211]⟩,⟨2,20604,0x110110201100,[.raw 2 0x35d7f5f 19 0x139020b04013f013b0138012c02230201020d]⟩,⟨2,9883,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x226bc,0x110201001011,[.raw 2 0x35fdf75 33 0x13f013d013a0224020b0a0a3705361932142c0525142414221018040d0a0c2d15]⟩,⟨2,36997,0x1001210110100,[.raw 2 0x1f775df 33 0xa3705361932142c0525142414221018040d0a0c2d15013f013d013a0224020b0a]⟩,⟨2,73396,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,45353,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17837.length) := [(3035,0,0),(6323,0,1),(5918,0,2),(6128,0,3),(6641,0,4),(6041,0,5),(6459,0,6),(5706,0,7),(5932,0,8),(6278,0,9),(5434,0,10),(6011,0,11),(5801,0,12),(0x17e3a1,0,36),(2444,1,1),(5155,1,2),(5205,1,3),(4942,1,4),(6590,1,5),(5647,1,6),(6773,1,7),(6412,1,8),(6435,1,9),(6749,1,10),(6022,1,11),(4988,1,12),(2813,2,2),(5554,2,3),(4785,2,4),(6658,2,5),(5436,2,6),(6240,2,7),(6654,2,8),(6266,2,9),(6782,2,10),(6075,2,11),(5639,2,12),(0xc1cff,2,36),(2798,3,3),(5129,3,4),(6467,3,5),(5661,3,6),(6572,3,7),(6380,3,8),(6234,3,9),(6658,3,10),(6087,3,11),(5485,3,12),(2734,4,4),(6468,4,5),(6100,4,6),(6963,4,7),(6068,4,8),(6698,4,9),(6305,4,10),(6032,4,11),(4342,4,12),(2826,5,5),(6058,5,6),(6050,5,7),(5763,5,8),(5670,5,9),(5987,5,10),(6034,5,11),(6788,5,12),(3124,6,6),(6672,6,7),(5848,6,8),(6270,6,9),(6074,6,10),(6055,6,11),(5225,6,12),(2400,7,7),(6044,7,8),(6310,7,9),(5024,7,10),(6023,7,11),(6249,7,12),(2990,8,8),(5637,8,9),(6298,8,10),(6072,8,11),(6871,8,12),(2900,9,9),(5871,9,10),(6071,9,11),(6190,9,12),(2874,10,10),(6064,10,11),(7155,10,12),(0x7832e4,11,11),(6078,11,12),(0x100f8b,11,26),(0x37992,11,33),(0x5bb607,11,36),(0x12add6,11,44),(0x240456,11,45),(0x1853dc,11,46),(0x10441b,11,58),(0x80913,11,61),(2977,12,12),(0x38c2b,12,34),(0x23695b,12,60),(0x10d557,12,62),(10131,13,63),(0x5a62d,14,35),(0x28bc8,15,63),(12254,16,63),(0x460b1,18,34),(0x72dc9,18,35),(53623,18,36),(0x3e936,18,54),(24034,18,60),(89351,18,62),(0x6d9d5,19,63),(36943,22,36),(0x586d1,24,35),(0x1d0f9,25,63),(0x1b992,26,44),(5777,26,54),(39972,31,36),(0x9744b,32,36),(83321,32,63),(0x762be,33,36),(15240,33,44),(0x32301,33,63),(74259,34,40),(0x488c6,34,44),(0xb7714,34,45),(0x25304b,34,47),(0x2191c,35,57),(0x2c7d80,35,58),(0x1acbec,35,63),(0xa771a,36,45),(0x2ec7c1,36,46),(0x49fa4,36,53),(0x27de30,36,58),(0x191f68,36,63),(6395,39,46),(45970,40,53),(12555,41,63),(0xcca4a,44,44),(0x1efa9,44,53),(0xf18e6,44,54),(0x60793,44,62),(0x8abc0,44,63),(0x1a8a8a,45,53),(0x4c306,45,54),(0x4a0b2,45,57),(0xd089c,45,61),(0x1085d9,45,62),(0xa25f9,45,63),(0xbad0a,46,54),(0x75678,46,55),(0x1116fb,46,62),(0x6d987,47,61),(0x2d71e,47,62),(25248,50,61),(0x9165a,53,61),(0x226027,54,63),(20010,56,61),(0x22488,57,61),(0x29635,58,58),(0x1a986,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(179,![9,-40,-30,-28,-40,18,-15,26,12,12,26,0,-35]),(2139,![16,3,13,0,3,-19,-8,40,-19,-19,18,0,9]),(2196,![19,2,-21,-6,34,-8,26,14,-20,12,-25,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t17837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17837

namespace W113Vega13.C00.N17840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x26c875,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x217eba,0x1100102111100,[.raw 2 0x17df55f 12 0x13a012f012c020c08014002]⟩,⟨2,0x6cc030a,0x120100111100,[.raw 2 0x37df55f 14 0x141013e013a0135012c0a012b02]⟩,⟨2,0xab08c3,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013a012f012c020c08]⟩,⟨2,0x17d6c0d,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x6017e5d,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x2adc81,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x9cd8ce4,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x73b709,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x6147187,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x83e5218,0x12011000011,[.raw 2 0x3df5ff5 8 0x140020141020204]⟩,⟨2,0x1acacf8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9afe4e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x242a68,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d020141013b013906]⟩,⟨2,0x4781532,0x21011000011,[.raw 2 0x3f75ff5 14 0x140020141013e013a0132012c0a]⟩,⟨2,0x23bd918,0x110210001111,[.raw 2 0x35f7f55 16 0x13a0135012f0224020b0a0137020c04]⟩,⟨2,0x825288,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x29ef101,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x594cc1c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x1c7d4ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17840.length) := [(65237,0,0),(0x201ef,0,1),(0x201ee,0,2),(0x1fc32,0,3),(0x201df,0,4),(0x1fd36,0,5),(0x20395,0,6),(0x1fe2e,0,7),(0x1fede,0,8),(0x1feba,0,9),(0x1f9ea,0,10),(0x2029a,0,11),(0x200c8,0,12),(65129,1,1),(0x1fddf,1,2),(0x204a3,1,3),(0x1fe94,1,4),(0x1fda7,1,5),(0x1f844,1,6),(0x20423,1,7),(0x1fe65,1,8),(0x1fe6d,1,9),(0x20333,1,10),(0x1ff3b,1,11),(0x1ff3d,1,12),(64378,2,2),(0x1fedc,2,3),(0x1f9d7,2,4),(0x202b9,2,5),(0x1f83f,2,6),(0x200d6,2,7),(0x2000c,2,8),(0x20067,2,9),(0x204d8,2,10),(0x1fb82,2,11),(0x1fc68,2,12),(0x352d6f1f,2,36),(64343,3,3),(0x1fba1,3,4),(0x1fe53,3,5),(0x20043,3,6),(0x1fdf0,3,7),(0x2016d,3,8),(0x2019a,3,9),(0x1fbde,3,10),(0x200a8,3,11),(0x203fc,3,12),(65312,4,4),(0x202be,4,5),(0x1fe44,4,6),(0x1fe85,4,7),(0x1ff45,4,8),(0x1ff52,4,9),(0x1ff05,4,10),(0x1fed7,4,11),(0x1faef,4,12),(65471,5,5),(0x2062f,5,6),(0x1fab3,5,7),(0x1fdc5,5,8),(0x1fdec,5,9),(0x1fbc2,5,10),(0x1fec0,5,11),(0x1fd02,5,12),(64958,6,6),(0x1fe4d,6,7),(0x1fde4,6,8),(0x1fdbc,6,9),(0x20493,6,10),(0x1fa83,6,11),(0x1f683,6,12),(65731,7,7),(0x20041,7,8),(0x1fff0,7,9),(0x1fc64,7,10),(0x202c8,7,11),(0x203e9,7,12),(65340,8,8),(0x1febc,8,9),(0x2003e,8,10),(0x1fee4,8,11),(0x1fff9,8,12),(65340,9,9),(0x20064,9,10),(0x1fede,9,11),(0x1ffdd,9,12),(64826,10,10),(0x2007e,10,11),(0x204e4,10,12),(65639,11,11),(0x1fdd6,11,12),(0x32f3d821,11,44),(0x38d326b,11,56),(0x5233a0ed,11,62),(65692,12,12),(0x110ac177,12,33),(0x436712,13,65),(0x185b1b1,14,65),(0x19bcfa8d,15,36),(0x8207864,15,61),(0x1653c343,17,65),(0xf499de6,18,62),(0x930877e,18,65),(0x66360ec,23,65),(0x71894d17,24,35),(0x63532fa1,24,36),(0x36ad465,24,61),(0x4a2eb4b,25,65),(0x12f5434c,26,36),(0x904d740,26,65),(0x1de66b03,29,36),(0x15b20d1,31,65),(0x34d5ad39,32,36),(0x1afbe48f,33,36),(0x77aeda,33,40),(0x164fe41,33,44),(0x11723650,33,45),(0x622c439,33,59),(0x5ca8935,33,63),(0x77135146,34,36),(0x175a5fa,35,40),(0x478297eb,35,44),(0x1ee65d74,35,46),(0x2eecb066,35,53),(0x752c244,35,65),(0xaf780d3,36,44),(0x1a72476a,36,51),(0x36a9ccf1,36,53),(0x367ccfdb,36,62),(0x1fb2442,40,53),(0x382eae88,44,46),(0x1ba28139,44,56),(0x1166d636,44,58),(0x38d4fc9a,44,61),(0x16381654,45,50),(0xb99c238,45,51),(0x21501e55,45,53),(0xca1551,46,55),(0x6c1bd20,46,59),(0x9edc357,46,60),(0x18389eea,46,62),(0x5fdecdf,47,50),(0x6db028be,47,53),(0x3366a6a,50,61),(0x2ad5c790,51,61),(0x2edaad07,53,54),(0x2b884098,53,59),(0x2ee64229,53,61),(0x126d37bd,54,56),(0x3f13dac,57,61),(0x30ccaa6,58,61),(0x4fcfc246,60,65),(0x3c4d67aa,61,62),(0x4b2f57d0,61,65),(0x1ba036fe,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11b1b6,![17,14,7,19,19,-29,-24,40,-7,-7,-9,37,15]),(0xd1824,![29,-29,-32,39,-12,12,-39,15,-2,-2,40,-21,-30]),(0x32517,![1,-6,-5,6,15,-12,18,-10,2,2,-4,22,-40]),(0x111482,![11,-16,-12,-40,-17,26,-23,2,6,6,7,-6,-6]),(24932,![3,-14,40,36,35,-26,4,18,-15,-15,-9,20,7]),(47913,![19,-17,-24,16,5,15,-40,26,-13,-13,29,0,-16]),(0xc131c,![15,-18,-8,-15,29,25,27,-15,-12,-12,-19,6,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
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
theorem conclusion : AffineWireTree.Solves t17840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17840

namespace W113Vega13.C00.N17843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x4233909e23a30765686,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x9b84fbbe958745becc4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x9866d20e30c0fd2d362,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0xb022c267a72e5c8259c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0x17f2834f7139672cb62c,0x1001020111000,[.raw 2 0x1f7f57f 24 0x14302194219410a2d192c012a01294624141f181b019113]⟩,⟨2,0x44e015e6d6439bb54ce,0x1001010121000,[.raw 2 0x1f7777f 17 0x143021e3205301e2c01290a2416213c0d]⟩,⟨2,0x4dbaed48810a0aa8ee2,0x1101102110000,[.raw 2 0x175f5ff 14 0x137020c020b060141013a012f06]⟩,⟨2,0x46e585c5fad4357c60,0x2101111000,[.raw 2 0x3fdd57f 15 0x13d013a0137013102090132020b04]⟩,⟨2,0xa058a5282645d4a6715,0x1010010201110,[.raw 2 0x1df7f57 27 0x13e020f40053a0f3705361935192c14241e221212020d1e0b3217]⟩,⟨2,0x9aa036480ead7cf9b,0x1110010201110,[.raw 2 0x15f7f57 10 0x13e020b040137020004]⟩,⟨2,0x4331b2469a2d6dd34cc,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x2465d2e5c3d3f53825e,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a02013e01370132020b08]⟩,⟨2,0x1d67174b38634140520,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x25b6ed689f0cf1f7177,0x10010201111,[.raw 2 0x3df7f55 14 0x13e013a012e060137020c020b06]⟩,⟨2,0x374effa2c2214cc952,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x251d5cf9dd0fadaa43b,0x110010201111,[.raw 2 0x35f7f55 14 0x13e013a012e020b080137020c04]⟩,⟨2,0x17ff7f17b163f804cc4,0x1100120111100,[.raw 2 0x17df55f 8 0x13f020c04014002]⟩,⟨2,0x5c6de9c0a31323bb18,0x110210001111,[.raw 2 0x35f7f55 16 0x13d013a01320224020b0a0137020c04]⟩,⟨2,0x5602d02f986485c5954,0x102101110000,[.raw 2 0x37dd5ff 12 0x137020b04013a0132012f06]⟩,⟨2,0x1e150b7a85d494e04c6,0x100101111200,[.raw 2 0x37dd57f 10 0x13a012f012c06013202]⟩,⟨2,0x2a5d509e06069784c18,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x1beedc34de973471fc4,0x12010000111,[.raw 2 0x3df7fd5 8 0x135020131020b04]⟩,⟨2,0x22e7faffd92eba4e170,0x11021000011,[.raw 2 0x3d7dff5 8 0x14002013f020c04]⟩,⟨2,0x27834d945cdfca61318,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013a012f012c020c08]⟩,⟨2,0x538a6f9ad5a0dcdbf86,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2c2f0ab46fd0867932,0x112010000111,[.raw 2 0x35f7fd5 8 0x135020b04013102]⟩,⟨2,0x101a7556984fdec26746,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x9be322a8127051ce48,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040143020204]⟩,⟨2,0x1c19411b48d5a48b64c,0x121101010001,[.raw 2 0x375ddfd 12 0x13a01370132020b08013e02]⟩,⟨2,0xaa825b078b33fdd8722,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x476b28c17080259d7f4,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x55ecf7e089c6dd731aa,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x517effae682653d6794,0x1000110121100,[.raw 2 0x1fd775f 10 0x1430224020206013002]⟩,⟨2,0x9acf3cec960f4cdf212,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17843.length) := [(0x1b404a43901309c63c30,12,19),(0x27bb68c95a6335f50868,12,26),(0x7e86c2b3dca0c1b5274,13,61),(0x257e3f36ea6cbc310eb6,13,67),(0x14e4f6f4796c2d80d2b8,14,14),(0xd940ba37d4654f00c7c,14,64),(0x29cf08af45da30aa778c,14,67),(0xe33057681cebe2b1a80,15,56),(0xf39aa76e58349040864,15,61),(0x2ddb3d6ab9a9eab3a836,17,44),(0xee2e2e95b6bc7dbbd9c,18,34),(0xc19c4203fcd63d610f8,18,35),(0x21692e89462106f1b6e8,18,67),(0x13b579a2c6f010086aa4,19,44),(0x6a7514113811a10ac784,20,36),(0xaa27c30ebe849115c98,22,34),(0x63ededa00a01af64830,22,36),(0xa25b2853f94d5ec1d058,24,35),(0x1da34906d80262053f28,25,50),(0x1974857a41fac37936e0,25,56),(0x300ecfacacb01fd67c5c,26,67),(0x24bb4785ba2ec596688c,29,44),(0xeca52f90a8247566d2a,30,53),(0x240700115e778ea9165e,31,45),(0x3e1edbcf5c140e83b18,31,58),(0x1e12b83404a57a5d8a4,31,65),(0x368316863d3bffdd1318,32,36),(0x2dccb1d99f8c26e8790c,32,61),(0x1c5f9e91fee9f56ae07a,33,66),(0x124c74557e3efeb9f80,34,42),(0xe8d2fd9188912716256,34,46),(0x373e1a7d58b3832c582,35,42),(0x1793426fbfe4d119a37a,35,46),(0x61ceb1435c0720c64fa,36,38),(0x47b248184521faa002e,36,40),(0x1a7282f7a9453014c52,36,42),(0x17953dbdcefef8fccb,38,61),(0xf27c8fa754ec2834d4,39,65),(0x6bbfc1bda27a61ab2d,39,67),(0x17e819ffac5987086c7,40,46),(0x8b38427b6f6df5e642,40,53),(0x29bd2fadf7c15f8965a,40,67),(0x31ab24bcf0c97ed29,41,53),(0x1964623a1280f981a6f,42,46),(0x9b92502ce1a2b807b6,44,55),(0x5ca6408e9de548f76cdf,44,56),(0x147df9bf30d2e9c5ab29,45,53),(0x2c060717eb3e91eb91cb,46,46),(0x3618c41c9cda27f13376,47,62),(0x57a1e603e5be9150244,48,54),(0x38bc026b9d5ea619b38d,50,62),(0x64afe7d8005b36043a6,51,51),(0x140325feed7e741ace5a,51,60),(0xf43c1d50203fbdc2b4e,55,55),(0x359447107a85667cd2dd,57,57),(0x5e9dd447ed6568b4b832,58,58),(0xf1469da34fde1fcfa0f,64,64),(0x14fe910a2c31fbc41d11,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17843

namespace W113Vega13.C00.N17845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfbae97b49ec7497d594e,0x11021000011,[.raw 2 0x3d7dff5 8 0x14002013f020c04]⟩,⟨2,0x1b6510a0c708cb51b8d4,0x11012000011,[.raw 2 0x3d77ff5 12 0x1400201440139012c020c08]⟩,⟨2,0x255545167ee9e9010f32,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201440139012c06]⟩,⟨2,0x1f625ab4598365932af8,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x200e4926cb2c35834e82,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x739a9a8a3ab1a3390822,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201440139012d020c08]⟩,⟨2,0x1bf428b7b4c24d686d48,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x68e41164fd578ec2070,0x101101210001,[.raw 2 0x375ddfd 27 0x53a0f370a35052e052d052c0a240a220812020d140b1917013e02]⟩,⟨2,0x1abe720876c042147d8a,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x492bfdd57e8f10afaea,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x4f1b3e65587e8de81a2,0x110012001111,[.raw 2 0x35f7f55 12 0x1440139012d060137020c04]⟩,⟨2,0x1debee5974cbccca02a8,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a02013e01370132020b08]⟩,⟨2,0x21a2a5515fec82cca99a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x266d184e97b9de03ffae,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201440139012c06]⟩,⟨2,0x3c0a98464c450d1d1a2c,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702014401390132020b08]⟩,⟨2,0x1eb1939e8276f8eee4b0,0x110210001111,[.raw 2 0x35f7f55 16 0x144013901350224020b0a0137020c04]⟩,⟨2,0x5d2e7d4c71fd9245308,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6806ebfe9a67316c0cc8,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x4986b9350af69b63066c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0xfd582b874c3743317c8,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x355575dac60cbed0010,0x100102111100,[.raw 2 0x37df55f 10 0x1440139012c06012b02]⟩,⟨2,0x1a5f73b6e872ffca4f8,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩,⟨2,0x4574c4dce9e327ff14a8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17845.length) := [(0xa9e5ae1cba6af4c42d08,13,68),(0x6de5a71bb4537c34beb8,14,53),(0x8d2fb53f6f1ca293b356,14,68),(0x4caac9c0f895a60aa242,15,53),(0x43c6ea1466c77b3248c8,16,34),(0x62f6ea185182e8e169d2,16,53),(0x54dd0ab783908f49499e,16,56),(0xaa356bcb6074483ccb64,17,44),(0x2fdbb2fbae8c9af8bf8a,17,61),(0x162513ddfc07fa0928710,18,34),(0xd3cf6d6fb87c00c47696,18,51),(0x51a01771709ef252730e,18,55),(0x25f2183897d88f342f23c,20,36),(0x1ed305d86bea463e2eae0,22,36),(0x69e467876ee805ddd936,22,61),(0x1aa5412afc5dbdcb2a30,23,68),(0x2ba01f882ec5a3c6e62cc,24,34),(0x1252981d722bba3b25d70,24,35),(0x198f64120f07132fa600,25,34),(0x883ed3bfb6ad8f2049f2,25,46),(0x1e17fa4bd8fb8459559a0,25,53),(0x271cd783541850a6a8d2,25,56),(0x14a10ec715954f15c96e,25,68),(0x1a0548f35cedc5cb238e8,26,68),(0x5a886231d45884cd605e,27,68),(0xae76775b8bc60b967a8,28,61),(0x8ac23b4dc228242bc958,29,36),(0x16a9613184592ad07b6b2,29,44),(0x1059f5aba797e0f6cbe68,29,65),(0x173a2ab5807bfa0e55dee,29,68),(0x622ba77d016af1b64404,31,51),(0x1cefc468e091583d0ba4,31,62),(0x48a812f725e31e98f2c00,32,36),(0xffaebf2711dbb53e118c,32,61),(0x1225d84b7779220caddc0,33,36),(0x650c853d4fc6ee249508,33,65),(0x1aa392296d57f6d7d72,34,42),(0x1fcbc21fb56ad4a65f52e,34,46),(0x6e62ea351825514d70c02,34,63),(0x9a8bb19b0d68c899f0e,35,39),(0x226a6abfecd36c05019a,35,40),(0x28b8c0b2f9f1cb70bb3a,35,42),(0x1478b51798d4107d09688,35,61),(0xf9db7ef694857e2991a,36,38),(0x3c99adc661044d5185ae,36,41),(0x1736bcc76dcf8a716db6,36,42),(0x1fdd0af0099fad52aee7,38,65),(0x235bca033e310988f31f,38,68),(0xe7b20db2140b4a67dc7,39,53),(0xb567140b962503b7575,39,61),(0x10c6089d244b19691207,39,68),(0x508d25e8f94cf8ede65,40,58),(0xc83258f77fb17939729,40,60),(0xbfc0095b7af809bd8,41,68),(0x2044790df4f37ecb16c65,43,65),(0x4d12853ac0a572a2de72,44,53),(0x5af28a2636168a7d48ec,44,67),(0x44d83889f89a864df41af,45,53),(0x1e21a03f64ec6050c4d44,51,65),(0x2a6317f9a50790536d955,53,63),(0x166eb0441697c9a160d78,55,55),(0x1723ef14b3fa24747f2b2,55,61),(0xb452944887f09685e155,58,58),(0xbcb450a4a716db23608b,58,65),(0x7c0a89ffb38483f5d824,61,61),(0x32f051ee33429c309763,62,67),(0x2612e2b7cae9bb45208e0,63,66),(0x108497cf94163a1e048ef,66,66),(0x157d30e07655369e3cac,67,67)]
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
theorem conclusion : AffineWireTree.Solves t17845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17845

namespace W113Vega13.C00.N17848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,91124,0x11021000011,[.raw 2 0x3d7dff5 8 0x14002013f020c04]⟩,⟨2,96018,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013a012f012c020c08]⟩,⟨2,44109,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1450224040140020b04]⟩,⟨2,15009,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a0132012f0224020b0a013702]⟩,⟨2,903,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,59513,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x31255,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,32625,0x1001010111200,[.raw 2 0x1f7757f 6 0x14502014302]⟩,⟨2,57670,0x1110101001120,[.raw 2 0x15ddf5f 8 0x14602013c022204]⟩,⟨2,16326,0x1010110021,[.raw 2 0x3f775fd 8 0x13c022204014602]⟩,⟨2,1988,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,74525,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,70444,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,95367,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,36824,0x110101000211,[.raw 2 0x35ddff5 6 0x14302014502]⟩,⟨2,51414,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014502]⟩,⟨2,25055,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,29785,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17848.length) := [(3112,0,0),(5362,0,1),(5252,0,2),(5893,0,3),(4602,0,4),(6380,0,5),(6127,0,6),(5692,0,7),(5986,0,8),(5741,0,9),(6222,0,10),(5856,0,11),(4821,0,12),(3136,1,1),(6366,1,2),(5617,1,3),(5374,1,4),(5737,1,5),(6465,1,6),(5012,1,7),(5975,1,8),(5643,1,9),(5628,1,10),(6060,1,11),(5707,1,12),(3459,2,2),(5275,2,3),(6536,2,4),(5079,2,5),(5775,2,6),(5708,2,7),(5496,2,8),(5650,2,9),(5532,2,10),(5850,2,11),(6445,2,12),(2564,3,3),(5719,3,4),(6365,3,5),(5824,3,6),(5321,3,7),(5674,3,8),(6851,3,9),(5133,3,10),(5679,3,11),(6598,3,12),(3289,4,4),(6276,4,5),(6357,4,6),(4338,4,7),(6427,4,8),(5916,4,9),(4912,4,10),(5504,4,11),(5251,4,12),(2728,5,5),(4995,5,6),(6835,5,7),(5556,5,8),(5617,5,9),(6115,5,10),(5553,5,11),(6192,5,12),(2820,6,6),(6455,6,7),(4982,6,8),(6053,6,9),(5773,6,10),(6389,6,11),(6092,6,12),(2460,7,7),(6533,7,8),(5615,7,9),(6020,7,10),(5642,7,11),(4674,7,12),(2698,8,8),(6110,8,9),(5627,8,10),(5630,8,11),(7118,8,12),(2646,9,9),(6021,9,10),(5768,9,11),(4890,9,12),(3050,10,10),(5920,10,11),(5795,10,12),(2878,11,11),(5275,11,12),(0x8ee9a,11,33),(0x31b2b5,11,35),(81548,11,53),(0xee745,11,56),(0x112902,11,65),(0x37bad,11,66),(2989,12,12),(0x42a81,12,33),(0x181667,12,61),(0x171ba3,12,66),(0x246d7,13,65),(0x3f40e,14,61),(0x1e5d4,15,61),(13295,17,36),(55856,17,61),(0x687d9,18,35),(0xc0e08,24,35),(0x8808c,32,36),(0xd8263,34,44),(0x12b1f2,34,61),(0xb8739,34,63),(0x243b32,34,69),(0x46ef99,35,36),(5952,35,39),(0x1615ec,35,53),(0x3da0e,35,56),(69115,35,58),(0x73c99,35,61),(0x125a57,35,64),(0x16058e,35,68),(0x92c95,36,44),(0x3414c0,36,53),(0x1fd668,36,56),(0xa82f2,36,58),(0x1c3272,36,68),(0x1c1f92,36,70),(11745,37,61),(7151,39,61),(0x24893,44,47),(0x36d2d,44,56),(0x267a5,44,61),(0x9c607,45,53),(0x1a579,45,62),(71673,46,60),(0x6bfd0,46,62),(55107,46,68),(0xc2f73,47,53),(0x61c64,47,61),(0x29eee,48,65),(67838,53,54),(0x56f06,53,59),(62209,53,62),(0x5aaa7,53,63),(0x1c227,54,65),(0x74f15,55,61),(47022,58,58),(0x92312,58,62),(40408,58,65),(0x34467,58,68),(0x1b553,61,68),(0x481c6,62,65),(96086,62,66),(0x3e4b6,63,70),(67680,66,70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(456,![16,-17,-31,-5,-40,27,0,2,10,8,10,-2,-9]),(206,![7,-40,13,-4,14,-3,-33,28,-6,-7,22,-8,-8]),(617,![40,31,-9,31,-23,-37,3,32,-29,-6,27,16,10]),(572,![12,4,-16,-38,12,6,-16,14,-26,40,-20,10,39]),(487,![16,-19,-35,32,40,-7,15,-8,-18,32,-14,-5,-39]),(439,![14,21,3,23,36,-40,-20,38,-26,-9,9,5,18]),(441,![25,-40,-35,-6,18,30,-29,27,-4,2,0,-14,-18]),(1559,![12,4,6,-20,-11,-11,15,12,-18,-3,14,17,-40]),(1032,![8,5,-9,-9,2,-12,19,-3,-9,11,0,-40,2]),(125,![1,-15,25,11,-25,-5,-11,11,19,-40,36,-31,-2])]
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
theorem conclusion : AffineWireTree.Solves t17848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17848

namespace W113Vega13.C00.N17849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a0fa,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013a012f012c020c08]⟩,⟨2,37943,0x1010102110,[.raw 2 0x3f777d7 8 0x13d02013a020c04]⟩,⟨2,2569,0x2010101110,[.raw 2 0x3ff7757 14 0x13d02013a01370132020c020b0a]⟩,⟨2,36055,0x112101010001,[.raw 2 0x35dddfd 12 0x13a01370132020b08012f02]⟩,⟨2,96479,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1a7b8,0x1001010110002,[.raw 2 0x1f775ff 12 0x146020c040143013a012f06]⟩,⟨2,44362,0x1011021000011,[.raw 2 0x1d7dff5 6 0x12b02013f02]⟩,⟨2,21829,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,40936,0x1001010121100,[.raw 2 0x1f7775f 8 0x145020130022404]⟩,⟨2,24133,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,2995,0x1002101110000,[.raw 2 0x1fdd5ff 14 0x137020c04013a0135012f020b08]⟩,⟨2,0x1be5d,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,56142,0x1102111000,[.raw 2 0x3f5f57f 15 0x13d013a013701310209012d020c04]⟩,⟨2,1122,0x1000110121100,[.raw 2 0x1fd775f 8 0x145022404013002]⟩,⟨2,16367,0x110210001111,[.raw 2 0x35f7f55 16 0x13a0135012f0224020b0a0137020c04]⟩,⟨2,0x1d8c8,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,74451,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,22004,0x110101001112,[.raw 2 0x35ddf57 12 0x143013a012f060146020c04]⟩,⟨2,6557,0x1110101201110,[.raw 2 0x15ddf57 12 0x143013e0134020c08014602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17849.length) := [(16491,0,0),(32920,0,1),(33043,0,2),(33149,0,3),(33357,0,4),(33129,0,5),(32850,0,6),(32732,0,7),(33004,0,8),(33096,0,9),(32845,0,10),(32936,0,11),(32989,0,12),(16307,1,1),(32615,1,2),(32949,1,3),(32727,1,4),(33539,1,5),(33044,1,6),(33002,1,7),(33084,1,8),(33020,1,9),(33001,1,10),(33014,1,11),(32997,1,12),(16334,2,2),(32876,2,3),(32358,2,4),(33271,2,5),(33119,2,6),(33333,2,7),(32977,2,8),(32870,2,9),(33294,2,10),(33046,2,11),(32966,2,12),(16600,3,3),(33314,3,4),(32885,3,5),(32933,3,6),(32867,3,7),(32931,3,8),(33180,3,9),(32894,3,10),(32907,3,11),(32984,3,12),(0x159a01,3,62),(0x287bd,3,69),(16198,4,4),(33183,4,5),(33201,4,6),(33425,4,7),(32833,4,8),(33130,4,9),(33132,4,10),(32917,4,11),(32982,4,12),(16156,5,5),(33056,5,6),(33107,5,7),(32902,5,8),(32975,5,9),(33014,5,10),(33016,5,11),(32959,5,12),(16475,6,6),(32780,6,7),(33069,6,8),(33032,6,9),(32881,6,10),(32999,6,11),(33003,6,12),(16280,7,7),(33183,7,8),(32927,7,9),(32895,7,10),(33031,7,11),(32969,7,12),(16491,8,8),(32923,8,9),(33047,8,10),(33026,8,11),(33055,8,12),(16582,9,9),(32889,9,10),(32942,9,11),(33008,9,12),(16499,10,10),(33013,10,11),(33002,10,12),(16513,11,11),(33021,11,12),(0x21bd5,11,14),(42867,11,17),(47950,11,26),(0x18e43,11,33),(0x1e40e7,11,35),(59945,11,48),(0x3334f,11,53),(0xb7c57,11,66),(0xd49ea,11,69),(16494,12,12),(0x55d38,12,43),(0x1a5d3,12,50),(0xb8265,12,59),(0x5e341,12,66),(776,14,62),(0x3d672,16,36),(56017,17,35),(0x5f298,17,36),(75883,17,47),(0x19c228,24,35),(75107,24,36),(0x548a7,24,47),(30092,24,62),(49738,29,44),(0x1060de,32,36),(0x2823fa,34,36),(0xf6224,34,47),(0x123759,34,70),(9754,35,38),(45847,35,39),(0x1141b4,35,61),(0x53adb,35,69),(0x8f113,35,70),(43721,36,39),(0x39083,36,50),(0x277798,36,53),(0x238859,36,56),(86788,36,68),(2034,38,47),(10909,38,61),(12218,39,61),(35835,39,70),(12310,40,70),(0x21b28,43,70),(0x2dd42,44,48),(0x4ffb4,44,51),(0xa97ef,44,56),(0x1a091,44,67),(0x37f5d,45,50),(38629,45,53),(0x3c441,47,47),(0x3fe93,47,56),(0xa395b,50,62),(11829,51,54),(0x152960,53,54),(75185,55,61),(0x8fa9d,56,69),(0x43e76,56,70),(0x307f8,57,62),(0x40f18,58,62),(0x2b40e,58,66),(26984,61,68),(0xa0652,62,65),(0x88442,62,70),(0x7ef0e,64,70),(0xc0f62,67,69),(0x779ad,70,70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(586,![11,-21,-33,6,-40,18,12,22,-4,0,12,0,0]),(519,![20,-40,34,27,6,-7,-28,10,-15,-19,30,-9,0]),(2177,![18,26,4,1,-10,-40,12,25,-11,-1,7,0,0]),(754,![31,-6,-35,40,33,-7,-1,-11,-14,34,-20,-14,0])]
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
theorem conclusion : AffineWireTree.Solves t17849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17849

namespace W113Vega13.C00.N17850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x715fa790a105b9c78f0,0x11021000011,[.raw 2 0x3d7dff5 8 0x14002013f020c04]⟩,⟨2,0x26d8681c94868183f22,0x1010012001111,[.raw 2 0x1df7f55 14 0x141013a012f020c080137020b04]⟩,⟨2,0x1957cddfe1d70b19372,0x10012000111,[.raw 2 0x3df7fd5 8 0x141020131020b04]⟩,⟨2,0x42f16d6d0bc037dd15c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4249acde1011f01e94a,0x110201000011,[.raw 2 0x35fdff5 22 0x14502012a01290128012701261421141a461801af11]⟩,⟨2,0x81a30e7f3501d13c0a,0x12010000111,[.raw 2 0x3df7fd5 8 0x135020131020b04]⟩,⟨2,0x204ff7de8e6eff9d94c,0x11001020011,[.raw 2 0x3d7dff5 8 0x13302013f020c04]⟩,⟨2,0x11340e48deb6a9dc03a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1e13dba87fb9553e602,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013a012f012c06]⟩,⟨2,0x1745961fbf325f9ec5c,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x4ec9dabba46e398e0c,0x110201011001,[.raw 2 0x35fdd7d 21 0x13a020f45054405320f2f052c06180213020d0f11]⟩,⟨2,0x83c01cb09939482ff6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x133d76f81b9c4aae416,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xb448c5d988ea60954c,0x112101010001,[.raw 2 0x35dddfd 12 0x13a01370132020b08012f02]⟩,⟨2,0x5aed2e4f83abd1510f8,0x110101000021,[.raw 2 0x35ddffd 10 0x1450201420137012f06]⟩,⟨2,0xab2dbab85fb2392582,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x35bdec39d70ef01156a,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x37eeef2f0efe802ccca,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x562b3156833d705812,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x3c4012bf604835a3f2,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,0x5f84f5f291f9abfb8c6,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x55696484feef7d1628,0x1021010011,[.raw 2 0x3f7ddf5 10 0x13c020139020c020b06]⟩,⟨2,0x21a015633cb72d3a53c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xf8478d2b7ac6d373b8,0x2101111000,[.raw 2 0x3fdd57f 15 0x13d013a0137013102090132020b04]⟩,⟨2,0x72b380cca2c3afcf06,0x100102110100,[.raw 2 0x37df5df 10 0x12c02013a012f012b06]⟩,⟨2,0x2a472c6289e066481d4,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x2328fd6d673eeab76d6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013a012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17850.length) := [(0xe86d9e3fae91f6f17b4,11,26),(0x4125f1bd5d52e6b8c08,13,18),(0xa41ed262416d2ede240,13,65),(0xc0991398322f84e36c0,14,59),(0xd3e1a720e53c118fa7e,14,66),(0xd55364881adcc9c16c,15,58),(0xdc7c1232036157cafe,15,63),(0x640a7421e6b9760e194,15,66),(0x7975b9a64534470a6a8,17,44),(0x1d88a44c10eae8d933a,17,47),(0x107add1d08e46ccfeaac,17,61),(0x168df6a1da9975c7248e,21,69),(0xe04f4554fa14d5f6762,22,62),(0x701bf5d060369b723d8,22,63),(0x97c41b15d68b9a31d24,23,35),(0x268b0e1e2bd081dc126,23,69),(0x58d14f8038dfc5dc2d0,24,35),(0x2421fe3f9bd8db8c6da,25,56),(0x20377af1b02643cf57c8,26,35),(0x1071f1afaca1367448,27,61),(0x2dee5c1110d8f25f360,27,69),(0x334d94e33373db029e2,28,61),(0x8214ae7144de5d12b9c,28,69),(0x2449835347e0e3bbfe4,29,61),(0x15b1d95a5aca33389322,29,69),(0x9198c2e8e4348658456,31,62),(0x92aabc59f2073ee09f8,32,44),(0x89e0198b2f5fff158f4,32,58),(0x5ba2ee80d0f9bbac17c,32,61),(0x76211c196bdb2d9a236,33,58),(0x495771464ef0ecb4ad0,33,62),(0xb54478758ce4fbbef14,33,69),(0x91b83991a4e165dcbee,34,63),(0x7e645f2a4a17678e0a,36,40),(0x5e606edc9d35ed7b2a,38,65),(0xe3abed20271fb0e1fc,38,69),(0x26e23835383068aed2,39,44),(0x682fad561baf2718ff,39,65),(0x587c6b62632bb6,39,69),(0x1864fc658075494c914,40,56),(0x8240b62ad404ea8b58,40,58),(0x122c4126b16896d6dde,40,60),(0x533b7c044ee65210e8,40,65),(0x56774620b3fab1d964,40,66),(0x7959a6e66a21debeb,41,69),(0x51805ce28d41eb1eac,42,61),(0x753c7f89c73ff0300a,42,69),(0x29012fdc044feafae0a0,45,53),(0xc245bc0e86774aa00f8,45,66),(0x55656859b044bede3c,46,61),(0x16417b74660e4907850a,48,59),(0x1884379b283834a478ca,51,59),(0x1ea6d5433ebb7382732d,51,60),(0xc9036b4ae7660e3ef65,53,54),(0x10e9e3fdd3ede4d45e4,53,59),(0x116178bf9208612697d2,53,63),(0x5465fabe153ead23c7a,55,55),(0x1a38546868d38f6aa4ed,56,62),(0x9ef6bb30228e3d5ad38,60,64),(0x24737a3208b685b61bf,61,61),(0x287ba8be0b9b1ceb8697,62,65),(0x1688c17126a87baceb32,63,66),(0x3c33d393c58da9cb7db,64,65),(0x54e184a02a3e3a15358,65,68),(0x149304ae7879ad1cb3cc,68,68)]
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
theorem conclusion : AffineWireTree.Solves t17850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17850

namespace W113Vega13.C00.N17851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x109806467b2,0x120101011001,[.raw 2 0x37ddd7d 30 0x13a022d42463e1e3769322830282f232c01263c220c10060f0e0d018c19]⟩,⟨2,0xbc5c3614f12,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4a475989b1a,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xc828ffa9008,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1f0c0e7d02e,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x5e0ee0beb8e,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0xd112f5938,0x1021010011,[.raw 2 0x3f7ddf5 10 0x13c020139020c020b06]⟩,⟨2,0x10426346022c,0x11021000011,[.raw 2 0x3d7dff5 8 0x14002013f020c04]⟩,⟨2,0x3144e8a4048,0x100120111100,[.raw 2 0x37df55f 6 0x13f02012b02]⟩,⟨2,0x22806164772,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x425866a7576,0x1100120111100,[.raw 2 0x17df55f 8 0x13f020c04014002]⟩,⟨2,0x70cdd19dd18,0x10012000111,[.raw 2 0x3df7fd5 8 0x141020131020b04]⟩,⟨2,0x374ac6cf2ee,0x1010012000111,[.raw 2 0x1df7fd5 8 0x141020c04013402]⟩,⟨2,0xa7df6bfdeee,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x2914b64a942,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x240f61b0e9e,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306014002]⟩,⟨2,0x892e238851c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17851.length) := [(0x20ebae484b84,0,62),(0x21846fc8c4a8,3,62),(0x13d54d53da50,11,17),(0x3a2fb5e00564,11,24),(0x17a0343243f8,11,33),(0x79e7cbc1bba,11,51),(0x1f8e74666b98,12,22),(0x105370843284,12,26),(0x36e98786a860,12,29),(0x2123cd5a78d4,12,33),(0x25145d8d662a,12,51),(0x222989e9035c,14,35),(0x1e9c030d11ba,14,62),(0x2f75344b6210,15,36),(0xf7beb0d324a,15,46),(0x5bcdb489a16,17,61),(0x1c0fc3031508,18,35),(0x18cf114026a,18,62),(0x5a950b72eac,19,66),(0x499cba2e9a0,22,35),(0x1c7c2aa680a2,22,66),(0x2a7ca3761b6,23,58),(0xe7e575c7298,24,34),(0x61e8c2acf064,24,35),(0x8e5f76f8b394,24,36),(0x72d5cce3494,25,66),(0x5b0b4a982294,29,36),(0x7875f71604,29,44),(0x993ec8b0ca2,31,62),(0x608740924e60,32,36),(0xa8eed9b35c6,32,61),(0x9706e362ed6,32,66),(0x1670daddcd20,33,36),(0xe302efbdbac,33,44),(0x252a6a5ec54,33,62),(0x828f953daf3e,34,63),(0x18686fcc7ea6,34,66),(0x3b2729f23b64,35,35),(0xbd9962590ec0,35,56),(0x53382f79164c,35,65),(0x5cd7a333adec,36,44),(0x8ac97c54711e,36,50),(0x1fda10a25f6c,36,53),(0x1fe6c8d8567a,36,65),(0xfa812e0136,40,58),(0x948c275cfb,41,66),(0x36e0ad8b1225,43,65),(0x2c71b7ce0f63,44,48),(0xc326a0979f2,44,54),(0x166524247602,45,50),(0x2d13bcd84da,45,51),(0x2a02ca8c22a5,45,65),(0x294938843be,47,61),(0x35b15c5942b7,47,62),(0x5117542d6b9b,48,54),(0x126a3a39f137,50,54),(0x42f00a6376ed,51,66),(0x22c243e3f9b3,53,54),(0xe57531443d1,53,63),(0x14b964dc0f87,54,54),(0x11653ca2f8cf,56,58),(0x3fbab1df3503,56,59),(0x29acdbb85ab3,56,62),(0x2492e7ed9f10,56,63),(0x39767a1e4b6c,58,58),(0xe33c2a6b482,58,59),(0x26e08280136a,58,65),(0xfc4a385dd93,59,59),(0x801eee621a,59,60),(0x1f4aad6bbc75,61,61),(0x1cd7caaf3f61,62,65),(0x1817686c7685,65,65),(0x4ffe7817d33,65,66),(0x3bd18eff0bd1,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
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
theorem conclusion : AffineWireTree.Solves t17851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17851

namespace W113Vega13.C00.N17852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x6ea2b30172ca36eb18a72,0x1100100121100,[.raw 2 0x17df75f 24 0x14002553c23395533012901260a1f0a160a0f0e0d019113]⟩,⟨2,0x36901f47585e74c2bf92a,0x1100100211100,[.raw 2 0x17dfd5f 31 0x140020f3d2d3a0f391e370a33372e642b01295a231e22101e021d041c7d1b]⟩,⟨2,0x11b5faf31658c826d88e1c,0x1100100112100,[.raw 2 0x17df5df 10 0x14002013d013a012b06]⟩,⟨2,0x421b9a5d412fb83b16270,0x120100111100,[.raw 2 0x37df55f 10 0x1400139013006012b02]⟩,⟨2,0x6fbf9cc58982387f4cd4e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x137020140012d012b020308]⟩,⟨2,0x1dbe7ca14f6a9c8c5de3a8,0x1102111000,[.raw 2 0x3f5f57f 17 0x13d013a0137013102090140012d012b06]⟩,⟨2,0xcb21443694096c387472c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,0x4de180d1ad960b75aac2a,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xcb39b515b3356e3cb66d2,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,0x8044a456e427bd5e6bdcc,0x110101021001,[.raw 2 0x35ddf7d 27 0x13a0219400a3e0a3d0a3b0f370f350532052c02190210060d1917]⟩,⟨2,0x834d083954f05759546c8,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1400137013206012d020304]⟩,⟨2,0x1fbc08f323e5e144bbb76,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x25dbfe96842cc29f9f1388,0x20110101100,[.raw 2 0x3fd775f 10 0x1390201400130012b06]⟩,⟨2,0xaac98af778cd1ee1dbfc,0x11011002011,[.raw 2 0x3d75ff5 10 0x13d013a012b06014002]⟩,⟨2,0x59964e14576ea892d5714,0x11011020011,[.raw 2 0x3d75ff5 24 0x553c23395533012901260a1f0a160a0f0e0d019113014002]⟩,⟨2,0x131036dfb1a3e2e5329eb6,0x11211000011,[.raw 2 0x3d75ff5 39 0x7d3d01af3c193901af3802ac3703c23503c22b01290b280d2706d22401821f781d079d1b014002]⟩,⟨2,0x97ccf2f0eac3e5404e714,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x165929313130923a58252,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401400137012b06]⟩,⟨2,0xe690e6997c3398218a756,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x146e500e25aa1b0827ace,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020132020304]⟩,⟨2,0x41393b554b25fc141c792,0x1110010201111,[.raw 2 0x15f7f55 12 0x13e0138012d020b08013702]⟩,⟨2,0x5ff97b1c81cd6bef5d91a,0x1000110121100,[.raw 2 0x1fd775f 10 0x140013b013906013002]⟩,⟨2,0xdd30995d6a89a8280c5de,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x8041678cad178e29a8ed0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x65c71f9e1e0b8abdf4e28,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xb5e9644a0be9af86d89e,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x21e9eeb2e68c06c9f578,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩,⟨2,0x7ad1a558f831084f5db86,0x1001010120110,[.raw 2 0x1f777d7 27 0x19400a3e0a3d0a3b0f370f350532052c02190210060d1917013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17852.length) := [(0x83d4a57041e3e7629630c,13,14),(0x891ead49e5842bc75de85e,13,59),(0x21f57909288e00de40bddc,14,14),(0x104f9d6b96a37fa4bb4768,14,43),(0xf27164554ae90d769f8dc,14,51),(0x812629f4fccf0dfc797b64,15,36),(0xc254875e4c4985511112,15,56),(0x1a5447e2e7ba55eb6a94c,16,60),(0xfce4621e9ea2ddf88a780,17,64),(0x52d9b0136fedc7b06d24f8,18,55),(0xd2d84ad24b57049282742,18,57),(0x56fd10ed8d0f97c3e1506,19,51),(0x98983b338d9a0bbfa2480,19,60),(0x22efc618185addd61e8e22,20,62),(0x7c7ee3581272b94c8282ac,21,36),(0x2a283d8178a84d5254ccb2,22,60),(0x33e96672df169fa7ee35f8,23,36),(0x3d4c320d6a58c919761f56,23,62),(0xedb898d32f745874807e14,24,35),(0x22b38d8f4e1c526bb77986,24,62),(0x264663738f52508ebaeb3c,25,50),(0x35c39c5111afdee3202e92,25,56),(0x2dfa17c7f7a8f8581f95ca,26,61),(0x20ae9e2e081f94f7a90afc,27,35),(0xb8b04cbdfdbd92c15cc96,28,61),(0xc98c521baf95acfd71bca,29,60),(0x2552aee3297cd89f82c0e4,30,53),(0x153a9e6ec558895e6cd09c,30,61),(0xabab8f364ad9cfc9ff840,31,45),(0xd8a8c4b95f254d9f00304,31,51),(0x13e090c7cb005678dc6aa4,31,53),(0x36ecee7058d1ff8f99b8d0,31,62),(0x1f544e9f3668e9800407bc,32,36),(0x36370e12170c0f8773b4e,32,56),(0x906ed29cb65fb65ad68aa4,33,36),(0x16eeb623265b8e20ebcb0c,33,58),(0x4d67cd803bf6613dc50de,34,40),(0xdc657d86246149800130a,35,40),(0x1600cf41802e3951e5d22,35,42),(0x191a2caa7d7fc9cdddd56,36,38),(0xd981d8a18a4ca715fe82,36,41),(0xd6e029163fe87405760f8,36,42),(0x386b0349484d35d07b7db,38,61),(0x93613acb54063aea5203,38,64),(0x6a16bb76b6b7fb490b6d3,39,51),(0x35fe84df222b3cf2c5db8,39,55),(0xb6428393572654d787ca,39,61),(0x4c45f18bc45d695c05b56,39,64),(0x355ee6a5b43d4c72cba1b,40,53),(0x39bc5ee240c6c138731cb,40,56),(0x2749d5767f9859fdb1da6,40,57),(0xc74a3384ee0f9d682502e,40,58),(0x43660c1707e32a436d0e6,40,61),(0xd02e263c720e78ca86d99,41,53),(0x883aa9752170afc7477f5,41,58),(0xa8d2f349c69c1966a6d92,41,61),(0x44a8f23b5c050c528e946,42,61),(0x37e4cc028cfd4c9e2ff6ec,46,46),(0x4f7e851c29e25eeef97464,46,57),(0x13e566fce99287681fa063,50,62),(0xc66d637abe922aa1a5b43,54,54),(0xbb34ce2a2d15744fef9b8a,55,55),(0x21b97ad1ed0db2e095fa23,56,62),(0x5aec258ba8b11941b016f0,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17852

namespace W113Vega13.C00.N17854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29398305f60,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0139012c06]⟩,⟨2,0x1d79036600,0x100102111100,[.raw 2 0x37df55f 10 0x13f0139012c06012b02]⟩,⟨2,0xfab1394a48,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x18e57409624,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xe041e4dfc9,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013f01390132020b08]⟩,⟨2,0x129e64866d,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x19b3bb181fe,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0xc0fa5b47de,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x10d102e3c76,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x14a4b81600,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x1b88d324cd0,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013902]⟩,⟨2,0xb031a4c43c,0x1112010000111,[.raw 2 0x15f7fd5 15 0x132020b04013d013a013701310209]⟩,⟨2,0x3479d09ac8,0x1112010001111,[.raw 2 0x15f7f55 12 0x13f01390132020b08013702]⟩,⟨2,0x9ecfabcdcc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5d23aa2d20,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17854.length) := [(0x1822f20693c,11,60),(0x236739a705f8,12,34),(0x54deef94c0,12,44),(0x23744f5f986c,12,53),(0x4e7d6136a074,12,60),(0x1d963cd786c,13,63),(0xad833ef720,14,44),(0x69780361104,14,63),(0x1c702f91d0,15,26),(0xcedc30bcea4,15,35),(0x3aade07503a,15,36),(0x2138b5585c0,15,45),(0x34685dd9194,15,50),(0x23211fc9a50,15,53),(0x7467ad9b2d8,15,62),(0x57b924e5f30,15,63),(0x7995c2f4fc,16,35),(0xb3eafe2fd8,16,62),(0x44b0eb34ca2,20,36),(0x1aba867a336,22,36),(0x4bc7cecc330,24,34),(0x60051be8f0,24,36),(0x85bae3b850,24,53),(0x254d9750,24,63),(0x28988a44e8,25,62),(0x2ffa4c7d05c,26,35),(0x45e61c27450,26,36),(0xe5eac4f2a4,26,63),(0x1ad2e0cca88,27,36),(0x27e4eb6b27c,28,35),(0x2876e197c72,28,36),(0x6390786c2c0,29,35),(0x11d7f6f62a86,29,36),(0x23c113faae4,29,61),(0x874ecc02ad8,32,36),(0x366d6cb9888,32,63),(0x31c1ae11818,33,44),(0xe43698407b4,34,35),(0x2d8f9f6e9e0,34,45),(0x610be6d2f70,34,59),(0x1714b0599094,34,62),(0xa8c552b3324,35,46),(0xa457fe5a9e2,35,56),(0x17ff051b828c,35,61),(0xf304782538a,35,62),(0x943b78088e,36,38),(0x26fabfc6f1,36,42),(0x47130a8354,38,53),(0xa6d2f8c72,40,53),(0x6fb51e00da,40,60),(0x1343266f686,43,51),(0x6f0dc06d334,44,44),(0x22d391f8598,44,58),(0x8d79fe049ce,44,62),(0xad88e277cea,44,63),(0x125b8afd7102,45,48),(0x15de734df2b2,45,53),(0x2e5fa846056,45,54),(0x1d42ccfa132,45,60),(0x70b69d8ecbe,50,63),(0x6536fe7f50e,51,55),(0x149e27098894,51,61),(0x18f4d963449e,51,62),(0xbfe95f18192,53,58),(0x67fea40f6b2,53,59),(0x99542c7a02,54,60),(0xe0e9127544,54,62),(0xd88bec33198,55,62),(0xa2784dd58c8,58,58),(0x80a590ae964,58,60),(0x857f442aabe,58,63),(0x76c33b30474,59,59),(0x68206a506f2,60,62),(0x10119e76c5f4,61,61),(0xc39b08c869c,61,62),(0xb17b7a3038e,62,63),(0xdb54b05e840,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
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
theorem conclusion : AffineWireTree.Solves t17854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17854

namespace W113Vega13.C00.N17856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a4837a4fe08229ce,0x11012000011,[.raw 2 0x3d77ff5 21 0x140013f013d013c013a012b020d012c020c020306]⟩,⟨2,0x15cac4c2e7677b04,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3483a1329ebab378,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x1ded968e345c528dc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12f3cbdea6c5f9fa,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xea362e292d10954,0x1001210100110,[.raw 2 0x1f777d7 25 0x53f0f3e053b0f371432192f052c1424021308101e15013a02]⟩,⟨2,0x8bac183b2405ce0e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2c2e5283dbccd1e0,0x1021010011,[.raw 2 0x3f7ddf5 10 0x13c020139020c020b06]⟩,⟨2,0x2014383306e219a6,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x8efceab43d902000,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x1d5e6fef4005d694,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩,⟨2,0x9d01a514e21ebe8a,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0xc138ed321f62f18,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x2abda583bf8b6270,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x1e85af67d68b43ca,0x112111100,[.raw 2 0x3fd755f 12 0x13b0139012c020308014002]⟩,⟨2,0xe1319a01705bdfe,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013a02]⟩,⟨2,0x408b7847f69b812,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩,⟨2,0x352167b5b9d15470,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x6c133e56445a4630,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17856.length) := [(0x4c223599994699774,3,26),(0x8a91bcbff7380fce4,3,33),(0x12d86eec41105d740,4,62),(0x37ccae8377502d624,11,26),(0x6238bec5fe9430108,12,26),(0x1b8259751d3f2cd44,13,45),(0x6fdd692e86971a88,13,60),(0x157c31c2b45f96912,15,45),(0x165525fcc554a30d2,15,58),(0x4577defa4bacf8e10,15,62),(0x27de2996bf35bfa80,16,45),(0x2aa89e830ed12d9e,16,64),(0x166d955fa5adc0ece,17,61),(0x287fb9eb56084b784,17,62),(0x2e974c19c8816b092,17,64),(0x3c7191c4419d1a58,18,35),(0xfdb5334c8a479f10,20,36),(0xfe26132afe109fbc,21,35),(0x2e12dab5bb659e768,21,36),(0x20e9f85d53ba0e60,22,35),(0x4703ad75b5e93c2c8,22,36),(0xdc185cd24d84643c,22,58),(0x183d044740535a1c0,23,35),(0xff5e0df2fb6c25d2,24,62),(0x19884a1ed88ce8e08,25,64),(0x74d65396c6a3cfa68,26,35),(0xdd17b8308ffc17c4,26,45),(0x54457af032e617ca,26,58),(0x527d1efe749adea2,26,64),(0x18f68d501f72ca930,27,61),(0xdcdffd82e6f4546a,28,61),(0xcd46fc767da5b6d3c,29,36),(0xccaa8c11f843834e,29,61),(0x963f72d6b7118cf4,31,58),(0x5408f868977fa715a,33,44),(0x141f033efff0f9488,33,58),(0x2a6f0ad14c8c0f35e,33,64),(0x64f02a051081ca7e,34,45),(0x330d3e80b4184e8a,35,38),(0x5cc353624b00dc52,35,39),(0x159e161fc1862a84,35,40),(0x123c856dfb8cacdc,35,42),(0x121a2c1f830a8db00,36,38),(0x129c7f3f1266835e,36,40),(0x40afe6c7cabde114,36,41),(0x36f7bf26c1c616ac,38,61),(0x3d7b1b63263eae66,38,64),(0xdd177076c9a2e63,39,61),(0x42c0cc602ba064a3,39,64),(0x24ddd76ccaac3e7c,40,53),(0x1b1127593426f14b,40,58),(0x2eabd4f381dd0cb5,40,60),(0x3abc4c65c480d804,41,58),(0x67a03e3982a1e1b3d,44,44),(0x48b81b579609988b,44,51),(0x67a03e3982a1e1b3d,44,56),(0xd9b5ef2fa07b13e0,45,50),(0x1d9f2b02d14596176,45,51),(0x95057845a74ae18f3,45,53),(0x26d20a847f64ac330,46,61),(0x2cf6434750c065365,47,53),(0x123262d61255ffd22,47,62),(0x3bb5943fce1a258c0,48,59),(0xe8348a7ebe48f0edd,48,62),(0x613e08ccd5a336838,51,62),(0x53850bfd690e80db4,53,54),(0x1e57e3cdd8447981c,53,59),(0xdaafddfb47e665a3,54,56),(0x13f2386a02751c8f7,55,61),(0x4f483f4a5c6c88047,59,62),(0x42e53f7ee044e8656,60,60),(0x42f03c8df1bacc7,61,61),(0xdd330c8cc00976e8,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t17856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17856

namespace W113Vega13.C00.N17858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb13af48df56,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x94dbe3a26,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x48e8172bdb2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2b3b4e67f7e,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xab9a33800c,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x4727bcb34ee,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0xa7067488a70,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x583e84908cc,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x7c24d5355e,0x10210101100,[.raw 2 0x3df775f 10 0x13902013e020c020106]⟩,⟨2,0x780553ece20,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x8c9c8f1962,0x100120111100,[.raw 2 0x37df55f 8 0x140020b04012b02]⟩,⟨2,0x119391e32c4,0x1101001210011,[.raw 2 0x177ddf5 12 0x13e0223020c020108013902]⟩,⟨2,0x85eb23900a,0x120111100,[.raw 2 0x3fdf55f 8 0x14002012b020b04]⟩,⟨2,0x841dc93a998,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x26fab8d1e4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0xd29ae8e2f8,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x2cb58cb8f4e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xe4e70ee0d4,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,0x84e55f6f60,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x143cb90cd46,0x100101111200,[.raw 2 0x37dd57f 10 0x13a012f012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17858.length) := [(0x1d56605187b2,3,44),(0x1150ae91bf80,3,65),(0x40f726cd9dc2,11,47),(0xdba531ba2f4,12,14),(0x465a7fbe8f0,12,15),(0x2792aad6d4f4,12,26),(0x39106a5fc9d2,12,44),(0x1221d5d2c18a,12,54),(0xdd5369200d6,13,45),(0x1da180fbac68,15,36),(0x188aac95fc64,15,62),(0xac1654d0914,16,62),(0x8642da37b10,16,63),(0x98ebd1c5e8,17,47),(0x344c57ffb90,17,61),(0xb7209b0a1e0,22,61),(0x498b6fa9ab48,24,35),(0x354e57b985e0,24,36),(0x8df48f50c,26,26),(0x260cab63be14,29,36),(0x395309bd8130,32,36),(0x199e2c200f38,32,61),(0x45e7d9e2430,33,33),(0x1ba46d078c8,33,36),(0x1758619c926e,33,44),(0x7c050ee9676,33,45),(0x1599accc5a82,34,46),(0x30756e3f195c,34,62),(0x4bd99e29ee24,34,65),(0x752f574b167a,35,44),(0x64a969506a82,35,46),(0x28a8d64c69c0,35,56),(0x35b28506580c,35,61),(0x21e6065e845a,35,63),(0x214903b73d2,36,38),(0x4d1735ad7796,36,50),(0x27aa945241ce,36,51),(0x27dcd80d406c,36,56),(0xe3770630,36,58),(0x935e0e2d53,38,61),(0x555d8b023a,40,61),(0x790d676e805,43,63),(0xbbfae7e3dd9,44,47),(0xae9fb97efa1,44,51),(0xc361ea824a0,44,56),(0x706f0bde6792,44,62),(0x3c15d658f0c,45,45),(0x115819f36790,45,50),(0x338d7a53210,45,51),(0xa8272544882,45,59),(0x53f2689fb97,46,64),(0x1ce0e8c25a07,47,47),(0x359f10fcfab4,47,62),(0x2f184162a74f,48,65),(0xd004898bd04,49,62),(0x188a96161a5,50,54),(0x3a4854fb113,50,64),(0x2fddab25aa63,50,65),(0x4eab69e8f6df,51,62),(0x106894c64366,51,65),(0x4fc16139b26,53,60),(0x1101454c01bf,55,55),(0x128e1c67ff8b,55,58),(0x190e1116855e,55,62),(0x96ecf4bbb2f,56,64),(0x1a6cabbc4607,58,58),(0x1a8b37192e7c,58,65),(0x18ca35a13ad9,59,59),(0x2f1a19b1951,61,61),(0xc6ed0bc4cc9,62,64),(0x11b476c62c7b,63,63),(0x2648e4a8f1b7,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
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
theorem conclusion : AffineWireTree.Solves t17858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17858

namespace W113Vega13.C00.N17860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x149463ead7b5c,0x11012000011,[.raw 2 0x3d77ff5 16 0x142013f013c0601420140012c020c08]⟩,⟨2,0x112253d7f08ae,0x11021000011,[.raw 2 0x3d7dff5 14 0x142013f013c060140020c020b06]⟩,⟨2,0x586f4762bd28,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x2923805f42070,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x134858c42afa8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1d2ea21a3f5e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201420140012d020c08]⟩,⟨2,0x1184bb64cf272,0x100102111100,[.raw 2 0x37df55f 10 0x1420140012c06012b02]⟩,⟨2,0x2141fc70a074,0x1100102111100,[.raw 2 0x17df55f 16 0x1420140012c020c080142013f013c06]⟩,⟨2,0x2b809cb1cc18,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x47992ec8e5ba,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x15d302136fc2,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x960cd1b73598,0x1000110121100,[.raw 2 0x1fd775f 8 0x140020c04013002]⟩,⟨2,0xda2dd0049c68,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x8d808fc41d9e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xc572aac7ebc0,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x20118884b7b2,0x1201110000,[.raw 2 0x3f7d5ff 14 0x137020142014001320224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17860.length) := [(0xefae0a7c3a67c,11,26),(0xbc85a1d7fcf74,12,26),(0x3c5914d74d25c,12,33),(0x1dde5d48e8390,13,45),(0x7147709187202,13,62),(0x123227051a6f6,13,66),(0x171bc268d6f44,15,45),(0x415e3efb7aeac,16,45),(0xc80338cdf0a6,16,62),(0x4a7c1900b5100,17,35),(0x3dfeeda26b766,17,61),(0x44461dc523470,17,62),(0x1f04952b331d8,20,66),(0x42ec3a079dad8,21,35),(0x7e40b6166d610,22,36),(0x858ec021b40a,22,58),(0x7f121c9fb8cc,22,66),(0x5b438f99a5650,23,35),(0x183fbf7283e12,24,62),(0xd83afd592714,25,35),(0x2edcb8a6c3338,26,35),(0x31d6124930e4,26,45),(0x65c39aacd3304,26,58),(0xb326d889bc16,26,66),(0x3be5b57311e0,27,61),(0x56ebce54efc8,28,61),(0x13a31fb74f73a0,29,36),(0x29486b738fa0c,29,62),(0x35b99711e3a2,29,66),(0x2d69092cd239a,31,58),(0x4e2d9755748c,31,61),(0x4546058d690,32,35),(0x3e6d186089124,32,36),(0x5bc39f2bda586,32,62),(0x46f4a1067703c,32,66),(0x501f3231fa578,33,35),(0x5d4072a565990,33,36),(0x77d7053e1d33e,33,44),(0x72719e1ad74,33,45),(0x3d5d253278338,33,47),(0x1fe635f67bac,33,58),(0x189ebc4c06f30,33,62),(0x7a1ee75fb92a,33,66),(0x127e3f676bfa44,34,64),(0x1580a6af1668e,36,38),(0x8b2268f9c4c10,36,51),(0x449592677ce38,36,53),(0x3298be992c3e,39,65),(0x6642942d64b8,39,66),(0x422e5edfbb17,40,65),(0x1ba510168aac,41,58),(0xa38c2a59163e7,43,60),(0x3b9b5a2996780,44,65),(0xe7e497a0cac42,45,53),(0x467f74c6c5c1e,46,61),(0x120617ecf8667,47,62),(0x138afb53e441b,47,65),(0x7bea2f0302bf0,48,62),(0x67da2fd9ad976,48,66),(0x3f6356d345dc7,49,62),(0x5523a0b899ea4,49,65),(0x35306b86f103e,51,60),(0x267380e18b2b2,51,66),(0x1debc8ddfd700,53,58),(0x9602ec665e088,53,61),(0x109673837cb80,53,64),(0x191ffb412ce9b,55,60),(0x8345df1af31de,58,58),(0x428771f05b4ce,58,60),(0x52dcf73b41bf6,60,60),(0x3790489a4a222,60,62),(0x3e08034052d71,61,61),(0x9d05e4684b6,62,65),(0x2bcaab0d56bfe,63,63),(0x710488a66307,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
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
theorem conclusion : AffineWireTree.Solves t17860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17860

namespace W113Vega13.C00.N17861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xaeee402,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x11d6f09,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x5bea2dc,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x72e74,0x1001010120110,[.raw 2 0x1f777d7 12 0x1420130012f020c08013a02]⟩,⟨2,0x3990ff9,0x100120111100,[.raw 2 0x37df55f 8 0x140020b04012b02]⟩,⟨2,0x3b761f8,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,0x41e426f,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x4e9d36c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x4cf00ea,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x4e5ab92,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3237709,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2068ba1,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x53ee594,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x480706d,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x79f867,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x58204b,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17861.length) := [(0x2cc68,0,0),(0x59a1a,0,1),(0x59c20,0,2),(0x5a02f,0,3),(0x59d5e,0,4),(0x5a3d5,0,5),(0x59d9b,0,6),(0x5953b,0,7),(0x5a447,0,8),(0x5a339,0,9),(0x59a2f,0,10),(0x5a004,0,11),(0x59fad,0,12),(0x2cc9f,1,1),(0x59cde,1,2),(0x59fed,1,3),(0x59a6a,1,4),(0x5a391,1,5),(0x59907,1,6),(0x598b1,1,7),(0x5a3a5,1,8),(0x5a1d3,1,9),(0x59eaf,1,10),(0x5a030,1,11),(0x59e13,1,12),(0x2cff0,2,2),(0x59fb5,2,3),(0x59a76,2,4),(0x59ef8,2,5),(0x59b1b,2,6),(0x59d23,2,7),(0x59f0c,2,8),(0x59ead,2,9),(0x5a299,2,10),(0x59faa,2,11),(0x59dbd,2,12),(0x251d18f2,2,61),(0x2cedd,3,3),(0x59d1f,3,4),(0x59b75,3,5),(0x59e30,3,6),(0x5a258,3,7),(0x59b4f,3,8),(0x59c4e,3,9),(0x5a232,3,10),(0x3f570e47,3,11),(0x59d64,3,12),(0x2ce27,4,4),(0x5a0a4,4,5),(0x59ad5,4,6),(0x59cb1,4,7),(0x5a0c6,4,8),(0x5a075,4,9),(0x5a0cb,4,10),(0x59bc4,4,11),(0x59d01,4,12),(0x2cbee,5,5),(0x5a21a,5,6),(0x5a70b,5,7),(0x597e8,5,8),(0x599d5,5,9),(0x5a142,5,10),(0x59ae9,5,11),(0x59cd0,5,12),(0x2cb91,6,6),(0x59c9e,6,7),(0x5a1ed,6,8),(0x5a023,6,9),(0x5a16c,6,10),(0x59d65,6,11),(0x59cd1,6,12),(0x2c7e6,7,7),(0x5a6fe,7,8),(0x5a62f,7,9),(0x5974c,7,10),(0x5a237,7,11),(0x5a11a,7,12),(0x2cbd0,8,8),(0x599ac,8,9),(0x5a0e5,8,10),(0x59ac8,8,11),(0x59cbe,8,12),(0x2ccf6,9,9),(0x5a079,9,10),(0x59b8c,9,11),(0x59dbb,9,12),(0x2ca9f,10,10),(0x5a52d,10,11),(0x5a226,10,12),(0x2ce5d,11,11),(0x59ca7,11,12),(0x1f7cdf8c,11,26),(0x44b4c0cc,11,53),(0xd27ffa0,11,56),(0x4e58130e,11,64),(0x414b4e1,11,65),(0x2cebe,12,12),(0xa45911d9,12,34),(0x417f4c0b,12,54),(0x2d93b984,12,60),(0x3046f412,12,65),(0x8cb51a4,12,66),(0x1025b6f7,13,62),(0x28eca966,15,36),(0x8f698f6,15,58),(0x1ee4fcfa,16,62),(0x1b87fff0,18,58),(0x191708bb,24,35),(0x295b5365,24,36),(0x9a613,26,38),(0x2a1a6b,26,39),(0xa078e7,27,58),(0x336d2d23,32,36),(0x877b4e7,32,61),(0x12abdb6c,32,62),(0xa6e55ae,33,58),(0x380cac9,33,66),(0x58e531a1,34,44),(0x6f577316,34,47),(0x4c34efc4,34,58),(0xa72ad7b,35,35),(0x29a54fa3,35,44),(0x725cc517,35,53),(0x62dbfe1d,35,56),(0x4aaff713,35,61),(0xaf015e3,35,64),(0x3f7ab6a2,35,66),(0x22673279,36,50),(0x260d42dd,36,51),(0x6a81f361,36,53),(0x12147053,36,58),(0x2ab71a4,36,62),(0x787a1ec4,36,65),(0x6626554,36,66),(0x2fa5e0,38,65),(0x1aa91e6,39,65),(0x317bce,40,65),(0x3eb6b5a1,44,58),(0x8826d94,44,61),(0x1920dd8f,44,65),(0x1b5d659,45,66),(0x680d734,51,60),(0x45e2d56c,51,62),(0x22baeff9,53,61),(0x3c08a7,55,62),(0xafe70a6,56,58),(0x1de4a90f,56,66),(0x2d21cc78,57,61),(0x7ff4d54,58,58),(0x1ae2d37f,58,64),(0x7aff3e8,60,62),(0x1e1e519,61,61),(0x3ccf0cb,62,65),(0x5251dec1,62,66),(0xc20cc31,64,65),(0xa6b127b,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4a271,![24,-3,0,-11,-8,-14,-19,40,-14,-15,27,-2,-11]),(0xf2c5f,![1,-3,-37,-10,-2,15,-4,-7,15,4,2,-40,-10]),(0x72867,![22,36,0,-18,-5,-40,29,39,-40,-21,40,-32,-18]),(0x49687,![1,13,-6,-14,19,-13,40,-20,-13,35,-39,2,-14]),(0x92be2,![28,31,10,-6,24,-28,25,40,-28,-28,-7,-6,5]),(0x171d86,![9,-6,-12,-5,-16,-6,-23,17,-6,-6,40,-20,-8]),(0x1161b7,![15,-15,-40,-18,28,10,-1,2,10,10,-21,-36,9]),(0x183d6e,![10,5,16,8,-17,-17,-14,25,-17,-17,40,9,8]),(0x289d0,![22,28,-31,-18,2,-10,20,19,-10,-10,3,-40,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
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
theorem conclusion : AffineWireTree.Solves t17861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17861

namespace W113Vega13.C00.N17864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5cf59,0x11012000011,[.raw 2 0x3d77ff5 12 0x13f02013d013a022f012c08]⟩,⟨2,16252,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,30241,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,73116,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x28a04,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,18574,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,4897,0x1001010100112,[.raw 2 0x1f777d7 10 0x13d012f012e06013a02]⟩,⟨2,67642,0x1110012001111,[.raw 2 0x15f7f55 12 0x13d013a022f012d08013702]⟩,⟨2,0x262ab,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d0136012f06013902]⟩,⟨2,61450,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,24332,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17864.length) := [(6983,0,0),(14034,0,1),(14174,0,2),(14214,0,3),(14277,0,4),(14461,0,5),(13989,0,6),(14003,0,7),(14358,0,8),(14323,0,9),(13854,0,10),(13959,0,11),(14420,0,12),(6959,1,1),(13992,1,2),(14304,1,3),(14407,1,4),(14524,1,5),(13898,1,6),(14163,1,7),(14350,1,8),(14287,1,9),(13762,1,10),(13995,1,11),(14486,1,12),(6988,2,2),(14216,2,3),(14361,2,4),(14324,2,5),(13992,2,6),(14299,2,7),(14215,2,8),(14226,2,9),(13940,2,10),(14125,2,11),(14288,2,12),(0x184bbd,2,62),(7054,3,3),(14043,3,4),(14027,3,5),(14311,3,6),(14107,3,7),(14107,3,8),(14128,3,9),(14340,3,10),(14225,3,11),(14004,3,12),(6959,4,4),(13764,4,5),(14498,4,6),(14120,4,7),(14013,4,8),(13994,4,9),(14599,4,10),(14376,4,11),(13795,4,12),(6738,5,5),(14637,5,6),(14402,5,7),(13828,5,8),(13829,5,9),(14914,5,10),(14595,5,11),(13503,5,12),(6839,6,6),(14223,6,7),(14356,6,8),(14390,6,9),(13586,6,10),(13872,6,11),(14629,6,12),(6864,7,7),(14263,7,8),(14295,7,9),(14027,7,10),(13940,7,11),(14343,7,12),(6990,8,8),(13999,8,9),(14508,8,10),(14362,8,11),(13855,8,12),(7001,9,9),(14545,9,10),(14382,9,11),(13872,9,12),(6675,10,10),(13709,10,11),(14886,10,12),(6923,11,11),(14585,11,12),(0x28c650,11,35),(0x211eea,11,36),(0x29d0b,11,51),(0x2b4ab6,11,53),(0x5dcc0,11,60),(6771,12,12),(0x28804f,12,53),(0x1beec,14,36),(0x54a30,14,62),(0x18726,15,46),(0x28b04,15,61),(0x2a842,15,62),(32946,15,63),(0xa8f9c,16,35),(0xf79b2,16,36),(0x356f6,16,45),(0x715c8,16,46),(0x31369,16,62),(0x64f75,17,35),(0xc5286,17,62),(0xf0e0d,18,34),(0x514d7,18,51),(99478,19,62),(0xb65f6,22,36),(82423,24,35),(0x146d92,24,53),(0x7f35d,24,62),(0x42d39,26,61),(0x2ac7c,27,36),(18472,27,62),(69406,29,35),(0xfa6a5,29,36),(0x1ec46,29,44),(0x2f233,32,46),(0x38d0a,33,36),(0x2f768,33,61),(0x410b9,33,62),(0xb4dac,34,44),(0x12c6fa,34,45),(0x27593a,34,60),(28800,35,38),(5786,35,39),(0xdfce4,35,50),(0x1eda0f,35,53),(0x19f66b,35,56),(0x22395,36,38),(24773,36,39),(0x2f09a3,36,50),(0x120884,36,56),(0xf0362,36,58),(6910,39,44),(28348,40,53),(5666,40,60),(0x2f240,43,60),(0x120725,44,44),(0x50629,44,55),(13938,44,58),(0x94231,44,61),(0x5be18,44,62),(0x95696,45,51),(0x358f7f,45,53),(0x6ff9d,45,58),(0x33dde,45,61),(0x10fc2d,45,62),(74801,46,51),(0x10a4d5,46,55),(0xd50c3,46,60),(0x151868,47,53),(28451,51,61),(9406,53,57),(0x1360aa,54,62),(0xe9e97,54,63),(0x27aff,58,58),(0x62199,59,61),(0x41771,59,62),(0xcd50d,60,61),(0x11c122,60,63),(0x22701,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1289,![10,-10,-19,7,13,-6,-17,40,-5,-5,-4,13,-4]),(708,![15,19,9,-8,-21,-37,27,9,-17,-17,40,23,-34])]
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
theorem conclusion : AffineWireTree.Solves t17864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17864

namespace W113Vega13.C00.N17865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xba9688dbe2e108fdfb6e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,0xf85c941b16fc5a78918c,0x1100100121100,[.raw 2 0x17df75f 22 0x13f023c3c3c395533012901260a1f0a1a180d019111]⟩,⟨2,0x59054ae28b68d56a312,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,0xa11979a1efc3a190979c,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x6660013872bdfb1eada,0x2100100111100,[.raw 2 0x37df55f 6 0x13f02012b02]⟩,⟨2,0x82eb3a663129857b80a2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13f0135013106012d02]⟩,⟨2,0x877e9fae2358fe6da04,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013d013a022f012d02220a]⟩,⟨2,0x40f76f580a7e2bc7c3dc,0x120100111100,[.raw 2 0x37df55f 10 0x13f0139013006012b02]⟩,⟨2,0x16bc757ea26bea3045d6,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,0x5effc2f21e1897a7eafa,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x365a06c8ad0bfaf9a6d0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x40c54583ed2153f204c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xac13c676f418c5a740d6,0x11011000211,[.raw 2 0x3d75ff5 10 0x1350131012d06013f02]⟩,⟨2,0x2bfd1066aaba2731b1c0,0x100101111200,[.raw 2 0x37dd57f 10 0x13a012f012c06013202]⟩,⟨2,0x32cf7cd6e6bb342946a4,0x11211000011,[.raw 2 0x3d75ff5 28 0x323c323a193819374b35192e322b012804270196240a1d7d17013f02]⟩,⟨2,0x96a199489a534bd5d8ac,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x79dfaa59cf5847fd34bc,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013d0136012f06]⟩,⟨2,0x2d7cde8d4b98b6cc8e8,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013d0139012f06]⟩,⟨2,0x36d2885de7fcd74f434c,0x1102001011011,[.raw 2 0x17fdd75 15 0x13e02013f0139013702350125020b]⟩,⟨2,0x5a9fc05d040f2f70ea68,0x1101201010011,[.raw 2 0x177ddf5 14 0x13e013701320224020b0a013902]⟩,⟨2,0x46e9dc88234f193372a4,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d0130012f06013902]⟩,⟨2,0x1c14251bf791b090b8f4,0x110012001111,[.raw 2 0x35f7f55 14 0x13a012f012d06013d0137012f06]⟩,⟨2,0x1d8c0265774cfc68840a,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013d0135013406]⟩,⟨2,0x318405a8c5f5747980c4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5785301885379d51143a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x48bda80337af04c8e0b2,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x4aac1cc3351ad94802ea,0x1110010201111,[.raw 2 0x15f7f55 14 0x13d013a022f012d02220a013702]⟩,⟨2,0x138606b55b5d1166b5e0,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x13e023d01370133022f012e0224022302110139020b04]⟩,⟨2,0x3198877270d6c4e7b95e,0x111001020011,[.raw 2 0x357dff5 10 0x13002013f013b013906]⟩,⟨2,0x1164987570a35df7e2ea,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17865.length) := [(0xebb3a124d8787bc80ba,3,39),(0x28c1a7eaa1ee9bd47d0,13,60),(0x3c6ddce504a524142de76,13,62),(0x1b47856d0b3b9410e299c,14,51),(0x401df272022234805b5e,14,62),(0x1bd26af3b658172584caa,15,63),(0x3623a8c9c773b009ff62,16,56),(0x9df1394d29b55c56597c,16,57),(0x191df7cf0996ad9f8f9fe,17,62),(0x83527c739d602916ecd8,18,35),(0x347667165bd3094982e7a,18,51),(0x447bdbfde9720ac7ad44,18,55),(0x1854ef665dc86f0f68c9c,20,36),(0x13b65a8fdcf13c4447ec,22,60),(0x16d1195a91aa2a4b63828,23,63),(0x683e938be4198eb7f1a40,24,35),(0xccfd15592103fc5ea83a,24,47),(0x6fbf73aac53019f229aa,24,63),(0x30067f9cac1a12c66443c,25,53),(0x2ce3c38b68bb816a8c4aa,25,56),(0x5711bc7568620136adb0,25,62),(0x19d0e8024ec6a49f59d2,25,63),(0xa7d663653c88706bb0ee,26,60),(0x1a942f8896d40bdb40f0c,27,35),(0x91ea866413888ddd9cf4,28,36),(0x2e126e425297e7720cbe,28,60),(0xc09a548ea7fa6993b1ca,29,46),(0xcfca933a03417b6da678,29,60),(0x7eb8db85cedc86ee212a,30,46),(0x256227bbab74e1b66f0e,30,53),(0x1f1fd2e1ed2b045f51c8,31,32),(0x27e639310d5c90bc4b210,31,45),(0x1a9f6d0654477e542206,31,51),(0xf8351be25799869b45a8,31,58),(0x1dfa7d25c80e2c779aa94,32,36),(0x61852b7ed6b29779b3918,33,36),(0x61b30424727b8303d1fe,33,45),(0x4139f23cc470eb8861a,33,62),(0x24380f77fa9bce20f51c,34,40),(0x4f328a6d3a46b289d162,35,40),(0x4a2618ac1bcfa69c2ce8,35,42),(0x539c735d77b162f1e3aa,36,38),(0x51d1679a93703b9699fc,36,41),(0x4fb7c7874c90f415b8c8,36,42),(0x1709e630d0cc93e2d651,38,60),(0x122cadfc42a0598b4c35,39,47),(0x5128e4d4b261a2eeab61,39,53),(0x449e409b2775cd5faf0b,39,55),(0x27f32cbfe38a522f798d,39,62),(0x13b218f14cb7bd4952f9,40,51),(0x4ee2f4f0283187f0876,40,53),(0x6328e37ced388b7cf263,40,57),(0x45609147f7c6a874390d,40,58),(0x63b5b1cebf5b779d2db9,40,60),(0x18701cb221b33f7b0027,40,63),(0x353087aab461cf08e74b,41,53),(0x26c8ed69392c7760a99e,41,60),(0x64b5033af53b3524d9da0,43,43),(0x1483c9702e7fa805a9335,46,46),(0xf7c3d8ff7337efcf2671,54,54),(0x7c0ae9c0ad45cecee713c,55,55),(0xe40bd653b7fc9c4d710d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17865

namespace W113Vega13.C00.N17873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xe3beb102a894116e3bc80,0x110101000210,[.raw 2 0x35ddff7 10 0x1450201400138012d06]⟩,⟨2,0x3b724b193de9bece1d2abe,0x1002100111100,[.raw 2 0x1fdf55f 12 0x14501400138060141020b04]⟩,⟨2,0xb1abab27b2a0404c447cd8,0x110101000120,[.raw 2 0x35ddfdf 12 0x14502013b013a012f022208]⟩,⟨2,0x3b198b15dc8d461e3b4b92,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,0x7282c6a4b7cb62d307007c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,0x5d35af4e065df8be57f68e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1450140013806012d02]⟩,⟨2,0x6b0b416d4ddcb5e6a36504,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x2eaf8e6d76868b3c337788,0x120101011001,[.raw 2 0x37ddd7d 29 0x13a0228420540233e193d1e320531372f282202190a15021106105519]⟩,⟨2,0x614d67678bc42c522030c,0x110101021001,[.raw 2 0x35ddf7d 12 0x13a0201450140013b022208]⟩,⟨2,0x413f8a205d29035b6ede2a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12fdea5e5e3f127d4bf3b8,0x112101010001,[.raw 2 0x35dddfd 29 0xf450f42143d143a0a3732350a2c0128041d06180c12140b4119012f02]⟩,⟨2,0x6bcd91a664edacfe96d938,0x120101000110,[.raw 2 0x37ddfd7 34 0x145026940018c3f463d233a018c384635053306284623021a1016020f2a0d01ff1b]⟩,⟨2,0xeb334453b7b103c760ea,0x102101110000,[.raw 2 0x37dd5ff 12 0x137020b04013a0132012f06]⟩,⟨2,0x311ec8d6c7a0c2fc1b75b4,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x419f62c5f235890f732540,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,0xc4d3718b210b5b5700a0e8,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x208db25de34de06a68311a,0x21011000011,[.raw 2 0x3f75ff5 16 0x1410201450140013d013a012f02220c]⟩,⟨2,0xf199f5bf065d215a152ec,0x10012000111,[.raw 2 0x3df7fd5 8 0x143020131020b04]⟩,⟨2,0xd4c1537d669cc31816d04,0x10012001111,[.raw 2 0x3df7f55 16 0x143013a012f06013d0137012f020b08]⟩,⟨2,0x26857d91b621a87444c690,0x12011000011,[.raw 2 0x3df5ff5 12 0x14102014501400138020b08]⟩,⟨2,0xa08456c057adb2780d36a,0x10110201100,[.raw 2 0x3dd7f5f 14 0x139020145013b01380223020b0a]⟩,⟨2,0x3ac04c1857ccb2b93a533e,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d013a022f012c08]⟩,⟨2,0x6c54d642e355dce1ea2f44,0x121011000011,[.raw 2 0x3775ff5 16 0x141020b0401450140013f013d01380a]⟩,⟨2,0x4c2f52f18eac350c26990e,0x112011000011,[.raw 2 0x35f5ff5 12 0x141020b0401450140013806]⟩,⟨2,0x4312c81776e8b1ea86c70e,0x110110201100,[.raw 2 0x35d7f5f 14 0x139020b040145013b0138022308]⟩,⟨2,0x2a605f8be42af11d7a49a,0x111021000011,[.raw 2 0x357dff5 10 0x141020b040140022404]⟩,⟨2,0x33f08f8d82a9e6e04ca48c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xd4037b4aae3a77479be4c,0x1101201010011,[.raw 2 0x177ddf5 12 0x145013b0138020b08013902]⟩,⟨2,0x259878bc1bd57e713f0ce6,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a012f022208014502]⟩,⟨2,0x21f141cde32ab2150189c8,0x1001010120110,[.raw 2 0x1f777d7 12 0x1450140013b022208013a02]⟩,⟨2,0xd5136d7f1a7055d3d6f82,0x1001201010011,[.raw 2 0x1f7ddf5 12 0x145013b0138060139020b04]⟩,⟨2,0x3ebe519eab79be5f461e72,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b0222040145013a012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17873.length) := [(0x61009962c1ad9cd14c7b98,13,35),(0x3885b9f1a85ba8dc815db0,13,61),(0x11dbdea2ccf4c4e11d0bf42,14,61),(0x7b39ac2d854b7fb6df3fd2,14,66),(0x41ab7ea76f1d40729b34d8,15,61),(0xf60c4e2517592042ced9e,16,53),(0x932be0b805dd7676f0145a,16,67),(0x430bda002922365a2c420,17,66),(0x1d6532c88dc1316def072,18,55),(0x1b18467927b2c7019e9a978,18,66),(0x2529e990c7e5b83cd36830,19,69),(0xcbee6e03b7fa3d1fa1814c,22,63),(0x16910a5b33af5a53a74174,22,68),(0xa609af2fd5378cf5896ac0,23,34),(0x872b85df78e84bc8c0c7da,23,56),(0x11946e9c17325059a799eee,23,61),(0x1fcca4626d8c14b6995fd88,24,35),(0x173e822d9fd74edd13c3602,25,56),(0xd254e192de8185abbb2d5c,26,26),(0x36b6aca69da7549cac2ec2,26,61),(0x452352388071e834742e92,26,64),(0x5485cd1500f2b1f851223c,26,68),(0x48f44701919217e32ef49c,27,35),(0x37bb79c3af420130c0b36,27,61),(0x4fbd7bad84b8ff301c8826,29,44),(0x1ffaa2e49fa05542fd1cd00,31,34),(0xdbe891de6d3137e0a9a7ea,31,58),(0x3051dbceb94a0b7ef28636,31,63),(0x191427b9808bbfd54111436,31,66),(0x8a48288fcf1b1a8b3965e4c,32,36),(0x98c77f331e81274f50d088,32,56),(0x1fb63cff97bfc338a33245c,32,68),(0x1046ab40b3a21a76fe96136,33,58),(0x2761d42c071e962bdb372e8,33,61),(0x22a8c190d201606f9eb536,34,38),(0x2b21cf5e182b48c1f95dd4,35,40),(0x5da5a305e59af943f841d6,35,41),(0x15e86ea97af19d4276972d8,35,54),(0xf735553ef23c93391d44a,36,42),(0x226d7c5f5b28bf09841b7b,38,56),(0x1db5f5bf9d63e77ba036f,38,61),(0x65ade452df708720ab0c7,39,63),(0x1ca7fe4db5711a97c52c11,39,69),(0x3bbae441b982e54eef713,40,53),(0x24e00ef2a7b5d79dbee8bb,40,58),(0x16008262fe29b9e306d1bb,40,63),(0x1073ec74503b41ba3afc1b,40,65),(0x1559d5c3c50c9dd2d2eceb,42,61),(0x7912a13e6526ef04db0db3,44,46),(0x5214e85cec14d63107d8a84,44,56),(0x52081e8d7cb7845728e9636,45,53),(0xec36fb9decd2aa8977cc1,48,54),(0x272b2d58a717a831ad5194b,55,55),(0xc99ba22b6aaad3726a78e8,55,69),(0x24a5ec0de47f0aa451d53c2,59,66),(0xd76224cc75e4e75d1ff14c,60,66),(0x2810ca1975f7560da825171,62,62),(0x287b97b8954702be004cfe5,65,65),(0x8b7840d961a11954fec750,68,68),(0x1a26ccf06a52ef40bfe3846,69,69)]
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
theorem conclusion : AffineWireTree.Solves t17873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17873

namespace W113Vega13.C00.N17874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1c829,0x1001010121001,[.raw 2 0x1f7777d 23 0x14502054314420a320a2c1e2404210218021102101913]⟩,⟨2,0x1f49b,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,27170,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,75961,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,56,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,73113,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,3467,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,45218,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x25d07,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,53671,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,22038,0x110210001111,[.raw 2 0x35f7f55 16 0x144013a0132022408013d0137012f06]⟩,⟨2,0x1bac7,0x11021000011,[.raw 2 0x3d7dff5 10 0x1410201400224020b06]⟩,⟨2,51868,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d013a022f012c08]⟩,⟨2,11655,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,19992,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,69387,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1400224040141020b04]⟩,⟨2,29828,0x1010010201111,[.raw 2 0x1df7f55 16 0x13f013d0138012f012d0a0137020b04]⟩,⟨2,3407,0x1110010201111,[.raw 2 0x15f7f55 16 0x13f013d0138012f012d020b0c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17874.length) := [(5576,0,0),(10496,0,1),(10226,0,2),(10591,0,3),(10944,0,4),(10308,0,5),(9623,0,6),(10882,0,7),(10245,0,8),(10266,0,9),(9912,0,10),(9723,0,11),(11368,0,12),(0xe9229,0,61),(5722,1,1),(10218,1,2),(10377,1,3),(10992,1,4),(9804,1,5),(10077,1,6),(10678,1,7),(9942,1,8),(10005,1,9),(10500,1,10),(11345,1,11),(9334,1,12),(0x1893d7,1,61),(6224,2,2),(10429,2,3),(11034,2,4),(9912,2,5),(10525,2,6),(9276,2,7),(10364,2,8),(10373,2,9),(9878,2,10),(10103,2,11),(10836,2,12),(0x63f462,2,36),(5221,3,3),(10645,3,4),(10341,3,5),(10064,3,6),(10439,3,7),(10389,3,8),(10350,3,9),(10157,3,10),(9986,3,11),(10911,3,12),(0xd7199,3,61),(5718,4,4),(9716,4,5),(9851,4,6),(10468,4,7),(10031,4,8),(9958,4,9),(10020,4,10),(10911,4,11),(10102,4,12),(5380,5,5),(10604,5,6),(10491,5,7),(10513,5,8),(10548,5,9),(10504,5,10),(10144,5,11),(10520,5,12),(5437,6,6),(9789,6,7),(10625,6,8),(10631,6,9),(10581,6,10),(10105,6,11),(10390,6,12),(5584,7,7),(10274,7,8),(10314,7,9),(10316,7,10),(10065,7,11),(10800,7,12),(5240,8,8),(10397,8,9),(10474,8,10),(10471,8,11),(10136,8,12),(5227,9,9),(10419,9,10),(10448,9,11),(10172,9,12),(5328,10,10),(10430,10,11),(10079,10,12),(4940,11,11),(10866,11,12),(0x82537,11,26),(0x76720,11,33),(0x12b356,11,45),(0x655e3,11,68),(5002,12,12),(0x110187,12,26),(16834,12,33),(0x7ba1c,12,53),(81426,12,63),(0x504bd,16,36),(14519,17,35),(0x69fe4,17,36),(0x1e4c2,18,44),(0x64434,18,66),(0x3a580,20,36),(0x51011,24,35),(0x6939a,24,36),(0x2c0ea,26,68),(0x4bb99,33,36),(87215,33,47),(83458,33,63),(0x385a6,33,66),(0x2fde2,34,36),(0x81e31,34,44),(0x36101,34,62),(72828,35,39),(0x19c13a,35,53),(0xc0729,35,56),(0xc92dd,35,62),(0x420e2,36,44),(0x3336f2,36,56),(0x78a12,36,57),(91556,36,62),(0x270dbd,36,63),(18330,39,66),(0x5ddd0,44,46),(0x156c70,44,56),(0x159689,44,66),(0xe6194,45,53),(0x118841,45,61),(0x9fa47,46,60),(0x6c9c0,46,62),(26445,46,64),(0x179eda,47,53),(0x7662d,47,63),(0x115d11,47,66),(68377,48,61),(82487,50,63),(16983,50,68),(0x22247,53,67),(0x362b4,53,69),(38778,54,61),(16503,56,60),(0x1ac058,56,66),(0x11e742,56,69),(0x19f350,58,67),(0x525cf,58,69),(0xcab18,60,67),(0x4db58,61,67),(12432,61,68),(0x80773,63,68),(0xa0990,64,68),(0xd589f,66,67),(0x5b510,69,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4776,![2,2,3,1,4,-2,-2,0,-1,-1,-2,1,0]),(472,![18,22,34,8,40,-23,-18,-3,-11,-11,-15,8,4]),(1266,![17,18,-40,3,7,0,-19,30,-6,-6,2,4,-1]),(25286,![0,1,-1,4,0,-2,3,0,-1,-1,1,-1,1]),(230,![21,-22,10,14,-12,0,9,12,-9,-9,1,37,-40]),(412,![36,-40,9,16,-7,13,-9,15,1,1,-18,-22,33])]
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
theorem conclusion : AffineWireTree.Solves t17874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17874

namespace W113Vega13.C00.N17876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0xeff35c398d978606589f78,0x110101000120,[.raw 2 0x35ddfdf 12 0x14502013f013b0138020b08]⟩,⟨2,0xd57d6f0684d849159d6176,0x110102000110,[.raw 2 0x35dffd7 29 0x145020544144314400a3c0a3b0f3a192f01280a241e2302170a123219]⟩,⟨2,0xed2a53177bb30c71c23e8e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,0x486a561b11a1cbb0db31a,0x10011000211,[.raw 2 0x3df5ff5 12 0x14302014501400138020b08]⟩,⟨2,0x61bdf843162e615fe7547a,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,0x5005e7b095c5676e2fc5ce,0x10012000111,[.raw 2 0x3df7fd5 8 0x143020131020b04]⟩,⟨2,0x1e9d8437197c520da1f1a,0x10012001111,[.raw 2 0x3df7f55 16 0x143013a012f06013d0137012f020b08]⟩,⟨2,0x93a0a9b18c401564e639fe,0x121011000011,[.raw 2 0x3775ff5 16 0x141020b0401450140013f013d01380a]⟩,⟨2,0x21184d174ebcaa1f067cb8,0x12011000011,[.raw 2 0x3df5ff5 12 0x14102014501400138020b08]⟩,⟨2,0x6822d3faebb5e35bd17c84,0x11021000011,[.raw 2 0x3d7dff5 10 0x1410201400224020b06]⟩,⟨2,0xc90876fba2e10872a72738,0x112011000011,[.raw 2 0x35f5ff5 12 0x141020b0401450140013806]⟩,⟨2,0xd31e5e53c9d46049230e4,0x111021000011,[.raw 2 0x357dff5 10 0x141020b040140022404]⟩,⟨2,0x10800cf42c838044f96be,0x120101000110,[.raw 2 0x37ddfd7 29 0x145020f442840233f193a23380f350532022814231e220816100d5a19]⟩,⟨2,0x96f9d9b127f721eaad2a56,0x1001010111201,[.raw 2 0x1f7757d 10 0x1400138012d06014502]⟩,⟨2,0x36b88c5527b19f91ed0788,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b0222040145013a012f06]⟩,⟨2,0x333aa5acbf69101dcd029e,0x10101010201,[.raw 2 0x3ddddfd 23 0x145014401430140013a01380135012c0211012f020b04]⟩,⟨2,0x372daef0e1c8dedc45673a,0x120101011001,[.raw 2 0x37ddd7d 28 0x13a0232445f422d40323e3232642f022a0a235a221015121001be17]⟩,⟨2,0x5163564776804a70313578,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x9d34c35dd06a65f7587ee6,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x9a6e7302b018adb92830e,0x112101010001,[.raw 2 0x35dddfd 29 0xf450f42143d143a0a3732350a2c0128041d06180c12140b4119012f02]⟩,⟨2,0x3596c2179ce5aed06a417e,0x110101021001,[.raw 2 0x35ddf7d 12 0x13a0201450140013b022208]⟩,⟨2,0xa23602c3f6e0c8ba69b012,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1450140013806012d02]⟩,⟨2,0x74869ce0826d7755d8c7be,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,0x339ac52e9ef586c8816d4e,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x494b0b70fd36a7c416ad30,0x1000102111100,[.raw 2 0x1fdf55f 14 0x144013a022f012c080141020b04]⟩,⟨2,0x437c832617cee70d4ed18,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13b0201450140013a022208]⟩,⟨2,0x835e067461dec804f04426,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x21e5ce152a7e6973af089c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0139012f06013002]⟩,⟨2,0x45a58a191ceee7b5763fe0,0x10110201100,[.raw 2 0x3dd7f5f 14 0x139020145013b01380223020b0a]⟩,⟨2,0x399e8bee4279db9b7c4a5c,0x110110201100,[.raw 2 0x35d7f5f 14 0x139020b040145013b0138022308]⟩,⟨2,0x4db55d454bd8381a2f6642,0x120110101100,[.raw 2 0x37d775f 12 0x139020b0401440130012f06]⟩,⟨2,0x5495a0a9df97b1a692370a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x12ecf6ef719baa52400fc,0x21001010011,[.raw 2 0x3f7ddf5 12 0x13302013d0139012f020b08]⟩,⟨2,0x39ab5eb77f292a07ec6a1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x375aa070384520c6e02718,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x145013b01380223080139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17876.length) := [(0x2905861b50410df6e4b064,13,68),(0x2df3d7debb8a658f7039a70,14,61),(0x281a0234636cb1b678a8ce,14,66),(0x1acfda3cffbc6b7e8dbb5f0,15,56),(0x6025b3032d9151f3504f34,16,68),(0x10c2a33721e4644ff82cf64,17,36),(0x155e45f1463db3f5cd9991c,17,66),(0x1228ebaee39532277c25b10,18,55),(0x247897c74a6e576efbbacb8,18,66),(0x695535f94a75f3c1b4552e,19,68),(0x3ba9b5045057d8bdbbd6ae,19,69),(0x5b174588974cf7454efa1e,22,63),(0xe02c28aef810f1f9be59d2,23,68),(0x240b32e5ecb61e3a57bed80,24,35),(0x37388c43383e09c560f08ae,25,56),(0x1c67c48ed8e4b4f14804bfe,25,66),(0x12c57fda6b458aec5b4acc0,26,26),(0x26681ee3a8e533708f4d0c4,29,35),(0xe7b8339cd88f876935fd44,29,67),(0x1837a7ccbbb0fb544707f54,31,34),(0x3a54e32a540b39fbf26a8,31,58),(0x4a2d47263e71627e3b7ec42,31,61),(0x29779fad9c1906481f51372,31,63),(0x2a5d12edcf90798ad2ddfae,31,66),(0xb645a33be9616f1a43f998c,32,36),(0xa19bcd106e0386e652b78,33,33),(0x7d722fb68161d3350518d0,33,36),(0x16b8ac262b00816bf122f00,33,58),(0x1c7c80eda7ab20633fc1076,33,61),(0x6c718b33af5e00a197c756,34,38),(0x1bd1ada065fdf286dfb2b2,34,40),(0x32d7588720eee9f226b320,35,40),(0x8c49708889f9b254659a4a,35,41),(0xd9b51b40f13af73cfb13a,36,42),(0x183c8ef3ff8eafab12be6b,38,56),(0x14b9c18cad10b03f96bd5f,39,47),(0x2601779c6f832099be53fe,39,63),(0xbf78e2a13bbddce969b0,39,66),(0x4f57b2555a6e297407ea4,39,68),(0x42e8ed3f62e9d170879853,39,69),(0x2648e13e1aaffdde786c4d,40,56),(0x4463bdd22eecf163e078ad,40,58),(0x69c7adb18fb05d5039fa9,40,63),(0x263ad8581ff4c984da95f5,40,65),(0x6673bb5d97d4702ad138f,41,68),(0x25270a780349a6a1aea7f69,44,46),(0x90eac412c5ffdf1d02bf1be,44,56),(0x27a9a1a0a5e830df3255715,44,69),(0x5f16615ebf7dc6e09956d5c,45,53),(0x1b2fc1c8a1f44091851333b,48,54),(0x38c908191881fe2c9e06bdb,55,55),(0x27d4f71318e46ffabcff01b,59,68),(0x473b15de52741c1a0454fc,60,66),(0x474ee86120bd00d6a491643,62,62),(0x4a4c152d1d5dce914c95448,65,65),(0x1641cc2cf9899c1c55f334f,68,68),(0x31b47d7b9de13617070aacf,69,69)]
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
theorem conclusion : AffineWireTree.Solves t17876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17876

namespace W113Vega13.C00.N17877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x26a30,0x1001010121001,[.raw 2 0x1f7777d 25 0x14502054414420a32052f0f2c14240421021f021802101915]⟩,⟨2,3489,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,52727,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,0x1ebeb,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,87931,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,8327,0x1101210000,[.raw 2 0x3f5ddff 16 0x13702013f013d0138012f012d020b0c]⟩,⟨2,20869,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1400224040141020b04]⟩,⟨2,0x1a5be,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,38469,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,29829,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,32847,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,91544,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,77379,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,6059,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,3065,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x1e020,0x11021000011,[.raw 2 0x3d7dff5 10 0x1410201400224020b06]⟩,⟨2,32400,0x1010010201111,[.raw 2 0x1df7f55 16 0x13f013d0138012f012d0a0137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17877.length) := [(6971,0,0),(11782,0,1),(12256,0,2),(12691,0,3),(12859,0,4),(12353,0,5),(12248,0,6),(13095,0,7),(12245,0,8),(12203,0,9),(11287,0,10),(12981,0,11),(12321,0,12),(7244,1,1),(12164,1,2),(12111,1,3),(12445,1,4),(11123,1,5),(12208,1,6),(12799,1,7),(11901,1,8),(11917,1,9),(13343,1,10),(11669,1,11),(12271,1,12),(6611,1,68),(7123,2,2),(12001,2,3),(12961,2,4),(11868,2,5),(12394,2,6),(11409,2,7),(12293,2,8),(12284,2,9),(12261,2,10),(12367,2,11),(12201,2,12),(7360,3,3),(12696,3,4),(12143,3,5),(13127,3,6),(12438,3,7),(12061,3,8),(12050,3,9),(11858,3,10),(12638,3,11),(12958,3,12),(0xacb87,3,36),(0x2109b5,3,68),(0x931b9,3,69),(6803,4,4),(12235,4,5),(11449,4,6),(12150,4,7),(12228,4,8),(12209,4,9),(11912,4,10),(12594,4,11),(12794,4,12),(6788,5,5),(11867,5,6),(12125,5,7),(12852,5,8),(12863,5,9),(11944,5,10),(12630,5,11),(12573,5,12),(7006,6,6),(12459,6,7),(12111,6,8),(12141,6,9),(12493,6,10),(12268,6,11),(11961,6,12),(6679,7,7),(12166,7,8),(12199,7,9),(12212,7,10),(12402,7,11),(12234,7,12),(6284,8,8),(12576,8,9),(12304,8,10),(12425,8,11),(12404,8,12),(6310,9,9),(12306,9,10),(12416,9,11),(12403,9,12),(6646,10,10),(11793,10,11),(12194,10,12),(6352,11,11),(12452,11,12),(0x1ac5e9,11,26),(0xd2e2f,11,44),(0x18945,11,53),(0x99e02,11,69),(6411,12,12),(0x58e85,17,66),(78069,18,62),(0xed2a0,18,66),(0x31c20,18,68),(0xcb4c9,24,35),(0x5d1a9,26,36),(0x407cd,26,47),(0x5950c,28,36),(25777,29,44),(0xd7463,32,36),(0x99373,33,36),(98755,33,44),(98174,33,61),(0x44e9d,33,66),(0x202be,34,36),(31147,34,39),(0xa614c,34,47),(77573,35,39),(0x10b393,35,53),(0xbd03a,35,56),(76504,35,58),(0x2890f,35,62),(0x94ab8,36,44),(0xda30c,36,46),(0x9de2e,36,52),(0x18fe9b,36,56),(0x10609f,36,57),(0x1a496,36,58),(21449,39,44),(0x1f9ba,44,46),(0x344f6,44,53),(0x145fc1,44,56),(0x470b5,44,66),(0x156e40,45,53),(0x46c81,45,61),(0x35b8c,46,54),(0x2eb4f,46,55),(0x43c7a,46,60),(0x78a4c,46,64),(0xb3aed,46,66),(0xf654b,46,68),(0x5c013,46,69),(32652,47,47),(0xd6725,47,56),(23394,47,63),(0x3e174,47,68),(0x239fb,51,68),(0x3b22a,53,66),(82746,54,58),(17306,54,68),(85122,56,62),(0xa4023,56,68),(0x227e4,56,69),(21340,58,61),(0x5e952,58,63),(0x47ee3,58,69),(0xd2990,59,68),(0xc17f2,61,61),(64311,65,69),(0xfff3e,66,67),(0x8495b,69,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![12,18,37,4,40,-22,-23,-9,-9,-9,-7,2,8]),(400,![23,21,-39,-25,10,7,-40,33,1,1,-3,1,3]),(761,![16,16,-18,40,0,-20,23,20,-13,-13,-4,1,3]),(1104,![40,-9,24,-39,-16,-20,27,21,-6,-6,-13,8,-34]),(1121,![27,-40,-2,19,12,22,-6,-1,6,6,-30,19,9])]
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
theorem conclusion : AffineWireTree.Solves t17877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17877

namespace W113Vega13.C00.N17878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,28324,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,64037,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x23254,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,60562,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x1afad,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,24584,0x21011000011,[.raw 2 0x3f75ff5 12 0x141020143013f013d020208]⟩,⟨2,0x292dc,0x12011000011,[.raw 2 0x3df5ff5 8 0x141020143020204]⟩,⟨2,16809,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d013a022f012c08]⟩,⟨2,38581,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,34376,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,11848,0x1001010100112,[.raw 2 0x1f777d7 10 0x13d012f012e06013a02]⟩,⟨2,83290,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,40360,0x110210001111,[.raw 2 0x35f7f55 18 0x13a0135012f0224020b0a013d0137012f06]⟩,⟨2,0x29547,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,4809,0x1010010201111,[.raw 2 0x1df7f55 14 0x13f013d012f0200080137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17878.length) := [(2102,0,0),(7415,0,1),(7005,0,2),(6080,0,3),(4809,0,4),(4434,0,5),(6000,0,6),(5628,0,7),(5919,0,8),(5918,0,9),(6610,0,10),(4632,0,11),(5511,0,12),(1963,1,1),(4372,1,2),(5371,1,3),(5994,1,4),(7449,1,5),(5261,1,6),(5695,1,7),(5566,1,8),(5637,1,9),(5703,1,10),(6377,1,11),(5974,1,12),(1134,2,2),(4489,2,3),(6260,2,4),(6729,2,5),(5421,2,6),(5147,2,7),(6486,2,8),(6601,2,9),(6147,2,10),(4651,2,11),(5796,2,12),(2594,3,3),(5837,3,4),(5862,3,5),(5800,3,6),(5186,3,7),(6155,3,8),(6116,3,9),(6322,3,10),(4934,3,11),(6401,3,12),(0x18feff,3,61),(0x423c99,3,67),(1977,4,4),(6793,4,5),(5635,4,6),(5291,4,7),(5860,4,8),(5869,4,9),(6527,4,10),(5347,4,11),(3424,4,12),(1946,5,5),(6758,5,6),(5800,5,7),(6063,5,8),(5990,5,9),(4784,5,10),(5606,5,11),(6167,5,12),(2762,6,6),(6078,6,7),(5776,6,8),(5747,6,9),(5300,6,10),(6494,6,11),(4295,6,12),(2309,7,7),(6048,7,8),(6031,7,9),(6656,7,10),(4466,7,11),(6369,7,12),(2752,8,8),(5422,8,9),(5402,8,10),(6654,8,11),(5641,8,12),(2694,9,9),(5337,9,10),(6601,9,11),(5580,9,12),(2969,10,10),(6228,10,11),(7895,10,12),(2001,11,11),(4933,11,12),(0x4f150,11,56),(2060,12,12),(31496,14,66),(0x32975,18,61),(0x3a899,18,63),(0x2cf30,18,66),(55623,18,67),(0x95ace,24,35),(0x9f407,24,36),(0x65001,26,45),(0x8fdfa,26,47),(87725,26,54),(18981,26,60),(0x801f9,31,61),(0xb1273,31,63),(37525,32,36),(0x8ebae,33,36),(5279,33,40),(0x551f5,33,45),(98234,33,54),(94182,33,59),(89040,33,60),(0x1be80,33,61),(0x25fabd,35,53),(0xe7420,35,60),(0x23edf5,35,62),(0x12ef08,35,67),(2129,36,42),(0x2256d3,36,44),(0x21ab21,36,50),(0xc7c87,36,51),(98669,36,53),(0x153529,36,56),(0x44f97,36,62),(0x21c7d5,36,63),(0x225b32,36,67),(11225,39,53),(25030,40,46),(1551,40,53),(0x30197,43,66),(0x8584d,44,46),(0x31e8d,44,47),(0x63909,44,56),(94128,44,65),(0x129735,44,67),(0x38c8c,45,53),(0x1ff91,46,61),(0x3c0af,46,63),(0x21d57,46,64),(0xb9417,46,67),(0x134305,47,53),(0xaf52f,47,61),(0x9c95f,47,63),(0xdc43b,47,66),(0x10ddaf,47,67),(0x18b3fc,53,60),(4554,56,63),(0x459a1,56,67),(60850,57,63),(0x3bad9,60,61),(0x5c8fa,60,63),(0x15ba3f,60,67),(0x4607d,61,65),(0x504bb,61,66),(0x3d2f3,62,63),(99144,62,66),(0x93575,63,67),(68638,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(494,![31,-14,-33,10,-4,2,-40,38,-3,-3,19,5,-6]),(59250,![2,-2,-1,2,2,2,2,-1,-1,-1,-1,-4,-3]),(786,![3,12,40,20,25,-24,2,27,-14,-14,-25,35,25]),(941,![24,-3,-15,15,-14,-17,-39,32,-6,-6,40,-11,25]),(1662,![5,11,6,-40,-14,1,-1,9,-2,-2,0,8,7]),(369,![19,-28,14,8,-17,40,-11,2,-14,-14,1,28,-16]),(933,![33,-31,-36,-17,37,11,8,-11,3,3,-18,8,40])]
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
theorem conclusion : AffineWireTree.Solves t17878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17878

namespace W113Vega13.C00.N17880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x3e7503682ba8bed00b07a,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d013a022f012c08]⟩,⟨2,0x18391d70f42e14044cd04,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x2c88003b999544c13890,0x11021000011,[.raw 2 0x3d7dff5 10 0x1410201400224020b06]⟩,⟨2,0x2c863270f1940db239a8e,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x28695991d498d4d3210e,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,0x37f4bb3af2ebf4199bd00,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xf71a794a3e38cce8b876,0x111021000011,[.raw 2 0x357dff5 10 0x141020b040140022404]⟩,⟨2,0xfdadb8202089543ee376,0x112101010001,[.raw 2 0x35dddfd 10 0x13d0135013406012f02]⟩,⟨2,0xd993664a57cf08ccb714,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x516fb04c9ce15c92f342,0x1001010101210,[.raw 2 0x1f77777 25 0x12f0205420540193d0f3a1e35192c042102200211020e2d15]⟩,⟨2,0x15de6512a8fd221b2b470,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8970ce2333489e3b082,0x12010000111,[.raw 2 0x3df7fd5 10 0x13502013d0134012f06]⟩,⟨2,0x4b1d468b52fd5dde1852,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2672be50c80ffba57b5c,0x110012001111,[.raw 2 0x35f7f55 29 0x1443054205400535052f0a2d042102200211020e1e15013d0137012f06]⟩,⟨2,0x4ebb17079efc9f0876e,0x1012010001111,[.raw 2 0x1df7f55 12 0x13a0132012f060137020b04]⟩,⟨2,0x5bc3a05f42c3bb140760,0x1112010001111,[.raw 2 0x15f7f55 12 0x13a0132012f020b08013702]⟩,⟨2,0x33c786c4f7c6f1b16ac5c,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x10df4df81d1ecee0c7e1c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0139012f06013002]⟩,⟨2,0x109feefb24a4364a8c8ea,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013a012f012c06]⟩,⟨2,0xf0650d1656b853d1a292,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1400224040141020b04]⟩,⟨2,0xbf6164e7aca40af6b7ea,0x10010201111,[.raw 2 0x3df7f55 35 0xa430f423c3f143d193a232e0a230a220621021a02190a165519013d0137012f020b08]⟩,⟨2,0x1cf0e23977a5627b451f6,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,0xbdad8492740ec70095ce,0x1010010201111,[.raw 2 0x1df7f55 29 0x5430a42143f143d05320a2f0a230221021a041602131e170137020b04]⟩,⟨2,0x7ee44ce3a4c843c5009e,0x1102110000,[.raw 2 0x3f5f5ff 23 0x137020f4305420540143d192f052d04210220040e1913]⟩,⟨2,0xd34f5423493604d727ca,0x1101210000,[.raw 2 0x3f5ddff 25 0x1370205430542053d053214230221021a02160410140b1415]⟩,⟨2,0xa0e58c4e452b7b0068b6,0x101101210000,[.raw 2 0x375ddff 29 0x137020b0405430a42143f143d05320a2f0a230221021a041602131e17]⟩,⟨2,0x1b4a536400f64af4b7e62,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x13d0137012f061443054205400535052f0a2d042102200211020e1e15]⟩,⟨2,0x158ba695b67caa5b745ba,0x1000110121100,[.raw 2 0x1fd775f 8 0x140022404013002]⟩,⟨2,0x5d0815dd23949d0d76e,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x2f88c7414701e4d67b14,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013d0139012f06]⟩,⟨2,0x507a66bacc801e09ae0c,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩,⟨2,0x335cc1d8539434132692,0x110101211000,[.raw 2 0x35ddd7f 14 0x13f013d013406013d012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17880.length) := [(0x9b18d0a3dce55be6f0a0,13,59),(0x3d8c23d2882393d864f96,13,60),(0x1fd8e85de5b99348b9aaa,13,66),(0x10210e65121b4943f91d0,14,14),(0x2ea4fa9979747a9435b74,14,67),(0x1364de2f87dd366d37116,15,46),(0xa13d7b8ac9fb5515230e,15,56),(0x567257c8baad486e30e82,15,66),(0x8cd3258cc641f995ea2a,16,53),(0x3f611db18a92b0bf91be8,16,63),(0x8634d1d7ecc5d9010f90a,17,44),(0xe89be27e15933ddf16c,17,47),(0xea0e0293050034b11878,18,61),(0x25f2f3451d0db5998d16a,19,61),(0x2bd541f83e388e2c91aac,20,44),(0x1dda83dc166333ad9f012,22,44),(0x485a196dae5f2cdc7994c,22,66),(0x462072430116efe0f9746,23,61),(0x6f7c13bced0701fd5fcbc,24,35),(0x2b693a2abdd0b50d37542,25,50),(0x43d5d60c990cca2b211dc,25,53),(0x5285863a9d0e9de5f948,25,56),(0x1ce07124a5258fc4e0b44,25,66),(0xd657e7249ee7833dc364,26,26),(0x29e7e1ed7a3ae6dac7770,26,47),(0x2ab25381826e536ee5b46,26,54),(0x2c9a36ba55fdad50386f4,26,64),(0x8e10f1613a0412ab7880,26,67),(0x573d6b119641ec4bcbed2,28,44),(0x9b9f276701fb3ea731144,28,67),(0x105ad735cd29739dba663c,29,36),(0x62e8e9ce14351d6e69ae,31,51),(0x90c1d7693ae98bcbe5d44,31,61),(0xa14f7c23f8fe588a35ffa,31,63),(0x1083da757717f0289599e0,32,36),(0x13f3f4997eaccd98eac00,33,33),(0x83e57a092c1fe103c8bc8,33,36),(0x542d978213c66d45b582e,33,44),(0x4dbeb256a7db436e8e2f2,33,61),(0x733fb19b154afb3437ca,34,41),(0x84149abb7d00c0eeb18c,35,40),(0x13ce70b57e9ff4641a84e6,35,66),(0x104a0a6c0763506c23822,38,67),(0x121dc78cf8f4ff33ec50,39,44),(0xd4036a52a607ee3d67b1,39,47),(0x2681de40c73f897ffe2f,40,46),(0x730c1d08b9f0044285f8,40,66),(0x3ab916f6ac9be9d4cef2,40,67),(0x33cff7a06ff94f5edb38c,44,56),(0x7b45d9fae5a8bfdbf6c4c,45,53),(0x62fd12999c72432012c40,46,62),(0xb4d355b611ff9a17fa143,51,66),(0xcee9573bf6fe25fd606cb,51,67),(0x18fe6a2f22a84ee8a418b8,53,67),(0x8efa6c705856315c0cc72,54,54),(0x14e70af767d1bd31e4102b,55,55),(0x84ea822aaf3754ae8af24,61,61),(0x8bae163bd21aa26218367,62,62),(0x11fc03f85eac66f4fb655b,63,66),(0x97a46c05339e577ac9977,64,66)]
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
theorem conclusion : AffineWireTree.Solves t17880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17880

namespace W113Vega13.C00.N17881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x38bcc,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,56280,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,773,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,72894,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,34449,0x110210001111,[.raw 2 0x35f7f55 18 0x13a0135012f0224020b0a013d0137012f06]⟩,⟨2,0x2202a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x2f6c6,0x12011000011,[.raw 2 0x3df5ff5 12 0x141020143013a012f020b08]⟩,⟨2,32057,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d013a022f012c08]⟩,⟨2,3932,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,7862,0x110012001111,[.raw 2 0x35f7f55 14 0x13a012f012d06013d0137012f06]⟩,⟨2,9449,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d020143013a012f06]⟩,⟨2,29709,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,59822,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,60110,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,66713,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17881.length) := [(3295,0,0),(6762,0,1),(6629,0,2),(7364,0,3),(6961,0,4),(5377,0,5),(5799,0,6),(7231,0,7),(5642,0,8),(5894,0,9),(6009,0,10),(6744,0,11),(6447,0,12),(2893,1,1),(6299,1,2),(6984,1,3),(7021,1,4),(6085,1,5),(6089,1,6),(6259,1,7),(6110,1,8),(6188,1,9),(5691,1,10),(6926,1,11),(6003,1,12),(3073,2,2),(6525,2,3),(6482,2,4),(5854,2,5),(6092,2,6),(6474,2,7),(6125,2,8),(6055,2,9),(6248,2,10),(6639,2,11),(6108,2,12),(3071,3,3),(6953,3,4),(4403,3,5),(6213,3,6),(7515,3,7),(4788,3,8),(6306,3,9),(6509,3,10),(7680,3,11),(7937,3,12),(3433,4,4),(4866,4,5),(5756,4,6),(7676,4,7),(5257,4,8),(5905,4,9),(6374,4,10),(6941,4,11),(6918,4,12),(3543,5,5),(6944,5,6),(4884,5,7),(6866,5,8),(6532,5,9),(6840,5,10),(5248,5,11),(6148,5,12),(2996,6,6),(5952,6,7),(6679,6,8),(6135,6,9),(6170,6,10),(5422,6,11),(5594,6,12),(3795,7,7),(5233,7,8),(6135,7,9),(5798,7,10),(7879,7,11),(7016,7,12),(3251,8,8),(6665,8,9),(6469,8,10),(5470,8,11),(6475,8,12),(2995,9,9),(6375,9,10),(5720,9,11),(5675,9,12),(2808,10,10),(6074,10,11),(5848,10,12),(3206,11,11),(6549,11,12),(0x91d31,11,26),(0x1465f1,11,35),(0x39731e,11,36),(0x76151,11,44),(0x125766,11,46),(0x303c0,11,47),(0x124928,11,63),(2575,12,12),(89798,18,66),(0x118b6e,24,35),(4759,26,45),(0x6e69f,26,47),(21809,26,54),(49936,29,66),(0x38f45,31,63),(0x186e3,32,66),(2416,33,38),(3774,33,39),(526,33,40),(59626,33,44),(0x2dcbf,33,45),(64903,33,54),(0x2ed15,33,60),(48460,33,61),(0x1a6f6,33,66),(49879,34,39),(0x14ba7b,34,60),(0xc6bb4,34,66),(51135,35,36),(0x25b40,35,44),(0xc15e5,35,53),(0x1969c2,35,62),(0x5ff74,35,66),(0x296de,35,67),(0x1e346,36,44),(0x4ca5b,36,53),(0x208042,36,58),(0x17fdaa,36,63),(0x40d0f,36,66),(0x53112f,36,67),(233,39,53),(1410,39,66),(3067,40,56),(0x3cbbd,44,46),(0x85e7d,44,56),(0x688d3,45,53),(0xc9cf4,45,61),(0x217c2,46,61),(0x58732,46,63),(0x4a5c4,46,64),(0x72b98,47,53),(0x186c2d,47,61),(0x2baae,47,64),(45482,50,60),(0x5de9d,51,61),(39218,51,64),(0xe5e9d,53,59),(30823,53,60),(0x41cde,53,63),(30707,54,63),(44137,54,67),(0x421ca,56,60),(0x24357b,58,61),(0x1388ce,58,63),(0x4618f,58,66),(0xa3065,60,61),(0x28290,60,67),(0xb2fe6,61,66),(0x1cfcc,62,63),(0x29a04,63,63),(0xd21ca,63,65),(0xd1298,63,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1078,![2,40,-2,-28,-24,-31,3,18,-10,-12,39,-6,20]),(808,![17,-11,-11,-18,10,-12,14,-12,-3,8,3,40,6]),(791,![26,12,8,34,31,-37,-12,40,-25,-8,-4,33,16]),(984,![40,-26,-29,-20,-14,12,-36,27,-10,9,19,-16,-4]),(1077,![3,1,8,-31,-3,-7,13,-6,-19,17,1,4,40])]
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
theorem conclusion : AffineWireTree.Solves t17881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17881

namespace W113Vega13.C00.N17882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xd840a73d284b2968f5e1d6,0x1100100211100,[.raw 2 0x17dfd5f 37 0x1410203f43f323a02933702932e03f42b092a0b2804a6235a1f6e1d321c4619141207b61b]⟩,⟨2,0x1f2913a9696d33d06ac77e6,0x1100100121100,[.raw 2 0x17df75f 34 0x14102193f01aa3c1439193501aa33012902280126141f0a150a141e0f120d02a21b]⟩,⟨2,0xc63f4e66a9a3c3e5115cea,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x2a63f6252284b1b4bccef28,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,0x683826bbc6817af8238116,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702013f020c020b020008]⟩,⟨2,0x273724b1b84fe8446b63514,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0x10f9c1469eb1b468d569ce,0x120100111100,[.raw 2 0x37df55f 29 0x293417d3f193e323a19377d353230042801271e201e1d01fa17012b02]⟩,⟨2,0x96b106e8d95b12a359d2fc,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0xd83339794afd47d2077b44,0x1001010120110,[.raw 2 0x1f777d7 29 0x19410a3e0a3c053705350a330532142f052c02190210060d1919013a02]⟩,⟨2,0x5a75e9a37157f7c5cf9a16,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0xbe234efb73511cf09b4af8,0x110101021001,[.raw 2 0x35ddf7d 29 0x13a0219410a3e0a3c053705350a330532142f052c02190210060d1919]⟩,⟨2,0xcdf174674bd7b8a2bddf20,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x34a795849fb8deafbb6b89c,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013d0135013406]⟩,⟨2,0x244293693759bdf449ccdfc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xb5a1aeeceb1942c411797c,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1410137013206013a012f012d06]⟩,⟨2,0x20679d034152b4f65c57590,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1410135013106012d02]⟩,⟨2,0x34d071488336a310840bc8,0x11011020011,[.raw 2 0x3d75ff5 34 0x193f01aa3c1439193501aa33012902280126141f0a150a141e0f120d02a21b014102]⟩,⟨2,0x307524fe8fa841295d29356,0x11211000011,[.raw 2 0x3d75ff5 28 0x323c323a193819374b35192e322b012804270196240a1d7d17014102]⟩,⟨2,0xa0d6c532cdb5344a039c16,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6c67a7d1e90e7e6835184e,0x110210001111,[.raw 2 0x35f7f55 16 0x13a0135012f0224020b0a0137020c04]⟩,⟨2,0x11cda25b3e00e0650899cf8,0x110101010201,[.raw 2 0x35dddfd 15 0x13d013a0135012c0202020b012f02]⟩,⟨2,0x336255b8ac5fdd463cb43a4,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x10b0cc023545ecbde82592,0x121101010001,[.raw 2 0x375ddfd 12 0x13d0135013406013f020c04]⟩,⟨2,0x2ab950dd1f26ef95bac5e20,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x14f8abbfefce5d6ac79c6f4,0x1110010201111,[.raw 2 0x15f7f55 12 0x13f020c020b020008013702]⟩,⟨2,0x671b9632d2891f8c9f4d10,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013902]⟩,⟨2,0x4ce7726fda887712da60c2,0x1010010201111,[.raw 2 0x1df7f55 12 0x13f020c0200060137020b04]⟩,⟨2,0x895f6be082773ee23b1158,0x110121100,[.raw 2 0x3fd775f 12 0x141013c0139060130020c04]⟩,⟨2,0x5df759a7731b1d4b9fcfb4,0x1000110121100,[.raw 2 0x1fd775f 8 0x140022404013002]⟩,⟨2,0x12c72a9b7460b2db3ec639e,0x10100121100,[.raw 2 0x3ddf75f 12 0x14101390133060136020c04]⟩,⟨2,0x6690cf954694f8f133338a,0x110100121100,[.raw 2 0x35df75f 29 0x293417d3f193e323a19377d353230042801271e201e1d01fa17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17882.length) := [(0x2a4fdf5441caad256a31d5c,13,50),(0x5f4bdc42a143c754ac5830,13,58),(0x47e7ef554cd39051621efb8,13,59),(0x1c44a09bd1468004f221a88,14,14),(0x3e2ea2e71e643c15144cac,15,36),(0x2448fc6062a834119f63362,15,56),(0x3008b723bad9140ca32adc6,16,53),(0x3a85fd6a7ec3c4efc0208c,16,62),(0xa57a7bd5ff3fd94e42d4cc2,17,65),(0x94e0bcbad85d31d6acd8770,18,55),(0x5edfeb27de1173970d33b7c,18,62),(0xb8b6297d879eec8a25bbfc,19,55),(0x19256b52047549b4bfd6546,20,63),(0x3164c3dfb55983a000adc48,22,60),(0x1ba7343950ceb0afafc06fc,23,36),(0x19a0793d9c08dc6d75d55a4,24,25),(0x110461476e347146f7591298,24,35),(0x8ecceafc7766db2b4ad56d4,24,36),(0x1397fc555cbc6088e5868afa,24,63),(0x2c5ead8f903997b6f29da80,24,65),(0x3b633504cb7011e0efceea,25,47),(0x9173a4385d6d9f7709bc5e4,25,56),(0x35b5d64b7f58caad81361da,27,63),(0xbf3b5a3dac95b0f5e4168,29,29),(0x4781ff54d7e0d8c80cef3fc,29,58),(0x3b61c869768d9bdf54fde74,30,53),(0x681a5c6cf7b84548735f328,31,45),(0x18cd002a9543123d4c332a,31,58),(0x1178e0515aaef72f38f3c982,31,63),(0x116f9731800f1cb01fb5f7ec,32,36),(0x194e175ec75e71183edf864c,33,36),(0x2226ecffe2791f949f2d26e,33,61),(0xa28fdfe819ff1b61811af8,35,39),(0xe37c7e0dba7c8a824b48b2,35,40),(0xd63d0ba92383ca53eb9e06,36,41),(0x10c7fe57ad1e693e6f46eb8,36,42),(0x11acdd685cd920424a5c9356,36,62),(0xc148656129b9b66d5bcb5b,38,47),(0x1f84027722fa7ef7865929,38,65),(0x8ab57c48cd22f15b2eea27,39,51),(0x338c43a60dfcdf27a695fa,39,53),(0x9a1360b0093c7df83adaa7,39,55),(0x68d7bc2aed3e037b24c242,39,65),(0x837228660f9393f2154ce1,40,46),(0xbec65701b244c08d747b6a,40,56),(0x1ca4c0823f4edc0460d8fe1,40,58),(0x3480490a956a0fed8859e4,40,63),(0xe33e9151c29afdde87c955,41,53),(0x3e408b5de47b8cee50907b,41,58),(0xde330d8f527154ede25d4c,41,60),(0x186ced28fedcbf879863a0,42,62),(0x6294e19ed8df8c274677a1,42,63),(0x5577b49de06781c989526ac,43,43),(0x79323ae2430c6c290fe1557,43,59),(0xaabe9103cc95c2e92a01595,46,46),(0x12c8ebf2870aa3f88bee31d,46,62),(0x775e86598c6f00bbf5fd0ad,53,54),(0xcc0792dbcb767912c3d1186,54,54),(0x131d8d4498caf823001c4f6d,55,55),(0x144f06c25703de4d171deef2,56,63),(0xb010975e3663b071d22e44c,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17882

namespace W113Vega13.C00.N17883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1026cb3a78b018e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3dc0081f1d4c8,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013d012f012e06]⟩,⟨2,0x7a24d3a963d830,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x804dee708b73ec,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x148a8260dc21644,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1eac1b53c8fa0,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0137012f06]⟩,⟨2,0x4a2bd97dc9c24c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0xd93d938d4340d0,0x110201000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x47b3bb0e2ab5f0,0x110101000021,[.raw 2 0x35ddffd 8 0x14002012f020404]⟩,⟨2,0x709e281197a9da,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x121bc1ede616094,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x135e3ede64956d,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d012f012d020308]⟩,⟨2,0x94fa13a96c3281,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d0137012f06012d020304]⟩,⟨2,0x6f3f5842726172,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013d0139012f06]⟩,⟨2,0x1be44b9dda750,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x371664855cb129,0x1102111000,[.raw 2 0x3f5f57f 12 0x137020304013d012f012d06]⟩,⟨2,0x166309501809d3,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3912c4be8e0a02,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x83f9591ec6cc32,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x7210d7c0bfd0e,0x102101110000,[.raw 2 0x37dd5ff 10 0x137020b040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17883.length) := [(0x169baefeb50c9562,3,48),(0xc572745a7191dc,11,14),(0x132fe2e21a0ee94,11,21),(0xa1cde77eb7d2a4,11,26),(0x17d7770e46409b0,11,31),(0x2ffd4ae817bc080,11,33),(0x45cd74bfed505fc,11,46),(0x7a7a0bd92f4e8e6,11,50),(0x340d959790400c,12,26),(0xd26061f909a2ca,13,45),(0xf5c543e5f9a03a,13,60),(0x3670df744eb2248,14,54),(0xd6d398176ab576,14,63),(0x123946a46854760,15,45),(0xe6b431326f2404,17,44),(0x3c96e31310af97c,18,63),(0x1ab2a59c8b49922,19,64),(0x68549c7435ade0,20,64),(0x16e923b220c1e76,21,64),(0x2891053efc79d2,23,63),(0x54e1ed813293418,24,35),(0x643b4e34037ace,26,47),(0x18606cfa976c8a0,28,64),(0xff0b07245a7cb6,31,61),(0x241148bc69efed6,31,63),(0x11702d6cbde6f72,32,64),(0x5bd0565104beb4,33,44),(0x192c6ad002fa2a8,33,58),(0xb35fa35ef92af8,33,64),(0x3a21713bf875cb4,35,36),(0x598a942de4b9de,35,40),(0xdec416d7225ac18,35,56),(0x169533557ffb00a,35,59),(0xc5524e775c12e,38,53),(0x1a794cbe6f1f59,38,56),(0x4cccda5ec0479,39,56),(0x3c97b0afe5652d,40,56),(0x2738ce477ac8f1,40,60),(0x1c414338414037,40,61),(0x4f16b258cd09bf3,44,44),(0xa3142050c5088a2,44,48),(0x13a06a2000fa58,44,51),(0x1786fed653f26a9,44,52),(0x5502c0ca3881e0a,44,58),(0x3f6f733653417ac,45,50),(0x6246d8d2595d8ab,45,53),(0x1133473ba5de7c6,45,54),(0xb44f6290b6a8036,45,63),(0x49adc58c979a903,46,54),(0x4837c013c0f60ae,46,63),(0x11b029de598b2c7,47,47),(0x960d608b3d785bf,47,48),(0x3670666fdc432de,49,64),(0x3dd5ed6ee12e611,50,54),(0xcd1b918bdeb7f4f,50,61),(0x6da9ed7aeac6ddf,51,60),(0x2ff0069bfe5bb6,51,64),(0x13e01e03cbff105,54,56),(0x6cc1048cea55e39,54,58),(0x71daf1d35a2099c,54,61),(0xc95040e46542f0,55,56),(0x1c2220f38a71c,55,60),(0x2518189f116d109,56,64),(0x5d5f0c53dfc7d8e,57,63),(0x364abf1cdfc355a,58,58),(0x31eec11b2240f87,58,61),(0x1be5a7d03745c6c,59,61),(0x1150999ecd90daf,60,60),(0x3248ae71c9fc56c,61,64),(0x271319fe645bd0e,62,62),(0x239486509b39e20,62,63),(0x20e071500522723,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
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
theorem conclusion : AffineWireTree.Solves t17883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17883

namespace W113Vega13.C00.N17886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0xa8a083f39e95a4efd54e86,0x1001010101210,[.raw 2 0x1f77777 15 0x12f02013d013a0135012c0202020b]⟩,⟨2,0x2ff62cbb176e79b418c9770,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1f31e831ee8c1b89ebaad4a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0x11f3e75b164abe2138b7110,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,0xdd7d467163e5dce57a22f6,0x1001010120110,[.raw 2 0x1f777d7 12 0x1410132012c020108013a02]⟩,⟨2,0xd48e9bf04ba3b77a538174,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x3cad495b90fa7c7cbcc5f0,0x2101111000,[.raw 2 0x3fdd57f 12 0x13a0137012f060132020b04]⟩,⟨2,0x5dac1a64f8305811c873142,0x1001020111000,[.raw 2 0x1f7f57f 32 0x14102193e323b019b2d192c042a02290284241e21321f481b0a1a140f03e519]⟩,⟨2,0x230b97a67e076ff8046d222,0x1001010121000,[.raw 2 0x1f7777f 23 0x14102053d05351e32232c01291a21021d021902104613]⟩,⟨2,0x4b02a7ab5c0b5b0b5cb041c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2473333abc33c175c301a6,0x110101010201,[.raw 2 0x35dddfd 15 0x13d013a0135012c0202020b012f02]⟩,⟨2,0x34d5a7efd8b6d2228f3f0c,0x102101110000,[.raw 2 0x37dd5ff 12 0x137020b04013a0132012f06]⟩,⟨2,0x9e69622237efc08784f560,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x9c5da044934f08be1a9a78,0x1101001210001,[.raw 2 0x177ddfd 27 0x13f022304053c0f3905370a330a2f0a240a220221021f06101915]⟩,⟨2,0x68e175f0bb2c7a98516d02,0x1101001210011,[.raw 2 0x177ddf5 10 0x13f0223020106013902]⟩,⟨2,0x3eb94b2a873ce07f28d6a2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2df1d31f1b33f9c9dfcc,0x11010000211,[.raw 2 0x3d77ff5 12 0x13502013a012f012c020c08]⟩,⟨2,0x219d78f03365ce31145bed4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x3b7418ab3c1b25ca05b15c,0x1101201010001,[.raw 2 0x177ddfd 25 0x13f02053c0f3905370a330a2f0a240a220221021f06101915]⟩,⟨2,0x231e43620c75eff7ed0acfe,0x10010201111,[.raw 2 0x3df7f55 14 0x140013a012e060137020c020b06]⟩,⟨2,0xb56103cb350493609bbfa4,0x10210101100,[.raw 2 0x3df775f 8 0x13902013f020104]⟩,⟨2,0xe1b95c4957c3630d24a098,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x53ed4ab0adf3a4482c4086,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,0xd495d547fc1fd3264a4830,0x110010201111,[.raw 2 0x35f7f55 14 0x13a012f012d0222080137020c04]⟩,⟨2,0x93e663524d4aedf90df242,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0xc4be260fdea9a939fc9d04,0x110210001111,[.raw 2 0x35f7f55 16 0x13a0135012f0224020b0a0137020c04]⟩,⟨2,0xbcd12a5a775c73a783620,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020140013d013406]⟩,⟨2,0x13711a33dd4474ad9d4e16,0x1100101111200,[.raw 2 0x17dd57f 12 0x13a012f012c020c08013502]⟩,⟨2,0x19130337c2203d239397412,0x1101001110002,[.raw 2 0x177d5ff 14 0x13f022304013a0135012f022408]⟩,⟨2,0x30f8bd8f63299640dec030,0x100120111100,[.raw 2 0x37df55f 18 0x141013a0135012f012c0224020b0e012b02]⟩,⟨2,0x1471e912687d4c71e75f398,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13f0133012f022402230a0139020b04]⟩,⟨2,0xf097dbcf41d86a5183c7f6,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x2c4c114c2f371e918f7074,0x2010010101110,[.raw 2 0x3df7757 6 0x14002013f02]⟩,⟨2,0x2d301fbe40317d5a82c6fc,0x1010010201110,[.raw 2 0x1df7f57 29 0x14002053f0a3e053a05370536232e1e2c01280a230e1d12120a0b5019]⟩,⟨2,0x9aff5dff204b8a33fd4680,0x1000110121100,[.raw 2 0x1fd775f 10 0x1410224020206013002]⟩,⟨2,0x2ee8933f3939deb1a9c1ea,0x10010121110,[.raw 2 0x3df7757 29 0xf410f40053e053c053605350533052c0a220621022002101419013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17886.length) := [(0xee0c734fad52b037a31b1e,13,63),(0x2026ed2ff0b9f9f5874bcc0,14,14),(0x19c705a49bac7664d695c70,15,56),(0xbd169b65821d07773fb2c,16,16),(0xd7affdf71ccafdca4ec995c,17,44),(0x3d1d3b2704a3790c5025988,18,44),(0x7d19be281e7efa5dc7a729e,18,65),(0x85dbca12537b433171082bc,20,36),(0x2d796b8adbbb514d3f0f69c,20,61),(0x18fde62805e569cf4733140,22,36),(0x10801f94ab16f9850d5c610,22,46),(0x1602d8a3ae03814af725eb8,23,65),(0x87df9781e8051354bfa33dc,24,35),(0x6c22f9fbf18d9c32a8f7730,24,64),(0x6376cca6f4c036382a56aea,25,47),(0x4c373cadf9a5041e4df28ce,25,53),(0x8c2e7cac9a3673dd5930b60,25,63),(0x8da6b3f11f57c5103d477c,26,26),(0x1272d4b13a26470846c0a9d0,26,35),(0x7a6a87540e902ce8d0243de,26,64),(0x6a403bfae24de9e2cec3832,26,65),(0x15e90aaef5076831a78b3e4,28,62),(0x8c5533ca9c816336c2f56e,28,65),(0x77c67da69d94ba38b42e9a0,29,44),(0x4c7ca901b6ec437c9a2df5c,29,61),(0x6b148c5f319a63a4e1e2e0c,31,45),(0xa76d1c46bf56407d4ee977a,31,58),(0xf0930465e343d69ffd254c,32,46),(0x1f06b1a2dc3fccd457f4874,32,65),(0x76b2da1063ed2a6ead08dee,33,61),(0x41386f81f96070b5fe214fa,33,65),(0x1d7d915c856e357168d30,34,42),(0x178ee6dc3d2f0f5f4ebe40a,35,40),(0x123170262d2808e9767c2ee,35,42),(0x1700b36ef9f720beb58c842,36,38),(0xaf712662b68e40740965fc,36,40),(0xe0f114990ab633639ff8a4,38,65),(0x4405c4ecb0d76d16ec3c2,39,39),(0xb96923f7739dfe7cc1d2a,39,43),(0x2e12016512e79c7d79c286,39,45),(0xdd28898fb142e73d8e7143,39,62),(0x198f0f3848db19e59889ed,40,45),(0x5a5df951e812c95d6add6,40,58),(0x345ec6e5fcf14cef68f048,40,62),(0x159565daa24f6ef11351e60,40,65),(0x15c3db69626fcc6917660d5,41,53),(0x17115492fef691a6732a318,41,63),(0xfd3455fce6edfb85b608ac,42,47),(0x92e3fae7eed49a682b72fa,42,53),(0x21ac16cc4389c7624a84aa,42,65),(0x98ffbb14d69122ab2a25d87,43,43),(0xcaf9acf639b27472a49062f,44,56),(0x50483568875ef439e0bff42,51,60),(0xde018655c4324994b000f00,55,55),(0x1783f7fd0e97a26ce81f4cde,56,61),(0xad7e796ccd0d528e0b2d829,57,62)]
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
theorem conclusion : AffineWireTree.Solves t17886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17886

namespace W113Vega13.C00.N17888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x14c1509151e7b1b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x73f8ff233615e18,0x110201000011,[.raw 2 0x35fdff5 22 0x14202012a01290128012701261421141a461801af11]⟩,⟨2,0x698c02207df9d4c,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a020140013f012e06]⟩,⟨2,0x205e4c6f981cbad8,0x110101010021,[.raw 2 0x35dddfd 8 0x142020404012f02]⟩,⟨2,0x658a93b001ec2c,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x2165134d2fac44d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3844516ba018868,0x110012001111,[.raw 2 0x35f7f55 12 0x12d0203040140013f013706]⟩,⟨2,0x26e2429e13fe668,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x6cad7b6a66c4e28,0x1012010001111,[.raw 2 0x1df7f55 10 0x1320203040137020b04]⟩,⟨2,0xfee523820ee2a78,0x20110101100,[.raw 2 0x3fd775f 10 0x139020140013f013006]⟩,⟨2,0x2eeccf1ff9421d0,0x10120101100,[.raw 2 0x3ddf75f 10 0x139020140013f013606]⟩,⟨2,0x103b5fec4b50a9a8,0x121001010011,[.raw 2 0x377ddf5 10 0x130020140013f013906]⟩,⟨2,0x1500056ec797bbf8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x159b4921c9124a8,0x1002010101110,[.raw 2 0x1ff7757 28 0x12f0219427d3f323a19377d3519300328022632221e201e1d01fa17]⟩,⟨2,0x27fa7d78fc1f460,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x61bdbc31317f600,0x1001010100112,[.raw 2 0x1f777d7 10 0x140013f012e06013a02]⟩,⟨2,0x517de958d0fed08,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11014202]⟩,⟨2,0x969ec3fd7f76ad0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6483cb03db57a68,0x102101110000,[.raw 2 0x37dd5ff 10 0x137020b040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17888.length) := [(0x1565b05819dabbdb0,0,54),(0x283f21f940e636c0,2,54),(0x24a1c943026fe3a0,3,13),(0x1847b0039e26b3cf4,3,48),(0xfb2d938163a93980,11,46),(0x57bf6db083685110,11,50),(0x9015347740e7bf8,11,56),(0xc8e10a4b2d6fa360,11,65),(0x1ac70f0d7c2d9d60,13,36),(0x69c10622602f8628,13,63),(0x165780908ea4e8b0,14,36),(0x1a5de78606a418e8,15,45),(0x5691c9d30bcdf8e4,15,58),(0x477df83ed4af1ba0,15,63),(0x2ddcbbf9a9c3e088,17,47),(0x2eab2b00ba38a15c,20,66),(0xf71578a45f95914,21,66),(0x98457d5f11e1af2,23,66),(0x1eaf95273217cde0,24,35),(0x18a695fb89698e10,26,35),(0xa615f3459cfbb80,26,61),(0x2deba1bb09f533e8,28,66),(0x17782cb68b47dd6e,29,66),(0x5d28b8ef6eea9510,32,47),(0x68376062ab04a930,32,58),(0x280dea319a192e36,32,66),(0x3cb7ca20273088,33,44),(0x6f2dd98448d77b0,33,58),(0x71a642124dd61f0,33,63),(0x250098d33e61b000,33,66),(0x41fcb4e1a05c37d8,34,43),(0xc576cbe96bfb6b40,34,57),(0x504a69c00384090,35,40),(0x5101cee7d63978,35,47),(0x10e644ab134448010,35,56),(0x46a7dbf646f71a0,35,60),(0x481639e104163af0,36,53),(0x9b7a8a6960f6ef90,36,61),(0x225fbe607c7962c,38,47),(0x5944a2ff8bd9fb0,38,53),(0x1835e7a78135dc0,38,56),(0x239908ac056f48,38,60),(0x7d03043ee6acd8,38,66),(0xb4d9e22884151c,40,53),(0x3cbaa3901e96fa0,40,56),(0x8cda80cd8e319d0,40,60),(0x87a5dce9f16cf94,40,64),(0x10f8b19e7fb3192,40,66),(0x26982a7ed838f2e,42,66),(0xb08ed478ad4880fc,44,44),(0xd88c3b6609d0f59c,44,48),(0x334b424381c88e0,44,53),(0x12991249521e110e0,45,53),(0xce8c722237930090,45,54),(0x2f862bddcef28540,45,58),(0x1f18e46d7f9b63c64,45,64),(0x6032c76a86ec0964,46,64),(0x731cd411645560a2,47,48),(0x80793abf9bca6a54,47,64),(0x68e6953de52e47c8,48,63),(0xa5711cc203ec67c1,49,66),(0x58b188baf1f10bb4,50,54),(0xb749f03a223a1508,50,64),(0x103ed6b010cb12334,51,60),(0x69154101172cc3ec,51,63),(0x2617d029892ad1c0,53,61),(0x935fec64276b0ec,53,62),(0x3f558508f3cc7d4,55,55),(0x1f9bdb07f328de80,55,60),(0x18c745195ab46b56,58,58),(0x4f72a8c43dfdb030,60,63),(0x348a099b60fd0f1b,61,66),(0x419bb451143a4534,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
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
theorem conclusion : AffineWireTree.Solves t17888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17888

namespace W113Vega13.C00.N17892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x272eb33c0c4c41826,0x11021000011,[.raw 2 0x3d7dff5 10 0x1430201420224020b06]⟩,⟨2,0xc8d9da429b708aaa,0x11012000011,[.raw 2 0x3d77ff5 14 0x143020140013f013a012f012c0a]⟩,⟨2,0x2d316617598c8026,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014202]⟩,⟨2,0x84a5c8b33c832e24,0x110101021001,[.raw 2 0x35ddf7d 12 0x13a02014401420133022408]⟩,⟨2,0x11f393a9e88c787c0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1590c4b158f23219c,0x1002010101110,[.raw 2 0x1ff7757 34 0x12f02194502ac3f323e643a19370293351934323008280226322250205a1d04d81b]⟩,⟨2,0x44632194a8c0c6c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1a26cc050a1135eaa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xb2eeba0d62d66bbe,0x110012001111,[.raw 2 0x35f7f55 14 0x13a012f012d060140013f013706]⟩,⟨2,0x29fb9d49b98f49f0,0x1001010100112,[.raw 2 0x1f777d7 10 0x140013f012e06013a02]⟩,⟨2,0x70f6ba748f389f6a,0x1001010120110,[.raw 2 0x1f777d7 12 0x14401420133022408013a02]⟩,⟨2,0xdecb2b71d6860cb4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xd28d728478996ef6,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x2fb255afb457b180,0x1001010210011,[.raw 2 0x1f77df5 16 0x13b0222040145013a0139012f012c0a]⟩,⟨2,0x27ad974dd765eb2e,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,0x3f1fa01e28981f84,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17892.length) := [(0xa6bbfc4cadfadd80c,0,64),(0x7521b89fe524c2a1c,2,60),(0x47b4a3e1df3d87fc,6,60),(0xc474d29e75cd593ec,11,26),(0x5986b46bad67fdf60,13,36),(0x1e2b1ee0d68c8293c,15,36),(0xa664f528d9974370c,20,36),(0x2feda2fc77b1dd050,21,60),(0x13ff6112eb09baa74,21,69),(0x13e4c9c8a55319824,23,69),(0x377fa7300070abe38,25,58),(0x411636cfb7f3674b8,26,61),(0x861808a77d5098906,26,64),(0x68f14ef4275cbbbe,26,66),(0x3a4ec05655490a08a,26,68),(0x2eb7e2c8de9849878,29,35),(0xce2f739493aacb270,29,36),(0x19d9146b6f2d76390,31,69),(0x465aaa7f349e5a4b8,32,69),(0x244c8148c7d7006c0,33,44),(0x30d5a305f4d5394da,33,45),(0x42bb43d16dce42780,33,63),(0x1aca3a95dc0eb4466,33,68),(0x125744a4240cde9130,34,35),(0xba0c2ca4ad77dd42,34,40),(0x11715d6e9a8b6b0822,34,45),(0x3d7de95dfa242bb97c,34,63),(0x8eaaa085721abebe,35,51),(0xb0275e4563f0afd1e,35,55),(0x88e176ebfcb463a6e,35,56),(0xa846e190bf88db2a,35,57),(0x4b437096c1ba8322c,35,62),(0xb6697ce43a49e784c,35,67),(0xd04f16532418a700,36,38),(0x3224e1a4c14605e4,36,40),(0x2e09bf03123883088,36,51),(0xf2395613b68870254,36,53),(0x12eb8660838793ceee,36,62),(0x2f70126f577ef34f,39,46),(0xf0f479a8ce2e1126,39,69),(0x30d5b24763c094c6,40,46),(0x5ccd99ca538e87cb,40,53),(0x78d3c0a3a2b8ece3,40,58),(0x652bc6844877a6428,43,69),(0x4a062e6be9ac9328f,44,44),(0xc6698491d2e4e4b94,44,69),(0xd88e4a6e49e9aec24,45,53),(0xbf4d8f7f0a0bb4aab,45,54),(0x37ae12fc83a0dfdae,45,58),(0x11dc4eb6200f038b68,45,64),(0x4d151c0b141c6d79f,46,60),(0xba2f32644e06e0270,46,64),(0x11ad088ad14b35f7a,47,51),(0x7db1bf348f02e9e76,47,53),(0x4a5ca5ec80bd46821,47,55),(0x5bd57157f4d75f5d9,47,57),(0xb9a879dfcf9b6a20d,49,60),(0xbe1384d336d9da216,49,69),(0x788a1fd541e7c417d,51,60),(0x41e6e88078901b563,51,63),(0xa639b6386ef8152ad,53,54),(0x3a5713f109ed98ad9,53,64),(0x56f60ca72e8523e29,53,68),(0x255c415353ee4bae8,55,55),(0x3b0b2b686d63e4633,58,64),(0x487008db939c5af6,60,60),(0x21d5e3d4120de4dc74,60,63),(0x49f2b3a3ddcfb3bb4,60,65),(0x637b4312e78db4f01,60,67),(0x7bf99fbc108c7fd9b,61,61),(0xf054627d0ca840d29,61,69),(0x550a9037db4583e35,62,62),(0xa3d0ef47aa14798eb,63,68),(0x826cbdad26ea653e,64,64),(0x14a60d355bc4728a9,67,67),(0x498f91eaed1df0ecd,68,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t17892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17892

namespace W113Vega13.C00.N17894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 37 → CachedRows.Data := ![⟨2,0x2f4712319ac9f6e8fff6,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x6c2e4925b44a7b6f3378,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1001f516461363ab9432,0x112101010001,[.raw 2 0x35dddfd 28 0x19467d3f323a19377d3519300428012632221e201e1d01fa17012f02]⟩,⟨2,0x34e649e2685f3c9e3e0c,0x1002010101110,[.raw 2 0x1ff7757 28 0x12f0219467d3f323a19377d3519300428012632221e201e1d01fa17]⟩,⟨2,0x51783670429965c2b982,0x1001010120110,[.raw 2 0x1f777d7 23 0x1460245034401420140013d013b013802330313013a02]⟩,⟨2,0x322973687d9c33783f48,0x110101000210,[.raw 2 0x35ddff7 10 0x1460201420138012d06]⟩,⟨2,0x2aca3333f44cee7376c4,0x110201000110,[.raw 2 0x35fdfd7 37 0x1460202de4502de3b07843801af3601af3201af2e01291d28501f0a1a5018018c1009fb19]⟩,⟨2,0x1a37917a2f5dbce186a8,0x110102000110,[.raw 2 0x35dffd7 16 0x14602013f013b013a0139012f02230c]⟩,⟨2,0x1cab075d0a37542850fc,0x110101000120,[.raw 2 0x35ddfdf 10 0x1460201400138013606]⟩,⟨2,0xce5cffeabd7b361fce0,0x1001010111021,[.raw 2 0x1f7757d 10 0x1400138013606014602]⟩,⟨2,0x114f17efdd37c04227ea,0x1001010111201,[.raw 2 0x1f7757d 10 0x1420138012d06014602]⟩,⟨2,0x6b06a3aae25d71b546a6,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b0222040146013a012f06]⟩,⟨2,0x766e021b98b0fcd678b4,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x363217e73b0d7d6b379e,0x21011000011,[.raw 2 0x3f75ff5 21 0x143020246014402420140013d023a013802220211]⟩,⟨2,0x544d6050f14bc296e4ad,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,0x1808074dbcc35a5cbcf,0x1102111000,[.raw 2 0x3f5f57f 14 0x13a0137012f06013d012f012d06]⟩,⟨2,0xcab596362049d2d8a9a,0x12011000011,[.raw 2 0x3df5ff5 14 0x14302014601440142013a01380a]⟩,⟨2,0x21e88437a235182d06aa,0x10120101100,[.raw 2 0x3ddf75f 10 0x139020144013b013a06]⟩,⟨2,0x8900d24d3744c07bdd0,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,0x4d8a5604c460ad911cfa,0x11021000011,[.raw 2 0x3d7dff5 14 0x1430201450144013d013a012f0a]⟩,⟨2,0x8e779c2005e8725165e,0x101201010011,[.raw 2 0x377ddf5 14 0x1460138013606013d0139012f06]⟩,⟨2,0xe84d2f8c5d503452694,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013d0139012f06]⟩,⟨2,0x286d7552138b636f5a76,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201460142013806]⟩,⟨2,0x26d83919a7bebb454d6a,0x112011000011,[.raw 2 0x35f5ff5 14 0x1440143013a0601460142013806]⟩,⟨2,0x15205ae21af970dd3b84,0x110100121100,[.raw 2 0x35df75f 12 0x1460142013a022208013b02]⟩,⟨2,0x142da894f3cc66f64ed6,0x110120101100,[.raw 2 0x35df75f 10 0x144013a013906013b02]⟩,⟨2,0x4d4cd0a6e21596c23de,0x111001020011,[.raw 2 0x357dff5 10 0x130020145013d012f06]⟩,⟨2,0xed29b1333fee559c8d6,0x111021000011,[.raw 2 0x357dff5 14 0x1440143013a060145013d012f06]⟩,⟨2,0x2298fab6d636bd04230c,0x1002100111100,[.raw 2 0x1fdf55f 14 0x146014201380601440143013a06]⟩,⟨2,0x3b6584223a9a56e3f8d4,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0139012f06013002]⟩,⟨2,0x45c5c029483062c5cef,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,0x486f27203ec1c46166f4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1460142013806012d02]⟩,⟨2,0xcc14a2b0427a1ebf9c3,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1608ee8bfd52826c5df4,0x1101201010011,[.raw 2 0x177ddf5 8 0x13f020104013902]⟩,⟨2,0xbe9082511001c896f34,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13b0201460142013a022208]⟩,⟨2,0xd7f42069ef322a82d84,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1f3fd33214e7456fbc42,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17894.length) := [(0x2a0db2e6ae971c4f9ee8,13,63),(0xb7c5d5f2a80ae095da10,14,64),(0x158d889240ec57434b16,15,58),(0x15336fe2e7e079b507728,15,63),(0x94f089c8eba4bb632f30,16,62),(0x4f4d982e2beee4a6fec,18,70),(0x2214dec745d409a3f3a4,22,36),(0x61f3a5e4d1f2b87aa802,22,64),(0x22d74273b02b8bfe1cfb4,24,35),(0x55ab759c7c4325dc175a,25,53),(0x4222c1826017c7bdb1c6,25,56),(0x8bbeb21a6891ec45f230,26,26),(0x1281a4aa5858bc0bfa310,26,61),(0x6f3387471f6dcb4b9668,26,66),(0xa50f872d1b4e8450572e,26,68),(0x1fe16d30b4eefc65c1800,27,35),(0x1963bc1152d6b150d7b8e,29,63),(0x5cf104f8068ad75d2682,31,58),(0xd51d98db7e2e426bec74,31,61),(0x143cba418975cb9fa23bc,31,70),(0x3c1333607559b6c7385d8,32,36),(0x5031f149250549fde80c,32,63),(0x2a887791ac005c0f3e48,33,58),(0xf16464c59bc67771fe8,33,61),(0x1b8345edbe595aa671e4,33,63),(0x20f52a62ced0c51d1478,34,38),(0xed4221520234d1ee982,34,40),(0xa6b9f674957c3080e3bd2,34,69),(0x49fda9ea6be0325f02dc,35,40),(0x3892decfe9fb75e6c9dc,35,41),(0x2f68b6ea229e7bc27fa2,36,38),(0x23f605752bd164d8d2cc0,36,50),(0xf69a7a8ae62047a6f27,38,47),(0xe40ef7da63cabd1c924,38,56),(0x193f7d40cf1cc16e0dc2,39,47),(0x2b851400d6a85382a239,40,58),(0x10a3ce6cb112f65849,40,62),(0x7ade7272f636fa5c47a,40,67),(0x1ea4ca8ae88cc8771955,41,63),(0x1aa536a14a1adfe3e33db,44,56),(0xbd49b5138690f114ae05,45,53),(0xf7f9f47aed75164b7447,45,68),(0xb38d28a4234eec055fed,46,68),(0xff50783d25471e90d379,48,60),(0x1713333600b52975d421e,50,61),(0x158ed67bc8a7210541e1f,51,63),(0xebe476d648bb80e04041,53,54),(0x7b6d9466f105e33e86c2,54,68),(0x2be78d3778607ea0f0666,55,55),(0xbf9fa7243e64f8fd840c,56,61),(0x277dfc834b93b8a71f806,56,69),(0x2063b1b5141aec27a69af,62,62),(0xd626166a10433a52ccda,66,68),(0x207031b09f82b968dbd42,67,67),(0x1ce258060d28ddd7c321a,70,70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17894

namespace W113Vega13.C00.N17895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2070a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x226bc,0x1001010111002,[.raw 2 0x1f7757f 6 0x14602014102]⟩,⟨2,18120,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,44121,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,37525,0x1001010100112,[.raw 2 0x1f777d7 10 0x13d012f012e06013a02]⟩,⟨2,40571,0x2101110000,[.raw 2 0x3fdd5ff 12 0x137020144023a0132012f08]⟩,⟨2,71596,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,19025,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13d0137012f06013a012f012d06]⟩,⟨2,97552,0x11021000011,[.raw 2 0x3d7dff5 14 0x1430201450144013d013a012f0a]⟩,⟨2,0x1a3c8,0x11012000011,[.raw 2 0x3d77ff5 12 0x14302013d013a022f012c08]⟩,⟨2,26353,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b020144013a013906]⟩,⟨2,0x22271,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,51155,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,31809,0x1110210001111,[.raw 2 0x15f7f55 14 0x144023a0132012f02240a013702]⟩,⟨2,7957,0x1000110121100,[.raw 2 0x1fd775f 10 0x145013d012f06013002]⟩,⟨2,19374,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,2294,0x110210001111,[.raw 2 0x35f7f55 18 0x144023a0135012f02240a013d0137012f06]⟩,⟨2,11331,0x110101200110,[.raw 2 0x35ddfd7 14 0x14401410140013a01370a014602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17895.length) := [(13629,0,0),(26630,0,1),(26352,0,2),(27023,0,3),(26808,0,4),(26461,0,5),(26833,0,6),(27054,0,7),(26027,0,8),(27067,0,9),(26800,0,10),(26523,0,11),(26748,0,12),(13207,1,1),(26552,1,2),(26517,1,3),(26138,1,4),(26839,1,5),(26691,1,6),(26932,1,7),(26985,1,8),(26681,1,9),(26898,1,10),(26773,1,11),(26626,1,12),(13532,2,2),(26061,2,3),(25726,2,4),(26577,2,5),(26463,2,6),(27032,2,7),(27555,2,8),(26151,2,9),(27160,2,10),(27407,2,11),(26648,2,12),(13530,3,3),(27011,3,4),(26900,3,5),(26924,3,6),(26569,3,7),(26122,3,8),(27322,3,9),(26491,3,10),(26102,3,11),(26661,3,12),(0x159010,3,59),(0x2db06a,3,64),(0x7600d,3,68),(13318,4,4),(27327,4,5),(27003,4,6),(26502,4,7),(26437,4,8),(27459,4,9),(26504,4,10),(25885,4,11),(26584,4,12),(0x972da,4,63),(13491,5,5),(26832,5,6),(26061,5,7),(26643,5,8),(26833,5,9),(26311,5,10),(26336,5,11),(26649,5,12),(13409,6,6),(26555,6,7),(26365,6,8),(27001,6,9),(26525,6,10),(26350,6,11),(26687,6,12),(13611,7,7),(26527,7,8),(26423,7,9),(27048,7,10),(27215,7,11),(26758,7,12),(13829,8,8),(25844,8,9),(26789,8,10),(27397,8,11),(26703,8,12),(13716,9,9),(26295,9,10),(25907,9,11),(26683,9,12),(13471,10,10),(27229,10,11),(26790,10,12),(13827,11,11),(26767,11,12),(0x4fcf9,11,36),(0x2533db,11,47),(0x1451a1,11,63),(13335,12,12),(0x1656e2,12,63),(0x1940c,16,35),(0x130dec,24,35),(0x26379,26,47),(22389,29,44),(80214,29,63),(89788,32,36),(23766,33,45),(0x31eac,33,58),(0x3a60e,33,61),(0x4895c,33,63),(0xd9c3f,34,36),(0x82db8,34,44),(0x7acbe,34,63),(0xbe81d,34,69),(39170,35,40),(0x30150,35,60),(0x9672a,35,67),(0x16e543,35,70),(29677,36,38),(23083,36,39),(0xa35df,36,48),(0x995e0,36,50),(0x1fcdba,36,53),(0x14b86f,36,58),(0x2af0c0,36,61),(84841,36,64),(10688,39,46),(39153,44,58),(0x6e20c,44,65),(0x94b80,45,48),(0x6bf38,45,51),(0x698fe,45,53),(0x42e72,46,68),(0x8a53a,47,59),(0xfd37d,47,61),(6362,47,64),(0x261ee,47,66),(0x4f031,47,68),(0x6ec72,47,70),(0x319e8,50,61),(0x8f3f1,50,64),(0x1e0a9,50,68),(0x12c18c,51,63),(0x60411,53,60),(0x77798,53,61),(0x56ad6,53,68),(0x23550,55,56),(4154,55,70),(0x24a65,56,60),(0x234ed,56,68),(0xa7a61,56,69),(0x74f2a,60,65),(76255,60,67),(0x39546,61,63),(63707,62,67),(0xa34be,63,63),(22737,63,68),(0x111b1e,64,65),(0xd41ab,65,66),(0xbfd9a,65,68),(0x33083,67,70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(790,![1,28,27,8,40,-18,-4,-13,-13,-13,-11,8,4]),(1508,![40,2,-4,7,-11,-35,0,40,-34,6,21,14,7]),(0x19261,![1,-3,-1,2,2,3,-4,0,0,-1,0,3,2]),(143,![15,-7,-34,26,29,14,15,-14,-35,37,-18,-40,-2])]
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
theorem conclusion : AffineWireTree.Solves t17895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17895

namespace W113Vega13.C00.N17897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2d615f5,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x28a607e,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a020140013f012e06]⟩,⟨2,0x144994e,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014202]⟩,⟨2,0x1c08884,0x110101000211,[.raw 2 0x35ddff5 6 0x14102014202]⟩,⟨2,0x77f3729,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa89db5,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0xb3f41f,0x1002010101110,[.raw 2 0x1ff7757 32 0x12f0201fa3f01963e01963a19387d35193401af30012704261e1d1e1c03db17]⟩,⟨2,0x2a5aa9d,0x20110101100,[.raw 2 0x3fd775f 10 0x139020140013f013006]⟩,⟨2,0x2386b19,0x21011000011,[.raw 2 0x3f75ff5 12 0x1430201450142013a022208]⟩,⟨2,0x4904aa1,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x4a0436f,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,0x3c61670,0x11021000011,[.raw 2 0x3d7dff5 10 0x1430201420224020b06]⟩,⟨2,0x25aa226,0x11012000011,[.raw 2 0x3d77ff5 14 0x143020140013f013a012f012c0a]⟩,⟨2,0x29dddfb,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x2cd1704,0x1100120111100,[.raw 2 0x17df55f 10 0x1420224020b06014302]⟩,⟨2,0x236ff0,0x1101001210011,[.raw 2 0x177ddf5 10 0x13f0223020106013902]⟩,⟨2,0x366d1a9,0x1102110000,[.raw 2 0x3f5f5ff 14 0x137020140013f013a012f012d0a]⟩,⟨2,0x584e9a3,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x46121c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x140013f013706013a012f012d06]⟩,⟨2,0x2c58f36,0x1012110001,[.raw 2 0x3f775fd 16 0x13f013c01390223080145013a012f06]⟩,⟨2,0x1c724e7,0x1010111021,[.raw 2 0x3f7757d 12 0x13c013a012f022208014502]⟩,⟨2,0x5c529d,0x1110010201111,[.raw 2 0x15f7f55 12 0x1400138012d020b08013702]⟩,⟨2,0x280d352,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17897.length) := [(0x4bfbc,0,0),(0x97cfb,0,1),(0x97e24,0,2),(0x97f45,0,3),(0x97eaa,0,4),(0x97e2c,0,5),(0x97c67,0,6),(0x97fb8,0,7),(0x97e9d,0,8),(0x97d2d,0,9),(0x980cd,0,10),(0x97fca,0,11),(0x9806b,0,12),(0x4c091,1,1),(0x981c7,1,2),(0x97d9e,1,3),(0x97d85,1,4),(0x97b0f,1,5),(0x98178,1,6),(0x97dc7,1,7),(0x97df4,1,8),(0x97d04,1,9),(0x980a4,1,10),(0x98115,1,11),(0x97aec,1,12),(0x4c0c3,2,2),(0x97d79,2,3),(0x97e92,2,4),(0x97ad1,2,5),(0x981bd,2,6),(0x97e82,2,7),(0x97c30,2,8),(0x97e1f,2,9),(0x97fb7,2,10),(0x97fd2,2,11),(0x97bf3,2,12),(0x4bfdb,3,3),(0x980d3,3,4),(0x980b0,3,5),(0x97d32,3,6),(0x97e65,3,7),(0x97ef7,3,8),(0x97ef8,3,9),(0x97b62,3,10),(0x97c8b,3,11),(0x98118,3,12),(0x72d375f,3,54),(0x1616b3bc,3,58),(0x47d22aff,3,64),(0x4c13f,4,4),(0x9815b,4,5),(0x97c29,4,6),(0x97dea,4,7),(0x97ffc,4,8),(0x97d47,4,9),(0x97a29,4,10),(0x97d56,4,11),(0x98241,4,12),(0x4c280,5,5),(0x97c05,5,6),(0x97d7b,5,7),(0x981cb,5,8),(0x9804c,5,9),(0x97827,5,10),(0x97a9e,5,11),(0x98256,5,12),(0x4c0ab,6,6),(0x97d7b,6,7),(0x97e9b,6,8),(0x97d1f,6,9),(0x98016,6,10),(0x9810c,6,11),(0x979f0,6,12),(0x4c017,7,7),(0x97d45,7,8),(0x97e48,7,9),(0x9817b,7,10),(0x97f86,7,11),(0x97f5b,7,12),(0x4bfd7,8,8),(0x98096,8,9),(0x979a8,8,10),(0x97ad0,8,11),(0x97fe0,8,12),(0x4bee3,9,9),(0x97f60,9,10),(0x97fb9,9,11),(0x97e79,9,12),(0x4c357,10,10),(0x980ee,10,11),(0x97b66,10,12),(0x4bf4d,11,11),(0x97c47,11,12),(0x4cb6a85b,11,26),(0x6644b495,11,45),(0xb2e842d,11,66),(0x4c264,12,12),(0x3c9db07,13,47),(0xc7d9187,24,35),(0xa2fdc17,33,36),(0xd72c782,33,63),(0x8a427b2b,34,36),(0xe48a1d,34,40),(0x43ab0351,34,44),(0x3f1b1598,34,47),(0x25f302aa,34,62),(0x5aa5c4f5,34,66),(0x1da19cc3,35,46),(0x89452d1f,35,47),(0x3eaf9ff,35,52),(0x16e4240,35,53),(0x8999a0bc,35,60),(0x554c5107,35,63),(0x27674d2a,35,68),(0x37a8b61c,36,44),(0x537ded08,36,51),(0x644a14c8,36,53),(0x38835c70,36,66),(0x4d03d030,36,68),(0xd8778b,38,46),(0xb263c7,38,68),(0x179c72,39,46),(0xd0fc48,39,68),(0x10f30c7,40,46),(0x97b0852,44,67),(0x1003113,44,68),(0x7ac7e7b,44,69),(0x8175aa8,45,45),(0x3cf6afe0,45,53),(0x2fa6cf1,45,58),(0x497bd511,45,64),(0x79f024c,46,55),(0x1017a13,46,60),(0x541d814,47,47),(0x246b6d5,47,56),(0xea5a2e3,47,60),(0x43fe0b38,47,64),(0x1a582fca,48,63),(0x4079a597,53,60),(0x2b9b73e9,53,64),(0x12efc9ec,54,63),(0x784072d,54,68),(0xfe07b55,58,58),(0x1456e83d,58,66),(0xada414f,58,68),(0x13373cc1,59,68),(0xdf7e52,60,60),(0x35be7f3e,60,63),(0x23712853,63,64),(0x223d4595,63,69),(0x4949f90,64,66),(0x33a06d41,64,68),(0x2593a4e,68,69),(0x1238f0a0,69,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xce531,![11,14,30,12,40,-21,-2,4,-17,-23,-11,10,20]),(0xb1a4c,![27,-23,-17,0,-6,-9,-30,28,-18,2,40,3,29]),(0x909cb,![2,-24,-22,19,26,40,-24,-6,22,3,-40,-22,35]),(0xad5058,![1,-2,-1,1,2,4,0,0,-4,0,0,3,-4]),(0x15089b,![23,14,-19,-15,11,-14,24,7,-36,39,-19,-40,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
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
theorem conclusion : AffineWireTree.Solves t17897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17897

namespace W113Vega13.C00.N17898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x209da,0x1001010111002,[.raw 2 0x1f7757f 10 0x1450140013f06014102]⟩,⟨2,0x20796,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,7743,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,83387,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,4244,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,2809,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,57018,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,19034,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,93600,0x11021000011,[.raw 2 0x3d7dff5 10 0x1430201420224020b06]⟩,⟨2,91519,0x11012000011,[.raw 2 0x3d77ff5 14 0x143020140013f013a012f012c0a]⟩,⟨2,0x2a080,0x20110101100,[.raw 2 0x3fd775f 10 0x139020140013f013006]⟩,⟨2,18511,0x10210101100,[.raw 2 0x3df775f 8 0x13902013f020104]⟩,⟨2,44737,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,9860,0x1020110101100,[.raw 2 0x1fd775f 10 0x140013f013906013002]⟩,⟨2,6016,0x1102110000,[.raw 2 0x3f5f5ff 14 0x137020140013f013a012f012d0a]⟩,⟨2,9584,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201400138012d020b08]⟩,⟨2,57600,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x140013f013706013a012f012d06]⟩,⟨2,55571,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17898.length) := [(10131,0,0),(19262,0,1),(19566,0,2),(19631,0,3),(19406,0,4),(18985,0,5),(19398,0,6),(20245,0,7),(18901,0,8),(19745,0,9),(20113,0,10),(19715,0,11),(19785,0,12),(9845,1,1),(19552,1,2),(19547,1,3),(19670,1,4),(19817,1,5),(19638,1,6),(19199,1,7),(19851,1,8),(19491,1,9),(19319,1,10),(19501,1,11),(19457,1,12),(0x1e4a1a,1,63),(9775,2,2),(19599,2,3),(19594,2,4),(19601,2,5),(19614,2,6),(19539,2,7),(19559,2,8),(19551,2,9),(19575,2,10),(19535,2,11),(19605,2,12),(9772,3,3),(19515,3,4),(19520,3,5),(19569,3,6),(19706,3,7),(19464,3,8),(19580,3,9),(19632,3,10),(19600,3,11),(19618,3,12),(0x632a3,3,61),(0xc3177,3,66),(9790,4,4),(19677,4,5),(19578,4,6),(19423,4,7),(19779,4,8),(19517,4,9),(19425,4,10),(19561,4,11),(19471,4,12),(16337,4,68),(10035,5,5),(19671,5,6),(19064,5,7),(20087,5,8),(19445,5,9),(19058,5,10),(19423,5,11),(19396,5,12),(9763,6,6),(19469,6,7),(19736,6,8),(19520,6,9),(19447,6,10),(19573,6,11),(19563,6,12),(10126,7,7),(18860,7,8),(19708,7,9),(20138,7,10),(19719,7,11),(19810,7,12),(10112,8,8),(19418,8,9),(19054,8,10),(19426,8,11),(19340,8,12),(9786,9,9),(19706,9,10),(19619,9,11),(19590,9,12),(10026,10,10),(19672,10,11),(19736,10,12),(9798,11,11),(19623,11,12),(0xab280,11,26),(0x3fd41,11,33),(9821,12,12),(0xe9374,12,47),(0x73070,12,61),(0x34d78,12,64),(0x21456,13,35),(0x5f3a0,13,47),(0x8f39a,16,35),(0x1039f4,24,35),(0x4396c,32,36),(22136,33,44),(10046,33,61),(0x1d49e,33,64),(0x620ddb,34,36),(0xa021f,34,44),(0x126d98,34,63),(0x1b0fdb,34,66),(1568,35,39),(0x1e3cee,35,47),(0x111c15,35,62),(0x5752d,35,63),(0x6c911,35,67),(0x25e723,35,69),(38340,36,38),(24656,36,39),(0x4e3a1,36,48),(0x246688,36,53),(0xd083e,36,58),(0x150eca,36,68),(20260,39,46),(0x1a433,44,48),(0x1c5c2,44,51),(0x14086b,44,63),(0x49f77,44,65),(0x9902d,44,68),(0x7cfac,45,45),(0xc0271,45,48),(0x453a4,45,51),(50191,45,60),(0x2a645,45,64),(93480,45,67),(0x6fe23,47,55),(0xd4877,47,59),(0x28225,47,66),(0x1f2d3,47,69),(0x4e194,48,63),(24265,50,64),(0x18788,51,60),(0xbda81,51,63),(0x262d5,51,68),(0x854a6,53,60),(0x62f8c,54,68),(0x61979,55,68),(0x60f7c,58,61),(0x74ec5,59,63),(0x6c446,59,68),(0x480cc,60,65),(0x1eb23,60,68),(0xa3145,61,63),(0x6cc60,61,68),(89196,64,64),(0xb33a2,64,65),(0xb9da2,64,68),(0x1144a6,65,66),(0x481e1,69,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74891,![1,2,3,1,4,-2,-1,-1,-1,-1,-1,0,1]),(1013,![40,-19,-1,5,-9,-32,-8,40,-38,9,32,9,13]),(68081,![1,-1,-2,4,2,1,1,-1,-1,0,-1,-1,1]),(1422,![6,-15,-19,40,16,10,7,-8,-7,3,-5,-13,7])]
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
theorem conclusion : AffineWireTree.Solves t17898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17898

namespace W113Vega13.C00.N17899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x47acb1a93dd9e3c63bd70,0x1100100111200,[.raw 2 0x17df57f 8 0x143020135020604]⟩,⟨2,0x6b3d0ae3d55196745bbcc,0x1100100121100,[.raw 2 0x17df75f 22 0x14302553c3c393c33012901260a210a16180d019111]⟩,⟨2,0x5d1973d9c7b3016f9724,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1430135013106012d02]⟩,⟨2,0x8adcd7c567032941e51c,0x2100100111100,[.raw 2 0x37df55f 6 0x14302012b02]⟩,⟨2,0x1d939bf456ba36c04660a,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,0x34ad7b3dec1e2ae8a249e,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xffd5272ba2610fe9a014,0x110101210001,[.raw 2 0x35dddfd 27 0x413e373d783a322e052c02290182231220021d181301af15012f02]⟩,⟨2,0xe6c708416dc5f793c890,0x110121010001,[.raw 2 0x35dddfd 15 0x13e013d013a01360207020b012f02]⟩,⟨2,0x69d0b8b7460e313c8a410,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013a022f012d08]⟩,⟨2,0x67f788e3955abd8237a20,0x1101210000,[.raw 2 0x3f5ddff 10 0x137020140020b020006]⟩,⟨2,0x1783681c63f6e56ac59dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1d7e2590005243cf22332,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x306f62548997aa298c942,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x13e4fedaefc20f5ba4900,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x3ebac4efd34974eb33aa4,0x1002010101110,[.raw 2 0x1ff7757 28 0x12f0219437d3f193e323a19377d353230042801271e201e1d01fa17]⟩,⟨2,0x1fa9b554455b065bb9ec,0x120100111100,[.raw 2 0x37df55f 10 0x1430139013006012b02]⟩,⟨2,0x1bc196629a00af378d01c,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1430137013206013a012f012d06]⟩,⟨2,0x1416414feb7b2f881432a,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a0132012f0224020b0a013702]⟩,⟨2,0x2992033302797df5bdd6c,0x1001010111200,[.raw 2 0x1f7757f 6 0x14202014102]⟩,⟨2,0x4eb1874fecbf46dcba1c,0x1001210100110,[.raw 2 0x1f777d7 25 0x54305410f3f193e0a3b282f0a24061d021302101e15013a02]⟩,⟨2,0x1dfa82ae080d30dab022c,0x1021010100110,[.raw 2 0x1f777d7 12 0x13e013d0130022f08013a02]⟩,⟨2,0x19a3204a7cf1e237c0fa6,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x79c29e466348d24f2578,0x10210101100,[.raw 2 0x3df775f 8 0x13902013f020104]⟩,⟨2,0x2e84899f565679a9fafc8,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x9a8bf014a0ac134e5dad6,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,0x4d707e319b76993afa974,0x11211000011,[.raw 2 0x3d75ff5 28 0x323c323a193819374b35192e322b012804270196240a1d7d17014302]⟩,⟨2,0x594df2f4794ffef03d1e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1c54ab701d7eabee53024,0x1000110121100,[.raw 2 0x1fd775f 10 0x143013b013906013002]⟩,⟨2,0x155eec727fd7f77b16486,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13b0201430139013006]⟩,⟨2,0xeacd60bf031ba51e55bc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x22a9737531918a11d620c,0x1101001210011,[.raw 2 0x177ddf5 10 0x13f0223020106013902]⟩,⟨2,0x155a8a5b81a371d63d11c,0x1001010120110,[.raw 2 0x1f777d7 25 0x19430f3e0a3c0a330532192f052c021d0219060d1915013a02]⟩,⟨2,0xe0b42e15720ae8290e12,0x1110010201111,[.raw 2 0x15f7f55 10 0x140020b020006013702]⟩,⟨2,0xa01dfa71f57d84e8cda2,0x1101001110002,[.raw 2 0x177d5ff 14 0x13f022304013a0135012f022408]⟩,⟨2,0x59baaf8ff76c6d4186e4,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013a02]⟩,⟨2,0x50196d60abfedc43fa10,0x1110010201110,[.raw 2 0x15f7f57 10 0x140020b040137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17899.length) := [(0x381c8987240c445dafa92,3,38),(0xd9e47c8e1bea850789844,13,47),(0xa3f7b9a5d1b119aad27c,13,59),(0xa586e271c817e686a2968,13,60),(0xb4f8bae786237db1e8fe8,14,45),(0x80c2721e1a1198149226,14,59),(0xcd20483e04c18fc7b0964,14,60),(0xe5ef06edb9e51da039d4c,15,67),(0x19c11334fb27a8fe32a91e,16,53),(0x6261fe08342f72392ec96,16,62),(0xbc373a381be11466ecb98,17,67),(0x112ab8508db57422536d58,18,55),(0x8ab9a2e7e31ba223dd070,20,64),(0xa2fe732a824e2f6fc720,23,35),(0x1cc8612c64d1f135b03310,23,64),(0x388a5c674b2145b535b89c,24,35),(0x16e2f85ddfde173b3b5082,24,64),(0x548c703b671ae149f4bd0,25,53),(0x179f40ec1422500fa5edac,25,56),(0x10e5958884f391dc38ec30,25,63),(0x75d68c2692ae487aa7140,26,54),(0x2310e711dcb09ef62dd26,26,60),(0xbda1535ec73e4788ea11e,26,67),(0xab0010df2815c5d1d50,27,60),(0x78253d9abd89debab008a,31,45),(0x8e585bb356b4ac2b0a356,31,51),(0x2979ad7327eea8532636,31,64),(0x169f175cf0c46fb63d1fd0,32,36),(0xd07b3079588266125089a,32,63),(0x472965912c9f04bfdc9d34,33,36),(0x60b2ec3fa7244f57c04d4,33,45),(0x1bdbda7931f7eea07930c,34,40),(0x15761162285756fa32b22,35,40),(0x8211040b118e51fbfe2e,35,42),(0x3054d31e97ccc6fab90d,38,47),(0x97a4eb02343abadd0459,39,51),(0xd1f4fa1ebcf26a03862f,39,55),(0x8f89bdc0537c33481dd3,39,64),(0x387c9384e6c9bdf444a04,40,53),(0xe7aa8eff3ce6cc87fbe3,40,56),(0x471637c72dd7fe7e398eb,40,58),(0x19bb8869c4597e52378c5,40,60),(0x7afb4470fd51bb5a534b,40,62),(0x78044afd8e5d36e721cb,40,64),(0x6abcf84188651e9a7887,41,53),(0x1da84651698a25487c7e4,41,60),(0x3a4855b8b743e6049293e,43,43),(0xa583504b6a3f5c6628ff6,43,51),(0x16f27c7527141ebaa7da14,46,46),(0x2b47b53e6fe443d1bc157c,50,64),(0xad036b4f596f5d23b6ef4,53,54),(0xde9a3a786aa0ea1d8edb6,54,54),(0x407029562130de710c7953,55,55),(0x12989ef8226a5c6076d38e,57,62),(0xf79f1ba99203ea5fa69dc,61,61),(0x188d60366a7660c8b481d3,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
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
theorem conclusion : AffineWireTree.Solves t17899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17899

namespace W113Vega13.C00.N17902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x7640a62870fccd3df94068,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d012f012c020308]⟩,⟨2,0x28a48d2ff861a1ddf5b3de,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02413e373d783a322e052c02290182231220021d181301af15]⟩,⟨2,0x123c664b5f4859d60d2b6da,0x21001010011,[.raw 2 0x3f7ddf5 12 0x13302013d0139012f020b08]⟩,⟨2,0x29302fd655e41a748e8bae,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13d0133012f060139020b04]⟩,⟨2,0x1e6abace3651e04d639daf0,0x1002010101110,[.raw 2 0x1ff7757 28 0x12f0264404b3d19386435193002280127022614201e1d0a1c01fa17]⟩,⟨2,0xad942789f9472aeccd8ba6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1306608d899fd1f030c120,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xdf9ff1de6d10c061aee224,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x965d19ebf77ee2f5f3c1ca,0x1001021000011,[.raw 2 0x1f7dff5 31 0x14202193919360a350a34052e0a2204210620021d021c021a0210160f411b]⟩,⟨2,0x35d2dede24c68331f045172,0x1001012000011,[.raw 2 0x1f77ff5 22 0x14202012a012901280127012614214620141a01af11]⟩,⟨2,0x23198b3172922230bb305a0,0x1001011000012,[.raw 2 0x1f75ff7 10 0x14202013a0222020206]⟩,⟨2,0x27524845e9460d04d63196,0x1101021000011,[.raw 2 0x177dff5 21 0x142020b04053c0f39053705330221021a060f140f]⟩,⟨2,0x1f570dccba5602e5d2a1ec,0x1101010201110,[.raw 2 0x1777f57 31 0x12f020b040a42143e053d0a3a0a380a330a24142302210420021902131919]⟩,⟨2,0x124763f595621c24d1fa9b2,0x101201010001,[.raw 2 0x377ddfd 25 0x140020542053e053d053905330531052f0221021a06100f15]⟩,⟨2,0xc93e1d5cd7f9db0da32e60,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x6afc6fa66d52425ed2884e,0x11010000211,[.raw 2 0x3d77ff5 12 0x13502013d012f012c020308]⟩,⟨2,0x6a2cda99c13982108d690c,0x1001210100100,[.raw 2 0x1f777df 12 0x13f013e012f06013a020104]⟩,⟨2,0x9f38e4389492815e79c290,0x1001210101100,[.raw 2 0x1f7775f 12 0x13f0139012f060130022404]⟩,⟨2,0xb069aae61934586578cba,0x10210100100,[.raw 2 0x3df77df 10 0x13e02013f0203020106]⟩,⟨2,0x8dff6696a570a310ae796,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x10748ee98e91c16e73c4642,0x1001010100012,[.raw 2 0x1f777f7 10 0x142022204013a020204]⟩,⟨2,0x34abbef4517648030fd13c,0x1001010101012,[.raw 2 0x1f77777 19 0x1420222020306013d013a0135012c0202020b]⟩,⟨2,0x2429cbafc4595acbe769a24,0x1001010200011,[.raw 2 0x1f77ff5 24 0x142022204012a012901280127012614214620141a01af11]⟩,⟨2,0x75faf65a244601e5cafcca,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a02013e013d0130022f08]⟩,⟨2,0x7527c074e43be534091f9e,0x110120100100,[.raw 2 0x35df7df 10 0x13e020b04013b020304]⟩,⟨2,0x15b86a0c85686471d83dbb8,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩,⟨2,0x4f023133df0ba9639795c,0x120110101100,[.raw 2 0x37d775f 12 0x139020b04013d0133012f06]⟩,⟨2,0x4ad41b8bd96be253a437ba,0x101101010002,[.raw 2 0x375ddff 12 0x14002013202240223020308]⟩,⟨2,0x2192ee6999155e6a188854,0x11010000112,[.raw 2 0x3d77fd7 12 0x13502013f02240223020308]⟩,⟨2,0x1512060dc1a1a79cfa47fe,0x1120110101100,[.raw 2 0x17d775f 12 0x13d0139012f020b08013302]⟩,⟨2,0x5a1d725c46571607a8bc12,0x10201010011,[.raw 2 0x3dfddf5 14 0x133022404013f0139012f020b08]⟩,⟨2,0x168b5e93c05fff3c10037a,0x12001010011,[.raw 2 0x3dfddf5 12 0x13302013f0139012f020b08]⟩,⟨2,0xe8de60ec2b74bb7adb11fa,0x112001010011,[.raw 2 0x35fddf5 10 0x13002013f0139012f06]⟩,⟨2,0x5cdb62011dac13a58f8d10,0x1100101111200,[.raw 2 0x17dd57f 12 0x13d012f012c020308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17902.length) := [(0xade64dc48a1dfe224ac774,3,38),(0x25332b732717b328ce6d44,3,40),(0x4b7bfbf20104cdf98195c,13,13),(0x5995de8ea9067561129fac,13,14),(0x43c16779f509911e3bd0fa,13,63),(0x355b75b792a434cbb7be94,14,14),(0xec7b8af3c4527a5353b3a0,14,26),(0x22545ecd89d03b3d04a4870,14,33),(0x43c16779f509911e3bd0fa,14,45),(0x83dad5dd134f7f17a7e6fc,15,15),(0x132296b14d5c7371461070,15,40),(0x3f06f0af04982c67398d4,15,42),(0x31ab83e994599c96667e78,15,56),(0x3a8c047e6aef14d7f0190ac,16,16),(0x116cd7c74a61245d7bc513c,16,24),(0x1498ad403c115156e1b18fc,16,61),(0x186257092f599317e000476,20,66),(0x9cf04babb04576623e5186,22,53),(0x135173b9443a6d55f5de166,22,62),(0x76718ee7ba51163047d8782,22,66),(0xe1e2293f0489ef1d72bbb4,24,24),(0xd4b9bbaf611787a1f488dc,24,26),(0x2c974744debef29404c9202,25,56),(0x2c5b107414d40c90681a654,26,26),(0xe445b4dcd76d2333f3084,26,40),(0x5d9756606462a5079fd566,26,46),(0x5180c508cc41b80d47ec62a,26,66),(0xb7fcb5b0ddf6cd5837a1c0,29,33),(0x1ebb39327787d091c66933a,30,53),(0x168a1a03a51c7d8fff628d6,31,53),(0x368a2f3c347d32cad59f3c0,32,32),(0x652f5fcb070dbe19b4170,32,39),(0x54d9ee6a799f2e2f871a2f4,32,55),(0x11728ae3e7fa86badc1aca,33,42),(0x9ab0b10aa45354b92d6e70,33,63),(0x1b276362a7db944d90c93ee,33,64),(0x18609c4cd659709d126a4c6,34,38),(0xf5b5fd6cadfaee72c73dd0,34,40),(0xbc1bc41994319c285a192e,34,42),(0xaf957541b41d4d3ebc3e9c,35,40),(0x3254e6ded1587083300fce,35,42),(0x1f454b9e32ba2d289b8d14,36,39),(0x56e6f3e5b98a9c5d14cac6,38,47),(0x69e7485fcd0e1cce59deee,38,64),(0x10514d7079ab9f1771b6c08,38,66),(0x69ca3c161d8e956b0c6024,39,55),(0x2b2647aaa7249d6298a5d0,39,66),(0x12af453541c42b044a4d29,40,50),(0x45b57e2395cd1ff40a69fa,40,53),(0x5ccd1c8755badc17c0f58b,40,58),(0x104b63e77c07771e65a58a,41,51),(0x1183c2ce4ade78dab3e38b8,41,53),(0xbdd09337454d439f7069c,41,56),(0xa8733add74138e6f16276d,41,63),(0xbc4520a93d851489229599,41,64),(0x10e609d24c4b9a1cb4245a6,41,66),(0x482505d1393c21c0bc64d4,42,47),(0x5790635fa8f4b6488eef83c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17902

namespace W113Vega13.C00.N17903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,24408,0x1120100111100,[.raw 2 0x17df55f 10 0x142013d012f06014102]⟩,⟨2,0x26759,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,35168,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x366f0,0x21011000011,[.raw 2 0x3f75ff5 10 0x141020142013d012f06]⟩,⟨2,30304,0x11012000011,[.raw 2 0x3d77ff5 12 0x14102013d012f012c020308]⟩,⟨2,0x1949b,0x1001010101210,[.raw 2 0x1f77777 15 0x12f02013d013a0135012c0202020b]⟩,⟨2,3629,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x22dbc,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d0130012f06]⟩,⟨2,0x2c3ab,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d012f012d020308]⟩,⟨2,15948,0x10210101100,[.raw 2 0x3df775f 8 0x13902013f020104]⟩,⟨2,22745,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,8217,0x1101001210011,[.raw 2 0x177ddf5 10 0x13f0223020106013902]⟩,⟨2,9280,0x1102111000,[.raw 2 0x3f5f57f 12 0x137020304013d012f012d06]⟩,⟨2,12468,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,25819,0x110210001111,[.raw 2 0x35f7f55 16 0x1350224020b020308013d0137012f06]⟩,⟨2,4003,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17903.length) := [(939,0,0),(2932,0,1),(2460,0,2),(2313,0,3),(2439,0,4),(3450,0,5),(2756,0,6),(2518,0,7),(3269,0,8),(3005,0,9),(3015,0,10),(2000,0,11),(1835,0,12),(1145,1,1),(2460,1,2),(3255,1,3),(2497,1,4),(3110,1,5),(2668,1,6),(2712,1,7),(2877,1,8),(3133,1,9),(3109,1,10),(2200,1,11),(2327,1,12),(0x1641a6,1,64),(1059,2,2),(2881,2,3),(2389,2,4),(3508,2,5),(2778,2,6),(2392,2,7),(3205,2,8),(3075,2,9),(3181,2,10),(1778,2,11),(1963,2,12),(1525,3,3),(2790,3,4),(2699,3,5),(3957,3,6),(1899,3,7),(2604,3,8),(2874,3,9),(3210,3,10),(1711,3,11),(2494,3,12),(0xa8901,3,44),(0x4b5e2,3,51),(1114,4,4),(3473,4,5),(2869,4,6),(2217,4,7),(3332,4,8),(3064,4,9),(3170,4,10),(1595,4,11),(1904,4,12),(1043,5,5),(2753,5,6),(3367,5,7),(2433,5,8),(2447,5,9),(2263,5,10),(4263,5,11),(4095,5,12),(1893,6,6),(1952,6,7),(2576,6,8),(3013,6,9),(3141,6,10),(1934,6,11),(2731,6,12),(1607,7,7),(3384,7,8),(2945,7,9),(3015,7,10),(2566,7,11),(1869,7,12),(1370,8,8),(2452,8,9),(2274,8,10),(4064,8,11),(3964,8,12),(1359,9,9),(2794,9,10),(3153,9,11),(3188,9,12),(1457,10,10),(3255,10,11),(3044,10,12),(665,11,11),(1265,11,12),(0x48c5b,11,53),(719,12,12),(0x2ed2d,13,64),(0x4064b,17,35),(0x955bb,24,35),(0x22a5a,24,36),(10,26,39),(0x3e43b,26,58),(68468,26,60),(0x32097,29,47),(0x5536c,32,35),(72204,32,47),(0x39e2e,32,64),(7897,33,38),(2718,33,39),(0x31944,33,45),(0x1de09,33,47),(0x31846,33,58),(0x36c7e,33,59),(0x59606,33,61),(0x87364,34,36),(24498,34,38),(0x8dad1,34,44),(0xb02eb,34,45),(0x241b22,34,60),(90056,34,62),(0x58cfa,35,35),(12374,35,38),(0x20c90e,35,47),(0x5de0c,35,53),(0x1934ad,35,56),(0x12f938,35,62),(0x1e4cbb,35,64),(0x241398,35,66),(0x1f36a0,36,44),(0x7315f,36,50),(0xc947a,36,51),(0x8c388,36,56),(0xee0bc,36,61),(0x679a7d,36,66),(4472,39,53),(0x2704e,44,47),(0x41aad,44,51),(0x243a3,44,56),(0x6bb60,44,64),(0x44376,45,48),(0x6ffbf,45,51),(0x49f48,45,53),(0x6310c,46,47),(0x227d3,47,51),(0x2d2e2,47,53),(0x7264c,47,66),(0x3bab3,49,64),(28435,51,60),(0x646dc,51,64),(44611,52,64),(0x78589,53,54),(3601,54,61),(6515,54,64),(0x93326,55,64),(0x49556,58,61),(18852,60,61),(0x8844d,60,63),(0x7a7da,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16308,![3,-2,1,0,3,-1,-4,4,-1,-1,-1,2,1]),(44647,![1,-1,-1,-1,1,0,1,-1,-4,3,1,1,-1]),(880,![2,17,14,7,28,-21,5,15,-18,-8,-12,40,22]),(398,![13,-12,-9,0,-5,0,-40,37,-6,7,9,21,-31]),(46,![6,1,4,40,3,-16,18,-6,-24,10,18,-11,-24]),(723,![28,3,21,8,14,-25,5,12,-17,-9,-9,29,40]),(579,![21,-22,-8,40,-1,-5,-22,21,-15,13,13,12,-32]),(266,![3,26,-17,-1,4,-40,-3,25,15,4,4,-27,-2]),(600,![21,-15,-40,-15,5,25,-26,14,6,-4,-4,-8,30])]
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
theorem conclusion : AffineWireTree.Solves t17903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17903

namespace W113Vega13.C00.N17904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x11a30e1ec0496059fd10a0,0x1100100121100,[.raw 2 0x17df75f 24 0x14102553c23395533012901260a1f0a160a0f0e0d019113]⟩,⟨2,0x845257c3674ea696bc404,0x1100100111200,[.raw 2 0x17df57f 8 0x141020135020604]⟩,⟨2,0xbba109fb2e40536410b6c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x15c966838bcbb0d7a786d2,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x5760886961c0d267324aa,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013a012f012d0222020c0a]⟩,⟨2,0xab9e604b61c23a2cc4a62,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x7a61419ee1f7c510eac9e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x9f2bb97850d4f1d7fa144,0x110121010001,[.raw 2 0x35dddfd 15 0x13e013d013a01360207020b012f02]⟩,⟨2,0x1cb9112fca5e00dd7b954,0x112101010001,[.raw 2 0x35dddfd 28 0x64404b3d19386435193002280127022614201e1d0a1c01fa17012f02]⟩,⟨2,0x8c1fa8d0ee71542c26162,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0xaab81b97550d1611e8d96,0x120100111100,[.raw 2 0x37df55f 10 0x1410139013006012b02]⟩,⟨2,0x1c565664e59692b446694,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x5258cc504e0cd346562be,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0xa425c4c97449a4237470c,0x1001010120110,[.raw 2 0x1f777d7 29 0x19410a3e0a3c053705350a330532142f052c02190210060d1919013a02]⟩,⟨2,0xee5ce337a29619c134d90,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c39f7cd43c1084eed114,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02413e373d783a322e052c02290182231220021d181301af15]⟩,⟨2,0xcca42fe8cbd0a35e6a06,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1410137013206013a012f012d06]⟩,⟨2,0x19fd105e7c32047aec08e,0x1101001210001,[.raw 2 0x177ddfd 27 0x13f022304053c14390a330f2f14240a220221021e021d04101e15]⟩,⟨2,0x14a47a8292c54bf0681e,0x10210100100,[.raw 2 0x3df77df 12 0x13e02013f013a012f020108]⟩,⟨2,0x147314b5d716ec7b9ae530,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x78a73d515c586abf577a8,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13e02013f013a012f022302010a]⟩,⟨2,0x2f6909b469b48fe533130,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902013f0223020106]⟩,⟨2,0xa30cf462bf4290a5122ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x647f9a0cd353125ab1a7a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x647c9391ed10283b64fe8,0x11011200011,[.raw 2 0x3d75ff5 38 0x193c01af3a1939019637643302932e03c22b0428012702de2302ac22641e0a1d04bf1b014102]⟩,⟨2,0x4a624216ddaceae1f61f6,0x11211000011,[.raw 2 0x3d75ff5 29 0xf40143e2d3c2339233805350a2e412b022728240c1f161d6e19014102]⟩,⟨2,0x4cf87b7e882f1ff89064c,0x1101001210011,[.raw 2 0x177ddf5 10 0x13f0223020106013902]⟩,⟨2,0x67b7febc4c66d29463486,0x1101201010011,[.raw 2 0x177ddf5 8 0x13f020104013902]⟩,⟨2,0x3330d01b2505aa51517be,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013902]⟩,⟨2,0x4e1efb38a88d5dd302f58,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0xaf8be60548e6ebc05c6a,0x1000110121100,[.raw 2 0x1fd775f 10 0x141013b013906013002]⟩,⟨2,0x11cef8ef887f8b24a02c2,0x1000110120100,[.raw 2 0x1fd77df 14 0x141013e013b06013a0130012f06]⟩,⟨2,0x256e35367c066fd0c3642,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13b0201410139013006]⟩,⟨2,0xb6870fb0995f91b33e84,0x1110010201111,[.raw 2 0x15f7f55 14 0x13a012f012d0222020c0a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17904.length) := [(0x20f85f5b6ef4acb602cfc,3,38),(0x7ac79f3894523bcf8ade0,3,40),(0x35ef89447f11e0afb526b0,13,59),(0x2013a4c7e53cd50af20f48,14,45),(0xb13a826a2c9f31abe2136,15,65),(0x676e438d981085c779fbc,16,24),(0x4fc8aab4589ceffdc3a15e,16,62),(0x1ef89764895ce37ba0408,16,65),(0x24d94b0686e48d35b6b8e0,17,65),(0x16b98059cb3938c7569484,18,35),(0x40811f860bffa0214be194,18,51),(0x10c1fc7763802c3ca9e808,19,65),(0x5c0cc8d5cc0cf02f3c8d2c,20,36),(0x15c5b26bdd5d1ad427d1fc,22,35),(0x1a1de8d6d0674eee7cfe86,22,60),(0x409aeed51ce15f13fe802,23,65),(0xc1ac295aa71466e7ea4858,24,35),(0x152d5abdb33420af94c49e,25,50),(0x2565f264a82fb8c257ffa0,25,53),(0x3f663bbeadf7be5ff22322,25,56),(0x11843115b3f2ab7c24316e,25,65),(0x411b0bac3e281569b4fa34,26,35),(0x157fc2c3c30380507cbbc4,26,60),(0x3d0e4f3e452476290ccdda,26,65),(0x178bf1159e7f0e31f4b058,27,35),(0x12e1ba5ca98072f79aa16,29,60),(0x1546b0683b713a3a8ce52,29,64),(0x1a325cdfb414592ec9af12,30,64),(0xc7f753068ce59a4378550,31,51),(0x6b96c54de0bded457931a,31,60),(0x8c05fcbc9f1fd175342a,32,58),(0x714330fa65b022304e3214,32,64),(0xc300e25803ee51626fa578,33,36),(0x3eefcd75dca7919b53ede6,33,45),(0x32305ef2d969694e2dda4,35,40),(0x445923b46dfb5690f039a,35,42),(0xdfefd9dda7d88bf3aea38,36,38),(0x2af13893cc867b6cfd233,38,58),(0xe8ef7cc9a6e6dd26acd4,39,45),(0xb9f3e46821427b371c923,39,47),(0xab37063de67e074258262,39,51),(0x1bdb1ab2301970767ae84,39,53),(0x30350c2a2f76d4c64ee89,40,53),(0x1f2f7a81121fbc9721672,40,57),(0x44ca5ba0dd7fd5fa6388b,40,58),(0x3ba49369a49e2d698d73,40,60),(0x26c30b06405871cada15d,41,60),(0x5e2f1f876a50afaca6d33,41,64),(0x2029c83566791498f121d,42,60),(0x29fa18201017536ea4b394,43,43),(0x36b1351db41e6600bf8b96,43,51),(0x8e4587ad31ced89dc3968,46,46),(0x68e36f9bb08712c05b544d,54,54),(0x8d65f126367ba68d0ab1b2,55,55),(0x1d96ed142a95055fe70877,55,56),(0x296bad9dc45d9e7159af12,57,57),(0x24763f1a664c6cd2f1943e,61,61),(0x4a8211a84a437dcd5f3a2a,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17904

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17904 : AffineWireTree.Solves t17904 goal := N17904.conclusion
theorem solve17903 : AffineWireTree.Solves t17903 goal := N17903.conclusion
theorem solve17902 : AffineWireTree.Solves t17902 goal := N17902.conclusion
theorem solve17901 : AffineWireTree.Solves t17901 goal := AffineWireTree.combine t17901 l17901 goal solve17902 solve17903
theorem solve17900 : AffineWireTree.Solves t17900 goal := AffineWireTree.combine t17900 l17900 goal solve17901 solve17904
theorem solve17899 : AffineWireTree.Solves t17899 goal := N17899.conclusion
theorem solve17898 : AffineWireTree.Solves t17898 goal := N17898.conclusion
theorem solve17897 : AffineWireTree.Solves t17897 goal := N17897.conclusion
theorem solve17896 : AffineWireTree.Solves t17896 goal := AffineWireTree.combine t17896 l17896 goal solve17897 solve17898
theorem solve17895 : AffineWireTree.Solves t17895 goal := N17895.conclusion
theorem solve17894 : AffineWireTree.Solves t17894 goal := N17894.conclusion
theorem solve17893 : AffineWireTree.Solves t17893 goal := AffineWireTree.combine t17893 l17893 goal solve17894 solve17895
theorem solve17892 : AffineWireTree.Solves t17892 goal := N17892.conclusion
theorem solve17891 : AffineWireTree.Solves t17891 goal := AffineWireTree.combine t17891 l17891 goal solve17892 solve17893
theorem solve17890 : AffineWireTree.Solves t17890 goal := AffineWireTree.combine t17890 l17890 goal solve17891 solve17896
theorem solve17889 : AffineWireTree.Solves t17889 goal := AffineWireTree.combine t17889 l17889 goal solve17890 solve17899
theorem solve17888 : AffineWireTree.Solves t17888 goal := N17888.conclusion
theorem solve17887 : AffineWireTree.Solves t17887 goal := AffineWireTree.combine t17887 l17887 goal solve17888 solve17889
theorem solve17886 : AffineWireTree.Solves t17886 goal := N17886.conclusion
theorem solve17885 : AffineWireTree.Solves t17885 goal := AffineWireTree.combine t17885 l17885 goal solve17886 solve17887
theorem solve17884 : AffineWireTree.Solves t17884 goal := AffineWireTree.combine t17884 l17884 goal solve17885 solve17900
theorem solve17883 : AffineWireTree.Solves t17883 goal := N17883.conclusion
theorem solve17882 : AffineWireTree.Solves t17882 goal := N17882.conclusion
theorem solve17881 : AffineWireTree.Solves t17881 goal := N17881.conclusion
theorem solve17880 : AffineWireTree.Solves t17880 goal := N17880.conclusion
theorem solve17879 : AffineWireTree.Solves t17879 goal := AffineWireTree.combine t17879 l17879 goal solve17880 solve17881
theorem solve17878 : AffineWireTree.Solves t17878 goal := N17878.conclusion
theorem solve17877 : AffineWireTree.Solves t17877 goal := N17877.conclusion
theorem solve17876 : AffineWireTree.Solves t17876 goal := N17876.conclusion
theorem solve17875 : AffineWireTree.Solves t17875 goal := AffineWireTree.combine t17875 l17875 goal solve17876 solve17877
theorem solve17874 : AffineWireTree.Solves t17874 goal := N17874.conclusion
theorem solve17873 : AffineWireTree.Solves t17873 goal := N17873.conclusion
theorem solve17872 : AffineWireTree.Solves t17872 goal := AffineWireTree.combine t17872 l17872 goal solve17873 solve17874
theorem solve17871 : AffineWireTree.Solves t17871 goal := AffineWireTree.combine t17871 l17871 goal solve17872 solve17875
theorem solve17870 : AffineWireTree.Solves t17870 goal := AffineWireTree.combine t17870 l17870 goal solve17871 solve17878
theorem solve17869 : AffineWireTree.Solves t17869 goal := AffineWireTree.combine t17869 l17869 goal solve17870 solve17879
theorem solve17868 : AffineWireTree.Solves t17868 goal := AffineWireTree.combine t17868 l17868 goal solve17869 solve17882
theorem solve17867 : AffineWireTree.Solves t17867 goal := AffineWireTree.combine t17867 l17867 goal solve17868 solve17883
theorem solve17866 : AffineWireTree.Solves t17866 goal := AffineWireTree.combine t17866 l17866 goal solve17867 solve17884
theorem solve17865 : AffineWireTree.Solves t17865 goal := N17865.conclusion
theorem solve17864 : AffineWireTree.Solves t17864 goal := N17864.conclusion
theorem solve17863 : AffineWireTree.Solves t17863 goal := AffineWireTree.combine t17863 l17863 goal solve17864 solve17865
theorem solve17862 : AffineWireTree.Solves t17862 goal := AffineWireTree.combine t17862 l17862 goal solve17863 solve17866
theorem solve17861 : AffineWireTree.Solves t17861 goal := N17861.conclusion
theorem solve17860 : AffineWireTree.Solves t17860 goal := N17860.conclusion
theorem solve17859 : AffineWireTree.Solves t17859 goal := AffineWireTree.combine t17859 l17859 goal solve17860 solve17861
theorem solve17858 : AffineWireTree.Solves t17858 goal := N17858.conclusion
theorem solve17857 : AffineWireTree.Solves t17857 goal := AffineWireTree.combine t17857 l17857 goal solve17858 solve17859
theorem solve17856 : AffineWireTree.Solves t17856 goal := N17856.conclusion
theorem solve17855 : AffineWireTree.Solves t17855 goal := AffineWireTree.combine t17855 l17855 goal solve17856 solve17857
theorem solve17854 : AffineWireTree.Solves t17854 goal := N17854.conclusion
theorem solve17853 : AffineWireTree.Solves t17853 goal := AffineWireTree.combine t17853 l17853 goal solve17854 solve17855
theorem solve17852 : AffineWireTree.Solves t17852 goal := N17852.conclusion
theorem solve17851 : AffineWireTree.Solves t17851 goal := N17851.conclusion
theorem solve17850 : AffineWireTree.Solves t17850 goal := N17850.conclusion
theorem solve17849 : AffineWireTree.Solves t17849 goal := N17849.conclusion
theorem solve17848 : AffineWireTree.Solves t17848 goal := N17848.conclusion
theorem solve17847 : AffineWireTree.Solves t17847 goal := AffineWireTree.combine t17847 l17847 goal solve17848 solve17849
theorem solve17846 : AffineWireTree.Solves t17846 goal := AffineWireTree.combine t17846 l17846 goal solve17847 solve17850
theorem solve17845 : AffineWireTree.Solves t17845 goal := N17845.conclusion
theorem solve17844 : AffineWireTree.Solves t17844 goal := AffineWireTree.combine t17844 l17844 goal solve17845 solve17846
theorem solve17843 : AffineWireTree.Solves t17843 goal := N17843.conclusion
theorem solve17842 : AffineWireTree.Solves t17842 goal := AffineWireTree.combine t17842 l17842 goal solve17843 solve17844
theorem solve17841 : AffineWireTree.Solves t17841 goal := AffineWireTree.combine t17841 l17841 goal solve17842 solve17851
theorem solve17840 : AffineWireTree.Solves t17840 goal := N17840.conclusion
theorem solve17839 : AffineWireTree.Solves t17839 goal := AffineWireTree.combine t17839 l17839 goal solve17840 solve17841
theorem solve17838 : AffineWireTree.Solves t17838 goal := AffineWireTree.combine t17838 l17838 goal solve17839 solve17852
theorem solve17837 : AffineWireTree.Solves t17837 goal := N17837.conclusion
theorem solve17836 : AffineWireTree.Solves t17836 goal := AffineWireTree.combine t17836 l17836 goal solve17837 solve17838
theorem solve17835 : AffineWireTree.Solves t17835 goal := AffineWireTree.combine t17835 l17835 goal solve17836 solve17853
theorem solve17834 : AffineWireTree.Solves t17834 goal := AffineWireTree.combine t17834 l17834 goal solve17835 solve17862
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v17626 : Valid t17626 x := by
      refine push_valid 38 t17625 ⟨l17625, false⟩ x v17625 ?_
      change 0 ≤ evalLinear l17625 x
      rw [e17625]
      exact hpos 5767 (by decide)
    have e17626 : evalLinear l17626 x = signedMass w 1619 := eval_mask w 1619 l17626 (by decide +kernel)
    have v17627 : Valid t17627 x := by
      refine push_valid 38 t17626 ⟨l17626, false⟩ x v17626 ?_
      change 0 ≤ evalLinear l17626 x
      rw [e17626]
      exact hpos 1619 (by decide)
    have e17627 : evalLinear l17627 x = signedMass w 5255 := eval_mask w 5255 l17627 (by decide +kernel)
    have v17653 : Valid t17653 x := by
      refine push_valid 38 t17627 ⟨negLinear l17627, true⟩ x v17627 ?_
      change 0 < evalLinear (negLinear l17627) x
      rw [evalLinear_neg, e17627]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e17653 : evalLinear l17653 x = signedMass w 1671 := eval_mask w 1671 l17653 (by decide +kernel)
    have v17654 : Valid t17654 x := by
      refine push_valid 38 t17653 ⟨l17653, false⟩ x v17653 ?_
      change 0 ≤ evalLinear l17653 x
      rw [e17653]
      exact hpos 1671 (by decide)
    have e17654 : evalLinear l17654 x = signedMass w 5420 := eval_mask w 5420 l17654 (by decide +kernel)
    have v17700 : Valid t17700 x := by
      refine push_valid 38 t17654 ⟨negLinear l17654, true⟩ x v17654 ?_
      change 0 < evalLinear (negLinear l17654) x
      rw [evalLinear_neg, e17654]
      exact neg_pos.mpr (hneg 5420 (by decide))
    have e17700 : evalLinear l17700 x = signedMass w 7311 := eval_mask w 7311 l17700 (by decide +kernel)
    have v17732 : Valid t17732 x := by
      refine push_valid 38 t17700 ⟨negLinear l17700, true⟩ x v17700 ?_
      change 0 < evalLinear (negLinear l17700) x
      rw [evalLinear_neg, e17700]
      exact neg_pos.mpr (hneg 7311 (by decide))
    have e17732 : evalLinear l17732 x = signedMass w 3270 := eval_mask w 3270 l17732 (by decide +kernel)
    have v17766 : Valid t17766 x := by
      refine push_valid 38 t17732 ⟨negLinear l17732, true⟩ x v17732 ?_
      change 0 < evalLinear (negLinear l17732) x
      rw [evalLinear_neg, e17732]
      exact neg_pos.mpr (hneg 3270 (by decide))
    have e17766 : evalLinear l17766 x = signedMass w 6739 := eval_mask w 6739 l17766 (by decide +kernel)
    have v17778 : Valid t17778 x := by
      refine push_valid 38 t17766 ⟨negLinear l17766, true⟩ x v17766 ?_
      change 0 < evalLinear (negLinear l17766) x
      rw [evalLinear_neg, e17766]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e17778 : evalLinear l17778 x = signedMass w 4774 := eval_mask w 4774 l17778 (by decide +kernel)
    have v17832 : Valid t17832 x := by
      refine push_valid 38 t17778 ⟨negLinear l17778, true⟩ x v17778 ?_
      change 0 < evalLinear (negLinear l17778) x
      rw [evalLinear_neg, e17778]
      exact neg_pos.mpr (hneg 4774 (by decide))
    have e17832 : evalLinear l17832 x = signedMass w 4819 := eval_mask w 4819 l17832 (by decide +kernel)
    have v17833 : Valid t17833 x := by
      refine push_valid 38 t17832 ⟨l17832, false⟩ x v17832 ?_
      change 0 ≤ evalLinear l17832 x
      rw [e17832]
      exact hpos 4819 (by decide)
    have e17833 : evalLinear l17833 x = signedMass w 723 := eval_mask w 723 l17833 (by decide +kernel)
    have v17834 : Valid t17834 x := by
      refine push_valid 38 t17833 ⟨l17833, false⟩ x v17833 ?_
      change 0 ≤ evalLinear l17833 x
      rw [e17833]
      exact hpos 723 (by decide)
    exact solve17834 x (fun j => hw.nonneg _) (weights_mass w hw) v17834
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
