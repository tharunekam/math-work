import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
def t17779 := AffineClosure.positive t17778 l17778
def l17779 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17780 := AffineClosure.positive t17779 l17779
def l17780 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17781 := AffineClosure.positive t17780 l17780
def l17781 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17782 := AffineClosure.positive t17781 l17781
def l17782 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17783 := AffineClosure.positive t17782 l17782
def l17783 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t17784 := AffineClosure.positive t17783 l17783
def t17785 := AffineClosure.negative t17783 l17783
def l17785 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t17786 := AffineClosure.positive t17785 l17785
def l17786 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17787 := AffineClosure.positive t17786 l17786
def t17788 := AffineClosure.negative t17786 l17786
def t17789 := AffineClosure.negative t17785 l17785
def l17789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t17790 := AffineClosure.positive t17789 l17789
def t17791 := AffineClosure.negative t17789 l17789
def t17792 := AffineClosure.negative t17782 l17782
def l17792 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17793 := AffineClosure.positive t17792 l17792
def t17794 := AffineClosure.negative t17792 l17792
def t17795 := AffineClosure.negative t17781 l17781
def l17795 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17796 := AffineClosure.positive t17795 l17795
def t17797 := AffineClosure.negative t17795 l17795
def l17797 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17798 := AffineClosure.positive t17797 l17797
def l17798 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t17799 := AffineClosure.positive t17798 l17798
def l17799 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t17800 := AffineClosure.positive t17799 l17799
def l17800 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t17801 := AffineClosure.positive t17800 l17800
def t17802 := AffineClosure.negative t17800 l17800
def l17802 : Linear 13 := ![1,1,1,1,1,-1,-1,1,-1,-1,1,1,-1]
def t17803 := AffineClosure.positive t17802 l17802
def t17804 := AffineClosure.negative t17802 l17802
def t17805 := AffineClosure.negative t17799 l17799
def l17805 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,-1]
def t17806 := AffineClosure.positive t17805 l17805
def t17807 := AffineClosure.negative t17805 l17805
def t17808 := AffineClosure.negative t17798 l17798
def l17808 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17809 := AffineClosure.positive t17808 l17808
def t17810 := AffineClosure.negative t17808 l17808
def t17811 := AffineClosure.negative t17797 l17797
def l17811 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17812 := AffineClosure.positive t17811 l17811
def l17812 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t17813 := AffineClosure.positive t17812 l17812
def l17813 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t17814 := AffineClosure.positive t17813 l17813
def l17814 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17815 := AffineClosure.positive t17814 l17814
def t17816 := AffineClosure.negative t17814 l17814
def t17817 := AffineClosure.negative t17813 l17813
def t17818 := AffineClosure.negative t17812 l17812
def t17819 := AffineClosure.negative t17811 l17811
def t17820 := AffineClosure.negative t17780 l17780
def l17820 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17821 := AffineClosure.positive t17820 l17820
def l17821 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17822 := AffineClosure.positive t17821 l17821
def t17823 := AffineClosure.negative t17821 l17821
def l17823 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t17824 := AffineClosure.positive t17823 l17823
def t17825 := AffineClosure.negative t17823 l17823
def t17826 := AffineClosure.negative t17820 l17820
def l17826 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t17827 := AffineClosure.positive t17826 l17826
def t17828 := AffineClosure.negative t17826 l17826
def t17829 := AffineClosure.negative t17779 l17779
def l17829 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17830 := AffineClosure.positive t17829 l17829
def t17831 := AffineClosure.negative t17829 l17829
end W113Vega13.C00

namespace W113Vega13.C00.N17784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3db6d,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,18294,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2b03b,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,50423,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,78528,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2f8ae,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,60410,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,33823,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,1127,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,6988,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013a02]⟩,⟨2,0x19406,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,23275,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17784.length) := [(2461,0,0),(5865,0,1),(7010,0,2),(6871,0,3),(5994,0,4),(7206,0,5),(6671,0,6),(4764,0,7),(5856,0,8),(5843,0,9),(5896,0,10),(5873,0,11),(6040,0,12),(3042,1,1),(6635,1,2),(6440,1,3),(6203,1,4),(6283,1,5),(6264,1,6),(5533,1,7),(5970,1,8),(5985,1,9),(6121,1,10),(6264,1,11),(6061,1,12),(3451,2,2),(6204,2,3),(6868,2,4),(4666,2,5),(5849,2,6),(6084,2,7),(5937,2,8),(5906,2,9),(6618,2,10),(7111,2,11),(6400,2,12),(2959,3,3),(6498,3,4),(5054,3,5),(5844,3,6),(6594,3,7),(6089,3,8),(6118,3,9),(6445,3,10),(6642,3,11),(0x63a2a,3,12),(0x3324f,3,24),(10395,3,40),(49394,3,44),(0x14f8c8,3,61),(3304,4,4),(5832,4,5),(6321,4,6),(5404,4,7),(5898,4,8),(5825,4,9),(6288,4,10),(6339,4,11),(6622,4,12),(2682,5,5),(5527,5,6),(7974,5,7),(6500,5,8),(6561,5,9),(6196,5,10),(5987,5,11),(6045,5,12),(2966,6,6),(6589,6,7),(6181,6,8),(6176,6,9),(6279,6,10),(6248,6,11),(6355,6,12),(2676,7,7),(6154,7,8),(6155,7,9),(5538,7,10),(5407,7,11),(5607,7,12),(3091,8,8),(6192,8,9),(5969,8,10),(5911,8,11),(5886,8,12),(3095,9,9),(6000,9,10),(5904,9,11),(5896,9,12),(3053,10,10),(6223,10,11),(6242,10,12),(3365,11,11),(0xdf21b,11,12),(83770,11,24),(0x8958a,11,33),(0x22de5b,11,44),(0x209400,11,50),(89254,11,58),(0x140591,11,61),(3910,12,12),(0x544a9,12,33),(319,12,63),(7081,13,61),(0x54e46,14,35),(0x1b612,15,45),(26572,15,53),(21341,15,54),(96283,15,59),(0x3912f,15,62),(86482,16,61),(0x460d5,16,63),(64951,20,36),(0x1db17,22,63),(0x1807c2,24,35),(0x58ac0,24,36),(0x1d523,24,48),(36828,24,54),(23235,24,56),(26816,24,59),(0x28647e,32,36),(20177,32,63),(0x4aa17,33,36),(4149,34,40),(0x4cfa5,34,55),(0x11d726,34,57),(0x3cd0d,34,61),(0x1bca9,34,62),(0xa4d2a,34,63),(0xd6bb7,35,53),(0xe37b0,35,55),(0xcce8c,35,58),(0x1d116,35,62),(0x28a9d4,35,63),(61280,36,44),(0x21e509,36,47),(0x3c39e6,36,50),(0xbb940,36,51),(55132,36,53),(0x2b027,36,55),(0x272741,36,56),(0x11258e,36,58),(6591,38,56),(8457,39,63),(15778,40,53),(3047,40,56),(8174,40,61),(33881,44,46),(0x6d0b9,44,56),(0xac837,48,61),(0x3db6d,50,61),(0x780ec,51,63),(0x55b93,53,61),(0x86d8d,53,62),(0x105042,54,62),(0x63872,55,58),(0xabb9a,56,61),(0x851e5,56,63),(0x3a59a,57,58),(0x21673,57,63),(0x771a1,58,58),(0x2542b,58,59),(0x36999,58,63),(0x799b4,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74914,![2,-3,-3,0,4,0,0,-4,3,3,-3,3,0]),(1537,![6,6,8,0,-4,-10,-6,6,2,2,2,23,-40]),(1031,![8,11,40,16,27,-30,3,-27,-12,-12,13,23,22]),(1691,![37,12,-19,-21,7,-40,-16,37,6,6,10,14,-1])]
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
theorem conclusion : AffineWireTree.Solves t17784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17784

namespace W113Vega13.C00.N17787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xafbd1a2ba7a067f2c,0x12010000111,[.raw 2 0x3df7fd5 8 0x135020134020c04]⟩,⟨2,0x10c2a98729f248c26,0x12010001111,[.raw 2 0x3df7f55 12 0x1350203040137020c020b06]⟩,⟨2,0x7d504355bb13f7002,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x125859e7083f2b06ea,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2ea302e7083b60668,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,0x32150abf4316aa232,0x101102110000,[.raw 2 0x375f5ff 12 0x137020b04013e020c020306]⟩,⟨2,0x181fe7f654517fccc8,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x168733ea080f33a52,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4526acf652d181506,0x1101102110000,[.raw 2 0x175f5ff 12 0x137020c020b06013e020304]⟩,⟨2,0x9a6a70895352b58a8,0x11010000211,[.raw 2 0x3d77ff5 10 0x13502012c020c020306]⟩,⟨2,0x24b8ca7f5449951fc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x11fb81f3d3a2ce589e,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x1410205400f3f0a3d0f390a1f04110210040e280b0a032315]⟩,⟨2,0xa1cf96c5690e3b53c,0x1001010120001,[.raw 2 0x1f777fd 21 0x14102053f053d053504210220021102100a0b0f11]⟩,⟨2,0x3639982a74882064,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x19a6306a3349357022,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18ed3af64c84440306,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x4b5309cbc50512d20,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x137020c0401350224020b020308]⟩,⟨2,0x1c77108e32645035e,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x73a5f88cd0b233426,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013c02]⟩,⟨2,0x2f1ee48e56b66fde0,0x1101010100120,[.raw 2 0x17777df 12 0x13a020b0401330224020306]⟩,⟨2,0x3a24e0717776261fa,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩,⟨2,0x905a53b8e720f619c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x62c59c5f78cc6369e,0x110101021110,[.raw 2 0x35ddf57 21 0x53f053d053504210220021102100a0b0f11014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17787.length) := [(0x5708ebd28d5b3ea38,0,24),(0x385645b45d41a6cf6,3,39),(0xb5f17dbd197dfd238,3,40),(0x4f213477b042040718,11,14),(0x4c6d6d8c3e2978d938,11,17),(0x3e2548b26ee4466bc4,11,33),(0x181ef02268c31aefbc,12,26),(0x3356f1b06fc63f4,13,53),(0x3793d0d2a14c5f0346,13,65),(0x5aac4f6eab04cc3bf6,14,61),(0x3b16ddb5142f17534,15,36),(0x1bde4feb1e113dc444,15,53),(0xabb618b0ddd0ea6d0,15,62),(0x3ce0dd783bac81a28,16,16),(0x19561879d91214f98c,16,47),(0x40b16647d277b6d2a,16,56),(0x627edc94bdd72c9ec,16,57),(0x25cb892e4b79375d26,17,63),(0x177a3cd70740e1b4c,18,18),(0x9b4e87e8ffee114ce,18,63),(0xaf7c285ee49ed5ee0,18,64),(0x715e643cb418f77be,19,56),(0x74bff7a6b252a4c360,20,36),(0x9adda694f9d539ea8,21,64),(0x17d9d9d4241c83b24e,22,64),(0x788655cb1d917c7e4,24,33),(0x1056f80bd7b829248,24,34),(0x17161d42f4aa0908054,24,35),(0x2ac70a68b87c9d29b8,24,36),(0x53989989bce92391ae,24,56),(0xe0808084dddd8301e,24,65),(0x5ae81f81ba06d5094,25,56),(0x273a28692f97020d0,26,56),(0x2cc128c2f993c209a,26,61),(0xf4be677b7e8ad3fa0,26,65),(0xc3d607046864c76ba,27,65),(0xade4392531acfcb4c,28,64),(0x16d63e5c0ab31fb3d8,29,36),(0x9e00c3ba0361845d6,29,65),(0x2ce9e2652dc71b2cec,31,53),(0x188666f031843cd3da,32,64),(0x188ec4cc84b87df888,33,33),(0xd5fd43987ef3ae02a,33,50),(0x22b6b59749be123760,33,63),(0x6a8c213703463e61e,35,39),(0x70d187daf764cba272,35,64),(0x1150b607edfcba9122,36,38),(0x2d622bec82bcfce54,36,42),(0x5366afd71ac32cf43,39,64),(0x43fda2f669628e368,40,59),(0x23b0c7682c6dfed1e,41,65),(0x60ceadef7c708613,42,64),(0x4cdbdb6c9558c1e0,42,65),(0xb412e19ea88c8f0fd,44,44),(0x102a4809587757124a,44,63),(0x172760e05fdc8e652d,45,50),(0xe9157b6202b3b1cd16,45,53),(0x14554b2ff5b6a1d142,47,47),(0x263dc02b4bc5b11f10,48,61),(0x5bae982884eb55aa8d,50,50),(0x4645428cae042a19e6,50,61),(0x20a1fac2daa13c21ec,50,65),(0x100544bb4632684817,53,61),(0x20d3a80fdd54d6d278,53,65),(0xa34974e734fd87ed73,55,64),(0x80e06f132f7cfaa1a6,56,61),(0xd16e46d78f9063d25,56,63),(0x3d2830b7ded7e76b1c,61,61),(0x4daae62774e0e06702,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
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
theorem conclusion : AffineWireTree.Solves t17787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17787

namespace W113Vega13.C00.N17788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9317d4c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x5523456,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x3cb5e0a,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x1b65f,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩,⟨2,0xa544067,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x949dc3,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xd29363,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x66d4478,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xe3b0e0,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c022204014102]⟩,⟨2,0xc4d745c,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0xbba6f0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x7cf4a26,0x110101001120,[.raw 2 0x35ddf5f 8 0x14102013c022204]⟩,⟨2,0xd5a7e2,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x8f8fbb,0x1110101211001,[.raw 2 0x15ddd7d 31 0x32414b383230012a092801fa2402ac233221142003900c3200029317014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17788.length) := [(0x54bad,0,0),(0xa95d2,0,1),(0xa935b,0,2),(0xa9477,0,3),(0xa93cf,0,4),(0xa9204,0,5),(0xa9388,0,6),(0xa9937,0,7),(0xa9002,0,8),(0xa96cf,0,9),(0xa97d0,0,10),(0xa93c1,0,11),(0xa923f,0,12),(0xff4d043,0,15),(0x54a0b,1,1),(0xa93fa,1,2),(0xa95ae,1,3),(0xa912a,1,4),(0xa9561,1,5),(0xa939a,1,6),(0xa96dc,1,7),(0xa9407,1,8),(0xa94a5,1,9),(0xa967d,1,10),(0xa9400,1,11),(0xa9142,1,12),(0x54b4d,2,2),(0xa930d,2,3),(0xa8c9e,2,4),(0xa9a6e,2,5),(0xa90ad,2,6),(0xa9724,2,7),(0xa962a,2,8),(0xa9320,2,9),(0xa947b,2,10),(0xa9286,2,11),(0xa8f6c,2,12),(0x5475a,3,3),(0xa9ac9,3,4),(0xa9403,3,5),(0xa97b2,3,6),(0xa9204,3,7),(0xa93f1,3,8),(0xa9452,3,9),(0xa909e,3,10),(0xa9633,3,11),(0xa9986,3,12),(0x146c8406,3,15),(0x2cf6e1,3,32),(0x44da9c81,3,36),(0x2c1ba60a,3,44),(0x226df9f4,3,56),(0xa216154,3,63),(0x54a28,4,4),(0xa9758,4,5),(0xa98fb,4,6),(0xa91e4,4,7),(0xa9609,4,8),(0xa94a1,4,9),(0xa94df,4,10),(0xa971c,4,11),(0xa963e,4,12),(0x54973,5,5),(0xa92b8,5,6),(0xa9122,5,7),(0xa9719,5,8),(0xa9337,5,9),(0xa92fa,5,10),(0xa940e,5,11),(0xa98dd,5,12),(0x54d14,6,6),(0xa8fdf,6,7),(0xa963d,6,8),(0xa941b,6,9),(0xa92e3,6,10),(0xa9724,6,11),(0xa970e,6,12),(0x54e61,7,7),(0xa8ebd,7,8),(0xa971b,7,9),(0xa9915,7,10),(0xa919c,7,11),(0xa8fe0,7,12),(0x54bc7,8,8),(0xa9390,8,9),(0xa9081,8,10),(0xa97ff,8,11),(0xa9833,8,12),(0x54a75,9,9),(0xa95dd,9,10),(0xa91a6,9,11),(0xa9345,9,12),(0x54af9,10,10),(0xa93a7,10,11),(0xa927f,10,12),(0x548e5,11,11),(0xa982c,11,12),(0x5258bff,11,24),(0xe9e3d71,11,26),(0x252bda85,11,32),(0x3211d055,11,33),(0x895359f,11,44),(0x32cc822e,11,50),(0x128da49,11,51),(0x6d3adea1,11,53),(0x4c182516,11,61),(0x54e1f,12,12),(0x1375740a,12,15),(0xa4b46fe,12,33),(0x34d1a7fb,12,34),(0x49e994ec,12,54),(0x67872e1,14,36),(0x586fd3,15,43),(0xbe0f9fe,15,45),(0x2190d73,15,50),(0xfb9edca,15,62),(0x2eff59b,15,65),(0x1822828a,17,36),(0x1818c46c,18,34),(0x36a6c86,18,63),(0x3f7161b5,24,34),(0x43b079fc,24,35),(0x6c70af9,24,53),(0x103b4c9a,24,63),(0x5077bc,26,50),(0xcd4d52c,26,53),(0x279b4179,32,36),(0x16b6f3d,32,56),(0x4f59536f,34,44),(0x3a1508d0,34,57),(0x210b5510,34,62),(0x757ada60,35,36),(0x46be76b,35,40),(0x28d9cf6c,35,53),(0xc6e089c6,35,64),(0x4535a899,36,50),(0x81b55508,36,53),(0x33d6db2,36,56),(0x30fec231,36,57),(0x9e6aab,36,62),(0x5be8c453,36,65),(0x9109a8,40,64),(0x1a07c31,44,63),(0x6899a6ec,45,53),(0x774b24f,45,61),(0x42d869d,45,63),(0x3e710e5e,53,61),(0x8fdb24c,56,57),(0xb54917c,56,65),(0x3d389a5,57,64),(0x4a9da33,60,62),(0x103ea24,61,63),(0x1b4bed78,62,63),(0x1df196,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x442af9,![1,0,-1,-4,0,1,0,1,0,0,-1,0,0]),(0x245af8,![14,0,-5,-40,4,13,3,5,-3,-3,-14,-1,-1]),(0x97b32,![4,8,29,-7,-23,9,-40,25,-5,-5,13,7,9]),(0x52c88,![18,8,10,0,40,-29,-8,-16,-10,-6,28,8,10]),(0x34b52,![23,17,-6,-17,40,-32,0,14,-10,-1,-7,7,10]),(0x68f35,![19,-10,1,40,-2,-17,-7,2,4,-1,23,17,0]),(0x132335,![18,2,0,-12,-21,2,-25,40,-24,17,14,-20,-28]),(0x9b677,![6,-1,-6,6,2,-8,4,2,17,-18,5,-40,4]),(0xab60f,![34,7,-31,11,34,-40,16,20,-26,9,19,10,13]),(0x2e100,![16,-16,-22,40,5,-4,8,-13,35,-14,2,-32,-38]),(0x62f3a,![12,15,19,-17,-18,-15,-7,21,-13,-1,13,-11,-40]),(0x552e3,![2,15,29,-13,40,-39,4,-16,-5,-2,2,2,23]),(0x4303832,![3,0,-4,-4,1,-1,3,2,-2,0,0,0,1]),(0xf6249,![6,-1,8,-4,-8,17,-19,11,-11,-2,5,-5,40])]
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
theorem conclusion : AffineWireTree.Solves t17788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17788

namespace W113Vega13.C00.N17790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0xa921efd7047ecd6f89ae02,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3b14428a2716f57bf672ec,0x10012000111,[.raw 2 0x3df7fd5 19 0x13e020541053d0537041202110210020f0f0f]⟩,⟨2,0x607db93a50ddf641e4259c8,0x110201000011,[.raw 2 0x35fdff5 24 0x141022404012a01290128012701261421141a461801af11]⟩,⟨2,0x780007f3738ce2c39dc532,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13e020c04013402]⟩,⟨2,0xe59373288e1e7e34556f4d4,0x112001000011,[.raw 2 0x35fdff5 22 0x14102012a01290128012701261421141a461801af11]⟩,⟨2,0xcd69b789ddeb23c2f200326,0x111002000011,[.raw 2 0x357fff5 25 0x141020a400f3e053d05310f2f0f2c0a2402180417040f1915]⟩,⟨2,0x25a07a28a056532f1c4b130,0x110101011021,[.raw 2 0x35ddd7d 29 0xa411440193f0a3814360a231e220821061f0212041028033719013a02]⟩,⟨2,0x68414fe80ae7b1f4840edaa,0x10011000112,[.raw 2 0x3df5fd7 8 0x13e020138020b04]⟩,⟨2,0x83836f813493b3e7488adc,0x110201001011,[.raw 2 0x35fdf75 35 0x1410224020306323a193701af3201af2c03290228642432220a1d018218140d02de17]⟩,⟨2,0x7be0e8a850513f67a05946,0x110101001021,[.raw 2 0x35ddf7d 25 0x1410224020306053f0f3a0530052c041a0218020f020d1411]⟩,⟨2,0x5349663a69c9d8a15f620a0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020140012f012d06]⟩,⟨2,0x3a1c32352df982ef171f28e,0x20011000111,[.raw 2 0x3ff5fd5 29 0x13e0237410a3f053d053a1e3805340531052f041802110210160f2819]⟩,⟨2,0x210bcc1523a4e64c26c6122,0x110211000110,[.raw 2 0x35f5fd7 29 0xa410a3f053d053a0a39052d052c1424021f0418040e1e0b1419013802]⟩,⟨2,0x574bfc5c345d21e24b13ede,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩,⟨2,0x169b914e9824bb9e7e5437e,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0xfb97e1030dc24c96fd203c,0x1001001210011,[.raw 2 0x1f7ddf5 29 0xa410a3f053e053a0538052c0a23041a02190412140c14170139020b04]⟩,⟨2,0xb7f1b2cab42df0f2461896,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x26ef27b6fccb9edb3a3cf36,0x1001010100120,[.raw 2 0x1f777df 29 0x13a020a411440193f0a3814360a231e220821061f0212041028033719]⟩,⟨2,0x1eb48e61fa60cfdacfc13d4,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a020a4105390a38053602285a245a23122104200c1c5a15]⟩,⟨2,0xfaaa11a4fd83e077c19fb4e,0x120101000011,[.raw 2 0x37ddff5 35 0x14102240428412340233d05391e351e3328320126018c230e202a180a161a0f01821b]⟩,⟨2,0x50ff88c1546f1654f08f0f2,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x17de43eff1bd2f95c809620,0x10110201100,[.raw 2 0x3dd7f5f 29 0x1390219410540053f053d05380a360f2c3223081a0c133c0c140b3c19]⟩,⟨2,0x176c8d84c8dd3ac230a8874,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x22da97c5a6f72735b91bc6e,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201400135012f06]⟩,⟨2,0xe4a1ba0cc1dc4861dc44da,0x1110101011002,[.raw 2 0x15ddd7f 6 0x14002012e02]⟩,⟨2,0xdc01f9df94e933b6e981f0,0x100101210100,[.raw 2 0x37ddddf 29 0x12c021e410a401e3e193d0539193805320f2f01284622041608103219]⟩,⟨2,0x39ed7518c1c8bdc3343b3d0,0x1001010111020,[.raw 2 0x1f7757f 12 0x13d02220401410224020206]⟩,⟨2,0x158f54200ef9a4c2ae974be,0x1011010001211,[.raw 2 0x1d77f75 10 0x1400135012f06012c02]⟩,⟨2,0x104b05cd379f50dda7aa3d8,0x1001010121010,[.raw 2 0x1f77777 12 0x13d02220401400135012c06]⟩,⟨2,0x89fa98ee867cfd39c22cfa,0x1001012010011,[.raw 2 0x1f77df5 14 0x13c02014101400139012f012c0a]⟩,⟨2,0xa9b3581898f944dc856e2,0x1001200111001,[.raw 2 0x1f7f57d 29 0x138020a410a3f053d053a0a39052d052c1424021f0418040e1e0b1419]⟩,⟨2,0x326667c8908075f78f4888,0x10101200101,[.raw 2 0x3dddfdd 20 0x141013e01390138012c020c0c013d0222020b06]⟩,⟨2,0x1e1743a047bf4cc43d6aa7a,0x11010200011,[.raw 2 0x3d77ff5 12 0x13b0222040140012f012c06]⟩,⟨2,0x16b6926c64985ca78236288,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x17959b00fc9a1d02eb31e6c,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013c02]⟩,⟨2,0x4bfe98fbdc4e8fff7758254,0x110101200100,[.raw 2 0x35ddfdf 16 0x1410139012c020c08013c0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17790.length) := [(0x13cfa75a609ef12956a4ea3e,13,45),(0x766d61cdadab2a108c76574,13,62),(0x9c2561e6e63a86224a63ee8,13,64),(0x5f98bf06ec322816e9af5dc,13,65),(0x288757adbef998dd1dbf94,15,15),(0xb57c8fed41755f29d423c40,15,31),(0x13b3f7650f383d45b31e216,15,45),(0x3e57ae840ccf9a324814ecc,16,16),(0x2beffd928c01d472be3e000,17,17),(0xe08b02975b17bafb235bb4,17,18),(0x72fa92ee031c9c1afd92f50,17,61),(0x42317688b4777bbcd67e4b6,17,63),(0x8a2464e5f6c132630d7e84,18,32),(0x73a671b885f652c8130f49e,18,52),(0xc07f0bde028f8f07e554b36,18,63),(0x114215194eb50ac602ba338c,20,62),(0x256deacd04b6c7a04ac741c,22,62),(0xbaa3bf554b8ec2f0aafbfc6,23,61),(0x7f2f1a45668c28d5f4d5a74,24,24),(0x6be3d17796c2c34d12d3188,24,25),(0x5ad6a652b4d9d08fd571c52,24,58),(0x85b3db293ac4f8db9bdf184,25,26),(0x2342e9f8d09b499bf6f76da,25,53),(0x4ecd657f3d736aedc67e80c,26,26),(0xf12c28f3929adb9bac1de80,26,35),(0x8ce29b0a7e51a59a77a5b8a,26,61),(0x806923c7fbea86afdd158b8,27,65),(0x1384a06380ebf4c07c93a78,28,61),(0xbd4d862c6a56a3a0c762d6a,29,44),(0x14d70e76f4d901dd243e12c2,29,61),(0x19cc09c853b2d2e3643669be,29,62),(0x1fe61444780361404a0bda86,31,65),(0xa124c55ba8a21f54b12924,32,32),(0x11fffbf691048b18ff281a30,33,35),(0x864494ef6f5b8668c34ef08,33,45),(0x12a2aba82c16485ef7d3b776,33,64),(0x7d77fd8263f90bc3347b4e6,33,65),(0x1dcf8c32cbabc2dff56edf2,35,40),(0x4674f10198d4624ad6a8b84,35,41),(0x2abb803f40c292800447840,35,42),(0x93856dbfd64fb73bc370680,36,38),(0x2be5b1872d732fd0bafa2d4,36,42),(0x1543229332fa6d73a24d797,38,44),(0x44a30382519127d303b6c7,38,61),(0x31261848e0394d04fd3bd,38,62),(0x7923f5c6c8072a2695e593,39,56),(0xe9b046508a94f95c9caf45,39,61),(0x770bb7298c0d384df804f0,39,65),(0x37ac0f9f7bd04e5caeeb68e,40,56),(0x23c4040215c746ebda24e05,41,64),(0x2df266f72f0939e01f8f501,41,65),(0x1e728732f13b4d9f3a2dab6,42,58),(0x22e4a9629df9bd1f869390,42,63),(0x2965311901b087d6372838c5,55,55),(0x17d09a608ad359a42ad395ff,57,57),(0x578d3c0d711e5202c3ff9a3,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17790

namespace W113Vega13.C00.N17791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,26940,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,56592,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020140012f012d06]⟩,⟨2,16036,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,74743,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0201400135012c020308]⟩,⟨2,0x24e0d,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,69,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,45458,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,44330,0x110101211001,[.raw 2 0x35ddd7d 19 0xa40053905361e241e230221081c1e0f013a02]⟩,⟨2,40083,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,13217,0x10012000111,[.raw 2 0x3df7fd5 8 0x13e020134020c04]⟩,⟨2,0x1924d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x192a2,0x11021000011,[.raw 2 0x3d7dff5 8 0x13b020141020b04]⟩,⟨2,15014,0x111021000011,[.raw 2 0x357dff5 8 0x13b020b04014102]⟩,⟨2,0x187cb,0x1000120111100,[.raw 2 0x1fdf55f 8 0x14102013b020b04]⟩,⟨2,31684,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b020140012f012c06]⟩,⟨2,31270,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,8566,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013902]⟩,⟨2,75130,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,63453,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17791.length) := [(731,0,0),(2513,0,1),(2200,0,2),(3214,0,3),(1846,0,4),(1237,0,5),(2218,0,6),(2490,0,7),(2169,0,8),(2161,0,9),(2710,0,10),(0x21b1d3,0,11),(1786,0,12),(1071,1,1),(2307,1,2),(1571,1,3),(1629,1,4),(1914,1,5),(2485,1,6),(2319,1,7),(1734,1,8),(1756,1,9),(2741,1,10),(2384,1,11),(2179,1,12),(838,2,2),(1886,2,3),(2168,2,4),(1984,2,5),(2628,2,6),(2102,2,7),(2393,2,8),(2358,2,9),(1578,2,10),(1505,2,11),(1946,2,12),(369,3,3),(2420,3,4),(2874,3,5),(2142,3,6),(2042,3,7),(2015,3,8),(2004,3,9),(1686,3,10),(0x9b1d9,3,11),(2312,3,12),(0xb66dc,3,34),(27003,3,58),(13492,3,65),(792,4,4),(2874,4,5),(1650,4,6),(2060,4,7),(2055,4,8),(2076,4,9),(2574,4,10),(2925,4,11),(2326,4,12),(1631,5,5),(1295,5,6),(1268,5,7),(2839,5,8),(2850,5,9),(723,5,10),(2404,5,11),(2444,5,12),(1277,6,6),(2418,6,7),(1613,6,8),(1631,6,9),(3130,6,10),(1971,6,11),(2164,6,12),(1348,7,7),(1887,7,8),(1896,7,9),(2698,7,10),(1581,7,11),(1708,7,12),(987,8,8),(2018,8,9),(2282,8,10),(3091,8,11),(2509,8,12),(1001,9,9),(2216,9,10),(3077,9,11),(2496,9,12),(836,10,10),(457,10,11),(1418,10,12),(580,11,11),(2015,11,12),(0x4dd96,11,26),(0x3fe52,11,33),(0xfb1bd,11,45),(0x1a94a,11,62),(0x17cd28,11,64),(0x9c5cf,11,65),(1155,12,12),(0xad4c4,14,35),(0x3b8e5,15,36),(16437,18,18),(0xe6f2e,18,35),(43098,18,56),(0x6b2b5,18,63),(0x117ab7,24,35),(0x124b0a,24,36),(89707,24,54),(31069,26,61),(0x1a7a4,26,64),(69900,26,65),(0xe738c,32,36),(0xb1de4,33,36),(0x28225,33,61),(98382,33,64),(10705,33,65),(0x39da6,34,62),(0x25be51,34,65),(0x1517a6,35,53),(0xd1bde,35,59),(0x347f3,36,44),(0x14c845,36,50),(0x1ff43d,36,53),(0x21b41,36,57),(0x96c87,36,62),(0x9f0b1,36,63),(0xb66bc,36,64),(0x4496b,36,65),(13862,40,46),(26605,40,56),(6105,40,63),(10609,44,61),(0x3f105,44,63),(26886,44,64),(0x3cc9d,45,45),(0x11a9bb,45,53),(0xb25dd,45,64),(0x22181,47,58),(0x8838e,50,61),(13127,53,54),(0x3ac4f,53,61),(0x7387a,53,65),(0x260f4,54,54),(10519,54,63),(0x2874e,56,56),(68646,56,61),(50221,57,63),(0x2a42f,61,61),(56612,61,63),(0x7fc5c,61,64),(43056,61,65),(88647,62,63),(0x9a639,64,64),(0x37767,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(632,![7,15,31,0,40,-19,-18,-7,-10,-10,-5,6,6]),(82,![17,-25,-18,13,19,4,-40,35,3,3,10,-2,-36]),(550,![31,-4,-14,-40,15,5,14,0,2,2,-25,-1,-3]),(469,![16,-15,14,-19,-16,16,-8,2,-18,-18,29,40,11]),(93045,![2,1,0,-1,-1,-4,2,2,-1,-1,3,-2,-1]),(660,![16,12,3,-9,-12,-40,23,23,-14,-14,29,-23,-13])]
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
theorem conclusion : AffineWireTree.Solves t17791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17791

namespace W113Vega13.C00.N17793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x502b2a06957000a89b7f88ac,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x121e8ecfe7a683c1da0e4692,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x1d60815a66a994750a61335c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x13891ea4e070cc988f90acec,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013e0132012d020308]⟩,⟨2,0x85daf343c09bc7ef0f36a48,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x137020c04013e0135012d022402030a]⟩,⟨2,0x1c033d12eae3a31ab4c3d2b4,0x1001010121000,[.raw 2 0x1f7777f 17 0x13f021e3205301e2c01290a2416213c0d]⟩,⟨2,0x520dc8683bfc8ed340e6ea4a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13f021932052d192c01290a24141f021b3c0f]⟩,⟨2,0xd3c3d27955c9f51ba761ce0,0x102101110000,[.raw 2 0x37dd5ff 12 0x13e0137012d060132020304]⟩,⟨2,0x6752d86263dd2fa54e4875a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x935ef37aea23bd7d1714726,0x11010000211,[.raw 2 0x3d77ff5 10 0x13502012c020c020306]⟩,⟨2,0x415d2b2348c8494c97eddc,0x1102101110000,[.raw 2 0x17dd5ff 12 0x13e012c012b060135020304]⟩,⟨2,0x61707da0be8bdf42eb1166e,0x1001010120100,[.raw 2 0x1f777df 14 0x13f0132012c0601300224020306]⟩,⟨2,0x7de72ff96c18bec2e71fa1c,0x12010001111,[.raw 2 0x3df7f55 12 0x135020304013e012c012b06]⟩,⟨2,0x9963f2c84b81201526fc486,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x508767442b878d57248f3ba,0x110010201111,[.raw 2 0x35f7f55 12 0x12d02220203060137020c04]⟩,⟨2,0x8974e108aa8640e571ab934,0x102100111100,[.raw 2 0x37df55f 12 0x13e0135012c020308012b02]⟩,⟨2,0xb4d23d5b96d734a1f14682,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xac0c10c4c42ce86a5db08f0,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013e0135012c020308]⟩,⟨2,0x30be765015f3913dabd4565a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x292985c5d98545913479680,0x11021000011,[.raw 2 0x3d7dff5 14 0x13b02013f013e012d022402020a]⟩,⟨2,0x6b994d5605f045833faed80,0x120111100,[.raw 2 0x3fdf55f 18 0x13f0135012c022402030a013e012d012b06]⟩,⟨2,0x6cfa98aa6e53f0b9f3704ac,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x184db441020ab083c6aeca0a,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x3bcc2eaf767d1983a73d6e,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x1928e849c6def5646759dc6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1b1421dc43f8fd4d69d4ab14,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4b1b57140be85bbef9a5e6e,0x110101020111,[.raw 2 0x35ddfd5 17 0x1e3205301e2c01290a2416213c0d013f02]⟩,⟨2,0x51569e255e1d906a6d0ab02,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f0224020206013002]⟩,⟨2,0x5aa5817c7abb4d15c6b4902,0x1120110101100,[.raw 2 0x17d775f 12 0x13e0139012d020c08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17793.length) := [(0x95a096d2049ae4440c18288,11,40),(0x2a0d48811eb3138dba9bc5cc,13,14),(0x35417c0d372c1e57510abc,13,48),(0x1d0fc531ea2169384ad38608,13,61),(0x4ba8bcd0aef6682df2dc9024,13,63),(0x5eb37dcb51f21fb7b721a20,14,14),(0xc4790ca2a90d765762302,14,40),(0x4ccb385f5fd6988334caa9a0,14,43),(0x8d7d4fb0bd6218333c5a6498,15,56),(0x24331bba00c621f20cfb009a,16,53),(0xc7496118d21b0ed0c046b28,16,56),(0x19d7f6a4cd1cd1ebd2958ff6,17,44),(0x2ad65903bf15611ecbc06e30,19,44),(0x7f5c4e6d5bb13b9730b069c,19,56),(0x62ac616e8e753101088245f2,19,62),(0xa931ec7920a97d3511e01ce8,20,36),(0xc1b640515f2d4454c8542bd8,22,36),(0x2286b872f2d06b0328506526,22,45),(0x44489ba77e4213809a645e92,22,58),(0xcb9aa0b025d5fede976e6464,23,36),(0x1364cb50415c92a5bc5f40710,24,35),(0x8706cb1a10f4ffd31e3acb76,25,50),(0x28e5271a1388f380cb3b0ee0,25,51),(0x7879fcaf4ebda7359da89b5a,25,56),(0x57a61649f07f581494c0497c,25,62),(0x570a4912c46bfbba8405794,26,34),(0x1209dacfafbc24e62fcd65f60,26,35),(0xa0d033ef9e32a721ebaa2372,26,63),(0x50c5d245847895b4719befec,27,35),(0xbdc88940fac6fc2dd6aa3b2,28,58),(0x1727e46363019a5329299184,29,44),(0x3529d9e7ec8ab582c705d560,30,53),(0x425f9410fea20bbdaa1c8da,31,45),(0x25f6ba3db32cbf1e43af98f2,32,58),(0x3553f6bd9ba2dc211f17bf14,33,33),(0x78396c4f7f553ced97553b70,33,36),(0x3fc746f0b27e484adc564e4,33,44),(0x1a5411f1fe03fe5cb95fce9c,35,38),(0x3da9abe84293392cdd845de,35,42),(0x3307a9577420f0e76128b492,36,38),(0x1155ff0eb5377391557b2040,36,39),(0x1a30ded9152c1f57084f5fa,36,42),(0xefd24f0e305185d848ba811,38,62),(0x60eb0d2dbffc10ebc65b823,38,63),(0x5e55d6a3cfe8bc1c60d4344,39,44),(0xe2d1929ede2e90a3426cf6d,39,45),(0x2342aaad63796e44f62fc76,39,59),(0xb017ff529fe3d949c545a2f,39,63),(0x417efbb39ad53bb51f02cc7,40,45),(0xa49e8f015090b31571a0817,40,53),(0xf1700046bb3118de2b8f923,40,59),(0xfa004f5bb4a597054aa452,41,53),(0x3ea3af28dd578610c246412,41,56),(0x3f12b6bf0814f54b08f3afd,41,62),(0xa1a4a71cc7c6c66d97249cd,42,46),(0xd710aec7409ac3861fe9d3,42,56),(0x14b4ea5e6790468c8c6c2cd,42,57),(0x11c0955c6fde12315f837af7,42,58),(0x14d1a6a1a0771fac54ced310,48,54),(0xe7e9c412fc4ad26a2c1c9dab,55,55),(0x3fc55a6e5f1ba37b0b2bf279,57,57),(0x1aa34e453d44bec84a779a99,59,59),(0x3ccacc9e080351b7c795a521,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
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
theorem conclusion : AffineWireTree.Solves t17793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17793

namespace W113Vega13.C00.N17794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,14848,0x1001210111000,[.raw 2 0x1f7757f 10 0x13e013c013906013f02]⟩,⟨2,527,0x1001010111020,[.raw 2 0x1f7757f 8 0x13d022204013f02]⟩,⟨2,0x38156,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,19287,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩,⟨2,38815,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,13296,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,75978,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,9633,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x30a9f,0x12011000011,[.raw 2 0x3df5ff5 8 0x13b02013e020204]⟩,⟨2,71087,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,19179,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,17635,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,4096,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13902013f013e013c022308]⟩,⟨2,30610,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,55237,0x110201000111,[.raw 2 0x35fdfd5 10 0x13f02013e013c013906]⟩,⟨2,0x1e955,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,75457,0x110101000121,[.raw 2 0x35ddfdd 8 0x13f02013d022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17794.length) := [(3796,0,0),(7796,0,1),(7771,0,2),(7710,0,3),(7355,0,4),(7970,0,5),(8158,0,6),(7426,0,7),(7962,0,8),(7945,0,9),(7799,0,10),(7583,0,11),(7799,0,12),(3823,1,1),(7567,1,2),(7812,1,3),(7787,1,4),(7865,1,5),(7738,1,6),(8042,1,7),(7808,1,8),(7804,1,9),(7931,1,10),(7843,1,11),(7853,1,12),(3694,2,2),(7750,2,3),(7794,2,4),(7853,2,5),(7647,2,6),(8257,2,7),(7789,2,8),(7806,2,9),(8038,2,10),(7826,2,11),(7836,2,12),(0x3bd78,3,3),(7598,3,4),(7809,3,5),(7923,3,6),(7789,3,7),(7803,3,8),(7873,3,9),(7862,3,10),(7686,3,11),(7774,3,12),(0x253ba,3,15),(8267,3,32),(0x18c7f,3,33),(0x1204ae,3,61),(0xd1bf2,3,62),(3522,4,4),(8054,4,5),(8379,4,6),(7173,4,7),(8075,4,8),(8081,4,9),(7762,4,10),(7366,4,11),(7768,4,12),(3832,5,5),(7624,5,6),(8048,5,7),(7637,5,8),(7735,5,9),(7868,5,10),(7955,5,11),(7800,5,12),(3669,6,6),(8430,6,7),(7636,6,8),(7607,6,9),(7949,6,10),(8113,6,11),(7827,6,12),(3426,7,7),(8042,7,8),(8001,7,9),(7469,7,10),(7465,7,11),(7825,7,12),(3856,8,8),(7760,8,9),(7833,8,10),(7959,8,11),(7818,8,12),(3870,9,9),(7853,9,10),(7930,9,11),(7810,9,12),(3819,10,10),(7800,10,11),(7830,10,12),(3788,11,11),(7790,11,12),(91829,11,45),(0x2912f,11,61),(3884,12,12),(0x1e444,12,26),(0x2edaf,12,36),(0x9b2b4,12,50),(65703,12,56),(0x18f335,12,62),(0x3d526,13,45),(6370,13,60),(0x8ddb8,14,35),(0x796b8,14,36),(56819,15,45),(0x3fbca,15,53),(34472,15,59),(0x2135b,15,61),(0x95d1b,18,35),(0x873bf,18,36),(99363,18,51),(0x8c342,18,62),(0x3e7f8,23,35),(14419,23,62),(0x169e1f,24,35),(0x12b0e9,24,36),(46250,24,58),(0xb319a,24,62),(83252,26,45),(0x6f300,31,36),(0x1a6f76,32,36),(48631,32,61),(0x48c19,33,45),(83462,33,61),(0x5b750,35,35),(29478,35,40),(0xcc0e9,35,45),(0x92466,35,46),(0x1c3021,35,58),(0x71a40,36,36),(4066,36,40),(0x2239a,36,43),(0x372d45,36,50),(0x83d14,36,57),(0x87539,36,63),(645,40,51),(55797,40,53),(9393,40,61),(40117,43,56),(0x77dd9,44,58),(0x42b08,44,62),(0x1065ab,45,50),(0x7d8e8,45,53),(0x211699,45,62),(0x3fbd5,48,61),(0x2115f,50,50),(0x1b996,50,60),(0xb90ce,50,61),(0x3f73c,51,59),(0x4ebed,53,53),(87601,53,58),(0x8ad69,53,61),(0x45fba,56,57),(0x487d0,56,58),(0x419a3,57,58),(0x5ae90,58,58),(0x65a89,60,62),(0x56512,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(422,![21,-6,-10,7,37,-12,-31,40,-12,-12,9,20,1]),(996,![12,24,40,13,23,-10,-1,-26,-8,-8,-24,11,0]),(0x2d8df,![1,0,-2,0,2,-2,4,-1,-1,-1,1,0,2])]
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
theorem conclusion : AffineWireTree.Solves t17794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17794

namespace W113Vega13.C00.N17796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1603d634ab38af8a8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x3d9dc84d30e11000,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x2be45c8d840e53e2,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩,⟨2,0x562ba9502cb4671a,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x4493b704ee9338e4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4be17771bc1ff422,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b10a6df3aaddc14,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013a02]⟩,⟨2,0x1612be81547b5e72,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x7916a63a0742a82e,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013902]⟩,⟨2,0x28dbc9ad36fc03c,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013902]⟩,⟨2,0x2792daff8c81f952,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x84fd214d45cd3a2,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17796.length) := [(0x168af5ef78806370c,3,16),(0x306db6ab8fbf2311e,12,51),(0x270dd63146996538,13,35),(0x14463eb00b3afed56,13,60),(0x285029890933c0be,14,62),(0x444743cde9b67818,15,35),(0x2aff310f54c4d948,15,45),(0x95f38b1e7ed1220a,15,53),(0x926030a19fae5f6a,15,60),(0xd8eaf70f4124bb00,15,61),(0x165ab4d110b8ecdc8,15,62),(0x1769f310c640809fe,16,45),(0xc1f196df2c416c9c,16,46),(0x61dd290a89181284,16,57),(0xb10cdd366919688e,16,61),(0x2c11f543a80bae1da,17,62),(0x151585bafce473ce8,18,51),(0x719c7ae391d788f6,18,59),(0x410f76f709956920,20,36),(0x1105f23500a4476ac,21,36),(0x10191050a474dbfcc,22,36),(0x1deb18ad848015c88,23,34),(0xe3cabd027fef89c,24,35),(0xa44437d626e33380,24,36),(0x127d36488b00566a,24,51),(0x233c759477a8f23bc,24,53),(0xc5a3593f71c7dfbc,25,61),(0x34933b65452ab978,26,61),(0x16f5edcece03bf4b0,26,62),(0x3733a70a7902f5e0,27,36),(0x710c52750f1279c,27,62),(0x2f982572b737635d0,29,36),(0x36e8e9f05d979d14,29,45),(0x58e2cde76bafffda,29,62),(0x11c63a449e85ea176,32,44),(0x17bf39505a6f48ce,32,61),(0x9c8b7c3dcb7a07a8,32,62),(0x2cc199d811669d864,33,36),(0x56d9fe46ef7785ca,33,58),(0x11f45b5722adf2458,33,62),(0x11527d569d8bd330,34,40),(0x9b52013528ca089a,34,56),(0xdb2d83b60cf7f18a,34,60),(0x368917a607465d34,35,38),(0xfb10d4fbb9a67e6,35,40),(0x3d1cee91a3e234ea8,35,50),(0x2784a6ba9e6da443e,35,56),(0x87c97039ec879cac,36,38),(0x3c13579df128b996,36,40),(0x3cafcb25a33f02fe,36,41),(0x914751e0810319610,36,50),(0x40367f532670cb72,40,53),(0x15566a80137c8053,40,54),(0x697881e0c00d354,40,56),(0x648abc5b78b537c,40,59),(0x2f79fab6959c431c,42,62),(0xa5a6f054a7cdad78,44,44),(0xfaa4c23de73bc1bc,44,51),(0x22adc40709dcabfbe,44,58),(0x6937dce42cd7f0b02,44,61),(0x404581f8f969162f7,44,62),(0x5491bb322b5f8cde9,45,51),(0x7fb83aea47224a157,45,53),(0x94d48e96d7ab7b7c,46,58),(0x239dd0bb2f5dcb8de,46,59),(0x38b9a9f253af839d7,47,58),(0x2c5bb394fdcd72f92,47,59),(0x31e7ccd9e54e38d2b,47,61),(0xa3cd1b8b34d30161,51,58),(0x13ef03b1680bfaa2f,53,54),(0x236a916951bf09337,54,54),(0x6d8c1e149ea8c14d,54,56),(0x2a24678323052cf3b,54,59),(0x1290a2672d5822d21,54,62),(0x29122bd66818b2bed,55,55),(0x17308f0a527a65c0e,55,58),(0x2285124232303fc1,57,59),(0x10f0ebd1fa23dcb8b,58,58),(0x6658b08dada79608,58,61),(0x1dd4fa0bbf871ae7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17796

namespace W113Vega13.C00.N17801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xf19dd7b7143aa48c266e3ce,0x21001010011,[.raw 2 0x3f7ddf5 10 0x133020139020c020b06]⟩,⟨2,0x3616c248ec858ce084cea98,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x69e97fab3408d4a68915a26,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x4dc15464a6e950f6a1df138,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xaeee5d40406d5a5d08b254,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a02053d053405330128282428230821041c0a032813]⟩,⟨2,0xc1fffb0ec4202ccb57e092,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩,⟨2,0xb310b44dc4cd5e44aa9b79e,0x1001021000011,[.raw 2 0x1f7dff5 31 0x14202193919360a350a34052e0a2204210620021d021c021a0210160f411b]⟩,⟨2,0xa21dbbfe5b318555115d3ca,0x1001012000011,[.raw 2 0x1f77ff5 22 0x14202012a012901280127012614214620141a01af11]⟩,⟨2,0x191485f5b1aa9d1a89efc54,0x1101012000011,[.raw 2 0x1777ff5 29 0x142020b040f41143f0f3e0a380f331931082116200618021702154617]⟩,⟨2,0x149a363c0f8a3f2cfe6b772,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x2a673738b6a3802d00bf2c6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x14de908e052a8d26a951a74,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132020b040137020304]⟩,⟨2,0x29009a0ced81170ef052af8,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x22acb93bddebf60f01bb406,0x1021001011011,[.raw 2 0x1f7dd75 12 0x133020c020306013e020b04]⟩,⟨2,0x1beff8ec17b9f44059d7348,0x1012010001111,[.raw 2 0x1df7f55 10 0x1320203040137020b04]⟩,⟨2,0x27d763e1570a381e63a2f12,0x11010000211,[.raw 2 0x3d77ff5 10 0x13502012c020c020306]⟩,⟨2,0x3d87ef6f237b7e8d713146c,0x10101010021,[.raw 2 0x3ddddfd 10 0x133022404012f020b04]⟩,⟨2,0x94273528c9fd709ee38790,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x56dc68113ed471daf124010,0x1001011000012,[.raw 2 0x1f75ff7 23 0x1420205400f3d0538053002210220021a040f14031413]⟩,⟨2,0x165ff482f636e54c1caf5420,0x1001010200011,[.raw 2 0x1f77ff5 24 0x142022204012a012901280127012614214620141a01af11]⟩,⟨2,0x113cbe64e769f2bf2e93060,0x1100110101120,[.raw 2 0x17d775f 10 0x12f0224020b06013302]⟩,⟨2,0x22884a968f47a118b291888,0x110101211001,[.raw 2 0x35ddd7d 23 0x53d053405330128282428230821041c0a032813013a02]⟩,⟨2,0x6708f6f4949ade354f5f634,0x110120100100,[.raw 2 0x35df7df 10 0x13e020b04013c020304]⟩,⟨2,0x65586cfcfccbca414276c8,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013c02]⟩,⟨2,0xe5e7e36419a4e8e658c548,0x1100112101100,[.raw 2 0x17d775f 25 0x1942053d05390a2c022002110210040f0a0b1e030f15013302]⟩,⟨2,0xed94095f7be7ea6054b5a2,0x1010010201110,[.raw 2 0x1df7f57 21 0x14102053d05370536192e192c01280a1d0c123c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17801.length) := [(0x6256ae56703c757ee1ae836,3,39),(0x57bc095a09441baede79fe6,3,40),(0x826733ed399b6cf957fdc30,11,41),(0x242e4cdf4fc53c69c1b1274,13,33),(0x2408309b67435e072058de0,13,53),(0x2670b7e51f2c9831a8e2f1c,14,33),(0x7a3d7388c30a374f255d05c,15,15),(0x1304d33392c72b976c5d10e0,15,56),(0x23d80559bbd5d104c7c6726,15,61),(0xb22522393c53896cf3f76dc,16,16),(0x42e6437ff05262d9e12efc0,16,24),(0x242978ad210c4e5202098cae,16,61),(0x148fd84ee9ed3701e2ae764,17,19),(0x963f2e5be19ebafc726f5cc,17,35),(0x9615328d8fcd8e926f98450,17,44),(0x2a89a51a52de0b612bced06,17,51),(0x83af6dded935913a6864bd2,19,56),(0x38e45c56ed34361adfd3528,19,58),(0x139ca840fe6a69843bbaefac,19,66),(0xfa45af03013f3219a0b3cda,20,66),(0x8067d9c955f1888c6a30064,22,53),(0x1b9d3af1a0e88a4e569add08,22,66),(0x115ea091c5d655d2742440c,24,25),(0x6bdb7237858b4c53b9b79c0,24,29),(0xfaa2ad2a19d5d53a1a7078,24,41),(0x7c86ac3f8125bbc1adf0d8c,24,51),(0x8eef48c5c5e3357e4edce50,25,53),(0xb8f2526bd9280a058779624,26,26),(0x183f915f5052555224bc6964,26,53),(0x1afb36a174634453c5793006,26,56),(0x3882573ff6adc4d5a5b5c882,26,66),(0xb82736be1ffc10b410a99a0,29,29),(0x8f309f1186e5d6ad0a712e4,29,33),(0x1ce8963714c850533d97f00,29,54),(0xad4ed2838e916aa79e92202,30,53),(0x9f0c49f212b0e8b6ad117ea,30,61),(0x4cb8947dc850dcb4f323afe,31,50),(0x86f527d08d57379e29a1e2,31,65),(0x27e1ca072201aefae70369ae,32,55),(0xe3d70c93938721c22c4bf0,33,38),(0x2072c73659ea426769103c,33,40),(0x269655240c220dd416782380,33,50),(0x1d9c02ea0b9b0a0c92edd7ee,33,66),(0x1764a9bae2bfa15fe2493ca,34,38),(0x1b80b6e0af241f3aa487d98,34,42),(0x3b49efd31daacbbdec7fe3c,35,38),(0x13b441ef147f1412cfb07ca,36,38),(0x239d736d266610c4748b930,36,39),(0x1b0d5e7de273f412e818b7e,38,51),(0x5844ded4ea6c5a7ed6cb2d,38,61),(0x10360f99a14c32582c48349,38,64),(0xa838ce09102f9768e2984b,39,44),(0x38c043d81d0dcd477e12f66,39,47),(0x2b4d3ff85ef18314cf5b4f1,39,66),(0x1dab6332e9fdd7503b15e33,40,53),(0x2a24160a9bc5fa5041a9fe,40,61),(0x5370024dc7036b38dcdb09d,41,53),(0x31c795e32c2046b8cacf3c2,41,56),(0xf2b1c5d1fe3a3bc007c76a,41,61),(0xb8ed483682e579892702ab9,41,66),(0x824278e9dafcff4a2a025d,42,61),(0x179715e0162654f3464f4cea,48,54),(0x7fed18015e11521afb432c0,52,52),(0xaa59e9c960af09803fb358e,53,63),(0x25c5cec8bd1567565ee92ca0,55,55),(0x3032f54f485fcdb0f7dd066,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17801

namespace W113Vega13.C00.N17803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,6825,0x1120100111100,[.raw 2 0x17df55f 8 0x142020c04013b02]⟩,⟨2,1123,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,0x2443f,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,28237,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x35593,0x21011000011,[.raw 2 0x3f75ff5 8 0x13b020142020c04]⟩,⟨2,0x281f2,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,54745,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,5992,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,98817,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,69776,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,68672,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,52151,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,5997,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,40850,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,35419,0x110210001111,[.raw 2 0x35f7f55 14 0x1350224020b0203080137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17803.length) := [(1258,0,0),(2529,0,1),(2495,0,2),(2082,0,3),(2953,0,4),(2113,0,5),(2426,0,6),(2748,0,7),(2744,0,8),(2263,0,9),(2448,0,10),(2646,0,11),(2661,0,12),(1133,1,1),(2192,1,2),(2421,1,3),(2278,1,4),(3082,1,5),(2519,1,6),(2251,1,7),(2441,1,8),(2828,1,9),(2353,1,10),(2313,1,11),(2234,1,12),(965,2,2),(2777,2,3),(2406,2,4),(3167,2,5),(2801,2,6),(1987,2,7),(2312,2,8),(3116,2,9),(2201,2,10),(2213,2,11),(2724,2,12),(338,3,3),(2793,3,4),(2707,3,5),(2440,3,6),(2405,3,7),(3637,3,8),(1734,3,9),(1984,3,10),(2718,3,11),(1934,3,12),(52425,3,33),(0xf0913,3,44),(46993,3,51),(0x12b969,3,64),(0x79d4a,3,65),(0x85bef,3,67),(1174,4,4),(2387,4,5),(1927,4,6),(3135,4,7),(2166,4,8),(2584,4,9),(3059,4,10),(2721,4,11),(1508,4,12),(1059,5,5),(2841,5,6),(2256,5,7),(2570,5,8),(2134,5,9),(2413,5,10),(2486,5,11),(3267,5,12),(1224,6,6),(2356,6,7),(2544,6,8),(2395,6,9),(2616,6,10),(2670,6,11),(1803,6,12),(1388,7,7),(2498,7,8),(2684,7,9),(2452,7,10),(2360,7,11),(2817,7,12),(924,8,8),(2991,8,9),(2822,8,10),(2323,8,11),(2725,8,12),(910,9,9),(2455,9,10),(2859,9,11),(2175,9,12),(1096,10,10),(2462,10,11),(2931,10,12),(1588,11,11),(2119,11,12),(0x271fe3,11,35),(0x3048a,11,44),(0x22e5d,11,61),(0x11091a,11,64),(0x107b2c,11,67),(413,12,12),(0x205ec6,12,67),(0x2a66e,17,35),(0x18e43,18,65),(0x69d68,24,34),(0x234abb,24,35),(0x102c44,24,36),(98382,24,51),(24900,24,65),(72311,24,67),(0x2fcd9,33,36),(24058,33,44),(14248,34,40),(52720,34,58),(0x20c53,34,63),(74639,35,44),(0x1a65f0,35,58),(0xf2906,35,61),(0x4dfee,35,62),(0x1bbbe7,36,44),(0xbe23c,36,50),(0xef32c,36,53),(0xc197d,36,56),(0xb9951,36,58),(0x98ca3,36,61),(0x1ee597,36,66),(0x129baf,36,67),(10213,38,67),(6834,40,51),(31805,40,56),(28984,40,58),(2024,40,61),(2465,40,67),(0x2f812,44,61),(0x56173,45,51),(0xa71cd,45,67),(0x82f49,46,58),(0x2bf13,47,47),(0x1d024,47,58),(66323,47,64),(0x535b3,47,65),(0x20b8d,48,63),(0x58ac2,48,64),(0x387ca,51,63),(0x1403bb,53,54),(0x3671d,53,64),(0x8f06c,54,56),(43825,54,58),(0x2ce38,56,64),(0x3305c,56,65),(0x2c7b3,57,58),(0x66b95,58,59),(0x324b3,58,62),(97254,61,62),(0x9d472,61,65),(0x356dd,63,66),(0x876ff,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8198,![1,-2,-4,0,-3,3,-2,2,-1,3,1,0,-3]),(185,![17,1,0,3,18,-33,-25,40,-7,-10,21,1,-6]),(4836,![0,0,0,1,-2,1,-1,1,0,-1,1,-4,2]),(873,![1,-4,-5,-6,17,-7,8,-6,2,7,-7,40,-22]),(1204,![8,-22,-19,0,-23,40,-6,-10,-5,19,1,-7,-40]),(1189,![18,11,21,33,-22,-23,-31,40,-24,-11,40,-3,-28]),(16074,![1,-1,1,-3,-3,1,1,-2,-1,-2,4,0,3]),(492,![6,-2,-15,40,0,1,11,-9,-23,24,2,-8,27]),(402,![19,15,-11,-37,7,-26,26,6,-40,33,0,24,-19])]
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
theorem conclusion : AffineWireTree.Solves t17803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17803

namespace W113Vega13.C00.N17804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,19644,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13f020c04013402]⟩,⟨2,0x26ffd,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,6671,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,7875,0x1120100111100,[.raw 2 0x17df55f 8 0x142020c04013b02]⟩,⟨2,0x2d15b,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,23822,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a02053d053405330128282428230821041c0a032813]⟩,⟨2,0x245f0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x34ec1,0x21011000011,[.raw 2 0x3f75ff5 8 0x13b020142020c04]⟩,⟨2,9048,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,25234,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,46181,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,85391,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1430142013c06012d020304]⟩,⟨2,31827,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,26662,0x10012000111,[.raw 2 0x3df7fd5 8 0x13f020131020b04]⟩,⟨2,4237,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,3254,0x110101201100,[.raw 2 0x35ddf5f 25 0xf430541053d0535052d0820021f140b1e031913013c022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17804.length) := [(7742,0,0),(15540,0,1),(16338,0,2),(16739,0,3),(15466,0,4),(16959,0,5),(15789,0,6),(15569,0,7),(16830,0,8),(16023,0,9),(16177,0,10),(16139,0,11),(15873,0,12),(7584,1,1),(16334,1,2),(17071,1,3),(15512,1,4),(17381,1,5),(15555,1,6),(15515,1,7),(17014,1,8),(15699,1,9),(16283,1,10),(16116,1,11),(15943,1,12),(7755,2,2),(15721,2,3),(15720,2,4),(15658,2,5),(16167,2,6),(16699,2,7),(15984,2,8),(17360,2,9),(15917,2,10),(16100,2,11),(15415,2,12),(7734,3,3),(16449,3,4),(15132,3,5),(16929,3,6),(16914,3,7),(14587,3,8),(17365,3,9),(15891,3,10),(16155,3,11),(15878,3,12),(80751,3,26),(0x224e57,3,35),(0x2a744,3,47),(0x15827d,3,51),(0x268ae,3,58),(0x8b4fd,3,65),(0x51fc8,3,66),(7165,4,4),(17272,4,5),(14783,4,6),(16875,4,7),(16796,4,8),(17354,4,9),(15893,4,10),(16165,4,11),(14929,4,12),(6655,5,5),(17378,5,6),(16171,5,7),(16308,5,8),(16522,5,9),(16262,5,10),(16160,5,11),(16665,5,12),(7032,6,6),(17376,6,7),(16987,6,8),(16114,6,9),(16272,6,10),(16148,6,11),(16030,6,12),(6879,7,7),(17097,7,8),(14843,7,9),(16464,7,10),(16143,7,11),(16710,7,12),(6736,8,8),(17040,8,9),(15481,8,10),(16151,8,11),(15589,8,12),(6639,9,9),(16890,9,10),(16144,9,11),(18109,9,12),(7948,10,10),(16139,10,11),(15620,10,12),(8078,11,11),(16154,11,12),(0x4c906,11,13),(25955,11,18),(0x256c0,11,35),(0xc4368,11,44),(0x180275,11,51),(0xca20a,11,60),(38246,11,63),(0x54f10,11,64),(7280,12,12),(0x2357e,12,67),(73532,15,56),(0x2e141,15,61),(0x468de,17,36),(17051,17,54),(0x24e8d1,24,35),(0x15e88d,24,36),(0x25653,24,51),(77196,24,54),(34962,24,64),(64206,26,54),(30092,32,61),(0x8a8c4,33,36),(3158,33,44),(86222,33,63),(11927,34,40),(0xbcb43,34,67),(0x38c97,35,44),(82514,35,45),(0xaca3f,35,46),(0x142878,35,47),(0x183f09,35,61),(0x1ae4df,35,67),(0xdd3a3,36,44),(73845,36,50),(69854,36,51),(0xfe1e5,36,53),(0x256be,36,58),(0x2708b5,36,66),(0x135bcd,36,67),(6525,40,51),(6604,40,53),(14135,40,56),(3337,40,58),(42023,44,61),(30526,45,61),(0xb636d,48,54),(0xfe74c,48,63),(0x39c00,50,64),(0xc8d4c,51,67),(0x3c997,53,63),(0x96d85,53,64),(0x8d61a,54,56),(0x8f518,54,66),(0x25ff9,56,60),(0x33343,56,67),(0x63e23,58,63),(50647,58,64),(0xcbde4,58,67),(53717,61,62),(0x2355d,61,63),(0x84d77,61,65),(0x33a51,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(444,![6,-6,-14,0,-22,12,-39,40,10,15,-2,0,-11]),(186,![2,-8,7,-4,6,40,1,3,-36,-8,-7,0,-6]),(670,![6,-9,-9,-40,14,8,-2,-5,23,-15,-10,0,-11]),(152,![20,28,-18,-36,11,-33,24,24,-40,39,-12,0,-16]),(1372,![18,11,10,-3,38,-22,8,-2,1,-40,10,0,37]),(2974,![2,-22,-21,0,15,-6,29,-40,28,2,-2,0,-15]),(229,![23,-11,6,-28,8,36,-8,-3,-17,-36,18,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t17804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17804

namespace W113Vega13.C00.N17806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 37 → CachedRows.Data := ![⟨2,0x17f5635b507c07c8042f1e,0x1021000011,[.raw 2 0x3f7dff5 22 0x14202012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0xdf079219669446a685956,0x1011000012,[.raw 2 0x3f75ff7 21 0x14202053d053805320a2304210212040f0a0c0f11]⟩,⟨2,0xc9f3b86662db3ffe579b4,0x1012000011,[.raw 2 0x3f77ff5 25 0x14202053104210a200415021202110210040f020d280c2315]⟩,⟨2,0x1beb059be65ceeaed76346,0x1001012000011,[.raw 2 0x1f77ff5 24 0x142020c04012a012901280127012614214620141a01af11]⟩,⟨2,0xbd08f96a2c5e8156ac62,0x1112001010011,[.raw 2 0x15fddf5 12 0x130020c0401410139012f06]⟩,⟨2,0x17f220f5be14619a354816,0x21001010011,[.raw 2 0x3f7ddf5 10 0x133020139020c020b06]⟩,⟨2,0x10701972618e9197f9971c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xed085aa2512c5a0c380,0x1012001010011,[.raw 2 0x1dfddf5 14 0x133020c0401410139012f020b08]⟩,⟨2,0x53bff2bd197aabdd48c3e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13a020f42053d0f3802282824462310210820041d021c04104117]⟩,⟨2,0x1b425e3ddbf8fe4abe264,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13302012f0224020b06]⟩,⟨2,0x514e0700d9c14c86e72e2,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13a020141020a020306]⟩,⟨2,0x75ed475e77cb8fa23ab00,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020141020a04]⟩,⟨2,0xd4ae9be7d632bcf71cee8,0x1001011000012,[.raw 2 0x1f75ff7 34 0x142020c0405422341413d28382335012850233c2228210c200a1a1e0f460301a51b]⟩,⟨2,0xc1befb9bc7f8447513c30,0x1001210100100,[.raw 2 0x1f777df 16 0x141013a0139020c0801300224020306]⟩,⟨2,0x12f5704663c61268ad76a,0x1001210101100,[.raw 2 0x1f7775f 14 0x1410139012f020c080130022404]⟩,⟨2,0x38c82fe86df971320e6c2,0x12010000111,[.raw 2 0x3df7fd5 8 0x135020131020b04]⟩,⟨2,0x397ebf11ec49e76077c02,0x12010001111,[.raw 2 0x3df7f55 12 0x1350203040137020c020b06]⟩,⟨2,0x7fc5bd1ed04f0d2e43108,0x2110101100,[.raw 2 0x3fd775f 12 0x1410139012f060130020c04]⟩,⟨2,0x367ac17b320b46d3c2c00,0x1001020100110,[.raw 2 0x1f7f7d7 25 0x13a020f420541053d05330a240220060f020d0a0c1e030a15]⟩,⟨2,0x2dfc946c7b2e168fc8bc0,0x1010120101100,[.raw 2 0x1ddf75f 8 0x139020c04013602]⟩,⟨2,0xefbd69af92f8e15595086,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x7cc9766e0ab76936bd4ca,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd58a5e4521ef055b5b598,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013a02]⟩,⟨2,0x46a627fe49b1a9edd9c60,0x110201010011,[.raw 2 0x35fddf5 14 0x13002240401410139012f020c08]⟩,⟨2,0xdb57d1a12f77257ef1b8,0x10102111100,[.raw 2 0x3ddf55f 23 0xa3f0538053305310620021802100f0f0142020c020b06]⟩,⟨2,0x8ae3efa30339d464a4d90,0x110120100100,[.raw 2 0x35df7df 10 0x13e020b04013c020304]⟩,⟨2,0x77e43d08051cb13302dee,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013c02]⟩,⟨2,0x531c243fcbb7ab4204ee,0x1110120100100,[.raw 2 0x15df7df 12 0x13e020c020b060140020304]⟩,⟨2,0x127943ca4873c7ceb2c0a,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x10f68c05c9d0db99c80b56,0x1010200011,[.raw 2 0x3f77ff5 27 0x142022204053104210a200415021202110210040f020d280c2315]⟩,⟨2,0x16dce4d99eb6a3b816da56,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1420222020c06012a012901280127012614214620141a01af11]⟩,⟨2,0x3252f3bd6e68133cd2ce2,0x11010000112,[.raw 2 0x3d77fd7 14 0x13502014102240223020c02030a]⟩,⟨2,0x6924fd1410be991b874ba,0x120110101100,[.raw 2 0x37d775f 10 0x139020b040133020c04]⟩,⟨2,0x33f825a81849ed8d3279a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd8223c191b23d45457488,0x101201010001,[.raw 2 0x377ddfd 17 0x141020a3f053805330531021808100f0d]⟩,⟨2,0x1e49d360eb39afe41d86c,0x101101010002,[.raw 2 0x375ddff 12 0x14102013202240223020308]⟩,⟨2,0xfb2c10b8ff466abab354,0x1100110101120,[.raw 2 0x17d775f 10 0x12f0224020b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17806.length) := [(0x147e2f41be13e672437fd2,3,40),(0xc7fd91d4973854aafdaca,12,42),(0x101d59cfbf8cc959fc9e1c,13,13),(0x3bac56aed643df05a7684,13,14),(0x92cecc0893c634dae6380,14,26),(0x13e1843d19b6e557066184,15,15),(0x11543f3d20f82e35e386,15,40),(0x2417d796634d71cb6834a8,15,61),(0x2b3e539815b9e28dd32acc,16,16),(0x730c001bf548432f7894c,16,24),(0x118071cec45c9553bd9a8,16,42),(0x56f9f97cd74bef46bf624,17,18),(0xadb394231a9a36a4b577c,22,50),(0xb8df50cdba0e8bc94807e,22,63),(0x473a383a28ae15373dd31e,22,66),(0x2d806a5c0921fdf1aadfdc,26,26),(0xc62dd92b55f2963a3d7c,26,40),(0x2bc398a4ab66c03de6d2,26,50),(0x48017b595c0dde4dbf22c4,26,66),(0x2fed51811d05cb5983914,29,29),(0x10b5a6ce218cf66e33f920,29,33),(0xd970efb81a3dd630de75a,29,66),(0x8b81d80ae14ea72b5aeb8,31,33),(0x31851aa47d40a69c6d792a,31,53),(0x20db8f16453b8fd89a47a2,31,61),(0x165a872b4e71cd816db7d0,32,32),(0x133f361f61e3e9bc8c81c,32,39),(0x54de9ae6caa360355a3972,32,55),(0x7bff365cf7fdd18c3580,33,40),(0x12f652923ea2a25221520,33,42),(0xc913a5ae4cc4ca860ff9e,33,65),(0x42a171223ccee721b51cc,33,66),(0x396057b668988e1637e36,34,38),(0x11abed15e7800e5449efa0,34,40),(0x33cdccb5e79b7a1094b6a,35,38),(0xca2d76b7ff40dda73a660,35,42),(0x2f145be801f020d4dabf6,36,39),(0x4afba2ab3203b95fc23c0,38,56),(0x6789d1956f8c394a2cc54,38,66),(0x3338a575de2b51479a6bd,39,49),(0x64db5269f5fb98a0f9fc,39,51),(0x48b4a9bb11c77ac45b39,39,55),(0x8979f9fa857e8c36168a,39,58),(0x520ca5a0b0b7a203ae391,39,66),(0x1f9fd694e4f032e1de0da,40,47),(0x27d9ca51111d3bdc5e584,40,50),(0xdb51ca78ba5cbfa3f72ac,41,50),(0x14d0d75bb750f62be3f84,41,53),(0x7a01afb8dece0ade26910,41,56),(0x132900200c35ee8c0db628,41,65),(0xe552f589353629d5af399,41,66),(0x2c13eb753972d0efb39b8,42,47),(0x561eb69e30c0d75a2d9af,42,58),(0x14f3fcb3c941f3ac9461a5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17806

namespace W113Vega13.C00.N17807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,87389,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,13785,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,99731,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013c020b04]⟩,⟨2,0x2d06f,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,70143,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0201420141013f020308]⟩,⟨2,2504,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,72293,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,7242,0x101201010011,[.raw 2 0x377ddf5 10 0x1410201040139020c04]⟩,⟨2,0x2b18f,0x21011000011,[.raw 2 0x3f75ff5 6 0x13b02014202]⟩,⟨2,62193,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩,⟨2,9766,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,14472,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,39891,0x2101111000,[.raw 2 0x3fdd57f 10 0x1370203040132020b04]⟩,⟨2,245,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1e67c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,16515,0x110101210001,[.raw 2 0x35dddfd 23 0x143d05331430052c012832240a23062006192d13012f02]⟩,⟨2,14224,0x110101211001,[.raw 2 0x35ddd7d 23 0x53d053405330128282428230821041c0a032813013a02]⟩,⟨2,4112,0x110101010201,[.raw 2 0x35dddfd 10 0x1420141013f06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17807.length) := [(2786,0,0),(7326,0,1),(6330,0,2),(6252,0,3),(6656,0,4),(5940,0,5),(7148,0,6),(5371,0,7),(6029,0,8),(6070,0,9),(6251,0,10),(6452,0,11),(6335,0,12),(2514,1,1),(6180,1,2),(6148,1,3),(6134,1,4),(6158,1,5),(5256,1,6),(7311,1,7),(6241,1,8),(6208,1,9),(6355,1,10),(6350,1,11),(6219,1,12),(0x17629f,1,65),(3170,2,2),(6169,2,3),(6498,2,4),(5988,2,5),(6128,2,6),(6525,2,7),(5989,2,8),(6094,2,9),(6249,2,10),(6564,2,11),(6535,2,12),(3126,3,3),(6231,3,4),(6247,3,5),(6211,3,6),(6253,3,7),(6208,3,8),(6229,3,9),(6209,3,10),(6227,3,11),(6248,3,12),(0x4d24f,3,17),(0x33f1a,3,26),(3062,3,38),(0x4ee1c,3,49),(0x151bf1,3,51),(4940,3,60),(0x60277,3,64),(0x8ac84,3,66),(3726,4,4),(5676,4,5),(5818,4,6),(6843,4,7),(5743,4,8),(5890,4,9),(6147,4,10),(6798,4,11),(6549,4,12),(0x1327d3,4,65),(3298,5,5),(6314,5,6),(5931,5,7),(6524,5,8),(6431,5,9),(6221,5,10),(5852,5,11),(5922,5,12),(2794,6,6),(6993,6,7),(6288,6,8),(6391,6,9),(6165,6,10),(6090,6,11),(6309,6,12),(2740,7,7),(5932,7,8),(6039,7,9),(6208,7,10),(6535,7,11),(6477,7,12),(3261,8,8),(6321,8,9),(6233,8,10),(5868,8,11),(5916,8,12),(3193,9,9),(6192,9,10),(6027,9,11),(6168,9,12),(3092,10,10),(6145,10,11),(6170,10,12),(3299,11,11),(6577,11,12),(0x1647f0,11,53),(0x3d211,11,54),(3343,12,12),(0x1f17f,12,33),(0x215f2b,12,51),(0xa1dad,12,53),(0x23139,13,65),(0x11d244,24,35),(0xbb6eb,24,36),(3573,26,40),(62377,26,64),(0x6846e,32,35),(0x9042d,32,36),(0x37b43,32,65),(0x69ec9,33,36),(2311,33,38),(1462,33,40),(0x47a4a,33,63),(0x2020f6,34,35),(12767,34,40),(0x3ea8b,34,60),(0x79ebb,34,63),(0x91e71,34,64),(0xe7607,35,35),(0x27cf6c,35,47),(0x2dc6e,35,53),(0x604c4,35,56),(0x6b4b1,35,61),(0x33a870,35,65),(0xde983,35,66),(0x132a42,36,44),(0xd7eac,36,56),(0x293e2,36,61),(0x5b3d7,36,65),(0x35f1a5,36,66),(17980,38,51),(4843,38,56),(8550,38,61),(943,39,56),(35,39,61),(0x4c18d,44,51),(0x4874a,44,56),(1597,44,61),(0x4451a,44,65),(0x80dff,47,47),(0x18ac7,47,49),(0x38ab7,48,64),(0x5f712,49,65),(0x3fb4e,51,60),(0xf7938,51,63),(0x8e1a7,51,65),(0x39413,53,54),(0x9d702,55,58),(0x7b846,55,65),(0x4fff1,56,64),(10520,58,58),(0x5431e,58,62),(0x509a4,58,63),(0x2fc11,60,65),(0x26704,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60,![13,-5,11,0,40,-15,-25,24,-13,-13,1,17,2]),(472,![35,-40,0,0,1,0,-38,40,0,0,1,1,-1]),(1890,![12,9,23,0,24,-27,16,13,-27,-6,-5,31,40]),(3907,![1,-3,1,0,1,2,1,-2,2,-2,-2,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t17807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17807

namespace W113Vega13.C00.N17809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,31005,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c022204014102]⟩,⟨2,69027,0x110201001110,[.raw 2 0x35fdf57 12 0x14102013e01380136020c08]⟩,⟨2,0x2c8d1,0x110101001120,[.raw 2 0x35ddf5f 8 0x14102013c022204]⟩,⟨2,0x21b6a,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,84675,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,39761,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,81975,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,10343,0x1120100111100,[.raw 2 0x17df55f 8 0x140020404013b02]⟩,⟨2,0x1f729,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x1d12e,0x21011000011,[.raw 2 0x3f75ff5 8 0x13b020140020404]⟩,⟨2,94617,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,1427,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,18705,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17809.length) := [(12487,0,0),(25103,0,1),(25360,0,2),(24828,0,3),(24974,0,4),(24621,0,5),(24609,0,6),(25211,0,7),(24638,0,8),(24809,0,9),(25210,0,10),(24929,0,11),(24979,0,12),(12286,1,1),(24365,1,2),(25817,1,3),(25719,1,4),(24777,1,5),(25271,1,6),(24320,1,7),(25659,1,8),(24874,1,9),(24471,1,10),(24922,1,11),(24672,1,12),(12206,2,2),(26066,2,3),(26868,2,4),(24566,2,5),(25320,2,6),(23953,2,7),(25755,2,8),(24442,2,9),(24402,2,10),(24905,2,11),(24935,2,12),(0x132ca4,3,3),(23306,3,4),(23839,3,5),(23729,3,6),(26437,3,7),(24315,3,8),(25420,3,9),(26070,3,10),(24891,3,11),(24359,3,12),(0x8b628,3,15),(0x587fb6,3,36),(0x13007b,3,56),(0xef16c,3,61),(0xa26ff,3,64),(12380,4,4),(24339,4,5),(23899,4,6),(25807,4,7),(23329,4,8),(24456,4,9),(25956,4,10),(24913,4,11),(25787,4,12),(46601,4,64),(12941,5,5),(25334,5,6),(24747,5,7),(24530,5,8),(25007,5,9),(24642,5,10),(24908,5,11),(25334,5,12),(12486,6,6),(24941,6,7),(24438,6,8),(25173,6,9),(24866,6,10),(24907,6,11),(25194,6,12),(12562,7,7),(25514,7,8),(24671,7,9),(25003,7,10),(24912,7,11),(24394,7,12),(12271,8,8),(25502,8,9),(25333,8,10),(24917,8,11),(24682,8,12),(12670,9,9),(24556,9,10),(24929,9,11),(24463,9,12),(12494,10,10),(24914,10,11),(24651,10,12),(12457,11,11),(24914,11,12),(0x1a3be,11,15),(0x8abd5,11,26),(0xd9331,11,44),(0xc3126,11,54),(0xa131a,11,64),(12778,12,12),(7665,13,54),(0x24a87,13,63),(0x1c1d2,14,53),(7111,15,45),(0x1bc86,15,47),(0x28372,15,60),(0x2bb95,15,64),(67421,16,64),(0x5d310,17,36),(43858,17,56),(0x272fd,18,34),(29853,18,55),(0x2556b,19,64),(0x110f96,24,34),(0x12022c,24,35),(0x1f46d,24,36),(0x2df13,24,54),(0x59239,24,56),(0x2d467,24,58),(55215,24,59),(0x32939,24,61),(0x1973e,24,65),(5519,26,36),(0x480e7,26,64),(0x225af,29,44),(89665,31,53),(124,33,36),(0x468b3,33,64),(0x40c96,34,35),(0x41ef4,34,44),(0x21e63e,34,45),(0x3399f,34,58),(0x2eaabe,34,63),(0xa0f55,34,64),(13075,35,40),(0x27805,35,54),(0x1af2a4,35,56),(0x28708e,35,58),(0x815d5,35,64),(0x312ecb,36,44),(0x1cde14,36,51),(0x24c502,36,53),(0x6848a,36,63),(0x2a3996,36,64),(7212,40,58),(14369,40,61),(53706,44,54),(0x46bf4,44,56),(0x8c45e,44,59),(50852,44,65),(0xf51c7,48,54),(17889,50,54),(0x26fe3,53,53),(0xfdd4d,53,54),(0x42fa3,53,63),(0x21b21,53,65),(0x2677e,54,61),(0x1e4e6,55,58),(0x2d14c,55,61),(0x8e090,60,60),(0x2c65b,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1557,![10,-1,20,-3,40,-13,-11,2,-14,-22,11,0,17]),(836,![1,24,36,-2,-1,-29,4,-40,23,17,-22,0,-1]),(895,![6,5,3,40,-4,-29,-19,23,10,6,17,0,-23]),(37597,![4,-2,-2,-2,-1,-3,0,-1,2,1,3,0,2]),(28,![7,-22,-33,35,40,6,18,-24,28,-8,-19,0,-6])]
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
theorem conclusion : AffineWireTree.Solves t17809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17809

namespace W113Vega13.C00.N17810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8d29730a78c0,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0xdf55707e65dc,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f02143d05331430052c012832240a23062006192d13]⟩,⟨2,0x107dd064c9770,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x385439cba024,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x13b3b700cf894,0x1001010210001,[.raw 2 0x1f77dfd 12 0x141020140013f0134020108]⟩,⟨2,0xddd24379a248,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x12b1aabebd6c,0x1001010211001,[.raw 2 0x1f77d7d 14 0x14102030401400137012d020108]⟩,⟨2,0x5a30c76b90c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x92cc03ebd0c,0x11012001011,[.raw 2 0x3d77f75 10 0x13b020304012c020c04]⟩,⟨2,0x1e361a0fb7c74,0x21011000011,[.raw 2 0x3f75ff5 8 0x13b020140020404]⟩,⟨2,0x97aee204d50,0x1120110101100,[.raw 2 0x17d775f 8 0x140020704013302]⟩,⟨2,0xba8b238cb38,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x8d63b679074c,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0xba5fa22a163c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x12de4027bf30,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x36d8fad9d660,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,0x8f504524760,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x62069cd747c,0x110101201110,[.raw 2 0x35ddf57 12 0x140013f0134020108014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17810.length) := [(0x372716e0192bc,1,24),(0xa262671babb8,3,16),(0xd57c75a6a690,3,18),(0x15f06d5219968,3,24),(0x23e183f9f3890,3,31),(0x5e588109682c,3,40),(0x2ee3ca965125c,12,44),(0xf2e19b7e3ee88,12,60),(0x2ccc239adb98c,14,65),(0x80128d535988,15,33),(0x39e6d9c8a065a,15,64),(0x1f2ad1802286c,16,47),(0xf995456c3e80,16,53),(0xec7c7b72bf84,16,64),(0x8e1d86726d84,17,60),(0x151b0a05373e0,17,64),(0x25dc73db47d50,18,55),(0x251c5777448a8,18,65),(0x12d91ad373c600,24,35),(0x1051d78b2cbd74,24,36),(0x100119c3483f8,24,46),(0x5b2a03e6fb62,24,47),(0xd653abde4952,24,51),(0x584669de1ad6,24,54),(0xdbeb8f8da124,24,56),(0x3f3b54c3ddc88,25,58),(0x5aab755d08a10,25,64),(0x14bc11c2f61b8,26,60),(0x85bfdae144b4,29,54),(0x11e51979f9fd6,31,64),(0x31536ac8660f0,31,65),(0x796d653ca716,32,64),(0x84556ba31340,33,36),(0x17e41e6ffa8c8,33,44),(0x765eb816274b8,33,60),(0x1ef7aee504f38,33,63),(0x6d04e8419e138,34,36),(0x16bc09cc7ead8,34,57),(0x6851ffbf7ba9c,35,44),(0xda69ad94d42e8,36,44),(0x7833c41c95efc,36,48),(0x8e2304dcf9208,36,53),(0x286fef127d778,36,56),(0xb7be6743bf696,36,64),(0x198658a71212,38,51),(0x3e5b96eb4b68,39,54),(0x5058fe279c0c,39,58),(0xdec8a2ea980,39,64),(0xbb872568508,40,47),(0x80c51d045dc,40,54),(0xdbc37d81e4ae,43,65),(0x2921e5a5819e5,44,64),(0x44f5b52affe,46,47),(0x9b4b571d3bb4,46,54),(0x15d18ed0eed04,46,57),(0x22e7dd3bc5fe4,47,65),(0xbc8be08cac3e,48,63),(0x19b6c012c17d0,50,65),(0x1b6a0f6ca6332,51,58),(0x5d8f348528c2,53,53),(0x9ee9e565ecec2,53,54),(0x2422ad95edd08,53,63),(0x3cb5dba129828,54,54),(0x117cf8d29d82e,54,55),(0x24fa70679c062,55,55),(0x3ddee7189dcb2,55,58),(0x5f2bb9c42ad10,55,59),(0x20878f0b33602,56,57),(0x1f875ab1686e8,58,59),(0x383868e6830d0,59,59),(0x21e134b0d7ed2,59,65),(0x98827389be9c,60,60),(0x98eea8a1cf261,63,64),(0xc5206bd4f921a,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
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
theorem conclusion : AffineWireTree.Solves t17810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17810

namespace W113Vega13.C00.N17815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xac6d49e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x28db7dc,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x2b1c626,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,0xd12556,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1400224020306013b020b04]⟩,⟨2,0xa56823b,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x2f088ed,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa702108,0x12011000011,[.raw 2 0x3df5ff5 21 0x13b0205400f3f053d052f042102180211020e1411]⟩,⟨2,0x42f913e,0x11021000011,[.raw 2 0x3d7dff5 12 0x13b0201400224020b020308]⟩,⟨2,0x902e8d0,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x7c0193,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1ec5eed,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013a02]⟩,⟨2,0xb7266b,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩,⟨2,0x2ba24e3,0x110101211001,[.raw 2 0x35ddd7d 23 0x53d053405330128282428230821041c0a032813013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17815.length) := [(0x48434,0,0),(0x909ff,0,1),(0x90a22,0,2),(0x90ae7,0,3),(0x90c1e,0,4),(0x90fa1,0,5),(0x90c39,0,6),(0x90585,0,7),(0x90dc9,0,8),(0x90d4c,0,9),(0x906c6,0,10),(0x90b62,0,11),(0x9075d,0,12),(0x48481,1,1),(0x90b6b,1,2),(0x90ae0,1,3),(0x90aa5,1,4),(0x90f60,1,5),(0x90a9c,1,6),(0x90882,1,7),(0x90bf4,1,8),(0x90c75,1,9),(0x90897,1,10),(0x90abd,1,11),(0x9068c,1,12),(0x482e1,2,2),(0x90aeb,2,3),(0x9091e,2,4),(0x90b73,2,5),(0x90787,2,6),(0x90c8f,2,7),(0x90d26,2,8),(0x90d83,2,9),(0x90dde,2,10),(0x90a38,2,11),(0x90977,2,12),(0x521dddb,2,36),(0x48585,3,3),(0x90b8d,3,4),(0x90bea,3,5),(0x90b20,3,6),(0x90a8a,3,7),(0x90b63,3,8),(0x90b7a,3,9),(0x90a7f,3,10),(0x90b83,3,11),(0x90aca,3,12),(0x99c2fd8c,3,53),(0x1fab522,3,56),(0xa85a10e9,3,63),(0x4417803b,3,65),(0x84c944c,3,66),(0x4844a,4,4),(0x90a95,4,5),(0x907e9,4,6),(0x90dd9,4,7),(0x90bd0,4,8),(0x90b57,4,9),(0x90ef4,4,10),(0x90a2e,4,11),(0x9089b,4,12),(0x4804f,5,5),(0x90b0c,5,6),(0x914a6,5,7),(0x9079a,5,8),(0x90797,5,9),(0x9137d,5,10),(0x90aa3,5,11),(0x9158d,5,12),(0x4814c,6,6),(0x91282,6,7),(0x90ab4,6,8),(0x90ac3,6,9),(0x91155,6,10),(0x91003,6,11),(0x906d2,6,12),(0x47df6,7,7),(0x90faf,7,8),(0x90fc8,7,9),(0x8fec5,7,10),(0x90651,7,11),(0x905b7,7,12),(0x48446,8,8),(0x90874,8,9),(0x90deb,8,10),(0x90d3d,8,11),(0x90eaa,8,12),(0x48440,9,9),(0x90dda,9,10),(0x90d3a,9,11),(0x90eb6,9,12),(0x47fcb,10,10),(0x90a6c,10,11),(0x906ff,10,12),(0x48125,11,11),(0x90b83,11,12),(0xc1f325a,11,67),(0x47f11,12,12),(0x1eae3aef,12,33),(0x3aedc7f,12,51),(0x454abf18,12,63),(0x5d9c1c39,12,66),(0x5371ad0,13,67),(0x359bdd2,15,66),(0xa025602,16,36),(0x22f0464,18,63),(0x9c1f83cc,24,35),(0xa00e7d1e,24,36),(0x1a208577,27,36),(0x591d976e,31,35),(0x8397e48,31,36),(0xcfddcaf,31,63),(0x42639247,33,36),(0x1b23ff,33,39),(0x7f3862,33,40),(0x7d3871a,33,45),(0xd64d281,33,60),(0x108a8375,33,65),(0xba0776b,35,53),(0x48feb1cf,35,58),(0xd9e60d3,35,59),(0x4dd08958,35,61),(0x12c130c0,35,62),(0x53016c53,35,67),(0xcab1a79,36,44),(0x161e0632,36,46),(0x997a1f2,36,47),(0x46d1ec0b,36,53),(0x4c838844,36,61),(0x3573a0b3,36,63),(0x5a3956,37,67),(0x48aa9b,39,51),(0x1f46d6,39,67),(0x102f4e2,40,51),(0x5bd15a4,43,58),(0x1438fa13,43,67),(0x18492d1c,44,51),(0xc5b1293,44,53),(0x1a6aa1b4,44,56),(0x1d4e63c4,44,63),(0x275f38e9,45,51),(0xde77ba8,45,53),(0x185dc745,46,64),(0x4de01e2,47,53),(0x2d6d54b,47,56),(0x3c8a3922,47,63),(0x1cbe288c,47,64),(0x9b54239,47,66),(0x13bbe153,51,60),(0x385dabf6,53,65),(0x1591c704,55,67),(0xc78ff58,57,63),(0x16fef0f8,58,58),(0x1a23a7e4,58,62),(0xdc22811,58,67),(0x22f5f708,59,67),(0x2984765e,61,64),(0x10d83511,61,67),(0x9f89000,62,67),(0x2525b5f4,63,64),(0x3a491fc3,63,65),(0x56901c5f,63,67),(0x413cfeaf,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x65abb,![0,5,-35,0,-20,-9,-40,33,7,7,37,8,-11]),(7773,![12,16,9,0,13,-31,-7,38,-20,-20,17,37,40]),(0x131009f,![3,1,1,1,-1,-4,0,4,-2,-2,4,-2,2]),(0x142215,![26,7,7,5,-13,-38,-2,39,-16,-16,40,-18,24]),(0x91abf08,![1,0,3,0,2,-4,-1,2,0,0,-1,4,3]),(0x822fd,![3,-17,11,0,-9,24,-32,17,-8,-8,3,30,-40])]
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
theorem conclusion : AffineWireTree.Solves t17815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17815

namespace W113Vega13.C00.N17816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6236f83d680b58e,0x1001210110001,[.raw 2 0x1f775fd 31 0x1e3f283e233d503c23380f3605320a2e0128142406180410020f551b014302]⟩,⟨2,0x12b5fe04b2ffd500,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x77a2b7e25cf96428,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c022204014302]⟩,⟨2,0x7121e8c3d9276b8,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,0xc3fc18e415678af6,0x110101001120,[.raw 2 0x35ddf5f 8 0x14302013c022204]⟩,⟨2,0x2936c939e9d9052e,0x1001010111200,[.raw 2 0x1f7757f 12 0x1400203040143013d013c06]⟩,⟨2,0x2e07ce2321e0c63c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x388f4eaa35f1a7b6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1430140013806012d02]⟩,⟨2,0x55c385d2cdab712e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3538646c25604552,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040140020304]⟩,⟨2,0x259f1e20649b0a30,0x1001010200110,[.raw 2 0x1f77fd7 34 0x13a02144319410f3f1e3d05381433062801f02401fa232c2106201e1c021201f51b]⟩,⟨2,0x2aa6dd13e6600394,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x6c02ae71dac61650,0x12011000011,[.raw 2 0x3df5ff5 21 0x13b0205400f3f053d052f042102180211020e1411]⟩,⟨2,0x6c30d1ce4f047750,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xda9e337535955b8,0x1100120111100,[.raw 2 0x17df55f 12 0x1400224020b020308013b02]⟩,⟨2,0x5fb5fbc2fc53ff98,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x409d28915e94086c,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x256434380e6cab86,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201430140013806]⟩,⟨2,0x146aeb301ac8caa2,0x111001020011,[.raw 2 0x357dff5 10 0x1300201400224020306]⟩,⟨2,0x2e4e711bb313850a,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013c020b04]⟩,⟨2,0xb88044bf353886e,0x1010120101100,[.raw 2 0x1ddf75f 8 0x139020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17816.length) := [(0xc8eeee03ef919ad0,3,15),(0x1ab21debe4b1edc58,3,16),(0x20491952286bfbb4,3,22),(0x160dca46eec1c79a4,3,26),(0x1977114b65ff9ee74,3,31),(0x160d7df7a30a4b0b4,12,13),(0x26fd959daf45ed84,12,25),(0x51da2c11ecb8c4b8,12,26),(0xead41be7a217bd7a,12,56),(0x528c48b82b5156a0,13,13),(0x7ca6fdf93f01dec,14,63),(0x2c9ca2a32944f2e0,15,50),(0xa3f88266a98be58c,15,53),(0x907f9e538f8089f0,15,56),(0xba02b64890221a0e,16,61),(0xc96138b5bb93414c,17,36),(0x43ba0406e8d372be,17,61),(0x17a9c1aa24c8fc0f2,17,63),(0x390b83f6bbbb52ae,18,58),(0x12eb3371c97212bb8,20,36),(0x775eb84e85863e38,21,36),(0x3b2b241dfb3c2ef6,21,63),(0x1021b059b81c04974,22,36),(0x2077753389d75ea0,23,63),(0x3523d8aa974365b4c,24,35),(0xe1797d0df60eab1e,24,61),(0x14f178ad0573761e8,24,63),(0x1343aedc92be9f604,25,35),(0x4029698ed71b9c00,25,61),(0x118ba06f36ee0604,26,26),(0xc84c8213ff7adac8,26,35),(0x5ada02cecf0c4678,26,61),(0x1439b68b239296fa6,26,64),(0xbed7722820fd8620,31,61),(0x233fe15f49027b39c,32,36),(0xd40c5fe41069ba2e,32,56),(0xdcb148417879efba,32,63),(0x2c3806f615bac82c,33,33),(0x9659fae23ef3fe92,33,56),(0x368d5ce65e3de52c,33,61),(0x23602819a9021a2a0,34,64),(0x452afac3a747dba,35,38),(0x1c5a17d11021e15a,35,40),(0x539f72ed2d032500,35,41),(0x4163c79fddb6c1b92,35,64),(0x2fcc267516c5e538,36,38),(0x5810b3f8e02e293,40,51),(0x11f9197b2835fe9,40,53),(0x16455c40f1d01f44a,44,58),(0x19e262feb20c7b5ae,44,61),(0x1917a5342e5bad0e6,45,53),(0x100f2684c5ae6a70a,45,54),(0xacb24fed54fa1aea,45,63),(0xe124904151a11089,46,63),(0xc742ccaa098e17ac,47,47),(0x29c1fe358ab183c51,51,60),(0x2b1a5acfbb41ed49c,53,54),(0x23cc6e02f148e02f,54,64),(0x13acece2d629bf574,55,55),(0x2b159aed46142f62,55,58),(0xbfb0b8528445664f,56,64),(0x132dd5709bd900d92,57,57),(0x1a0a813bc0d571cbf,58,58),(0x12d87c3c9b1042910,59,59),(0x316b8f6a3102edb0b,59,62),(0x11a2d7c3f2edee80b,60,64),(0xbb7daaa50d62ce6f,61,65),(0xcda4ffd2a939c5d,62,62),(0x1074d1c13aaaa1c87,63,64),(0x3e9b5f2fba1583616,63,65),(0x21ab89bbd099f3832,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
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
theorem conclusion : AffineWireTree.Solves t17816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17816

namespace W113Vega13.C00.N17817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,38537,0x1100120111100,[.raw 2 0x17df55f 14 0x142014101400224020b0a013b02]⟩,⟨2,74733,0x12011000011,[.raw 2 0x3df5ff5 21 0x13b02054205400f3f052e042102180211020e1411]⟩,⟨2,0x24df6,0x21011000011,[.raw 2 0x3f75ff5 19 0x13b020f420540053f053304210219040f140f]⟩,⟨2,97172,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370202420141013c012d08]⟩,⟨2,30518,0x1102111000,[.raw 2 0x3f5f57f 14 0x14201410137060142013c012d06]⟩,⟨2,50936,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702014201410132020b08]⟩,⟨2,9835,0x1201110000,[.raw 2 0x3f7d5ff 14 0x137020142014101320224020b0a]⟩,⟨2,76402,0x1000120111100,[.raw 2 0x1fdf55f 14 0x14201410140022408013b020b04]⟩,⟨2,60877,0x20110101100,[.raw 2 0x3fd775f 10 0x139020142013c013006]⟩,⟨2,0x33919,0x1001010100120,[.raw 2 0x1f777df 12 0x13a02014201410130022408]⟩,⟨2,41448,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,11317,0x110210001111,[.raw 2 0x35f7f55 18 0x142014101350224020b0a0142013c013706]⟩,⟨2,44888,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,28186,0x110101020011,[.raw 2 0x35ddff5 12 0x13002240401420141014006]⟩,⟨2,72897,0x110101201100,[.raw 2 0x35ddf5f 14 0x24201410137012d08013c022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17817.length) := [(4840,0,0),(9412,0,1),(9191,0,2),(9476,0,3),(9104,0,4),(9679,0,5),(8587,0,6),(10260,0,7),(9712,0,8),(9708,0,9),(9251,0,10),(9323,0,11),(9629,0,12),(4811,1,1),(9907,1,2),(9476,1,3),(10070,1,4),(9121,1,5),(10027,1,6),(9026,1,7),(9112,1,8),(9164,1,9),(9481,1,10),(9935,1,11),(9653,1,12),(5174,2,2),(9441,2,3),(10657,2,4),(8858,2,5),(10282,2,6),(8859,2,7),(8858,2,8),(8906,2,9),(9282,2,10),(10234,2,11),(10152,2,12),(4730,3,3),(9458,3,4),(9495,3,5),(9415,3,6),(9514,3,7),(9475,3,8),(9481,3,9),(9439,3,10),(9465,3,11),(9539,3,12),(0x1aa627,3,66),(5592,4,4),(8553,4,5),(10591,4,6),(8648,4,7),(8701,4,8),(8681,4,9),(9153,4,10),(10591,4,11),(10517,4,12),(0x1acfd8,4,36),(4905,5,5),(9202,5,6),(9635,5,7),(9813,5,8),(9807,5,9),(9864,5,10),(8976,5,11),(8753,5,12),(5208,6,6),(8589,6,7),(9172,6,8),(9128,6,9),(8922,6,10),(9530,6,11),(10238,6,12),(5130,7,7),(9693,7,8),(9697,7,9),(9863,7,10),(9599,7,11),(8950,7,12),(4905,8,8),(9788,8,9),(9783,8,10),(9036,8,11),(8864,8,12),(4901,9,9),(9725,9,10),(9022,9,11),(8847,9,12),(4562,10,10),(8908,10,11),(9580,10,12),(0x191931,10,36),(5144,11,11),(10642,11,12),(0xac87c,11,53),(0x4e9e1,11,65),(0xc4261,11,66),(4960,12,12),(91171,12,33),(83623,13,47),(0x25625,13,65),(0x65832,13,66),(20108,15,47),(95805,15,65),(0x18898,15,66),(0x1e574,18,35),(24706,18,51),(0x1a902,22,36),(0x1dadf6,24,35),(0x17d2e0,24,36),(33373,24,63),(0x496c5,26,65),(0x45a64,26,66),(0x4c48d,32,36),(0x19228d,33,36),(0x44622,33,45),(66713,33,65),(6837,33,66),(0x791dc,34,36),(5962,34,62),(0x53cb6,35,46),(0x49138,35,53),(0x2981d,35,56),(0x1951c3,35,58),(0x125af5,35,59),(0x16fa09,35,61),(0x695da,36,53),(0x7d5ea,36,56),(0xd8970,36,61),(0x69b5e,36,62),(0x228d40,36,64),(13329,40,51),(15688,40,53),(296,40,56),(1978,40,61),(0x13cb65,44,63),(0x3c9c7,45,47),(82676,45,51),(0x28bc7,45,53),(0x26e96,46,64),(0x3ef9d,47,53),(78978,47,54),(0x7958b,51,60),(0x2da9b,53,57),(0x79d16,53,64),(0x16fd2b,53,65),(0x2d945,53,66),(67995,54,56),(0x3848f,56,60),(0x9b97b,56,63),(2979,56,64),(0x7a789,57,63),(0xc3710,58,61),(20130,58,62),(0x21e22,58,64),(0x6aeb4,61,62),(52587,61,63),(1416,61,65),(0x2f579,63,64),(0x1832f6,63,65),(0x2b775,64,65),(29839,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24581,![2,-2,0,0,4,-2,-4,4,-2,-2,3,1,1]),(385,![14,-13,-28,0,-40,18,-35,29,18,18,6,-21,-20]),(709,![5,14,3,0,-26,-36,12,-3,-1,-1,40,18,-24]),(1133,![20,6,13,1,21,-19,-19,25,-12,-12,-7,40,27]),(159,![17,-26,3,1,-1,17,-23,11,9,9,-17,15,-40]),(1196,![22,-16,2,5,8,-17,40,-33,-16,-16,35,33,-29])]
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
theorem conclusion : AffineWireTree.Solves t17817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17817

namespace W113Vega13.C00.N17818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60101,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1400224020306013b020b04]⟩,⟨2,17497,0x1100120111100,[.raw 2 0x17df55f 12 0x1400224020b020308013b02]⟩,⟨2,0x3570e,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,63204,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,64495,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,16852,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,48136,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,34439,0x1120100111100,[.raw 2 0x17df55f 23 0xa41053f053302210220021a040f0a0c0a031413013b02]⟩,⟨2,0x20b1c,0x21011000011,[.raw 2 0x3f75ff5 23 0x13b020a41053f053302210220021a040f0a0c0a031413]⟩,⟨2,76407,0x12011000011,[.raw 2 0x3df5ff5 21 0x13b0205410a3f05350221021a021804110a0b1411]⟩,⟨2,77850,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,2704,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,51673,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,11624,0x1001010210011,[.raw 2 0x1f77df5 14 0x13c02220401410137012d040308]⟩,⟨2,25897,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,40330,0x110101020011,[.raw 2 0x35ddff5 10 0x1300224040140020304]⟩,⟨2,55982,0x110101201100,[.raw 2 0x35ddf5f 14 0x1410137012d040308013c022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17818.length) := [(2973,0,0),(6153,0,1),(6322,0,2),(6054,0,3),(6480,0,4),(5981,0,5),(6152,0,6),(6084,0,7),(5904,0,8),(5899,0,9),(5830,0,10),(5973,0,11),(6233,0,12),(2990,1,1),(5885,1,2),(6017,1,3),(5653,1,4),(6086,1,5),(5871,1,6),(6155,1,7),(6180,1,8),(6203,1,9),(6235,1,10),(6172,1,11),(5858,1,12),(2694,2,2),(6006,2,3),(5230,2,4),(6094,2,5),(5908,2,6),(5970,2,7),(6388,2,8),(6374,2,9),(6482,2,10),(6365,2,11),(5703,2,12),(3032,3,3),(6078,3,4),(6024,3,5),(6074,3,6),(6058,3,7),(6073,3,8),(6059,3,9),(6060,3,10),(0xea815,3,11),(6069,3,12),(0x3f86c,3,13),(0x70f9e,3,15),(0xe3e4c,3,26),(0x57226,3,33),(0xc956a,3,53),(0x6f87d,3,54),(0x2abcc2,3,63),(0xe70da,3,65),(3068,4,4),(6704,4,5),(5172,4,6),(6992,4,7),(6630,4,8),(6630,4,9),(5128,4,10),(4721,4,11),(5467,4,12),(2916,5,5),(6481,5,6),(5662,5,7),(5974,5,8),(5988,5,9),(5857,5,10),(6328,5,11),(6273,5,12),(2587,6,6),(6828,6,7),(6260,6,8),(6279,6,9),(6142,6,10),(5499,6,11),(5561,6,12),(2653,7,7),(5973,7,8),(5973,7,9),(5780,7,10),(6541,7,11),(6463,7,12),(2932,8,8),(5812,8,9),(5758,8,10),(5858,8,11),(6327,8,12),(2916,9,9),(5815,9,10),(5881,9,11),(6327,9,12),(3515,10,10),(6863,10,11),(6135,10,12),(2885,11,11),(5998,11,12),(2817,12,12),(0x4028d,15,36),(3267,15,65),(0x41a5e,18,35),(0x1cca5,18,63),(51201,20,36),(7832,23,63),(0x1eaaeb,24,35),(0x912c3,24,36),(0xab32e,26,36),(33,26,40),(0x26bf7,26,59),(48770,26,60),(0x3e2cb,27,36),(87325,32,65),(0x18ca9f,33,36),(0x284ba,33,45),(35555,33,54),(0x198dc,33,60),(0x9ae5b,34,58),(0x8cb8e,35,46),(0x281b5,35,53),(8871,35,56),(0xfde20,35,58),(0x7be15,35,59),(0x177580,35,61),(0x828d7,35,63),(0x8525e,36,53),(0x12269f,36,56),(0x173505,36,57),(0x233b35,36,63),(0x2cfb95,36,64),(0x204a45,36,65),(12337,40,51),(19515,40,53),(0x336a5,44,63),(92382,45,51),(0x99c7a,45,65),(62305,46,62),(0x30d2b,46,63),(0x43750,46,64),(0x4ffd7,47,53),(0x5df54,47,54),(0x28834,47,61),(0x23053,51,60),(0xbde29,53,54),(0x36dfd,53,60),(11741,54,61),(0x4bd49,54,65),(0x7dd33,55,63),(0x21711,56,58),(0x5e780,56,64),(0x2e8b3,57,61),(0x4d95d,58,61),(0x97a90,58,64),(0x37242,60,63),(0x5d4eb,60,65),(0x30a2b,61,64),(0xa83e8,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39267,![2,-2,0,0,4,-2,-4,4,-1,-1,2,1,1]),(432,![15,-13,-30,0,-40,20,-33,26,20,20,2,-21,-25]),(659,![10,-9,-22,0,40,2,4,-2,13,13,-38,-13,-5]),(81958,![2,1,2,0,3,-2,-1,2,-2,-2,-1,4,4]),(407,![9,16,-14,0,-8,-2,33,-29,-12,-12,21,-24,40]),(57870,![0,3,-1,0,0,0,-1,3,1,1,-4,-3,2]),(836,![15,-13,-40,0,40,-9,23,-30,20,20,-30,21,-5])]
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
theorem conclusion : AffineWireTree.Solves t17818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17818

namespace W113Vega13.C00.N17819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x40425,0x12011000011,[.raw 2 0x3df5ff5 8 0x13b02013f020204]⟩,⟨2,0x1feef,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,72205,0x1001210111000,[.raw 2 0x1f7757f 14 0x13f013c01390601400132012c06]⟩,⟨2,47380,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,47188,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13a0214400a3d05390a38053602280a241e2314220e210c2008194619]⟩,⟨2,32013,0x1001010100120,[.raw 2 0x1f777df 23 0x13a020f40053f05360a330a2404210219040f0a031913]⟩,⟨2,0x18be1,0x110201000111,[.raw 2 0x35fdfd5 14 0x1400132012c06013f013c013906]⟩,⟨2,84420,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,11946,0x110101011021,[.raw 2 0x35ddd7d 23 0xf40053f05360a330a2404210219040f0a031913013a02]⟩,⟨2,3176,0x110201001011,[.raw 2 0x35fdf75 19 0x14002053f053e053c1e321e2c012916183c0f]⟩,⟨2,63036,0x110101001021,[.raw 2 0x35ddf7d 8 0x14002013a020404]⟩,⟨2,18771,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,1433,0x110101211001,[.raw 2 0x35ddd7d 29 0x14400a3d05390a38053602280a241e2314220e210c2008194619013a02]⟩,⟨2,0x1e0cb,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013f013c012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17819.length) := [(10137,0,0),(20239,0,1),(20051,0,2),(19740,0,3),(20046,0,4),(19768,0,5),(20375,0,6),(20101,0,7),(19925,0,8),(19993,0,9),(20223,0,10),(19974,0,11),(20528,0,12),(0x1d93d1,0,63),(10006,1,1),(19646,1,2),(19517,1,3),(19885,1,4),(19887,1,5),(20438,1,6),(20226,1,7),(19964,1,8),(19968,1,9),(20598,1,10),(19589,1,11),(20607,1,12),(9635,2,2),(19607,2,3),(19783,2,4),(20213,2,5),(20222,2,6),(20296,2,7),(20117,2,8),(19981,2,9),(20828,2,10),(19363,2,11),(20239,2,12),(10061,3,3),(19810,3,4),(20826,3,5),(19976,3,6),(19707,3,7),(20214,3,8),(20093,3,9),(20372,3,10),(19363,3,11),(0x44d496,3,12),(95067,3,26),(0x65b552,3,34),(0x11b990,3,63),(9962,4,4),(20150,4,5),(20223,4,6),(20041,4,7),(20065,4,8),(20033,4,9),(20409,4,10),(19672,4,11),(20146,4,12),(10241,5,5),(19379,5,6),(20041,5,7),(20275,5,8),(20205,5,9),(19597,5,10),(20598,5,11),(19073,5,12),(9985,6,6),(20720,6,7),(19933,6,8),(20053,6,9),(19932,6,10),(20721,6,11),(20634,6,12),(0x63493,6,63),(9715,7,7),(19934,7,8),(19988,7,9),(20120,7,10),(19505,7,11),(20489,7,12),(10057,8,8),(20082,8,9),(19959,8,10),(20066,8,11),(19743,8,12),(10048,9,9),(20109,9,10),(19932,9,11),(19947,9,12),(9682,10,10),(20949,10,11),(20306,10,12),(9315,11,11),(20159,11,12),(0x441af,11,58),(10718,12,12),(47905,12,26),(54270,12,33),(0x1dd7b7,12,35),(0x8c224,12,44),(0x10b002,12,54),(0x2984c,13,45),(0x49a0d,13,62),(0x22957,13,64),(0x1b4e1,14,36),(0x423d8,14,64),(0x37f4c,15,60),(86936,18,51),(91569,18,58),(0x2f60f,18,63),(0x221dd,21,64),(0x2f648,26,44),(0x9be44,26,45),(69875,30,64),(29151,31,64),(0xefed9,32,36),(0x4cc75,32,64),(0x276e0,33,44),(6183,33,60),(0x6259c,33,64),(0x8a9d5,35,44),(0x37ab97,35,45),(0xdfc70,35,49),(0x151088,35,50),(0xcb5e6,35,56),(0x16a7a8,35,60),(0xdbef7,35,61),(0x6e854,36,43),(0x2c4099,36,50),(0xa1ee6,36,51),(0x95790,36,57),(0x11e491,36,61),(0x124e64,36,64),(2439,40,51),(10567,40,53),(0x87eba,43,64),(0xa472b,44,44),(0x2574b,44,58),(0x7d4f3,44,61),(0x1017aa,44,63),(0x93206,44,64),(36345,45,48),(0x5528e,45,50),(0xd01f2,45,51),(0xe27f4,45,53),(0xce479,45,63),(0x683ac,45,64),(0x2b4b4,46,63),(72796,47,61),(0x7b245,47,63),(0x3c1d8,48,60),(0x4df4c,50,54),(0x14a1e1,51,60),(9591,53,57),(0x4dacc,53,62),(8571,54,58),(0xc6639,58,58),(42072,58,61),(46247,58,62),(0x8432c,60,61),(0x137479,60,63),(0x45f15,62,62),(0x405ac,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1816,![3,-12,-27,0,-5,-6,-20,40,4,2,16,11,-1]),(861,![3,16,24,19,12,-15,-16,11,-1,3,-27,40,-2]),(1795,![14,15,4,-22,2,-28,18,11,-9,-4,8,1,40])]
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
theorem conclusion : AffineWireTree.Solves t17819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17819

namespace W113Vega13.C00.N17822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x8a02a00c8b038d993c272,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053e193c05360f33052c0a24021a0218060f1913]⟩,⟨2,0x1277e597dc7c7cbe462840,0x12011000011,[.raw 2 0x3df5ff5 19 0x13b020a3e0f3c0532052c06180213020d0f0f]⟩,⟨2,0x1b06e4f49cd3aecb786518,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x6827fd5df86aebc613dec,0x1012011000011,[.raw 2 0x1df5ff5 21 0x12b020a3e143c05360530052e052c021d08181411]⟩,⟨2,0xf4a6ebfac964efe374cce,0x120100111100,[.raw 2 0x37df55f 23 0x53e193c05360f33052c0a24021a0218060f1913012b02]⟩,⟨2,0x20e0e731c1961084cb834,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4c4ecc515cffdae560434,0x1120100111100,[.raw 2 0x17df55f 23 0x53e0f3c053a05380a33052c0221080f1e0c1913013b02]⟩,⟨2,0x7cf016eab74542db6c894,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x76991f84c108521f759e,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩,⟨2,0x59f086231511e56358332,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩,⟨2,0x4650f8e54b50563d02892,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,0xc71d6289ed53963067970,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13a02373c0538053705360a330328282432231a21021f101902125519]⟩,⟨2,0x139584122f6e1f6a91656e,0x1001010100120,[.raw 2 0x1f777df 26 0x13a021e3e233c1e363c3301280182240a210a10020d46035a15]⟩,⟨2,0x11e204c70463118fbff890,0x110201001011,[.raw 2 0x35fdf75 39 0x13e013c013b022408193c323a19381937193501963201af2c0429012864240182181e0d02de19]⟩,⟨2,0x5c9da50eb1cb1fbaf8c0c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b4c0599020fdde50e550,0x1001010110120,[.raw 2 0x1f775df 29 0x53e193a05360f33052c0a24021a0218060f1913013e013c013b022408]⟩,⟨2,0x5d2afe3cd1c1caf684c20,0x1001210110100,[.raw 2 0x1f775df 39 0x193c323a19381937193501963201af2c0429012864240182181e0d02de19013e013c013b022408]⟩,⟨2,0x16b78e7487f6d200518e0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1980e24c20d2f21fda614a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x610d5cc3a9edfd14d4f2c,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x43570aaca374964c3f396,0x1002110110100,[.raw 2 0x1fd75df 37 0x193c323a19381937193501963201af2c0429012864240182181e0d02de19013e013c013b06]⟩,⟨2,0xbbeda2563e7582976166a,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,0x1757511b2b51c5c51f9ee,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0xf4351c19b75d2662859c,0x1121001010011,[.raw 2 0x177ddf5 21 0xa3e0f3c0f330532052c0213080d1e0c1e11013902]⟩,⟨2,0x1275f1cbaea6ffc59b1136,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x6042da0c604160c6c9572,0x1001011010211,[.raw 2 0x1f75df5 10 0x13d0132012c06013c02]⟩,⟨2,0x846424f27a21734c03f66,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013c02]⟩,⟨2,0x1045572ed4ac04303450dc,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17822.length) := [(0x1fe5e22dd53c72a0f07fc8,13,45),(0x1ff262ccf474eadbcb9046,13,53),(0x16839f670e5e8956f499b6,13,57),(0x11c80e7a1c6782bdc6491a,13,61),(0x4a672a5c8cc72ef38f6fc,14,45),(0x25239d1628cb59f950f72e,14,51),(0x5ff268a359a88e88ed6ac6,14,58),(0xaa5449827cb772164c7d4,15,26),(0x5eea888931eceff56e7a,15,40),(0x1d52d4d54effbb49b1b86e,15,45),(0xb239fcb7fc9071448253a,15,57),(0x2352d88bc409162fc77550,16,24),(0x25f5bdcb2d0bcf289ea640,16,53),(0x22b7f86c59d7a660930a68,17,35),(0x2c8654f8e3cbd4efcfebc,17,58),(0x18d5c5ca46fef80f414fa8,18,35),(0x4cec1769ca7c2f0b17774,18,62),(0x1bdf2114d7c1f65d846372,19,44),(0x6a55cfbb13f79ac308cf78,19,62),(0x21c1afdcd6e5ebbb02521e,21,58),(0xfc2c713c5f09353dbbec14,22,36),(0x1ef7d99d80dc3474618b5c,23,34),(0x4319b55a7b7a2abc8929e0,24,34),(0x22add1ec4495e71184b65e,25,56),(0x3e79f7d295c6c8151d478,26,26),(0x53156efe7511e43610a85c,26,35),(0x1e98ec19ee3b31a37ebf56,26,54),(0x12f8e3b549ac670176b6e8,28,36),(0x1a46972c6acdacaae707c6,28,62),(0x93632be4b71856206430a,29,45),(0x1dcc55f01012454b905f0,29,62),(0x5e16f8ac765d9ab01c9b32,30,53),(0x50487b5ca4fc0617af97f2,30,60),(0x40fff6ae414ea8947b8aba,31,53),(0x1784e3b3d13102a5a3e4d0,31,58),(0x5efe530244879e9d6f12a,32,44),(0x257f0364e7967fa7b4c2cc,33,35),(0x109c37f9842fe106f0bffd0,33,36),(0x5591c432fbbc65bbf1a5ce,33,45),(0x3fcb57bbe3b4c2cddf94bc,33,62),(0x73c53a1cb20e88f9fc5bc,35,42),(0x12ce2214de169aba8f57da,36,38),(0x2f7939b56c2e7bd47bf18,36,39),(0x14a1eed64653f378993014,36,41),(0x12a7486903d235ff743f92,36,42),(0x77990f2ffd14763c3cbb4,38,60),(0x907c2e72f76acdce4ddc4,38,62),(0x1005469fb077ea0402393,39,53),(0x95e7ca06596cd9e6c4514,39,62),(0x2fd877c3b1e96ca613e2,40,40),(0x11d734b82596c61ed69112,40,53),(0x2a98454db6a93bfc09c07,40,54),(0x18cc762330ad1154b4ba6,40,56),(0x17472fff8cce1abb32415,40,57),(0x2a316ea016dbbc0b10cf0,40,60),(0x47beb7493324755ef045f,40,62),(0x90f7177e44cc63858c10,42,45),(0x90c97c502cd15ecd5c17db,43,59),(0x916665340498f97ab54a21,44,60),(0x3544006fa289da249014e7,46,47),(0x7a0264ea2da61e85994722,46,58),(0xb418c624d39d117b4c44a0,53,54),(0x1ba9037bb194a0cabc9a4f,54,56),(0x113f18cb531454ccd5c2da2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17822

namespace W113Vega13.C00.N17824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ba0f,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02013c020c020406]⟩,⟨2,29976,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,39900,0x1120100111100,[.raw 2 0x17df55f 10 0x13c020c020406013b02]⟩,⟨2,0x280d3,0x1001010100120,[.raw 2 0x1f777df 12 0x13a02013d013c0130022408]⟩,⟨2,86125,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,25174,0x110101011021,[.raw 2 0x35ddd7d 12 0x13d013c0130022408013a02]⟩,⟨2,0x329b3,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,66737,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,17479,0x110210001111,[.raw 2 0x35f7f55 16 0x13d023c0136013202240a0137020c04]⟩,⟨2,11737,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d013c012d020c08]⟩,⟨2,99246,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013d013c012d06]⟩,⟨2,7928,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,65664,0x1001010211011,[.raw 2 0x1f77d75 12 0x13d022204013c012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17824.length) := [(8524,0,0),(16457,0,1),(16004,0,2),(16834,0,3),(17100,0,4),(16660,0,5),(15850,0,6),(17210,0,7),(17250,0,8),(17287,0,9),(16907,0,10),(16950,0,11),(16934,0,12),(8392,1,1),(16363,1,2),(16800,1,3),(16693,1,4),(17173,1,5),(17001,1,6),(16397,1,7),(17221,1,8),(17300,1,9),(16138,1,10),(16865,1,11),(17031,1,12),(7805,2,2),(16940,2,3),(17376,2,4),(17798,2,5),(16734,2,6),(16402,2,7),(17605,2,8),(17502,2,9),(15733,2,10),(17118,2,11),(17076,2,12),(8424,3,3),(16766,3,4),(16730,3,5),(16848,3,6),(16879,3,7),(16757,3,8),(16676,3,9),(16962,3,10),(16737,3,11),(16721,3,12),(0x2dec5,3,13),(0x25033,3,16),(0x3598e,3,26),(0x341a0,3,53),(0x1ef7b6,3,54),(0x1db945,3,61),(8698,4,4),(16742,4,5),(16848,4,6),(17344,4,7),(15940,4,8),(15953,4,9),(17523,4,10),(16654,4,11),(16342,4,12),(8537,5,5),(17776,5,6),(16374,5,7),(16081,5,8),(16118,5,9),(16595,5,10),(16880,5,11),(16997,5,12),(9066,6,6),(15456,6,7),(17111,6,8),(17010,6,9),(15305,6,10),(17204,6,11),(17352,6,12),(8805,7,7),(17026,7,8),(16987,7,9),(17349,7,10),(17152,7,11),(16975,7,12),(8233,8,8),(16459,8,9),(17645,8,10),(16259,8,11),(16285,8,12),(8271,9,9),(17520,9,10),(16344,9,11),(16425,9,12),(8436,10,10),(17287,10,11),(17165,10,12),(8056,11,11),(15918,11,12),(7952,12,12),(0x38519,12,33),(0x3c3a2,12,44),(0x3b53f,13,61),(0x2ce0c,13,63),(0xedc26,15,36),(89152,15,54),(0x2e8d5,15,60),(57500,15,63),(12183,16,54),(17424,16,60),(60380,16,63),(0x1edc5,17,36),(0x19944,18,44),(0x2a4f7,18,55),(57780,18,58),(2215,22,54),(0x1a987,22,60),(56516,23,36),(0x1db31c,24,35),(0x867df,24,36),(68750,24,54),(0x15547c,26,36),(0x2db7d,26,54),(76508,26,60),(0x30373,29,36),(29924,29,54),(0x32dd9,30,60),(65863,32,54),(0x40cc6,33,36),(4784,33,38),(3535,33,45),(0x13af1e,34,63),(0x122423,35,47),(2437,35,54),(0x3934f,35,60),(0x17cd0f,35,63),(0x1196b0,36,44),(0x18f52e,36,51),(94795,36,53),(0x107541,36,58),(8079,38,51),(2984,38,56),(7952,39,51),(19264,39,58),(3492,40,56),(3052,40,58),(0x57af5,45,45),(0x7739b,45,53),(0xb5c97,45,60),(0x5fbf5,47,60),(0x5ffff,47,63),(0x129ff2,50,61),(0x422eb,51,54),(0x43c49,51,63),(0x10af88,53,54),(0x7c5fa,54,54),(18872,55,56),(99491,55,58),(78008,55,63),(0x650f3,58,58),(0xa291f,58,59),(0x49601,58,63),(0x150f67,60,61),(0x12f1fc,60,62),(0x65817,61,63),(0x81dd2,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7,![12,-15,5,0,35,-18,-40,32,-11,-11,28,17,8]),(116,![3,-4,40,0,9,-31,19,-22,0,0,2,8,12]),(512,![12,5,-5,0,-34,-40,-16,7,27,27,26,-22,-16]),(833,![7,2,30,0,23,-21,-18,7,-15,-17,11,40,40]),(325,![23,-6,-20,2,-12,-12,-40,26,9,8,20,-5,-5]),(80,![18,18,40,-6,-27,-21,21,13,-32,-27,35,-27,-28])]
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
theorem conclusion : AffineWireTree.Solves t17824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17824

namespace W113Vega13.C00.N17825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,89866,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,28845,0x110012001111,[.raw 2 0x35f7f55 12 0x13d013c012d060137020c04]⟩,⟨2,0x195b4,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,4340,0x1120100111100,[.raw 2 0x17df55f 10 0x13c020c020406013b02]⟩,⟨2,0x26a98,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,7415,0x110101011021,[.raw 2 0x35ddd7d 8 0x13f020004013a02]⟩,⟨2,0x205e3,0x1001010100120,[.raw 2 0x1f777df 8 0x13a02013f020004]⟩,⟨2,0x1fd9d,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,49802,0x110210001111,[.raw 2 0x35f7f55 16 0x13d023c0136013202240a0137020c04]⟩,⟨2,18494,0x100102111100,[.raw 2 0x37df55f 10 0x13d013c012c06012b02]⟩,⟨2,0x22187,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02013c020c020406]⟩,⟨2,45425,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013d013c012d06]⟩,⟨2,90897,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17825.length) := [(974,0,0),(2182,0,1),(1693,0,2),(2494,0,3),(2214,0,4),(1846,0,5),(2495,0,6),(1753,0,7),(2637,0,8),(2290,0,9),(2060,0,10),(1645,0,11),(1633,0,12),(0x103432,0,63),(1238,1,1),(2479,1,2),(1992,1,3),(1384,1,4),(2448,1,5),(1959,1,6),(2563,1,7),(2267,1,8),(1474,1,9),(2132,1,10),(1443,1,11),(2841,1,12),(1130,2,2),(1847,2,3),(1137,2,4),(2173,2,5),(2372,2,6),(1844,2,7),(2328,2,8),(2169,2,9),(2377,2,10),(1432,2,11),(2916,2,12),(1296,3,3),(704,3,4),(2970,3,5),(1627,3,6),(2345,3,7),(1429,3,8),(2948,3,9),(2358,3,10),(731,3,11),(2077,3,12),(1066,4,4),(2834,4,5),(2673,4,6),(1313,4,7),(2669,4,8),(2734,4,9),(1532,4,10),(1913,4,11),(487,4,12),(0x93c10,4,60),(412,5,5),(2071,5,6),(2045,5,7),(2353,5,8),(2272,5,9),(2502,5,10),(2736,5,11),(2171,5,12),(878,6,6),(2578,6,7),(1936,6,8),(1665,6,9),(2025,6,10),(3114,6,11),(2050,6,12),(0xcbacd,6,60),(918,7,7),(3064,7,8),(1899,7,9),(2115,7,10),(767,7,11),(2284,7,12),(1423,8,8),(491,8,9),(1507,8,10),(2202,8,11),(1718,8,12),(1741,9,9),(2304,9,10),(3108,9,11),(1969,9,12),(1167,10,10),(1889,10,11),(2805,10,12),(1096,11,11),(1229,11,12),(0x80ce5,11,33),(1864,12,12),(0x10c554,15,36),(32928,15,53),(0x25f5b,15,54),(0x28d9d,15,60),(0x7c5c6,18,35),(0x4903f,18,63),(0x1c7210,24,35),(0x117022,24,36),(31878,24,51),(0x44c80,24,54),(0x71094,26,36),(0x30297,26,45),(20394,26,54),(0x4b326,26,60),(78741,26,61),(0x1cdbf,30,60),(5895,31,63),(0x7d02c,33,36),(4150,33,38),(2084,33,40),(8571,33,45),(0x3c1f2,33,54),(0x49fe8,33,60),(10463,33,63),(0x127153,34,61),(23614,35,44),(0x11b9fd,35,46),(0x260f8,35,53),(0x3a290,35,58),(0xf7d82,35,60),(0xffd91,36,44),(0x1c245,36,46),(0x2e591f,36,51),(0xf0c02,36,53),(0x5edcb,36,54),(6699,36,56),(0x1cb1ce,36,60),(81197,36,62),(42526,36,63),(7620,38,56),(21163,40,53),(10710,40,56),(0x45ab4,44,51),(0x58fee,44,58),(16778,44,60),(0x9dc5f,44,63),(0xae39f,45,45),(0x5e0e9,45,53),(0x2db2b,45,58),(15089,45,60),(58562,45,63),(0x357c7,46,58),(0x3b8ad,46,62),(0x2c373,51,54),(0x17e8da,53,54),(0x1dcb0,53,61),(44426,54,62),(0x3b4c1,56,62),(41450,58,58),(0x3a81f,58,59),(0xd42c4,58,60),(0x19314,60,61),(0x12f128,60,62),(0x4f31c,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7683,![3,-2,-4,0,-3,4,-3,3,1,1,-1,-3,-3]),(485,![1,22,21,24,-38,-2,-17,25,-13,-13,19,-29,40]),(405,![18,4,17,10,23,-17,-30,28,-8,-19,3,40,20]),(160,![26,-1,-14,29,7,9,-19,34,13,-18,-13,-35,-40]),(0x2a8d8,![1,-3,-2,-1,4,3,1,-2,2,-1,-4,2,1]),(1284,![9,4,-19,-9,11,-40,23,-8,24,-11,21,20,-31]),(608,![6,9,22,40,31,-15,-15,35,-22,-25,5,13,2]),(305,![21,-9,6,-15,-21,40,-20,26,-21,-9,-9,-18,-5]),(48,![5,21,-1,-2,-37,-40,-19,23,9,11,37,-21,-23]),(830,![1,-13,-7,23,-2,5,-6,-11,-32,40,9,3,-6])]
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
theorem conclusion : AffineWireTree.Solves t17825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17825

namespace W113Vega13.C00.N17827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x186dad6,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,0x26659cc,0x1120100110100,[.raw 2 0x17df5df 12 0x13d020c020406013b020304]⟩,⟨2,0x8ab587,0x1120100111100,[.raw 2 0x17df55f 10 0x13c020c020406013b02]⟩,⟨2,0x1ac6b08,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3389682,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013a02]⟩,⟨2,0x2f5786f,0x110101011201,[.raw 2 0x35ddd7d 8 0x13e020004013a02]⟩,⟨2,0x9ee12d0,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x4a59e82,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02013c020c020406]⟩,⟨2,0x6b78914,0x12011000011,[.raw 2 0x3df5ff5 12 0x13b02013e013a0138020b08]⟩,⟨2,0x168d51,0x112011000011,[.raw 2 0x35f5ff5 12 0x13b020b04013e013a013806]⟩,⟨2,0x1793125,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013e013a013806]⟩,⟨2,0x20ed91e,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x764a7ea,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x5e5c94a,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13e013a013806013b020b04]⟩,⟨2,0x2b921b2,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x2bbc1cd,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x39f3f31,0x110210001111,[.raw 2 0x35f7f55 16 0x13c01360132022402030a0137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17827.length) := [(0x8d10d,0,0),(0x11a089,0,1),(0x11a02d,0,2),(0x119f5a,0,3),(0x119dfb,0,4),(0x119d1e,0,5),(0x119e9f,0,6),(0x11a206,0,7),(0x119e5e,0,8),(0x119e80,0,9),(0x11a135,0,10),(0x11a0bc,0,11),(0x119e80,0,12),(0x25b43a1,0,35),(0x8d180,1,1),(0x11a1be,1,2),(0x119f7d,1,3),(0x119bc8,1,4),(0x1198d5,1,5),(0x11a1c0,1,6),(0x119ff3,1,7),(0x119e23,1,8),(0x119e71,1,9),(0x11a4b8,1,10),(0x119f91,1,11),(0x119d57,1,12),(0x8d09a,2,2),(0x119f6a,2,3),(0x119b64,2,4),(0x119d21,2,5),(0x119e8c,2,6),(0x11a0e9,2,7),(0x119e3b,2,8),(0x119e59,2,9),(0x11a336,2,10),(0x119dbd,2,11),(0x119fa5,2,12),(0x10d84f701,2,36),(0x8cfab,3,3),(0x119f4c,3,4),(0x119f37,3,5),(0x119f6c,3,6),(0x119f57,3,7),(0x119f63,3,8),(0x119f47,3,9),(0x119f81,3,10),(0x119f78,3,11),(0x119f45,3,12),(0x3cf0d143,3,15),(0x117a7e08,3,24),(0x1a88ff05,3,26),(0x14afc81a,3,50),(0xb52770b,3,60),(0x82a8ca25,3,62),(0x8d1b4,4,4),(0x11a48e,4,5),(0x119f3c,4,6),(0x119d19,4,7),(0x11a121,4,8),(0x11a0f6,4,9),(0x119b1a,4,10),(0x119e79,4,11),(0x119f15,4,12),(0x55ec509,4,54),(0x8d407,5,5),(0x119dd4,5,6),(0x119b14,5,7),(0x11a069,5,8),(0x11a03e,5,9),(0x119a5b,5,10),(0x119e6b,5,11),(0x11a508,5,12),(0x8cf3c,6,6),(0x11a1dd,6,7),(0x11a0b4,6,8),(0x11a093,6,9),(0x119dcc,6,10),(0x11a013,6,11),(0x119b9f,6,12),(0x8cf6f,7,7),(0x119d94,7,8),(0x119d98,7,9),(0x11a4e1,7,10),(0x11a024,7,11),(0x119ffc,7,12),(0x8d000,8,8),(0x119ff7,8,9),(0x119e49,8,10),(0x119f55,8,11),(0x119f34,8,12),(0x8cffd,9,9),(0x119e23,9,10),(0x119f36,9,11),(0x119f16,9,12),(0x8d08d,10,10),(0x11a137,10,11),(0x119d5b,10,12),(0x8cf50,11,11),(0x119d5c,11,12),(0x8d1e9,12,12),(0x1b496a19,12,44),(0x46764970,12,54),(0xb4cd682,13,45),(0x143f3da,13,46),(0x1630d0a3,14,35),(0x316ed42a,15,36),(0xacf66,15,46),(0x6b02517,18,35),(0x3bcd4f5,18,51),(0x9b39590,23,61),(0x572634bc,24,35),(0x2602f63b,24,36),(0xa351f54,24,47),(0x174779c,24,51),(0x165af95,24,60),(0x10683a18,25,61),(0x2d04d918,26,36),(0x958e90,26,40),(0x1248e8b5,26,47),(0x1c7ac777,26,54),(0x1b602223,31,35),(0x4049b5fd,33,36),(0x36676f0e,34,45),(0x4f242f7e,35,46),(0xf27e073,35,50),(0x2b4e702,36,38),(0x41854c,36,41),(0x40314dc6,36,44),(0x15f5e996,36,48),(0xc730f24,36,51),(0x338d79c1,36,53),(0x4f8403f4,36,56),(0x1fea04c,40,51),(0x8eb19f,40,61),(0xce4cbd0,44,51),(0x316676de,44,60),(0x1e4c346a,44,61),(0x1adbf5ac,45,51),(0x1aac5a03,45,61),(0x8542e26,46,58),(0x7645df5,47,47),(0xb09a637,47,53),(0x2093ef8f,47,56),(0xbbd3639,47,60),(0x4147463f,47,61),(0x280f6a4,51,54),(0x55556d3,54,54),(0x132f9aaf,54,56),(0xa2f48e,54,61),(0x26e85e82,54,62),(0x50d7abb,55,56),(0x38cf17f1,56,62),(0x14ec3077,57,58),(0x177216ab,57,60),(0x733246f,57,61),(0x2f7d454,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbc4fc,![1,7,-40,0,-26,12,-15,16,13,13,11,-31,-30]),(0x1d030a,![8,31,26,0,-35,-40,5,16,-11,-11,34,0,-4]),(0xb64f6,![40,-11,-2,0,-10,1,-27,31,-14,-14,23,8,11]),(0x2ee27,![8,0,-14,0,-29,23,10,3,-1,-1,4,-40,-25]),(24471,![8,-20,-7,0,1,-15,28,-33,-6,-6,40,-5,15]),(0x205c2a,![11,16,-10,0,1,-35,13,10,4,4,9,15,-40]),(0xdab38,![23,-8,-22,0,-2,-1,-40,35,0,0,17,-1,-13]),(0x8f1b9,![6,-8,-8,0,-18,26,11,-8,-12,-12,16,-40,4]),(0xa9a0b,![9,23,30,0,-23,-32,16,15,-26,-26,40,11,-1])]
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
theorem conclusion : AffineWireTree.Solves t17827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17827

namespace W113Vega13.C00.N17828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c0b8,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02013c020c020406]⟩,⟨2,50839,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013c020404]⟩,⟨2,0x1f5de,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,3188,0x1021011001011,[.raw 2 0x1f75f75 10 0x12b020304013d020404]⟩,⟨2,19629,0x120100110100,[.raw 2 0x37df5df 10 0x13d020404012b020304]⟩,⟨2,62420,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,82065,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x20447,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x24b7f,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,4871,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c04013b020304]⟩,⟨2,35272,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013b02]⟩,⟨2,25668,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,10675,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,48385,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17828.length) := [(21362,0,0),(43098,0,1),(42854,0,2),(42898,0,3),(42639,0,4),(42967,0,5),(43251,0,6),(42423,0,7),(43081,0,8),(43062,0,9),(42590,0,10),(42896,0,11),(42964,0,12),(0x13e5f7,0,47),(21266,1,1),(43024,1,2),(42925,1,3),(43329,1,4),(42679,1,5),(42277,1,6),(43633,1,7),(42635,1,8),(42536,1,9),(43434,1,10),(42904,1,11),(42648,1,12),(21470,2,2),(42905,2,3),(42768,2,4),(42884,2,5),(43001,2,6),(42698,2,7),(43007,2,8),(42928,2,9),(42800,2,10),(42900,2,11),(42929,2,12),(21448,3,3),(42900,3,4),(42917,3,5),(42888,3,6),(42883,3,7),(42891,3,8),(42882,3,9),(42874,3,10),(42884,3,11),(42882,3,12),(0x3cc35,3,28),(0x24be9b,3,34),(0x1f3be,3,60),(21241,4,4),(43360,4,5),(43676,4,6),(41826,4,7),(43128,4,8),(43187,4,9),(42103,4,10),(43027,4,11),(43209,4,12),(21887,5,5),(43144,5,6),(42365,5,7),(42601,5,8),(42550,5,9),(42261,5,10),(43423,5,11),(43247,5,12),(21048,6,6),(43768,6,7),(42233,6,8),(42270,6,9),(43267,6,10),(43161,6,11),(42809,6,12),(20997,7,7),(43751,7,8),(43725,7,9),(42577,7,10),(42433,7,11),(42898,7,12),(21324,8,8),(42720,8,9),(43464,8,10),(42718,8,11),(42676,8,12),(21353,9,9),(43497,9,10),(42771,9,11),(42645,9,12),(21469,10,10),(42394,10,11),(42774,10,12),(21601,11,11),(43102,11,12),(0x1d87ec,11,36),(0x45f246,12,12),(0x18b445,12,33),(0x1d657,12,51),(0x1b9bb,13,24),(0x2c9bf,13,53),(0x108882,15,36),(50647,15,47),(28883,15,53),(0x31a8d,16,45),(0x27af8,17,54),(73158,18,51),(53632,18,62),(0xa8a91,24,35),(0xe6274,24,36),(0x1d69c,24,51),(0xc7ebe,24,60),(0xc501a,24,62),(0x48c00,25,61),(0x177bf7,26,36),(0xaf7b7,26,47),(55925,26,60),(0x74095,29,36),(0x284b8,29,54),(67094,29,62),(0x97cb5,33,35),(0x12a319,33,36),(20955,33,40),(0x1eefe,33,43),(99376,33,45),(0x22d27,33,54),(0xc5856,35,47),(0xa9b5b,35,50),(0x5f122,35,53),(0x30d06,35,56),(0x38d48,35,58),(0x108855,36,44),(0x10bfdb,36,48),(0x1757ee,36,50),(0x1a57f9,36,53),(0x13fbe9,36,54),(0x3e7a0,36,58),(0x172a42,36,61),(18807,38,62),(3621,39,62),(60807,40,62),(0x201962,43,62),(0xcf503,44,51),(0xa6deb,44,60),(0x1fae0,44,61),(0x5631c,45,47),(0x10f20d,45,50),(0x9a25f,45,51),(0x45dac,45,53),(0x3787d,45,58),(0x2441b8,45,60),(0x37b9d,47,53),(0x260a3,47,54),(0x60063,47,61),(0x38d1e,49,54),(0x14b2cc,50,54),(0x14cbee,53,54),(0x1bbbd,53,57),(0x161355,54,54),(0x89ab7,54,56),(0x55c6e,54,58),(0x28798,55,56),(0x23eeb,55,62),(0x80117,56,59),(0xad30f,60,62),(0x9d5ec,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1492,![14,-24,5,0,29,2,-34,40,-22,-22,22,6,-6]),(2317,![5,-9,0,0,21,40,10,-21,-17,-17,-28,26,14])]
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
theorem conclusion : AffineWireTree.Solves t17828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17828

namespace W113Vega13.C00.N17830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x50e2532,0x1100100121100,[.raw 2 0x17df75f 19 0x13b020a3905360f33021f02190218040d140f]⟩,⟨2,0xd1bbed,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x1e8f59b,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020132020b020306]⟩,⟨2,0x7890c77,0x1102111000,[.raw 2 0x3f5f57f 12 0x137020304013b012d012b06]⟩,⟨2,0x262c836,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013b012d012b022202030a]⟩,⟨2,0x10b487,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa0409c2,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x66c9125,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x4e5713,0x11011020011,[.raw 2 0x3d75ff5 19 0xa3905360f33021f02190218040d140f013b02]⟩,⟨2,0x3eb54eb,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0135013106]⟩,⟨2,0x1d87d69,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x467a49f,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013b0130012b06]⟩,⟨2,0x31dfdf5,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013b0136012b06]⟩,⟨2,0x37dd6a6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12bac86,0x110210001111,[.raw 2 0x35f7f55 16 0x1350224020b020308013b0137012b06]⟩,⟨2,0x11d1606,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350224020b06013102]⟩,⟨2,0x2e43925,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c013b013906013002]⟩,⟨2,0x32230d8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17830.length) := [(0x6aa5f,0,0),(0xd56ab,0,1),(0xd56af,0,2),(0xd556b,0,3),(0xd539b,0,4),(0xd55dc,0,5),(0xd5708,0,6),(0xd53a6,0,7),(0xd5574,0,8),(0xd5565,0,9),(0xd54b4,0,10),(0xd54c5,0,11),(0xd552c,0,12),(0x18825f68,0,36),(0x22cf57e,0,54),(0xfe0d361,0,58),(0x6a9f3,1,1),(0xd53a4,1,2),(0xd5550,1,3),(0xd583c,1,4),(0xd53c4,1,5),(0xd52c7,1,6),(0xd5921,1,7),(0xd5512,1,8),(0xd554c,1,9),(0xd56ff,1,10),(0xd571c,1,11),(0xd53a3,1,12),(0x6a983,2,2),(0xd5594,2,3),(0xd575a,2,4),(0xd5551,2,5),(0xd5243,2,6),(0xd59e7,2,7),(0xd55c1,2,8),(0xd55d4,2,9),(0xd5657,2,10),(0xd57b0,2,11),(0xd50bf,2,12),(0xcbbae84a,2,36),(0x6aac6,3,3),(0xd5566,3,4),(0xd5594,3,5),(0xd5579,3,6),(0xd557f,3,7),(0xd5576,3,8),(0xd5564,3,9),(0xd5577,3,10),(0x176385d0,3,11),(0xd5583,3,12),(0x20642a92,3,15),(0x858e8fc,3,24),(0x2ef39a,3,26),(0x12e0357,3,40),(0x65a65fc7,3,47),(0x1c96f32c,3,53),(0x2ee53c6c,3,54),(0x192dc1a7,3,56),(0x6a9ba,4,4),(0xd57d6,4,5),(0xd5977,4,6),(0xd4d65,4,7),(0xd569e,4,8),(0xd565a,4,9),(0xd5075,4,10),(0xd54d6,4,11),(0xd57a1,4,12),(0x6aa00,5,5),(0xd5432,5,6),(0xd5669,5,7),(0xd54b9,5,8),(0xd5497,5,9),(0xd573b,5,10),(0xd54ce,5,11),(0xd5a7b,5,12),(0x6a89c,6,6),(0xd5a64,6,7),(0xd55a4,6,8),(0xd5577,6,9),(0xd570a,6,10),(0xd577d,6,11),(0xd536c,6,12),(0x6a9e0,7,7),(0xd548a,7,8),(0xd5470,7,9),(0xd5666,7,10),(0xd5265,7,11),(0xd5316,7,12),(0x6aa96,8,8),(0xd554b,8,9),(0xd5599,8,10),(0xd5566,8,11),(0xd585c,8,12),(0x6aa87,9,9),(0xd5593,9,10),(0xd5532,9,11),(0xd5850,9,12),(0x6aaec,10,10),(0xd53e3,10,11),(0xd504e,10,12),(0x6ab51,11,11),(0xd5571,11,12),(0x19171600,11,53),(0x6aa2e,12,12),(0x55f7b0db,12,53),(0xd431393,13,53),(0xfcc4798,13,60),(0x27d130,15,36),(0x3331145,16,46),(0x4bebc45,16,53),(0x3404c1e,16,60),(0x2ab5cbce,18,35),(0x828966a,18,51),(0x2b4afb2,18,54),(0x14f991c1,23,35),(0x3eb76381,24,35),(0x2b015d62,24,36),(0xc0490fa,27,36),(0xa969e3a,31,35),(0xc11a552,31,36),(0xd71e1e7,31,51),(0x2119823f,33,36),(0x2f5b643a,34,57),(0x2cd63579,35,43),(0x7cdcec99,35,53),(0x5f85fcd9,35,58),(0x25fccf4,36,40),(0x13ef11ba,36,50),(0x4c87311f,36,53),(0x29686ae4,36,57),(0x23e8fb99,36,59),(0x94672a,40,51),(0xb2bc27,40,53),(0x181d91,40,54),(0x1a75b6a8,43,51),(0xd7b8a2b,43,53),(0x3cf743d,43,59),(0x141766d,44,58),(0x13797e17,45,45),(0x328949b,45,53),(0x150f8c00,45,60),(0x7acb218,46,47),(0x11401b67,46,57),(0x3f650c7,46,58),(0x662f204,47,56),(0x91fbc3c,47,57),(0x1997341b,50,60),(0xf66bb61,51,54),(0xe8d2a16,53,54),(0x1490ee,54,54),(0x3aa61293,54,56),(0x136766d5,55,55),(0x1cdac350,55,58),(0x364c0530,56,57),(0x20f27a5c,56,59),(0x17ef8460,57,58),(0x707a632,58,60),(0x2ab528bd,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4b118,![14,-26,-28,0,39,-11,-37,40,1,1,14,16,-6]),(0x739d1,![2,0,18,0,8,-27,5,2,-14,-14,22,-2,40]),(0x109100,![4,13,16,0,18,-25,8,-14,-4,-4,-11,40,-22]),(0xe9739,![2,10,17,0,-35,-13,6,38,-12,-12,34,-6,-40]),(0x28261f,![14,3,-38,0,13,-22,40,-11,6,6,15,-19,-11])]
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
theorem conclusion : AffineWireTree.Solves t17830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17830

namespace W113Vega13.C00.N17831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1cb77e4b3c52,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b02013c0136012b06]⟩,⟨2,0x24fb981ea060,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13b0135013106013c0136012b06]⟩,⟨2,0xbb662926936,0x120100111100,[.raw 2 0x37df55f 21 0x143c053b053705360a330221021a060f1911012b02]⟩,⟨2,0x105c94756cea,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013b012d012b020308]⟩,⟨2,0xf29d2107072,0x1102111000,[.raw 2 0x3f5f57f 12 0x137020304013b012d012b06]⟩,⟨2,0x2e075184f3c,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13a02373c0538053705360a330328282432231a21021f101902125519]⟩,⟨2,0x1f0f6eb4033e,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201300224020306]⟩,⟨2,0x137512bfb06e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x19c56b009032,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x3a98ef99b68,0x1002100110100,[.raw 2 0x1fdf5df 16 0x13b0137013206013c0136012b020308]⟩,⟨2,0x1e0dbc5dc140,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1231ff9a63a6,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013702]⟩,⟨2,0xba9441443ce,0x11011020011,[.raw 2 0x3d75ff5 19 0xa3905360f33021f02190218040d140f013b02]⟩,⟨2,0x68f4872ec34,0x11011200011,[.raw 2 0x3d75ff5 28 0x553c0a390a3605343c33372e4b2b0228021f141e2019018217013b02]⟩,⟨2,0x5a873208b84,0x11211000011,[.raw 2 0x3d75ff5 35 0x193c32394b387d37643601963501c82b0128042702ac241e1f1e1d640302ac1b013b02]⟩,⟨2,0x88f763ebb42,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x25d3d03fd03e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xc989d07b194,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0135013106]⟩,⟨2,0x23e7f03dc360,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013b0130012b06]⟩,⟨2,0x75fd9eb3d0a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013c02]⟩,⟨2,0x85a142f1c14,0x110101211001,[.raw 2 0x35ddd7d 29 0x373c0538053705360a330328282432231a21021f101902125519013a02]⟩,⟨2,0x152950851c5c,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013b0136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17831.length) := [(0x5a11174cd0c4,3,16),(0x20df630b6eb4,3,26),(0x201be445cba6,3,38),(0xef1eaf925e8,3,39),(0x5c3c654c252,3,40),(0x2e3abd42ab14,13,53),(0x2338ce07392c,13,59),(0x167f518ccda0,14,51),(0x1064fe45f916,14,59),(0x85c8a4ab4c10,16,53),(0x544dc13ef20c,18,51),(0x9009ff274536,18,59),(0x1fa813cd1308,18,60),(0x2d5a2e8bc0a8,19,59),(0xe14acdc7bb8c,23,35),(0x186ceef6d2f4,23,36),(0x307c9ce92de,23,60),(0xbc01ee4374,24,34),(0x11b8d17a6406c,24,35),(0x20d6d5ecfe9e8,24,36),(0x3d1763caff0,24,54),(0x62f507e52c98,24,60),(0xdeec63187944,25,36),(0x20652dd1b020,26,35),(0xb04259d00240,26,36),(0xc3edd13f4b38,27,36),(0x373a2e217e48,29,51),(0x4a559171312c,31,51),(0x467404cbe74c,31,60),(0xcee4c45f93d0,32,36),(0x4617a270dfa,32,60),(0x1f86895158d24,33,36),(0x9e324fba976,33,59),(0x235ca48f8076,34,56),(0x2a6decdde0184,34,57),(0x761428ab029a,35,46),(0x1105c6c8d1ce,35,50),(0x11e91d1e1ea6,35,53),(0x108ab047437c8,35,56),(0x89727d80366,36,38),(0x1371d9fb1494,36,40),(0x83a4388c5c0,36,41),(0x8540dcff931,39,51),(0x585d169bfd4,40,51),(0x7471e12d80d,40,53),(0x1054b70e267d,40,54),(0x275046e1862,43,43),(0x1aa1afb4c2dce,44,58),(0x286c0e2663461,44,60),(0x179ce4b485708,45,45),(0xd2827c6f4a3d,45,58),(0x6b17e24423ba,46,47),(0x2f1ec4ab908e,46,55),(0x7dc49f5216ce,46,58),(0xc6c4d4254c06,47,47),(0x3a6920288e9e,47,56),(0xb21caa0ff969,47,59),(0x5c0043e84401,48,59),(0x1f1c5a37c0013,51,54),(0x4f2f376d073f,51,55),(0x1044d2ec7047c,53,54),(0x8db21cfd31ab,53,57),(0x10af18a01a0a9,54,54),(0x924ba033c727,54,56),(0x44b6d8c3cf8e,54,57),(0x160c17127cdcb,54,59),(0x100e16d6dadee,55,55),(0xb8bf5f151d05,55,60),(0xb09434d1a177,56,57),(0x86fba1f9e6e1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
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
theorem conclusion : AffineWireTree.Solves t17831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17831

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17831 : AffineWireTree.Solves t17831 goal := N17831.conclusion
theorem solve17830 : AffineWireTree.Solves t17830 goal := N17830.conclusion
theorem solve17829 : AffineWireTree.Solves t17829 goal := AffineWireTree.combine t17829 l17829 goal solve17830 solve17831
theorem solve17828 : AffineWireTree.Solves t17828 goal := N17828.conclusion
theorem solve17827 : AffineWireTree.Solves t17827 goal := N17827.conclusion
theorem solve17826 : AffineWireTree.Solves t17826 goal := AffineWireTree.combine t17826 l17826 goal solve17827 solve17828
theorem solve17825 : AffineWireTree.Solves t17825 goal := N17825.conclusion
theorem solve17824 : AffineWireTree.Solves t17824 goal := N17824.conclusion
theorem solve17823 : AffineWireTree.Solves t17823 goal := AffineWireTree.combine t17823 l17823 goal solve17824 solve17825
theorem solve17822 : AffineWireTree.Solves t17822 goal := N17822.conclusion
theorem solve17821 : AffineWireTree.Solves t17821 goal := AffineWireTree.combine t17821 l17821 goal solve17822 solve17823
theorem solve17820 : AffineWireTree.Solves t17820 goal := AffineWireTree.combine t17820 l17820 goal solve17821 solve17826
theorem solve17819 : AffineWireTree.Solves t17819 goal := N17819.conclusion
theorem solve17818 : AffineWireTree.Solves t17818 goal := N17818.conclusion
theorem solve17817 : AffineWireTree.Solves t17817 goal := N17817.conclusion
theorem solve17816 : AffineWireTree.Solves t17816 goal := N17816.conclusion
theorem solve17815 : AffineWireTree.Solves t17815 goal := N17815.conclusion
theorem solve17814 : AffineWireTree.Solves t17814 goal := AffineWireTree.combine t17814 l17814 goal solve17815 solve17816
theorem solve17813 : AffineWireTree.Solves t17813 goal := AffineWireTree.combine t17813 l17813 goal solve17814 solve17817
theorem solve17812 : AffineWireTree.Solves t17812 goal := AffineWireTree.combine t17812 l17812 goal solve17813 solve17818
theorem solve17811 : AffineWireTree.Solves t17811 goal := AffineWireTree.combine t17811 l17811 goal solve17812 solve17819
theorem solve17810 : AffineWireTree.Solves t17810 goal := N17810.conclusion
theorem solve17809 : AffineWireTree.Solves t17809 goal := N17809.conclusion
theorem solve17808 : AffineWireTree.Solves t17808 goal := AffineWireTree.combine t17808 l17808 goal solve17809 solve17810
theorem solve17807 : AffineWireTree.Solves t17807 goal := N17807.conclusion
theorem solve17806 : AffineWireTree.Solves t17806 goal := N17806.conclusion
theorem solve17805 : AffineWireTree.Solves t17805 goal := AffineWireTree.combine t17805 l17805 goal solve17806 solve17807
theorem solve17804 : AffineWireTree.Solves t17804 goal := N17804.conclusion
theorem solve17803 : AffineWireTree.Solves t17803 goal := N17803.conclusion
theorem solve17802 : AffineWireTree.Solves t17802 goal := AffineWireTree.combine t17802 l17802 goal solve17803 solve17804
theorem solve17801 : AffineWireTree.Solves t17801 goal := N17801.conclusion
theorem solve17800 : AffineWireTree.Solves t17800 goal := AffineWireTree.combine t17800 l17800 goal solve17801 solve17802
theorem solve17799 : AffineWireTree.Solves t17799 goal := AffineWireTree.combine t17799 l17799 goal solve17800 solve17805
theorem solve17798 : AffineWireTree.Solves t17798 goal := AffineWireTree.combine t17798 l17798 goal solve17799 solve17808
theorem solve17797 : AffineWireTree.Solves t17797 goal := AffineWireTree.combine t17797 l17797 goal solve17798 solve17811
theorem solve17796 : AffineWireTree.Solves t17796 goal := N17796.conclusion
theorem solve17795 : AffineWireTree.Solves t17795 goal := AffineWireTree.combine t17795 l17795 goal solve17796 solve17797
theorem solve17794 : AffineWireTree.Solves t17794 goal := N17794.conclusion
theorem solve17793 : AffineWireTree.Solves t17793 goal := N17793.conclusion
theorem solve17792 : AffineWireTree.Solves t17792 goal := AffineWireTree.combine t17792 l17792 goal solve17793 solve17794
theorem solve17791 : AffineWireTree.Solves t17791 goal := N17791.conclusion
theorem solve17790 : AffineWireTree.Solves t17790 goal := N17790.conclusion
theorem solve17789 : AffineWireTree.Solves t17789 goal := AffineWireTree.combine t17789 l17789 goal solve17790 solve17791
theorem solve17788 : AffineWireTree.Solves t17788 goal := N17788.conclusion
theorem solve17787 : AffineWireTree.Solves t17787 goal := N17787.conclusion
theorem solve17786 : AffineWireTree.Solves t17786 goal := AffineWireTree.combine t17786 l17786 goal solve17787 solve17788
theorem solve17785 : AffineWireTree.Solves t17785 goal := AffineWireTree.combine t17785 l17785 goal solve17786 solve17789
theorem solve17784 : AffineWireTree.Solves t17784 goal := N17784.conclusion
theorem solve17783 : AffineWireTree.Solves t17783 goal := AffineWireTree.combine t17783 l17783 goal solve17784 solve17785
theorem solve17782 : AffineWireTree.Solves t17782 goal := AffineWireTree.combine t17782 l17782 goal solve17783 solve17792
theorem solve17781 : AffineWireTree.Solves t17781 goal := AffineWireTree.combine t17781 l17781 goal solve17782 solve17795
theorem solve17780 : AffineWireTree.Solves t17780 goal := AffineWireTree.combine t17780 l17780 goal solve17781 solve17820
theorem solve17779 : AffineWireTree.Solves t17779 goal := AffineWireTree.combine t17779 l17779 goal solve17780 solve17829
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
    have v17779 : Valid t17779 x := by
      refine push_valid 38 t17778 ⟨l17778, false⟩ x v17778 ?_
      change 0 ≤ evalLinear l17778 x
      rw [e17778]
      exact hpos 4774 (by decide)
    exact solve17779 x (fun j => hw.nonneg _) (weights_mass w hw) v17779
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
