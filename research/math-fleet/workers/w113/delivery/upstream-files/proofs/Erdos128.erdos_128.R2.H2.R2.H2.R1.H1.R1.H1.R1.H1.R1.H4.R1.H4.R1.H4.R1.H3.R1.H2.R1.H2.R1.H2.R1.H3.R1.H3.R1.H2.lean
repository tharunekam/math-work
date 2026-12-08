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
def t17905 := AffineClosure.negative t17833 l17833
def l17905 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17906 := AffineClosure.positive t17905 l17905
def l17906 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17907 := AffineClosure.positive t17906 l17906
def l17907 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17908 := AffineClosure.positive t17907 l17907
def t17909 := AffineClosure.negative t17907 l17907
def t17910 := AffineClosure.negative t17906 l17906
def l17910 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t17911 := AffineClosure.positive t17910 l17910
def l17911 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17912 := AffineClosure.positive t17911 l17911
def t17913 := AffineClosure.negative t17911 l17911
def t17914 := AffineClosure.negative t17910 l17910
def l17914 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17915 := AffineClosure.positive t17914 l17914
def t17916 := AffineClosure.negative t17914 l17914
def t17917 := AffineClosure.negative t17905 l17905
def l17917 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t17918 := AffineClosure.positive t17917 l17917
def l17918 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t17919 := AffineClosure.positive t17918 l17918
def l17919 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17920 := AffineClosure.positive t17919 l17919
def l17920 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17921 := AffineClosure.positive t17920 l17920
def t17922 := AffineClosure.negative t17920 l17920
def t17923 := AffineClosure.negative t17919 l17919
def l17923 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17924 := AffineClosure.positive t17923 l17923
def l17924 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t17925 := AffineClosure.positive t17924 l17924
def t17926 := AffineClosure.negative t17924 l17924
def t17927 := AffineClosure.negative t17923 l17923
def l17927 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t17928 := AffineClosure.positive t17927 l17927
def t17929 := AffineClosure.negative t17927 l17927
def l17929 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17930 := AffineClosure.positive t17929 l17929
def t17931 := AffineClosure.negative t17929 l17929
def t17932 := AffineClosure.negative t17918 l17918
def l17932 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17933 := AffineClosure.positive t17932 l17932
def l17933 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t17934 := AffineClosure.positive t17933 l17933
def l17934 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t17935 := AffineClosure.positive t17934 l17934
def l17935 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17936 := AffineClosure.positive t17935 l17935
def t17937 := AffineClosure.negative t17935 l17935
def t17938 := AffineClosure.negative t17934 l17934
def l17938 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17939 := AffineClosure.positive t17938 l17938
def t17940 := AffineClosure.negative t17938 l17938
def t17941 := AffineClosure.negative t17933 l17933
def t17942 := AffineClosure.negative t17932 l17932
def l17942 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17943 := AffineClosure.positive t17942 l17942
def t17944 := AffineClosure.negative t17942 l17942
def t17945 := AffineClosure.negative t17917 l17917
def l17945 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t17946 := AffineClosure.positive t17945 l17945
def l17946 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17947 := AffineClosure.positive t17946 l17946
def l17947 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17948 := AffineClosure.positive t17947 l17947
def l17948 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17949 := AffineClosure.positive t17948 l17948
def t17950 := AffineClosure.negative t17948 l17948
def l17950 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17951 := AffineClosure.positive t17950 l17950
def t17952 := AffineClosure.negative t17950 l17950
def t17953 := AffineClosure.negative t17947 l17947
def t17954 := AffineClosure.negative t17946 l17946
def t17955 := AffineClosure.negative t17945 l17945
end W113Vega13.C00

namespace W113Vega13.C00.N17908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x44d0e1ccdd0e502cfd560,0x21011000011,[.raw 2 0x3f75ff5 23 0x13f020a3d233c14330a2c0a24021d041a02180c0f2d13]⟩,⟨2,0x3e49cc857601a07e703fa,0x12011000011,[.raw 2 0x3df5ff5 21 0x13f020a3d143c05360530052e052c021d08181411]⟩,⟨2,0x3bf1070cb01ff708b114a,0x11012000011,[.raw 2 0x3d77ff5 35 0x13f0201963e02933d01af3c3231322f01e12c0228032602ac24642332180a0f02de19]⟩,⟨2,0x49f94ad6407e620f28c68,0x20110101100,[.raw 2 0x3fd775f 19 0x139020a3d0f3c0f330532052c0213080d1e0f]⟩,⟨2,0x53232b5d2d35d2ccada,0x10110201100,[.raw 2 0x3dd7f5f 17 0x139020a3d0532052c1e230813020d1e0d]⟩,⟨2,0x270c38e5b9fa54ec6076,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x1b4a9e1745ce32341d82a,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x177c047e9c27b932ccc02,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x2170a9d6301cff5805db8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0139013606]⟩,⟨2,0x31f668921d7cf6532b0a0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d0139012d020c08]⟩,⟨2,0x2e95a151a47ac791b148,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013d013c0135020708]⟩,⟨2,0x15c3d041aa214bf503c6e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8a8512daef1c4d19678a,0x112101010001,[.raw 2 0x35dddfd 14 0x13c013a0137013601320a012f02]⟩,⟨2,0x27235378a789524afc2a,0x1012010001111,[.raw 2 0x1df7f55 14 0x13d0139013206013c0137013606]⟩,⟨2,0x1cc24ab153da2fc84b8bc,0x21001010011,[.raw 2 0x3f7ddf5 8 0x13302013c020704]⟩,⟨2,0x9e24fccc312415597b6a,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x4b8fbf49a6d2ff58d8d50,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x111825a1bd481039853a8,0x1102100111100,[.raw 2 0x17df55f 21 0xa3d143c05360530052e052c021d08181411013f02]⟩,⟨2,0xb83ee8dcc071b7777e6,0x100101111200,[.raw 2 0x37dd57f 10 0x13d0139012c06013202]⟩,⟨2,0xe178383a7f3385110c7a,0x1110010201111,[.raw 2 0x15f7f55 29 0x1e3e233d193c05350f2f192d012814244622041a0410040f3219013702]⟩,⟨2,0x3f12ef4ff76166a3e64,0x1101100111200,[.raw 2 0x175f57f 21 0xa3d143c05360530052e052c021d08181411013e02]⟩,⟨2,0x10dfd7c3523934ee6f5c6,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0xdd7c11f18142cad9bbfe,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013c013a0137013601320a]⟩,⟨2,0xf3a0351f01093b9e3c36,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17908.length) := [(0x2d01aa087c77f823814a2,13,62),(0x232cb36b309bc19ce1512,14,51),(0x649a11e144dbd6ba76c48,14,53),(0x70e9718f73dcaf68f2904,15,45),(0x1275b252aea5ce5447e51a,15,53),(0xe6ae2c02b05abd197a3a,15,54),(0x20477c30281b6b5a7188c,15,62),(0x4fc0ff8c8c2301d6f888a,16,46),(0x198d48266e449e14c7a40,16,53),(0x72a731af9cd4051cbb232,17,61),(0x10008859367619a5c24eb4,18,51),(0xe89cee7105ed065ecc2bc,19,61),(0x4c71b4e482c6225ea8608,21,36),(0xf11a92b4efe0c830d4e3c,22,36),(0xb5b1385986a06101da336,22,62),(0x16de2a46ff12d4fd43b544,23,34),(0x57f873238aae9faa67ec,23,61),(0x120da5816593a3950d0804,24,34),(0xe0d902bbf443187965cd8,24,35),(0x92f23447ff92e4f56031a,25,53),(0x34f95705867578a57e1e,25,56),(0x1ad745cd7c6894770780,25,60),(0x150c2af35b6b86a118848,25,61),(0x7c8b88b5d9a7da29d4690,26,54),(0x4895f6325822ce0e876aa,26,61),(0x34df14b03d9154ce10cc8,27,35),(0x20069a68944e1066c4cca,27,61),(0x431d65f727e66690c5950,28,36),(0x2e992b54c3202fa2483d0,28,54),(0x150abb02cd390c0e3dd12,29,44),(0xf9bc27a17e8c6d7d7cfe,29,45),(0x96782c7bc2d958c114736,29,62),(0x2876ad2606cc25b313696,30,46),(0x13bfc8013f73f156c71fc2,30,60),(0xadba625db90c69244b930,31,34),(0x19683503f63716897d50a,31,60),(0x84bd969b878a7a2eddb42,32,46),(0x2ab0c48433ea30cc92ef98,33,36),(0xd9b4a297797c6e429b9a,33,44),(0xe44ec6fef14d01adb2962,33,61),(0x9ce4a451ee43b560138a2,33,62),(0x1290b5f7cf2f0edca147a,34,40),(0xac59c97f73691e03d9e2,34,42),(0x1b615e9cd7cd40f4636e4,35,40),(0x4b4f2ad0937a3606ab07c,36,38),(0x36754611280bb1ad2b01c,36,41),(0xdc8530eaee4bd813ea32,36,42),(0x2d8ad16c930e4fce95a05,38,61),(0x16b29d79d67efc0092978,38,62),(0x34b107259eb11e114f5b,39,46),(0x5b38b3dd53ae015adaf7,39,47),(0x240c1829c2106ae224b9e,39,53),(0x14a39f72799f31d14d8d8,39,55),(0x123570ac5beea1044cdf2,39,61),(0x1061afaf76c8d37b98c01,40,58),(0x6f6c26ed3007cda447b5,42,60),(0x8ce7a3372be8638bd03c,42,61),(0x1008d157e13ea7268ab2b1,44,44),(0xd13128b421be6055282e7,44,60),(0x12f3fdc3cd4f990b39dca6,46,46),(0xa46f1c06ef2324720d392,48,54),(0x1e818c73794b9258ab5c3,50,59),(0x28a9bc0989a5c2c7a640e,50,62),(0x1d363a7dbafcdfea47bde0,51,62),(0x377613eb8740ca50cd9314,53,54),(0x6e94e87f5aef0e4f2d52e,54,54),(0x20de31b0650bdaba34892e,55,55),(0x164ccf15337715fa6d70ca,63,63)]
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
theorem conclusion : AffineWireTree.Solves t17908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17908

namespace W113Vega13.C00.N17909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1e017a70bb8fc2584f71ec,0x1100100121100,[.raw 2 0x17df75f 19 0x13f020a3905360f33021f02190218040d140f]⟩,⟨2,0x71293588e948588119c4e,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f013b013906013002]⟩,⟨2,0x317bcb4b662c2b327667c,0x2100100111100,[.raw 2 0x37df55f 6 0x13f02012b02]⟩,⟨2,0x22944c9a401b66368b8cc,0x1100200111100,[.raw 2 0x17ff55f 29 0x13f02053d0f3a0a390a380f370f361935052e192b01273224021d2819]⟩,⟨2,0x1d2e7160949f764d3087de,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013d0139012d020c08]⟩,⟨2,0x409f5f69beb575bfc7672,0x1102111000,[.raw 2 0x3f5f57f 12 0x13d0139013706012d020c04]⟩,⟨2,0x949e27bbf716834c5b526,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013d013c0135022402070a]⟩,⟨2,0xee8eef7d6817f7d1a03b8,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013d013c0135020708]⟩,⟨2,0x1d8a03927e2ffcf17f8594,0x20110101100,[.raw 2 0x3fd775f 19 0x13902053f053d0a3c0f330213020e060d190f]⟩,⟨2,0x493b4d33eaac01c2b4544,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x81ab6ef8072684a20f11e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13f0135013106012d02]⟩,⟨2,0x75c341a291b143f38f60,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x8832f18e18911aa108016,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x6f2b7882ac74e7787d2ac,0x120100111100,[.raw 2 0x37df55f 10 0x13f0139013006012b02]⟩,⟨2,0x139e64f9577adac55294aa,0x1121001010011,[.raw 2 0x177ddf5 19 0x53f053d0a3c0f330213020e060d190f013902]⟩,⟨2,0x83f4a583771cdd474f16,0x111001020011,[.raw 2 0x357dff5 10 0x13002013f013b013906]⟩,⟨2,0x66920ff45ca4cf5ca2258,0x1101001210011,[.raw 2 0x177ddf5 19 0x53f053d0530142302190613020e190f013902]⟩,⟨2,0x272b643b9f838fe7f4e8a,0x1101201010011,[.raw 2 0x177ddf5 16 0x13d013c01370136013202240c013902]⟩,⟨2,0x19f50cbceadbc842d835dc,0x11011000211,[.raw 2 0x3d75ff5 30 0x1af3e01af3519347d33322e03270226141f1e171e111e0e02f717013f02]⟩,⟨2,0xb97e859740e6efd7389e4,0x11211000011,[.raw 2 0x3d75ff5 29 0x53d0f3a0a390a380f370f361935052e192b01273224021d2819013f02]⟩,⟨2,0x6b4e87606090d5e8523c4,0x110201011001,[.raw 2 0x35fdd7d 16 0x13a02013c013701360132012f02240c]⟩,⟨2,0x4686130d5b83f0c879e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x92f2ddf9ed1ab4718e0ee,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013f0135013106]⟩,⟨2,0xdb066d9546ab5745edce6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x5af2bd52e91fbe45f9270,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x23f023e063d083c043705330132032e042404190b15013c0139013606]⟩,⟨2,0x390593c71144262bc0176,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x14263ed0b1bafc63628694,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x254c5ddd21437356afdee,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013c013a0137013601320a]⟩,⟨2,0xbf9b206d404404d48c448,0x1110010201111,[.raw 2 0x15f7f55 27 0x143f1e3e193d053c0535052f0f2d01283222041608102817013702]⟩,⟨2,0x26e1eee0665ee2e4f9a60,0x1102001011011,[.raw 2 0x17fdd75 15 0x13d02013f0139013702350125020b]⟩,⟨2,0x18a06dac65c63a7e0d454,0x1101002011011,[.raw 2 0x177fd75 17 0x13d02023e02390137012c0125020c030d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17909.length) := [(0x15ec0f7b737bc22a43246,3,40),(0x253e46555ef9a3c4df8e36,13,53),(0x2239b933a50cec1dda6e80,13,59),(0x6b84cf36e7863b4e40f392,13,61),(0x1b3ba5c718f372076761ca,14,51),(0x489a77dd8488043e04d90e,14,61),(0x232fe760d2c59016bfe814,14,62),(0x327b6f621a3ac831d2d5c,15,36),(0x1911ad684fd47317c2198,16,31),(0xe036c55549f886f909020,16,57),(0x21d1fa2546e70da1d660a6,17,61),(0x87f5e6905e2f4d23faf148,18,51),(0x60a8b5241df71c10dda76,18,55),(0x2e1175c099504a998a32,21,62),(0x1b844abd755ba420499f16,22,47),(0x1edfb9ccf88d38ca521ecc,22,62),(0x1927d023d3de01fa3529c,24,25),(0xca23acc09bf3ef5b472788,24,35),(0x3abc5a9564520b7cbb4386,24,63),(0x6ff60df46aa17848abf75e,25,53),(0x8ddcc4e4463a8dfe0eb58e,25,56),(0x465a8fb8dab4902e0d6fc4,27,35),(0x238341bb75c41362d23c84,28,54),(0x20d5adbbe7cd8fe424dad6,29,46),(0x3ed14a9c633e5f08f05712,30,46),(0x68139db2ea947bc023528,30,53),(0xf5a5d4c7861c024d7f98,31,33),(0xe55b8544855c85456ec50,31,48),(0x2aa0e10463dd14e6b03906,31,51),(0x4c5b0a6735eb2bfe95ee94,31,58),(0x62bb733c7d7fcb58f72b48,32,36),(0xc646f656a2153c3c61445c,33,36),(0x1216c80255c0e4f9411b5c,33,61),(0x35a4f5dc3dcf4ecde1da2,34,40),(0x913728ce6423b8cd42998,35,40),(0xb8082f5c8b661afdebe80,36,38),(0xc531a491b32693df525de,36,39),(0xca409fa9c9d4c442fad10,36,41),(0x340e01c955a40643a2c6a,36,42),(0x2400f32fb0946b894bb21,38,61),(0x9dad6fe3cf7580feb5349,39,47),(0xbdab37dd7bb8c24bfee6d,39,53),(0xbff60f2e733768b40ad5f,39,55),(0xa2c1b738dd93328502866,39,61),(0x414649844595adc4c5a03,39,62),(0x2936958a3911a8aac6be3,40,51),(0x1f784598f2a43063ba49d,40,53),(0x4f94e53190af6da844f42,40,54),(0xdee1e71386550b809a4e3,40,57),(0x3cd9e45f0338573024993,40,58),(0xbfde5ec71126767382fb,41,53),(0x79c0a76c3dfe41968bb22,42,62),(0x1f1a367ab1c26847c104f4,43,43),(0x842adfb643954c13073f0a,43,51),(0x14c34a36d3ac18fde1b263,44,44),(0x42837231385804550f0200,46,46),(0x46344345ce4a04cb521be2,54,54),(0xe823cfa9b83e435ce89a10,55,55),(0x772cb7cd4618c43e235692,59,59),(0x3d02324497e26306118b6,61,61),(0x44d5e1fc2ab5b4bf5f502b,63,63)]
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
theorem conclusion : AffineWireTree.Solves t17909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17909

namespace W113Vega13.C00.N17912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2b618d37692f46ae568c4,0x21011000011,[.raw 2 0x3f75ff5 21 0x14002053e143c053b0a33052c0221021a060f1911]⟩,⟨2,0x2ba33172f427397b28e58,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013c013b012c020308]⟩,⟨2,0x9bd61cf725ee0e9ef1dc,0x1001210111000,[.raw 2 0x1f7757f 20 0x13e013b013906013d013c01370135012d02240c]⟩,⟨2,0x14e9c3be0f90b49a5bbc0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013c013b012d020308]⟩,⟨2,0x947f833a7472df2b700c,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13e013b013906012d02]⟩,⟨2,0xd41f989153540d1db7c,0x1110210001111,[.raw 2 0x15f7f55 14 0x13e0132012d022402030a013702]⟩,⟨2,0x1baeccb5f26c57f183514,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x13452696a62715f24a5b8,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x66cfc8c59cad7753e5a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x12b221b952c1bbe7fc8ac,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d02013e013b013906]⟩,⟨2,0x128de1cd9e1510c9e1a98,0x1102100111100,[.raw 2 0x17df55f 23 0xf3e053c0535052c0221021a02180211020e1413014002]⟩,⟨2,0xc4fdc57bf6c752548a8,0x1120100111100,[.raw 2 0x17df55f 21 0x53e143c053b0a33052c0221021a060f1911014002]⟩,⟨2,0x13808e9f3c48af5e626c4,0x20110101100,[.raw 2 0x3fd775f 19 0x139020a3d0f3c0f330532052c0213080d1e0f]⟩,⟨2,0x13f28260e4a8a6aa3dfcc,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013e013b012d06]⟩,⟨2,0xa989f80d73dcca17de80,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013c013b013906]⟩,⟨2,0x322c335081b86563a0cc,0x1101021010011,[.raw 2 0x177ddf5 10 0x13e013b012d06013902]⟩,⟨2,0x7bc50492e7af4af21564,0x110201000111,[.raw 2 0x35fdfd5 20 0x13d013c01370135012d02240c013e013b013906]⟩,⟨2,0x23bd693d6bf6e73d9884,0x1001010210011,[.raw 2 0x1f77df5 14 0x13b022204013c0137012d020308]⟩,⟨2,0x6c2de0382645780a120,0x1002010101110,[.raw 2 0x1ff7757 25 0x12f020a3e053c143a0f371435052c0a240212040e040d1915]⟩,⟨2,0x15c9fbc95f7701f7f730,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0xf47ac093e2af1418bac0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xe488413241c8e6de140,0x1001210100110,[.raw 2 0x1f777d7 27 0xf3e053b14370a350a32142f052e052c32240410060e1e17013a02]⟩,⟨2,0x539c44a007f36ef136a0,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17912.length) := [(0x1b2ca0258a2bc5b161c1c,13,59),(0x3608176f8440a787e3838,13,61),(0xb830751f7a4086786928,14,51),(0x13349c238a149dfb1b8fc,15,58),(0x392a97535abb0dd1c4958,16,46),(0x7aa951e22c2d4d8d432c4,17,61),(0x2fea0e6ba247570bba128,18,35),(0x4caeb37b96e1aa2acce30,18,51),(0x12c843e6fabe6d5d16894,19,61),(0x2c1689dc95ee28b28bd50,20,36),(0x14115a11a24800ea2b488,21,36),(0x29c14f3f7b6c49f84e978,21,61),(0x4338e82caebd08da0b2b8,22,36),(0x6378cd2913b4fd06bd648,23,34),(0x6d74c655e8492f657fef8,23,35),(0xea5cee177fc8c4c1ae7d8,24,34),(0x8ca5cf2156cfefc31ad4,24,54),(0x33cd8ba950cc695fbb654,25,53),(0x89fa6f2e213727148ad8,25,60),(0x4f3191587f38a4579da30,26,35),(0x7769678e5352b0415e5b0,28,36),(0xa8404c6dc9222c93ad7c,28,61),(0x4fea17dcff2ea23587a58,29,36),(0x341475a8935c561af7230,29,44),(0x18cf745458b1a9a198e8,29,61),(0x96497c3e7813a5ea344c,30,53),(0x639f06b0b1d6e932c03d8,30,60),(0x4129dab0d75a9dc2d4908,31,35),(0x10d0d85d76120a64206bc,31,51),(0x391af24001262fc113e4,31,62),(0x32dfae08802fe306b12a8,32,45),(0x48b7657c0b4ea7b26e074,32,46),(0x639c9d17e3cd9f052b4d4,32,61),(0x190e188683c25bc8c35778,33,36),(0x31c2de6f8101e977bebd8,33,44),(0x430b3f4ee3f7a406222c4,33,61),(0x1d76a85c703b5b4e3f38,35,40),(0xdd92829898e8bc069b84,35,42),(0x1a66dbb47dbbb56e2c1c0,36,38),(0xfb63b03cae59c7cc31fc,36,41),(0x54b89087f30b20f25cc6,39,47),(0x6c4a98399cda92d735f0,39,53),(0x119e5737f009a838fe88,39,55),(0x38cd2f894f94d4273bae,40,53),(0x2759226a9d9defbb1d62,40,54),(0x42fba447d7d1c6e27828,40,58),(0x25522d3fbdfad258a13a,41,61),(0x85d3648bcbf4d7f0cdc,42,61),(0xa396a121d516db7fb0b0,43,51),(0x38ffc5935c8036557cfed,44,44),(0xa6a9c52eda904b9038e6,44,46),(0x120ce2e1e9a56301d82f62,44,60),(0xa4853f93a6d81ae2a2bbf,45,48),(0x679e165570fd319c571e5,45,51),(0x5a64a018d724d6173f438,45,53),(0x63bb51dc43561d6ec2bab,45,62),(0x1701a4802bc6476bb18c8,46,46),(0x2564e1418d1f083030bec,46,47),(0x9e27e0f36ff8a4f4f66c0,46,54),(0x569894598948070c322,46,62),(0xeff77056425b75decbde,47,47),(0x10ce2b9627c9823d155eea,53,54),(0x7eb28d91b8b0fbcda9208,54,54),(0x718b14d98d252e6fbaca8,54,62),(0xace226ac53f85cdff556,54,63),(0x13ba3d61cf75b2a05c9739,55,55),(0x839cca901696c0db2c578,62,63),(0x88b2c6e20ff0fb6d642a,63,63),(0xaf08064fa6c545a5b8cc7,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17912

namespace W113Vega13.C00.N17913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc8dda65b3eb379106b3c2c,0x1100100121100,[.raw 2 0x17df75f 28 0x14002323f283b37390f3619356933192d022901260a0f060d01aa17]⟩,⟨2,0x1b3676b19eb904d70b9450,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x47ded2456091196c584c0,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013e0132012d020308]⟩,⟨2,0x7f30b909d0c08812ea95de,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013e0132012d022402030a]⟩,⟨2,0x8c9e055cc269a129053088,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013c013b012d020308]⟩,⟨2,0x458aaba5bad8a132dfda9e,0x120100111100,[.raw 2 0x37df55f 10 0x1400139013006012b02]⟩,⟨2,0x26a1c0682d627939a2108c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1400135013106012d02]⟩,⟨2,0x6acf9b1f0698af593b82,0x1101210000,[.raw 2 0x3f5ddff 31 0x137020a40193d0f3c2332052f322d01283c243c233c22041a081046034b1b]⟩,⟨2,0x6be504c0e888a0d4d747e8,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x55fe9402fc8a5dc3b723a,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013c013b012e06]⟩,⟨2,0x3202f104df892cc6243e2,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c013b012e06013a02]⟩,⟨2,0x51fc630d71343a654a6f28,0x11011000211,[.raw 2 0x3d75ff5 10 0x1350131012d06014002]⟩,⟨2,0x22e19932c4c1bca249e674,0x111001020011,[.raw 2 0x357dff5 10 0x130020140013b013906]⟩,⟨2,0x452b9c0d264cac8a35e524,0x11211000011,[.raw 2 0x3d75ff5 40 0x1af3f03f43e01fa39643806873705bc354b2e08cc2b0b29042706d22402fc1f641d0c8e1b014002]⟩,⟨2,0x252b5542e03f0a40ec3cd8,0x20110101100,[.raw 2 0x3fd775f 19 0x139020540053d0a3c0f330213020e060d190f]⟩,⟨2,0x38171601e501f4d95789f6,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013e013b012d06]⟩,⟨2,0x60914358b521f17ba6023e,0x10110201100,[.raw 2 0x3dd7f5f 19 0x139020540053d0530142302190613020e190f]⟩,⟨2,0x5202622c81fbb3962bec3c,0x1101201010011,[.raw 2 0x177ddf5 25 0x5400a3e0f3d053b0a370532052e2824041d060e1915013902]⟩,⟨2,0x27ca3cb094dfdfef4fb108,0x1121001010011,[.raw 2 0x177ddf5 19 0x540053d0a3c0f330213020e060d190f013902]⟩,⟨2,0x5c2bdf80714e9637cc0428,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x4a0460f11541d24a873310,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x55dcabd5b380560e496cf2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xbe8b6fc41fc3b46b6e98a,0x110201000111,[.raw 2 0x35fdfd5 20 0x13d013c01370135012d02240c013e013b013906]⟩,⟨2,0x417a381984605308b2768e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013e0139012d06]⟩,⟨2,0x361e7c4f62acfa90f4e5e6,0x1110010201111,[.raw 2 0x15f7f55 31 0xa40193d0f3c2332052f322d01283c243c233c22041a081046034b1b013702]⟩,⟨2,0xe94a16862e5ed680be30,0x1101002011011,[.raw 2 0x177fd75 10 0x13d020139012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17913.length) := [(0x18e48c97f042751aff5ddf2,13,53),(0x30cd588b3b0a56865818cc,13,59),(0x6ae8f04afe5cae43aa0128,14,51),(0xb294e09a980caed11238a0,14,61),(0x5efd6fc23eae6a31acf1b8,17,61),(0x274c1b3e0a5e35b2f678b90,18,51),(0x539854679a2be6ec17660,18,55),(0xbce47c27a9e261ac9a91a8,20,36),(0x5b00effe41823c80948ff2,20,47),(0x10f6dfd5dc2cb4319c46df0,22,36),(0x5d8339e024c4d9a4a0438c,23,64),(0x5b7c00e6c1abae381d77d00,24,35),(0x107540b8d8020adf95550ae,24,64),(0x2008d40285ed5c70b0437ac,25,53),(0x1eb8d30804ed5b556bc3922,25,56),(0x18645692d7e6838551916c6,25,61),(0x1aafa7804f894a3a5a3e90,26,63),(0x6d50033624e904566c854,27,35),(0x134538598d96ab9f793195c,29,46),(0x199522a88aec13e9396dc0,29,63),(0x45740aa65331b1ab21c78e,30,46),(0xe7c32fabc733ce8b010c76,30,53),(0xa545404e23e8bdd529af4,30,58),(0x2006c8044b35bbbc361a14,31,32),(0x137db4fea554415798c8608,31,45),(0x66eeffb1fae0b97b3e559a,31,51),(0xa622306a06f6697c5df0e8,31,58),(0x9bdb572a0d15990b6acede,31,60),(0x17313e1ade2fd18575e986,32,46),(0x448be3fb331f5ef34f710e0,33,36),(0xe684b0b2e9ad1ce274c8c6,33,45),(0x18c54d8e6f0386f397695a8,33,61),(0x3ce1f3e78bf7874a6ed2a4,35,40),(0x44193a93ece642085d9da4,35,42),(0x650a6b08b19dd3a9c8827c,36,38),(0x3a55570c3641ecf17e6da4,36,41),(0x48439b530aad48e4426df4,36,42),(0x1dd94e9e24369af08fd9af,38,61),(0x136180dcb454715bb785cf,39,47),(0x43013381884cd0570c0f83,39,53),(0x32dc48df29f153e646c7ce,39,55),(0x2846083789c6076712f5e9,39,61),(0x740af76ed4c08c8a49483,39,63),(0x4085172a9876e10386565,40,51),(0x1c70b8889c41528879a5a2,40,53),(0x168b48e8b0bee2bbf49454,40,57),(0x1587f882486084f6468f8a,40,58),(0x365c085291dcd98c16ff70,40,63),(0x88a65824b712f71f3ac23,40,64),(0x129980e7192956b23c10d3,41,58),(0x167a4ea278cad5b1f0874f,41,63),(0x30835b18c4fa43b8add37,42,58),(0x2f554dade9a3378752b7b92,43,43),(0x29d7dddaaf4c7a6f2d13fb1,43,51),(0xc9146c909b2e53b61268ef,44,60),(0x33cc5154f0dfcaf16bbfec,45,53),(0x1db1ec1092660e1ea221df2,46,46),(0x6d8231c397de05e19ec3d8,46,54),(0x7c325b353ed692ca8e08a8,47,47),(0x56796e5f2906035138a57e,48,54),(0xc7f2a49b94dd4a87d1440a,52,55),(0x1728c8fd6338b789334e32f,54,54),(0x4c542e63a3e6af78a1f1a1e,55,55),(0x386991a21a96e865eb26771,57,57),(0x10d2728a773541b021515b4,59,59),(0xb5b2dd4bae40432a1a54a8,64,64)]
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
theorem conclusion : AffineWireTree.Solves t17913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17913

namespace W113Vega13.C00.N17915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa37753aac72241e3d48,0x21011000011,[.raw 2 0x3f75ff5 25 0x140020f3f053e053d0a3c0a33053104210220041a0a0f2815]⟩,⟨2,0xa039e505bce7c7e5844,0x11012000011,[.raw 2 0x3d77ff5 12 0x14002013c013b012c020308]⟩,⟨2,0x73c433e405c1a518ea,0x1120100111100,[.raw 2 0x17df55f 25 0xf3f053e053d0a3c0a33053104210220041a0a0f2815014002]⟩,⟨2,0x19258120f2175fc461c,0x110101011002,[.raw 2 0x35ddd7f 17 0x13a02013f013b0138012f012e012d020d]⟩,⟨2,0x232b12166665c705482,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x471ac6666e9a86dc104,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x3a41a98d5418796fd5a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1ba69194b2664b3686c,0x112101010001,[.raw 2 0x35dddfd 32 0x233f1e3e7d3a413705365a35192c0128161d0c180c12180e0c0d01b41b012f02]⟩,⟨2,0x12415dd380dce532f3c,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013a02]⟩,⟨2,0x3d99b36dab700bd0cfc,0x1102100111100,[.raw 2 0x17df55f 27 0xa3f193e053d0f35052c0221021f041a02180811020f2817014002]⟩,⟨2,0x1c3c7d417aa55d8b74c,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013e0132012d022402030a]⟩,⟨2,0x33649572fa4bff81a44,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d02013e013b013906]⟩,⟨2,0x611b0ac0a5690006092,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013c013b012d020308]⟩,⟨2,0x582b53cf06d9e9b8f6,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13e013b013906012d02]⟩,⟨2,0x39def2b8972ce9d0ec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2a4f4528f604e0ff5a,0x2001010101110,[.raw 2 0x3f77757 10 0x12f02013f013b013a06]⟩,⟨2,0x17383c0528125d7cbf6,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013c013b013906]⟩,⟨2,0x30a52901935d4ec57b8,0x1101021010011,[.raw 2 0x177ddf5 10 0x13e013b012d06013902]⟩,⟨2,0x223a184787005e8f3da,0x20110101100,[.raw 2 0x3fd775f 23 0x139020f3f0f3d053c143302210216021302110c0d2d13]⟩,⟨2,0x3520ee4b8a7ecacbb5c,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013e013b012d06]⟩,⟨2,0x51488ffdd55c674ea56,0x110201000111,[.raw 2 0x35fdfd5 20 0x13d013c01370135012d02240c013e013b013906]⟩,⟨2,0x68f79a451daef4f4d2,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013e0139012d06]⟩,⟨2,0x1c22b8a43b60f916990,0x1001010210011,[.raw 2 0x1f77df5 14 0x13b022204013c0137012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17915.length) := [(0x19c67d0d3458d9b239c,13,58),(0x665287e183ec7a32796,13,59),(0xbac19f8ed24ea9ea72,15,46),(0x7bc19f3d07d6991478,15,58),(0xa348569d7b870b8bc98,16,46),(0x18271026e2ebdef428c4,17,61),(0x13d24709c0b2c9a101f8,18,35),(0x162e8bb2421711052f16,18,51),(0x454cd1b14e390164cd8,18,54),(0x19d6ab03b8e8920caa1c,22,36),(0x16c5d15425938e7c6b9c,23,34),(0x88f0f01f4f088be9bf8,23,35),(0x5fc4c67814240fd938c,23,51),(0x2454eb23ccd5bed334b4,24,34),(0x6e1b78092fe8de1e26a,24,54),(0x56100c320fae577d618,25,51),(0x1886de8d707d9afc4962,25,53),(0x1af86fcc82e3915250c,25,56),(0x1c89bf6258e7f5d90410,25,61),(0x15d928156922ba3de2b8,25,63),(0x12c32721f5be20b34b54,26,35),(0x1189b9d445c8b1fa210,26,54),(0x9c5c01ef6b3ade7dde8,28,36),(0x1711da4ce61cd71236ce,29,45),(0x91a36f30bd8a46d12a0,29,61),(0x2eea148397de8132872,30,60),(0xa8986a8b0a0cb78a476,31,51),(0xa1ecda26b8a8274624a,31,60),(0xd27485c7dc05b81922e,31,62),(0xce6437ee160c4c15456,32,46),(0xbc16d7983fd5aeeb300,32,61),(0xdbc64003caec27be2ac,32,63),(0x5807e0bb7454801f4894,33,36),(0xf549d41ba8c06ff87de,33,44),(0xb324585e5c532d63004,33,45),(0x364aec33cc9c08b87ec,33,47),(0x1e3ccc0abc35494e04f0,33,61),(0xa55fe38bb486298afce,33,63),(0x2e67dcedb718a9cd9fe,35,42),(0x5dcd38ed13da4bc0482,36,38),(0x5acecfd8bbcc9ad7f8,36,40),(0x481b1b842e16e06da2e,36,41),(0x22f16f2507f3575075c,36,42),(0x154e52675a1e6e0c437,38,61),(0x1052143d86ec07769c0,39,47),(0x1852454eecfb685c6cb,39,53),(0xe0156635335e679a12,39,55),(0xa8174df6b3caf9f573,39,61),(0x218450aad5b3f4e730,39,63),(0x1852745b2efdb0bd409,40,54),(0x133b4ef5b0613bf76c2,40,58),(0xb77c1295bc375cf8fe,41,61),(0x905eec1a8ebb00ec78,42,63),(0x73384b1f951ee80aa70,44,60),(0x1a185a6a805e356198be,44,62),(0xc48f547d0cf5a887fde,44,63),(0x31630c2c95ae96fdb1f3,45,48),(0xd19eda86f662367df8,45,51),(0x66535bd3137315b5688,45,53),(0xc55c27096378904a4b6,46,47),(0x30ce84484d7726633e11,46,54),(0x26049e34103b69a7da3a,53,54),(0x125ca9bce5ea3233b116,54,54),(0x5d5512582865b3abcd,54,61),(0xc95f6a54e0ce4f5db38,54,62),(0x46593e4da21a496f5870,55,55),(0x451d28b92cde7b5cdd,56,59),(0xd6848c81a828cced088,57,57),(0x2593d5dc8bfeae527354,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t17915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17915

namespace W113Vega13.C00.N17916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xb212871d1c71fb4b590,0x1100100121100,[.raw 2 0x17df75f 19 0x140020a3905360f33021f02190218040d140f]⟩,⟨2,0x1ad663255cf9029ba7c,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x42e54cf451698fbd092,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013e0132012d020308]⟩,⟨2,0x5a7ea1f42db81f2d0a8,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013e0132012d022402030a]⟩,⟨2,0xa5585056386996c9a52,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013c013b012d020308]⟩,⟨2,0x69e7b222e72b8714ade,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x4c52c1b282315e7344,0x110101011002,[.raw 2 0x35ddd7f 17 0x13a02013f013b0138012f012e012d020d]⟩,⟨2,0x7f791b4363ba7918f24,0x120100111100,[.raw 2 0x37df55f 10 0x1400139013006012b02]⟩,⟨2,0xce22d72b67008a950a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1400135013106012d02]⟩,⟨2,0x29607b4c2beb838c3c4,0x110101021001,[.raw 2 0x35ddf7d 18 0x13a020140013f013b013901360133012f0e]⟩,⟨2,0x65193f01b16f1c8155a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x13a28bac82900bd6bf6,0x1001010120110,[.raw 2 0x1f777d7 18 0x140013f013b013901360133012f0e013a02]⟩,⟨2,0x4b95863b9515d24806,0x1001210100110,[.raw 2 0x1f777d7 33 0x463f0a3e413b0f3705360f35552f322e0227019624141d041b141801871b013a02]⟩,⟨2,0x617a2002e82b2545ba4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1aa3196c034c8f2de0,0x1002010101110,[.raw 2 0x1ff7757 32 0x12f02233f1e3e7d3a413705365a35192c0128161d0c180c12180e0c0d01b41b]⟩,⟨2,0x4facb3945ff06e4012e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1e27e0586d31a36eaf2,0x1000110121100,[.raw 2 0x1fd775f 10 0x140013b013906013002]⟩,⟨2,0x140a23b86000d00aaaa,0x20110101100,[.raw 2 0x3fd775f 23 0x139020f3f0f3d053c143302210216021302110c0d2d13]⟩,⟨2,0x5ce5a1e2e81749c486e,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13902053f0f3d0530052c2823021a02190c13020e020d3215]⟩,⟨2,0x1ff2c29933658fded18,0x1101201010011,[.raw 2 0x177ddf5 25 0xf3f053e193d0f3b0537052e1e24041d041b02181e15013902]⟩,⟨2,0x45404d07cc9a5791de4,0x1121001010011,[.raw 2 0x177ddf5 23 0xf3f0f3d053c143302210216021302110c0d2d13013902]⟩,⟨2,0x5ae97277d4fd4b386d0,0x11011000211,[.raw 2 0x3d75ff5 10 0x1350131012d06014002]⟩,⟨2,0x1b2f571641b4827fed8,0x11211000011,[.raw 2 0x3d75ff5 29 0xf3e0f39053819370a360f35052e2d2b1e240c1f061d02143719014002]⟩,⟨2,0x35b72f4b9f593753bac,0x110201000111,[.raw 2 0x35fdfd5 20 0x13d013c01370135012d02240c013e013b013906]⟩,⟨2,0x9e264d32f0b8ad20f58,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013e0139012d06]⟩,⟨2,0x2ac3acd0620841d2818,0x1110010201111,[.raw 2 0x15f7f55 31 0xa40193d0f3c2332052f322d01283c243c233c22041a081046034b1b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17916.length) := [(0xd501eda77082330874,13,53),(0x5d7cf621e6a9be28384,13,59),(0x197a03a4f40c2d311564,13,61),(0x3c373d82909f1a80e6c,14,51),(0xb515bafd428a7dea98e,14,61),(0xd483ea328821eb7cae6,16,46),(0x3c929df0efcb29b4b62,16,53),(0xa78ce14a4c26aaba81a,16,57),(0x442f4877c38cfdec5d98,17,36),(0x2684bb6a65d27a8a970,17,54),(0x15af55271a346c3c1e40,17,61),(0x458268dac4a7cd8b8e3c,18,35),(0x389cc153e5a3f61176ea,18,51),(0xe18a93ed98f331cd0f4,18,54),(0xffb321a427a21a61bf4,20,36),(0x139bfeac4c901094ccca,20,47),(0x788a72adcd6dc2b46d8,21,36),(0xb50a0b043a15103a95c,24,34),(0x61f725e51c86f9d09818,24,35),(0x38059c0805572911da2,24,54),(0x131b75421ff8ab84875e,24,62),(0x10b729dc4c57524e8932,24,64),(0x22c40aacdb18888db430,25,53),(0x1ad7fcd7ca0e2b6a8e5a,25,56),(0x3027abb3557e79c3646,29,45),(0x79dde671bfd6aad86ee,29,46),(0x2c0c9674d13e5264ed8,29,61),(0x9044130d548a05f1a80,31,45),(0x60a69c85c4357c4f9f8,32,36),(0x77811befde4ec50aa22,32,46),(0x41cdbe5ba81c368a3760,33,36),(0xc44a34b84a92b134744,33,45),(0x29f94953bee955130d4,33,61),(0x2f4034407c439d557742,34,46),(0x4f328ff6713bfc1aa8d6,35,53),(0x21cdb951ef28e8357d2,35,56),(0x114cd81c9d69b052c16,36,38),(0x13b2642122a74d91e8e,36,40),(0x1a18cdb2cc39025eee0,36,41),(0x255716333f3c2adc4e2,36,42),(0xccc376d51721ce6d35,38,61),(0x1f441c1c9a47e122453,39,47),(0x4cc404f4439f3df0801,39,53),(0x2e28cd9851a278d5a3d,39,55),(0x2abd1092e418902522f,39,61),(0x1aa628dc7d4c994a545,40,53),(0x3e1af0917c998e450b2,40,57),(0x350a509d55760a9eae6,40,58),(0xb09c9396366ac68f5a,40,59),(0x245d7c4ee0b70c037a96,43,51),(0xcc2bd24c21348a91a40,44,46),(0xab94e3ce1f4750b857a,44,54),(0x4045380f54fac999782b,45,53),(0x275a85c067e294b835c,46,46),(0xe6415892bf5a3b882fd,46,54),(0x7584cd0402950e724e,46,55),(0xb1ec295f4979076c589,46,62),(0x2d1532d3ca909a728e2,52,54),(0x60d0311943b23a34999,53,54),(0x12efc261a5a82f00f3e5,54,54),(0x3c86bc72ded4176dd9b,54,58),(0x165f785637ab33dd22d2,54,62),(0x570a115572e39bf16436,55,55),(0x47df35439c1860fae5a1,59,59),(0xc1d14bf253c8d5b94b,59,62),(0x366fb8996a4fe761da0c,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t17916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17916

namespace W113Vega13.C00.N17921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,62935,0x11021000011,[.raw 2 0x3d7dff5 16 0x141020140013c013a0136012f02240c]⟩,⟨2,0x4646b,0x21011000011,[.raw 2 0x3f75ff5 8 0x14102013c020404]⟩,⟨2,44280,0x1100120111100,[.raw 2 0x17df55f 16 0x140013c013a0136012f02240c014102]⟩,⟨2,93717,0x110101020011,[.raw 2 0x35ddff5 12 0x1300224040140013a012f06]⟩,⟨2,7958,0x110101210001,[.raw 2 0x35dddfd 31 0xf3f413d193c01823a1933412c032964231e2206190a13640001b419012f02]⟩,⟨2,40909,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,53967,0x110101000211,[.raw 2 0x35ddff5 20 0x13f013a0135012f012c02240c0140013a012f06]⟩,⟨2,35032,0x1002010101110,[.raw 2 0x1ff7757 31 0x12f0205402d3f0a3d053c323a05370a3623351e2c01280e1d10180212501b]⟩,⟨2,4526,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,24346,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,12453,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,68993,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,63149,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,44264,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,73252,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13902013f01380136012c0223020c0201020f]⟩,⟨2,2544,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,35069,0x1001010210011,[.raw 2 0x1f77df5 16 0x13b022204013c013a0137012f012d0a]⟩,⟨2,24692,0x110101201100,[.raw 2 0x35ddf5f 16 0x13c013a0137012f012d0a013b022204]⟩,⟨2,20060,0x2101110000,[.raw 2 0x3fdd5ff 14 0x13702013c013a01360132012f0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17921.length) := [(2729,0,0),(5119,0,1),(4877,0,2),(5211,0,3),(5308,0,4),(5082,0,5),(4651,0,6),(5737,0,7),(5362,0,8),(5257,0,9),(5123,0,10),(5562,0,11),(5507,0,12),(2604,1,1),(4780,1,2),(5230,1,3),(4957,1,4),(5499,1,5),(5436,1,6),(4966,1,7),(5515,1,8),(5408,1,9),(4958,1,10),(4893,1,11),(4954,1,12),(2334,2,2),(5182,2,3),(3395,2,4),(5763,2,5),(5090,2,6),(5276,2,7),(5359,2,8),(5812,2,9),(6368,2,10),(4549,2,11),(3372,2,12),(0xf4b4b,2,36),(2586,3,3),(5187,3,4),(5193,3,5),(5200,3,6),(5192,3,7),(5190,3,8),(5219,3,9),(5222,3,10),(5215,3,11),(5202,3,12),(0x1635fe,3,58),(2023,4,4),(5769,4,5),(4743,4,6),(5683,4,7),(6208,4,8),(6124,4,9),(5109,4,10),(4830,4,11),(4427,4,12),(2508,5,5),(5722,5,6),(4669,5,7),(4961,5,8),(4823,5,9),(4871,5,10),(5164,5,11),(5613,5,12),(3162,6,6),(4042,6,7),(5448,6,8),(5460,6,9),(4804,6,10),(4209,6,11),(4562,6,12),(0x126a56,6,63),(3168,7,7),(4932,7,8),(4921,7,9),(5554,7,10),(6207,7,11),(5884,7,12),(2601,8,8),(4994,8,9),(4277,8,10),(5366,8,11),(6219,8,12),(2373,9,9),(4754,9,10),(5463,9,11),(5972,9,12),(3148,10,10),(5543,10,11),(4930,10,12),(2811,11,11),(5153,11,12),(73150,11,47),(0x314d2,11,60),(2424,12,12),(0x129f55,12,36),(0x12fb1b,12,58),(0x37ea6,14,47),(71254,14,63),(0xaf526,15,36),(0xe5bad,24,35),(0x492b1,24,36),(0x54f50,26,47),(39006,26,54),(41451,29,35),(0x4f4a8,31,63),(34955,32,58),(0x30421,32,63),(0x72cca,33,35),(0x18fc90,33,36),(6482,33,40),(0x4b944,33,45),(0x1b1e5,33,47),(0x4d91b,33,54),(0x1320b3,34,35),(1961,34,40),(0x206f12,34,45),(0x15c794,34,59),(0x2651b,35,51),(0x163983,35,56),(0x1eeb92,35,60),(39966,36,38),(0xa0ef3,36,50),(0x2c5f77,36,51),(0x22bfc,36,57),(0x3832e0,36,60),(0x43bfe,36,61),(0x19dc12,36,64),(3391,39,46),(23917,40,46),(14235,40,51),(0x5724d,44,54),(0xcdb15,44,63),(0x40477,45,51),(0x93833,45,53),(0x4ce6f,45,60),(51663,46,47),(0x52697,46,54),(0x7e839,46,55),(0x5d480,46,59),(21364,47,48),(0x7904f,47,53),(56866,47,54),(0x2c739,47,63),(81246,49,58),(0x3dabb,51,58),(0x9c16e,51,63),(0x32c7d,51,65),(0x93457,53,59),(0x1fe6d,54,60),(0x68367,54,64),(0x3c43a,55,55),(22652,55,63),(5678,57,58),(0x76d29,58,59),(0x3a426,58,64),(0x134d6a,59,63),(0x5c35d,63,63),(0x743c0,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(816,![1,9,39,0,40,-17,9,-10,-21,-23,-10,13,33]),(1328,![18,-9,-9,0,5,-12,-39,40,-2,-1,12,28,14]),(1778,![8,8,-32,0,18,4,3,-2,24,9,-40,0,25])]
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
theorem conclusion : AffineWireTree.Solves t17921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17921

namespace W113Vega13.C00.N17922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x21adf57f23e48ca1a57a,0x1100100121100,[.raw 2 0x17df75f 19 0x141020a3905360f33021f02190218040d140f]⟩,⟨2,0x456483fe5d1df0013140,0x211011000011,[.raw 2 0x3d75ff5 10 0x13f0139013606014102]⟩,⟨2,0x35cade8e91ccd145520c,0x2100100111100,[.raw 2 0x37df55f 6 0x14102012b02]⟩,⟨2,0x144918a670738270750e,0x1002100111100,[.raw 2 0x1fdf55f 14 0x1410135013106013f0139013606]⟩,⟨2,0x12de46d4d2ec7267d938,0x11011000211,[.raw 2 0x3d75ff5 8 0x135020604014102]⟩,⟨2,0x2b34f71302e83e46f064,0x1200100111100,[.raw 2 0x1fdf55f 10 0x14102013f0139013606]⟩,⟨2,0xe2af390a93f7d0ef3f6,0x112011000011,[.raw 2 0x35f5ff5 14 0x13f013901360601410135013106]⟩,⟨2,0x19f48b0b6c3a3a3457e8,0x1201111000,[.raw 2 0x3f7d57f 16 0x13a0137012f06013c01360132022408]⟩,⟨2,0x46193655f4a37b632aca,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x907c870ebc347755702,0x1101210000,[.raw 2 0x3f5ddff 31 0x137022341193f0a3b463a23324b2f3c2d01283c243c235022041a0810551b]⟩,⟨2,0x476fe9276c446e2bcaca,0x110101020011,[.raw 2 0x35ddff5 12 0x1300224040140013a012f06]⟩,⟨2,0x1198ed8f77b30404c7f0,0x110101021011,[.raw 2 0x35ddf75 8 0x13a020104014002]⟩,⟨2,0x14c43871aa0140bfa0cc,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x567ffcb573568fa98d8,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,0x285486acb5bd4d6d372c,0x1001010110200,[.raw 2 0x1f775ff 16 0x14002013f023a0135022f012c02240c]⟩,⟨2,0x509ab8aceecff277854,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201410135013106]⟩,⟨2,0x16909adfab3cd28176a6,0x110101000211,[.raw 2 0x35ddff5 20 0x13f013a0135012f012c02240c0140013a012f06]⟩,⟨2,0x950586e83c554ac23a6,0x110101001211,[.raw 2 0x35ddf75 16 0x13f023a0135022f012c02240c014002]⟩,⟨2,0xfe3a840cff24cbea5cc,0x120100111100,[.raw 2 0x37df55f 10 0x1410139013006012b02]⟩,⟨2,0xe0aa11afaa2632d7d06,0x1001010120110,[.raw 2 0x1f777d7 8 0x140020104013a02]⟩,⟨2,0x1c97f607ab8ecca994a4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1681c90fc3bb0fab0c76,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f020f3f413d193c01823a1933412c032964231e2206190a13640001b419]⟩,⟨2,0x1bc8beb958fc81515240,0x2001010101110,[.raw 2 0x3f77757 12 0x12f020140013f013a022408]⟩,⟨2,0x38498715273576831d48,0x20110101100,[.raw 2 0x3fd775f 23 0x139020a410f3f0a3c14330221021a021302110c0d2d13]⟩,⟨2,0x14879830f78b0169d1c4,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x421debf037238dd5fb14,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1390214411e3f0f36053046230421041a081912130411020d5a17]⟩,⟨2,0xce532121f003b8e852,0x1101001210011,[.raw 2 0x177ddf5 27 0x14411e3f0f36053046230421041a081912130411020d5a17013902]⟩,⟨2,0x170c97f76250613925ce,0x1101201010011,[.raw 2 0x177ddf5 29 0x1e41233f143b05380a370a36052f052e1e24061f081d06182819013902]⟩,⟨2,0xeb6362e19f2eafdce74,0x1121001010011,[.raw 2 0x177ddf5 23 0xa410f3f0a3c14330221021a021302110c0d2d13013902]⟩,⟨2,0xa226f8ea427976e93b8,0x1101201011011,[.raw 2 0x177dd75 29 0xf410f3f0a3b0f3a053805370536142f0a24041f041d02181419013d02]⟩,⟨2,0x557ad85949c9d25748b6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x249343f1808a9abd544,0x1110010201111,[.raw 2 0x15f7f55 31 0x2341193f0a3b463a23324b2f3c2d01283c243c235022041a0810551b013702]⟩,⟨2,0x1de8f73d7d4ab0347496,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0139013606]⟩,⟨2,0x27da5c668c6375cf8424,0x1001010210011,[.raw 2 0x1f77df5 16 0x13b022204013c013a0137012f012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17922.length) := [(0x1cca4877c72e751d5bbe,3,38),(0x7a9d6d8ef94e72af4a6e,13,59),(0x6087560d877389ab4f08,16,46),(0x64cd330bb4fdbfaf3aec,17,36),(0x96089f2c0dc05e66bcdc,18,51),(0xf69f7ac065aa9298d86,18,54),(0x21868dde4617c9a2f9f0,18,55),(0xeb8071a3978a591e2dbc,18,65),(0x10015c7f25d76d2da47ac,20,36),(0xdca103d696e744a6b1f0,21,36),(0x60fc677849d655496dc8,22,36),(0x1a99d5344489893d9fe64,23,35),(0xc3e5fe1e6b7a8d945fe,23,47),(0x18dbc562aa6e053ffb8a,23,51),(0x1a34fa91a531457fb7c48,24,35),(0x73a414339ac62e8a707a,25,53),(0x1203f6ee36b3bcd4c5406,25,56),(0x47831ca79312616ce676,25,63),(0x67548007498e664359a0,26,35),(0xa1f26ba5ffe3e514536,26,59),(0x843646b89da43b8b3d78,27,35),(0x711f962577eb464e232,30,46),(0x1ff0191fab743be5e0ae,30,63),(0x3bc15532493911bf0e40,31,32),(0x17bc6ce5e46856cf1d490,32,36),(0x1e377b074c8e2207a9f2,32,46),(0xd0736679a6555251168,32,63),(0x2955094fe3c7d431fb5d0,33,36),(0x8339efd7848150e43862,33,45),(0x18aefcd272529af2bc23a,33,63),(0x10f7a2adf842a954d944,35,42),(0x87512ccd8b9caa20576,36,38),(0x5b20fce1095ecb0edd0,38,58),(0x142d075ae7cf747d8882,39,53),(0x8e134f990423a551a5c,39,55),(0x17942fb39671cc46442b,39,63),(0x6821954960095efe1ed,40,51),(0x1eb4451d9f0a8e04e047,40,53),(0x2095c130dd42d25f1bc3,40,58),(0x11a8c8fd590ab25d776b,41,58),(0xf26aa8e0a39c4aaf1f2,42,47),(0xcfa431acf22bf578bf66,44,44),(0x176ae31a1af4654f3b1b7,44,63),(0x9bac0654a8bc62a73f63,45,45),(0x21aea2dfb133c328a25a3,45,53),(0x180ced78d992671f5f2ad,46,54),(0x99d0da0b0ec6ece44a2d,50,59),(0x13945e36bf692f63d47d6,51,63),(0xcc629c01c21b0570cce5,52,55),(0xe512b0a46a213a720435,53,54),(0xf11078823cef020ec74a,54,54),(0x25b363a74fcf451d930f2,55,55),(0x1c7f52251a448e89a0bc,55,60),(0xa745013381aa05f7b492,57,57),(0xd3a9d2c47893cd183da2,59,59),(0x26db71d409d41433389c9,59,63),(0x126c4ea4f95a56581b426,61,61),(0x23f1093e83350111b34df,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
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
theorem conclusion : AffineWireTree.Solves t17922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17922

namespace W113Vega13.C00.N17925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x13c78b2c47336d0cc3f4b3f8,0x21011000011,[.raw 2 0x3f75ff5 15 0x14201370135012b0209013c020404]⟩,⟨2,0xec5561757320a0cda59afa4,0x11012000011,[.raw 2 0x3d77ff5 17 0x14201370135012b0209012c020c020306]⟩,⟨2,0x2e12a103b1d130244ad2800,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x108d29f0db1feaaa4f9657b8,0x1112001000011,[.raw 2 0x15fdff5 25 0x13f020f390a3605350a34052e02210220021d021a0c182315]⟩,⟨2,0xb2c1c0800c3aec7df36887c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1ec740acf9b67d19ae040876,0x110201001011,[.raw 2 0x35fdf75 17 0x14002053d0532052c06180213020d0f0d]⟩,⟨2,0x36ff9fb9a3137f3c4e5bcc,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a020141013e013806]⟩,⟨2,0x357b5a5fb6b3f95b637fdc0,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x414d659d5ab36ce52fcdf5e,0x20110111100,[.raw 2 0x3fd755f 23 0x542053d0539053705330221021a0218040f0f13013f02]⟩,⟨2,0x3a19a2d6a7104ba17e4f528,0x1001010100112,[.raw 2 0x1f777d7 10 0x141013e013806013a02]⟩,⟨2,0x5a7e065a09628b2fa1a0452,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x881284b526e1264b593e870,0x2110111100,[.raw 2 0x3fd755f 25 0xf390a3605350a34052e02210220021d021a0c182315013f02]⟩,⟨2,0x470fcb7813b2293608102c2,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013e013a013906]⟩,⟨2,0x8f200d71f951678da99e174,0x20110101100,[.raw 2 0x3fd775f 8 0x13902013f020404]⟩,⟨2,0xbeca9d9068d0d756c9e6218,0x10110201100,[.raw 2 0x3dd7f5f 21 0x139020140013f013e013b0138012c022302040211]⟩,⟨2,0x5c58cd61527195221bf18,0x110110201100,[.raw 2 0x35d7f5f 25 0x13e013a013906013f013b01380133012f012c022402230211]⟩,⟨2,0xccc4a48f91fbe489076ea04,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x657b417d837c6e3d19bac18,0x1110012001111,[.raw 2 0x15f7f55 25 0xf420541053c052d0221021a02180211020e1e0c1415013702]⟩,⟨2,0xd696a5d0d6d7958137e60da,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x57f8fcea9928a2147432fe8,0x1102110000,[.raw 2 0x3f5f5ff 25 0x137020f420541053c052d0221021a02180211020e1e0c1415]⟩,⟨2,0x27b1d48b2caf9bf125af73e,0x110101201100,[.raw 2 0x35ddf5f 27 0xa420541053f0f3c05390a37052e0420021f04111915013b022204]⟩,⟨2,0x45465b303b836493387da74,0x110101211000,[.raw 2 0x35ddd7f 16 0x142013c01370204080141013e013806]⟩,⟨2,0x4ae46cc06b7401b65a4e06,0x110120101100,[.raw 2 0x35df75f 10 0x13e013a013906013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17925.length) := [(0x2e11b5e43221bda65d640304,13,65),(0x2dcb095e3459f6a5542c2aa2,15,58),(0x1897c10dba2d13247a90aebc,15,65),(0x54423952671408320ee30a4,15,66),(0x79864b83915385c40a2f758,16,60),(0x1d4b7a1e3ceccc1a46ee9d30,18,34),(0xd3f796845f217df5c877a80,18,51),(0x1b6e0c081e5e01477cf4b7d8,19,44),(0x3978dc60839568a241518980,19,63),(0x20af5e70d20a0ca3b5b5ce54,22,36),(0xf92e926ffc6f43edfbb6080,22,44),(0x108587132aa483f355f4f0b2,22,61),(0x3fbaa974239867343dbe472,22,65),(0x25531fdf0b12365b6d1d66de,22,66),(0x365840b37ee594c610400338,23,34),(0xa63bc163328d29d0ad153ba,23,60),(0x5290fe0a1b7126cae8bdc48,24,24),(0x12d350f9a48ac604fb97a8ee,24,47),(0x1319216981d93d4d93a0728,24,55),(0x13b9a3027476baca2bf8ebe4,25,46),(0x35b95a7077b86bfeb24da6a,25,56),(0x2ebef7239cb3e17153d72d0,26,26),(0x2b43957b0bce8df87aac38e8,26,35),(0x5f0195afde82b42b850a584,26,44),(0x1ef302fd3893ca1022e3f550,26,62),(0xe92ff9a9cd8f3e69babde8a,26,66),(0x2905987ed3a67f47920cedd8,27,66),(0x6e88f49324511e3c9e4a676,28,44),(0x2e5ecd19d7bbd9d7a936178c,28,66),(0xce112f7aabf251c5e0c4f3e,29,54),(0x1a924c73023842c669363b98,29,59),(0x20034cbf0fa720fdbfd3101c,29,63),(0x5333ccc2a2650354a696c0a,30,46),(0x2412325f64a3aac8767e5702,30,53),(0x38974c7dede4b171621cb9ba,30,60),(0x1229e3bba0ffd9229a49325e,30,62),(0x312558adc8fbc87975224560,31,35),(0x4db927aedd9efa139ac0ecc8,31,51),(0x658c5b3946f313403149d0a,31,53),(0x18e53b8f3772124785d1f410,31,62),(0x1f9bd9a7e24d5887d1f71c1e,32,44),(0x1a18a088afdc777a443f9b2,32,66),(0x33a723f7570273021b16f74,33,33),(0xe6d0cc64982a9f0d9274945c,33,36),(0x319e8dbabffbfc22ba50b7fe,33,44),(0x1f14c60e646532e1dce1eeb2,33,63),(0x55821592069d6177195caca,36,38),(0x574e52f76aa215d3dee709e,36,41),(0x148da56dc2fd1b9b0629973,38,46),(0xec160f75343ccfb704d34,39,44),(0x198a648728787bb2bba63bc,39,53),(0x193744f68e9489b287f277f,39,62),(0xc53715c992ed3d31f063c2,40,53),(0x11b598a08310905b9d5bae7,40,56),(0x595d29271d88da10692cf0,40,61),(0xf25633831fe7db2c3cb2cc,41,53),(0x8f508027e60789b112130b,41,56),(0x271fbbe94126f8a91e58c0f,41,63),(0x108ad61b36ae9196c8b6ffc,41,65),(0x35064e03c1111f22ef82055,42,44),(0x10323c54cf85ad067a49d3f,42,53),(0x103fda10c58d6ebf7d0ed2c,42,65),(0x9610bb5ec9c140da6ba591,42,66),(0x1388c451e879a82e069f293c,46,46),(0x208450fe503ae511516c329f,48,54),(0x33aeb65673d5465dfed536c8,53,65),(0x1b6f24b84c8923d988423e35,54,54),(0xc3dab19349eb6e78e088e641,55,55),(0x16284c31e3bd3f1ca45d9839,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17925

namespace W113Vega13.C00.N17926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12a97bb252b9e4bb98e8,0x112011000011,[.raw 2 0x35f5ff5 12 0x13f01390136060142020304]⟩,⟨2,0x50655e8c9168245ad30,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020142020304]⟩,⟨2,0x205c3ad51ff4609f4e4,0x1121001000011,[.raw 2 0x177dff5 21 0x13f020f3905360a330a240220021a0218040f1411]⟩,⟨2,0x10d8a8fcf1edd7bd077c,0x110201001011,[.raw 2 0x35fdf75 25 0x140020196423241193d193b4b36032a022950181e0f02ac13]⟩,⟨2,0x6bedfd4bf7739dc1126,0x2110111100,[.raw 2 0x3fd755f 25 0xf390a3605350a34052e02210220021d021a0c182315013f02]⟩,⟨2,0x3968b5f296d11e5884c,0x20110111100,[.raw 2 0x3fd755f 21 0xf3905360a330a240220021a0218040f1411013f02]⟩,⟨2,0x840ff849191872e4c6,0x1001210110100,[.raw 2 0x1f775df 25 0x196423241193d193b4b36032a022950181e0f02ac13014002]⟩,⟨2,0xa2a2dad0eefb78021ca,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013e013a013906]⟩,⟨2,0x5850d70c4b89b8ad854,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x5b08f91f2a265a3fb0,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x20ae732b31f874c32b2,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩,⟨2,0xbe0fe143a55f37c6698,0x20110101100,[.raw 2 0x3fd775f 8 0x13902013f020404]⟩,⟨2,0x3b02bd329028cc0806c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x166253a62545ddb79d0,0x1001010100112,[.raw 2 0x1f777d7 10 0x141013e013806013a02]⟩,⟨2,0x62536c55fbbb3800fe6,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x2570b69eeff78823eae,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x129c2f8c371ae53570,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020c04]⟩,⟨2,0x209b239a439c66e45de,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040141013c013406]⟩,⟨2,0x1f6bc494c47c3a78eac,0x110101201100,[.raw 2 0x35ddf5f 12 0x141013c013406013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17926.length) := [(0x9e469860da8f10fd5a4,13,58),(0x38fd520f254636a5a2b0,13,63),(0xb1210e126e6f5e36c3e,13,65),(0xb0b34c5cc769f44495c,14,36),(0xed20d22cb156acd9fc8,16,46),(0x3954348da6258e29726,16,53),(0x4dceeb59f47162fc394,16,60),(0x19e96e55d025c4281e6,16,64),(0x7fdf0a03ddbe98ab134,17,36),(0xfe02e7909291bf9d078,18,35),(0x3256c6fd1fa5417c3820,18,36),(0x181e60639d4cee6b482e,18,51),(0xe6959f6953ae672f44c,19,63),(0x3f1f2bbd2237074ab94,22,36),(0x713ee909316ff165b78,22,65),(0x241adcee110735271bc,25,60),(0x130f29fcf5685146b71e,26,62),(0x995b4453c2faf629e3c,28,36),(0x167a8dc2fe5d794e2e86,29,64),(0xa4e33f5aaaf708600c8,30,60),(0x62be7c95550da1622230,31,35),(0xdf36175e1d3a30f9fc,31,60),(0x3d8563899b6faa3077e8,33,36),(0x762e204c114f9eb682c,33,62),(0x143f2cbf56a522074cf4,33,64),(0x1c341264865af05673ca,33,65),(0x8807703edf48d26bce0,34,40),(0x2a3e8f98ecafd2ef8418,34,45),(0x22e568bec58389e2fc64,35,35),(0x3c87bd037fce0dcdb92,35,40),(0x4643fcf6de62d72f5a6c,35,45),(0x51e2cc7bf0c3b5f9d1fc,35,46),(0x2e67e1d0665c3b77ae2,35,62),(0x2d8b124398f11329e608,36,53),(0x50af63c88c5a893b6e,39,51),(0x31e89c3dd8000f09788,39,53),(0x2a9347caea4a51b0ebd,39,60),(0x14033255b63da291787,39,63),(0x161830b5f5b4c85c142,40,53),(0xa8a12f5a0b9df6695,40,60),(0x99e4c127c057a6d8a6,41,60),(0x454e749a7f9665a4402,41,65),(0x242f73d582ae1756a74,42,64),(0x40b8c2ddd7f06390ae0a,44,44),(0x8f1315cba8dbc9edea0,44,51),(0x6143d9f12c7e63a166b0,44,63),(0x7932fdab9ff54fa3d7e,44,64),(0x17f20f977d4958d56bdf,44,66),(0x5e572ca7126604c228fa,45,53),(0x12b7712fe90ff366fd8f,46,47),(0x11e6f9ce5a000862a999,46,64),(0xcacd659bd2f6a78c554,47,47),(0x318f7b889f64e1db0493,47,55),(0x20a8ad82af2f6f789c0d,47,66),(0x8dd0d8cfecfa9a65435,48,54),(0x2794541d2054824ad84f,51,54),(0x2e0cbc81f1d6f73dd5ef,51,59),(0xeed9365b185b58a6452,53,54),(0xa3de874e932e7666603,53,61),(0x1f9b82abd9a4117fa0f8,54,60),(0x1c959accc9e9bcda66c6,54,63),(0x3f4816a787e2f1fefefb,55,55),(0x1321eb6f3a45def1c456,55,66),(0x13e044937f598a75d224,57,61),(0x402456496f7ad9480167,58,58),(0x12a0322914c8cd952b9,59,63),(0x235c4a8d6a71d47c2fd8,59,66),(0x3a66cf743b0505fa986,62,63),(0x47cce2f7248aca906e8e,62,64),(0x3b3934d4197aabeef4,63,63),(0x2fdb6350ddc294fec2a9,63,64),(0x63873b1e7075bc16e09,64,64),(0xb364588e571f55b84d7,65,65)]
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
theorem conclusion : AffineWireTree.Solves t17926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17926

namespace W113Vega13.C00.N17928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xa363d4d490d06a202926,0x21011000011,[.raw 2 0x3f75ff5 25 0x142013f013d0605410f3c0a33052c0221021a060f0a0c1911]⟩,⟨2,0x859edf934359878ac74a,0x12011000011,[.raw 2 0x3df5ff5 27 0x142013f013d060f41053c0535052c0221021a02180211020e1413]⟩,⟨2,0x29a500c31dcda8e0c412,0x11012000011,[.raw 2 0x3d77ff5 14 0x142013f013d06012c020c020306]⟩,⟨2,0x7494322bdb9279f97556,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xfc036b5198cb2fe5fd6,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xf62933e36a962330090,0x1100102111100,[.raw 2 0x17df55f 14 0x12c020c0203060142013f013d06]⟩,⟨2,0x27b5745cd4ec53110100,0x1001210111000,[.raw 2 0x1f7757f 14 0x141013b01390601400132012c06]⟩,⟨2,0x59b530db4f1a0369ab8,0x1102100111100,[.raw 2 0x17df55f 27 0xf41053c0535052c0221021a02180211020e14130142013f013d06]⟩,⟨2,0x86c273c8e79f6c527120,0x110201001011,[.raw 2 0x35fdf75 19 0x140020541053d053b1e321e2c012916183c0f]⟩,⟨2,0x4971bbc3a48a1afb236,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x2396bc37f3a1d5eafeac,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x27deb7b0cb424909577e,0x1001210110100,[.raw 2 0x1f775df 19 0x541053d053b1e321e2c012916183c0f014002]⟩,⟨2,0x4356ed488dac6732604,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013e013a0132020308]⟩,⟨2,0x7527b2ae412b7a43214,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013e013a0132022402030a]⟩,⟨2,0xf7cbec4d732fd972f38,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x237956fede302ca84610,0x1112001000011,[.raw 2 0x15fdff5 27 0x13f0205420a39053605350a340a2e02210220021d0c18020f2317]⟩,⟨2,0x31169ff3747dad0fb564,0x2110111100,[.raw 2 0x3fd755f 27 0x5420a39053605350a340a2e02210220021d0c18020f2317013f02]⟩,⟨2,0x59d4b72f1820451c972,0x20110111100,[.raw 2 0x3fd755f 21 0x542053d0a39053705330221021a060f1411013f02]⟩,⟨2,0x1a55be09aaf5c74641c8,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d020141013b013906]⟩,⟨2,0x41492424e6576aabd32,0x110201000111,[.raw 2 0x35fdfd5 14 0x1400132012c060141013b013906]⟩,⟨2,0x5387606d8a6f9eb39b1e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x5404f211c7d5251942ba,0x20110101100,[.raw 2 0x3fd775f 23 0x1390205410f3f0a33052c0221021a020f040d0a0c1913]⟩,⟨2,0x16af2dbe6fd46d5be960,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x1318c4ab52bf91cf1e06,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x141481afa395ee9c276,0x1001010210011,[.raw 2 0x1f77df5 14 0x13b022204013f0139012c020308]⟩,⟨2,0x4af0697e34d3b232e650,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013e013b013a06]⟩,⟨2,0x29d6de58a3bfcc6d17a4,0x110101201100,[.raw 2 0x35ddf5f 14 0x13f0139012c020308013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17928.length) := [(0x11847aa34407dd525fef4,13,58),(0x79b5d928b1352db2dbfe,13,59),(0x59b1db587a9fda8c5d8c,14,62),(0x5cba7105c02bd7a561d4,15,36),(0x33ab43a705293e260ada,15,58),(0xd451e9577845ad7ed2e,16,45),(0xcbee4c670b10b33df08,16,46),(0x518c447568cf6a2c0ee,16,66),(0x9efce1749a9decd5dba0,17,44),(0xe97255a1e5ef8d9a0b58,18,35),(0x4b37c9f759e0539244a2,18,51),(0x10f8088391d2d62e03bf8,18,65),(0x8bcf86fbdb4c816f3cc2,21,64),(0x1332bb2249e7ebb980800,22,36),(0xe1eb86df573dc35910d2,22,45),(0x23214bbdbe52ac7d34ea8,23,35),(0x2aa3f0aa18f82621c956,24,62),(0xfbeac87a526e87a0b442,25,60),(0x208cb3ed59da22fa3710,25,63),(0x28545b49a01fbcd6e2b5c,26,35),(0x375a858e6c839cd8f4d2,26,45),(0x1bd66ab84d6da17c14170,28,36),(0x9ef81cecd93bc38fc75c,28,64),(0x4b14170d158cb7923c2c,29,45),(0x3a599b81485bad6ff0b6,30,46),(0xdb984eb87c35260acb04,30,60),(0x26ac30b624327c3f90670,31,35),(0x65e40e65634441e954e8,31,60),(0x202bd5dc1d1572631396,31,65),(0x4af13efa2cd04aa8f96e,32,47),(0x2e659797de90e0912dba,32,64),(0x4c917003f18c7aaabdca0,33,36),(0x1e2f1d6f85e4464e0de66,33,44),(0x12abb2595f800588d7384,33,64),(0xd5664aa6870b603fbea,35,42),(0xb06a0899dd48b2583f4,36,38),(0x43646ff8088dae9f518,36,40),(0x1b3bdb13841fe4a45744,36,41),(0x76160c5693231028d42,38,60),(0x751624efa08720943cb,39,46),(0x3c725e7b676441eb1be,39,47),(0x1777a8437f976f40b149,39,53),(0x124caf0a12d8d9d13431,39,63),(0x682ed9e5e2fc3bcd2c3,39,64),(0x1fdffa638faa94481ae4,40,53),(0x22ae7b7d9c1ebfda7e8fa,44,63),(0x58d0e1d139f0fa8cd638d,45,48),(0x9e927a11184c0e2f6a1e,45,53),(0x1dc45f0e245576e4aaf09,46,54),(0x834dfbca1a010eddf516,46,62),(0x271bcf4cb659ee7771dc,47,62),(0x39dd6c6de871a45b5fea6,51,59),(0x29803b20f958f721b339c,51,63),(0x32fe457a852854605c23a,51,64),(0x131e25504b232e155f70,53,54),(0x1a271194d1b2fe8620990,53,61),(0x6071b73cb4a9401746f8e,53,66),(0x420b7ba12c9a1ff77c9f0,55,55),(0x8d735ed20a4f5d2e78de,55,63),(0x1e796a03681eb892e223,57,61),(0x58200422105853a7f783,59,65),(0x12da807f8ecb07aaf1943,61,61),(0x78b5039b10040d09142c,62,62),(0xab5e988b4c9eebe18322,63,63),(0x51685125ad426f03bb24b,65,66)]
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
theorem conclusion : AffineWireTree.Solves t17928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17928

namespace W113Vega13.C00.N17930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x13ba02460fcb5e076a,0x110201001110,[.raw 2 0x35fdf57 38 0x1430201e142323e02c53d02de3b04a63802de364b32642e0129092802ac2428181e0f05d51b]⟩,⟨2,0x21dd3756119e848226e,0x110101001120,[.raw 2 0x35ddf5f 8 0x14302013b022204]⟩,⟨2,0x33e01c1067acc11fc8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0x89bc89da597afc2ff4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x219c341827be644b278,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b020141013a0135012f012c0a]⟩,⟨2,0x561f0d87c0387dc2fa,0x1001210110001,[.raw 2 0x1f775fd 38 0x1e142323e02c53d02de3b04a63802de364b32642e0129092802ac2428181e0f05d51b014302]⟩,⟨2,0xb3a9f003ec54c0a190,0x1001120111000,[.raw 2 0x1f5f57f 10 0x141013b013906012d02]⟩,⟨2,0x1d465c6c1ce9627784,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xd93a54f600af0a4480,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b022204014302]⟩,⟨2,0x12101a2d4265a7ee994,0x110201001011,[.raw 2 0x35fdf75 19 0x140020542053b05351432192c01291618370f]⟩,⟨2,0xc87ae71628e5103ca4,0x1001210110100,[.raw 2 0x1f775df 19 0x542053b05351432192c01291618370f014002]⟩,⟨2,0x2303402609715f6b9a,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x807eb36712ea1073d8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xed961f7cb58053ae6,0x112101010001,[.raw 2 0x35dddfd 32 0x23421e417d3a413705365a35192c0128161d0c180c12180e0c0d01b41b012f02]⟩,⟨2,0x72f1722ca01f87416,0x1112001000011,[.raw 2 0x15fdff5 25 0x13f020f390a3605350a34052e02210220021d021a0c182315]⟩,⟨2,0x1263e619cc7c7eb556,0x1121001000011,[.raw 2 0x177dff5 21 0x13f020f3905360a330a240220021a0218040f1411]⟩,⟨2,0x73386ffa002f20f2d6,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x161d93c99305b34928e,0x20110101100,[.raw 2 0x3fd775f 23 0x13902054205410a3f053b053302210220021a040d1413]⟩,⟨2,0xde6a90e8837fc990a,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013c013b013906]⟩,⟨2,0xc08ac4915005bf66c,0x201011010011,[.raw 2 0x3f75df5 6 0x13602013c02]⟩,⟨2,0x22fa6497bdac80a3e4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x25e1d8d4cc0d53f3c2,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0xd680690cacc5700408,0x110120101100,[.raw 2 0x35df75f 8 0x139020b04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17930.length) := [(0x2c2dce985c83f60a112,13,59),(0x2236c83e500c1c949d0,13,63),(0x2db7b57a62d6ddd9658,14,53),(0x5433f4411fb6336ccc,14,54),(0x3e233d800b4e6d9864e,14,65),(0xc93ca9d81bea51cd54,15,24),(0x3a4987967f69b8201a,15,46),(0x13e07cb6766f906686c,15,53),(0xc08abea4a36f8e03c0,16,45),(0x226941bc8025a62230,16,53),(0x3048c4176d6d02ea1e2,16,58),(0x493ed04bd2974c0c01c,17,36),(0x16b3be93196e1ee3154,17,54),(0x3d05962f59ecce1de8,17,64),(0x457bef4652143860a0a,17,65),(0x2b0a518c1fb731b71a4,18,36),(0x26a0a6e6f988b2581cc,18,54),(0x136a3eb9f84414d8312,21,54),(0x5b66dd240ebe7329d98,23,35),(0xaaa8d454c2448e9f4e,23,66),(0x24a0bdc0221792c6ea8,24,35),(0x476efcf4f14e96de0de,24,65),(0x22de48fb2967c1cab56,24,66),(0x145ab2fada274282c84,25,35),(0x4ca6aad0128282b60e6,25,53),(0x4aad181ee133441c20,25,61),(0x1e713b012a96fa8265e,25,66),(0x1308e1595cd70aa3c20,26,35),(0xa16e6ee09d56a2d14c,26,54),(0x17f2c7ef37c8b3486aa,29,58),(0x50f46f7a8ba2dd522c,31,35),(0x5bbd3e2cd4cbf1869fa,31,53),(0x1a19caa2f5ed034d4f4,31,58),(0xe6da88994a7d30f268,31,65),(0xd5ae79bd3628fa313c,31,66),(0x15e9af8fcb0d6a105a0,32,36),(0x1363706fb465743f860,32,46),(0x247e6d3ce339e3f7146,32,53),(0x1ce443627d25d11f912,32,64),(0x20fd281df26978ac6ba,33,58),(0x4e99ee4b712fc4078e6,33,66),(0x623519b365fe1bf8a8c,34,45),(0xdcf4e02d7cdb768c92,35,41),(0x116775a1a39661f4a8a,35,54),(0x3174d8547f115a1672,38,53),(0x507c2a628c84ca934a,39,61),(0x2547e497060e4a1ee5,39,66),(0x4484efdd55202d8d9d,40,58),(0x12faf476a201cbaf0e,40,59),(0x3ca6b5eb689031eda5,40,61),(0x9c9150f47c7891b05,41,58),(0x209e425a7e949d89d4,41,66),(0x119c53eb32a20ee07b,42,66),(0x611dfa18fddd00852f1,43,61),(0x1ab4598a3c1cf6f229,43,63),(0x2c835a04e2fd813d2af,44,44),(0x5a6491aec8cc678713f,45,62),(0xd15c85a2fbc0f08d69,46,67),(0x84ef99810c09ce54713,47,62),(0x205cc71a4473f85d052,48,59),(0xf3381255750cbf85fa5,51,59),(0x1a07754ce10572278cb,53,60),(0x89d221542b3f599e5da,55,55),(0x2b706016a56f416f906,55,64),(0x551195c8299476ea111,55,67),(0x177a0fc5437bee6c45d,56,58),(0x535cce51044eec9244b,59,66),(0x105c87b8112737cc54ef,64,67),(0x1df235fe87b058cf245,67,67)]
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
theorem conclusion : AffineWireTree.Solves t17930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17930

namespace W113Vega13.C00.N17931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x14553ec5626e9de66b5d70860,0x1001010110002,[.raw 2 0x1f775ff 8 0x143020140020204]⟩,⟨2,0xae372376f69a4e0fde5f20a8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a012f012c06]⟩,⟨2,0xbe3380824b602913ad5a9f18,0x1001010210001,[.raw 2 0x1f77dfd 30 0x14302414269402833782f192e02271a213a20261e041906151613028919]⟩,⟨2,0x85940c743e9d897e000e65ac,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b020141013a0135012f012c0a]⟩,⟨2,0x42b8ec44d4d322e74e7601aa,0x1001210110100,[.raw 2 0x1f775df 26 0x5430a42053e0a3d0f3b69326e2c0429041d5e1801f015014002]⟩,⟨2,0x7311157379be2eebafe58920,0x110121010001,[.raw 2 0x35dddfd 17 0x142013d013b023a01360207020d012f02]⟩,⟨2,0x6264ef4e57a4b33698ca2040,0x1002010101110,[.raw 2 0x1ff7757 29 0x12f020f430f421441503a23372d350f2c0128161d06180411140e7819]⟩,⟨2,0x5bedb1eea9543c488b3f029a,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f0223437d421e40053d01eb3a0a33732e052d0f2c052936202e19028e19]⟩,⟨2,0x4d6c3915534f36342ab1c256,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x54dd975090427b71959c6e4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1cb8e522c1869e7c19062f50,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,0xb2bc38dd5834780c43a41f6,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,0x47b8400d43717197473e591e,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d020141013b013906]⟩,⟨2,0x4eb5c9aadc261693811e5f3e,0x110101001112,[.raw 2 0x35ddf57 8 0x140020204014302]⟩,⟨2,0x37827e26870e0c586e7b4bde,0x20110111100,[.raw 2 0x3fd755f 21 0xf3905360a330a240220021a0218040f1411013f02]⟩,⟨2,0x3ee18e2cb3ee5ea5381a8944,0x1121001000011,[.raw 2 0x177dff5 21 0x13f020f3905360a330a240220021a0218040f1411]⟩,⟨2,0xab7a082245d80b88471316a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xe3f06d61c50fa46ce2e95ac2,0x110201001011,[.raw 2 0x35fdf75 26 0x1400205430a42053e0a3d0f3b69326e2c0429041d5e1801f015]⟩,⟨2,0x684783b563126be7bfd5cd78,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013a012f012c06]⟩,⟨2,0x22dd7a0dcb278298b3569690,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c013b013906013002]⟩,⟨2,0x589f43456860b5485588fbc0,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013c013b013906]⟩,⟨2,0x6613b0d05bafa029b4caf43a,0x102100111100,[.raw 2 0x37df55f 14 0x141013a0135012f012c0a012b02]⟩,⟨2,0x93942ce3538092722dd773b0,0x1001012010011,[.raw 2 0x1f77df5 14 0x13b02013f013a0139012f012c0a]⟩,⟨2,0x27208e395b0ec34121c99d62,0x1201100111000,[.raw 2 0x1f5f57f 6 0x14102012d02]⟩,⟨2,0xa98fbd3184a9e68b27d59d1c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x4fc7afc54b8d995680b376c,0x110101201110,[.raw 2 0x35ddf57 30 0x414269402833782f192e02271a213a20261e041906151613028919014302]⟩,⟨2,0x6ef97b108990f92fd419134,0x1110100211100,[.raw 2 0x15dfd5f 31 0x54205410a3c053b053302210220021a040f1413014301400137012f012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17931.length) := [(0x21dfce082dcda2400772d3c,13,53),(0x10ea2c8bd34f8ce943f9a1070,13,63),(0x61d997232b26008729692d4e,14,45),(0x154d044acb737365cb4da69be,14,54),(0x7663ed2668922797a6af1c04,14,62),(0xb6602fcffe9e0c7d82867c34,15,18),(0xac55f0e187997dbe50964344,15,46),(0x65b47446e1d7e62a701852a8,15,60),(0x78706f0281c7b74963059f26,16,53),(0x816922dbfb25ce6205f88104,16,63),(0x9cb68292d3cb1989d0236ab0,17,47),(0x85f995315aac10c9edd71760,17,54),(0x106c61e67ebda9cd39e7452ec,17,59),(0x705780da62430b5c7fcf1764,17,62),(0x2e57e7fd12c24cf24c3660fa2,17,65),(0xa189168cb3f8035084446892,18,54),(0x60139d86931330fdc08da694,22,54),(0x1521dbc36d540b5e8bf7adea6,22,59),(0x558ca90f9d9e0ba80966720c,22,67),(0x71ab76b3a27e53d998d23a7e,23,65),(0x98868b75066d012901bbdd52,24,47),(0x255f34f06329bc2fa31a38baa,24,66),(0xec73981b60a8747ed0b238de,25,53),(0x8d7e27cd9ddb29ecbe50f240,25,66),(0x2399bee3b9f0973135f227100,25,67),(0x8354176da73f1c25aca2dbf0,26,47),(0x7fe40b04522b3164ae14c6e,26,65),(0x6d366113178eda32336d11c4,26,66),(0xa22b58f72b4d5409af98d84,26,67),(0x6dfc097bd5455ff70e97f616,28,54),(0x1e3aaed375a1c9c38e6857050,29,44),(0xd810b36970558cfb290dd720,29,59),(0x1cd222bfdc853c476cae63624,29,64),(0x152c2dce4b48280420e0e5bac,31,53),(0x21771e0fd32607404c3cf6312,31,64),(0x13f9a64999db25a471c6911b2,31,66),(0x159902c8fa21e402025c0cf0,32,32),(0x3bc16d199c7d0a1da051c6f96,32,44),(0x2575f580ec94ee9d21b89b49e,33,58),(0xc536c988f8f4e8724194b0d2,33,63),(0x17d4aca70dfc305a9e951c652,33,66),(0x2116881eb6f76451c3053b0a,35,40),(0x222d9e065db6b09acc516bd2,36,38),(0x695565fcacb84cc1dcbbe3c,36,42),(0x39caf2078cf827bbaa085cd,38,51),(0x64ff6d81ac402a01d857ec4c,38,64),(0x362bd9f2bc87e5761023a07f,39,47),(0x18a8359324ebc9aa8bf2570,39,53),(0x10fbc4d68f32f74b1a318bd1,39,54),(0x66c772800d2fe499836c25f7,39,61),(0x1da0e5ef450715272d407af4,40,53),(0x5d45a9958ab5adc847613df,40,57),(0xd7f0ab24811323ea00a096a,40,58),(0x3d9663bb36a5ab5fd3f7a68d,40,61),(0x5eba2164f673f5057d64ca0,40,64),(0x71a2e3743c4bf6cbeee9f372,40,67),(0x35c3537576e643b0b69d9a7d,41,63),(0x43810fb7a4b5dd94cd746dc8,42,59),(0xefd2394fb0d8a7d67fcee8f,42,66),(0x1e33cc0f984af04da7f49062e,46,62),(0x2f1006b02c903244baa061b5a,51,55),(0x3e14d88e088cd6b70c93189bc,55,55),(0x46e551e21e09ca94f5b64e190,59,63),(0x1388418a1efd6aea570b562c1,61,61),(0x182336e950d54dc8e46c3947,67,67)]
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
theorem conclusion : AffineWireTree.Solves t17931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17931

namespace W113Vega13.C00.N17936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c713,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f013c013b060143020b04]⟩,⟨2,39110,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f013c013b06013002]⟩,⟨2,49783,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,36435,0x11021000011,[.raw 2 0x3d7dff5 12 0x14302013f013c013b020b08]⟩,⟨2,10743,0x11012000011,[.raw 2 0x3d77ff5 14 0x14302013c013b013a012f012c0a]⟩,⟨2,0x28803,0x21011000011,[.raw 2 0x3f75ff5 8 0x14302013c020404]⟩,⟨2,0x236c3,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,23654,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,50691,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,69791,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,92487,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,44606,0x1102111000,[.raw 2 0x3f5f57f 14 0x13a0137012f06013c013b012d06]⟩,⟨2,43249,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,15241,0x110210001111,[.raw 2 0x35f7f55 18 0x13a0135012f0224020b0a013c013b013706]⟩,⟨2,7928,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040140013c013406]⟩,⟨2,53489,0x110101201100,[.raw 2 0x35ddf5f 12 0x140013c013406013b022204]⟩,⟨2,35311,0x110110200110,[.raw 2 0x35d7fd7 19 0xa3d05360530052e052c021d0810140f014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17936.length) := [(1406,0,0),(5598,0,1),(6206,0,2),(4114,0,3),(4051,0,4),(3221,0,5),(4084,0,6),(5080,0,7),(4233,0,8),(2757,0,9),(3372,0,10),(4330,0,11),(2874,0,12),(1781,1,1),(3234,1,2),(4960,1,3),(4369,1,4),(3581,1,5),(4542,1,6),(3452,1,7),(3087,1,8),(4231,1,9),(4382,1,10),(4938,1,11),(5956,1,12),(1171,2,2),(5244,2,3),(4533,2,4),(3238,2,5),(4292,2,6),(3200,2,7),(2674,2,8),(4861,2,9),(5012,2,10),(4518,2,11),(7224,2,12),(2166,3,3),(4009,3,4),(2474,3,5),(3636,3,6),(5746,3,7),(4278,3,8),(2197,3,9),(4824,3,10),(5232,3,11),(0x9a6be,3,12),(0x2f8a3c,3,60),(0x6215f,3,63),(0xb5c13,3,64),(3027,4,4),(3313,4,5),(3587,4,6),(4757,4,7),(4525,4,8),(3078,4,9),(2607,4,10),(5049,4,11),(5531,4,12),(2547,5,5),(4129,5,6),(3124,5,7),(5329,5,8),(4440,5,9),(3825,5,10),(3199,5,11),(2722,5,12),(2348,6,6),(3758,6,7),(3717,6,8),(4053,6,9),(3582,6,10),(4494,6,11),(4844,6,12),(1965,7,7),(3369,7,8),(4302,7,9),(4970,7,10),(4022,7,11),(4844,7,12),(2155,8,8),(5150,8,9),(2821,8,10),(3985,8,11),(4674,8,12),(1570,9,9),(4299,9,10),(3591,9,11),(1269,9,12),(2808,10,10),(2758,10,11),(2154,10,12),(2287,11,11),(6008,11,12),(0x518da,11,60),(2201,12,12),(80379,12,36),(0xf360f,12,60),(0xa0a1a,18,35),(0x155ee5,24,35),(0x198d5a,24,36),(0x295bc,26,36),(74473,26,64),(0x1cdee,31,35),(0xb6185,33,36),(0x27dbe,33,59),(0x26117,33,62),(4633,33,63),(0x16cd26,34,63),(0xc55db,35,53),(80953,35,58),(0x1c2e08,35,60),(0x89762,35,64),(0x188bb3,36,44),(0xae158,36,48),(0x164e17,36,50),(0x2b2cd5,36,51),(0x440300,36,60),(0xe7ab4,36,62),(0x15b399,36,63),(20676,38,60),(2324,39,60),(27045,40,46),(1816,40,51),(0x1b34c,44,51),(78617,44,58),(0x63551,44,60),(0xbb1ed,45,60),(0x1ddb9,46,54),(0x36c36,46,59),(0x1995c,46,61),(0x53c33,46,62),(0x11f9f1,47,53),(0x4fa95,47,54),(0x2e869,47,59),(0x56ad1,47,61),(0x104e8f,47,62),(32285,51,54),(0xdc36c,51,62),(54,51,64),(0x6370d,51,65),(0x4e7c4,53,62),(0x5368c,53,64),(0x578a1,54,60),(0x4ef28,55,65),(0x42b67,56,63),(0x3b388,58,60),(0x52b16,58,63),(0x15c7bb,58,64),(0x332e5,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37357,![0,1,2,1,4,-2,0,1,-1,-2,-1,1,3]),(95,![2,-7,-21,-7,-40,24,4,-13,6,22,7,-10,-30]),(92,![38,-26,-15,5,-1,11,-35,40,-13,-11,13,7,-3]),(73,![1,-16,-19,-29,26,26,-10,-9,33,-2,-40,16,4]),(12,![19,12,-25,-40,-20,-27,4,-7,21,-8,30,4,37]),(321,![10,-22,-34,40,19,-1,4,-23,3,21,2,-34,33]),(603,![30,3,2,14,20,-32,-29,40,-7,-25,17,9,37]),(24,![7,25,4,11,-1,-8,35,-18,-4,-2,-24,40,27]),(1491,![2,23,19,-40,-40,-12,7,6,-19,-9,36,11,-7]),(409,![27,20,19,16,14,-28,-1,20,-9,-25,-13,40,31]),(206,![14,-12,-8,39,-2,-3,-26,30,-9,-2,21,1,-40]),(22695,![3,-2,-4,2,0,1,0,-2,-2,3,1,1,3]),(184,![33,-22,-40,17,-3,12,1,-20,-22,33,8,14,34]),(48,![14,4,21,-40,-36,15,-5,10,-39,2,21,18,-8]),(616,![31,-36,-25,-40,27,-12,18,-23,31,-37,23,37,-34])]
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
theorem conclusion : AffineWireTree.Solves t17936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17936

namespace W113Vega13.C00.N17937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x2d90d6619d42689ab9e2,0x1100100121100,[.raw 2 0x17df75f 26 0x14302324219400f3f0f391935413302290126040f0c0d018215]⟩,⟨2,0x194637f03581cba36668,0x1100100111200,[.raw 2 0x17df57f 36 0x1430201af4201c84104bf40193704bf3501af3308270726018c1b3c1546110a0e0a9419]⟩,⟨2,0x1de4a70f6025f9d07898,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f013c013b06013002]⟩,⟨2,0x85f32e3ddb7ef260d6,0x2100100111100,[.raw 2 0x37df55f 6 0x14302012b02]⟩,⟨2,0x342d9bf1420b52cc9c26,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,0x8398cf6dc2c6366439e,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x3965a8fd88aa6ee15892,0x10110201100,[.raw 2 0x3dd7f5f 12 0x139020141013e0130022408]⟩,⟨2,0x4fe8a17ab6b49b8e3a7c,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,0xb8e726a79d50de253f0,0x1102111000,[.raw 2 0x3f5f57f 14 0x13a0137012f06013c013b012d06]⟩,⟨2,0x18b3bab8f9ee25afece2,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x814ae1676575fd3fce2,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013c013b012e06]⟩,⟨2,0x152845e1227e6e915d84,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x262b4b46ef5f50f71260,0x1001010120110,[.raw 2 0x1f777d7 29 0xf430540053f143e053d0a3b1933052f021904180210020f1e19013a02]⟩,⟨2,0x141fe4da678ba0531b66,0x120100111100,[.raw 2 0x37df55f 10 0x13f013c013006012b02]⟩,⟨2,0x251cf9519abbabc30cca,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1430135013106012d02]⟩,⟨2,0x2160047f5d8e613ab4a,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13c013b013706013a012f012d06]⟩,⟨2,0x10200da0fb019f34db2a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x327687ce8b607cde406,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c013b012e06013a02]⟩,⟨2,0xe48caa25758536b6254,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f02013a01370132020b08]⟩,⟨2,0x153cb060fa2359405526,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x256e6eb414123531585a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1f687965d0f7a5936d68,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014302]⟩,⟨2,0xda66b95561854ba3cbe,0x11011000211,[.raw 2 0x3d75ff5 36 0x1af4201c84104bf40193704bf3501af3308270726018c1b3c1546110a0e0a9419014302]⟩,⟨2,0x437628e8d51aa8801ae6,0x11211000011,[.raw 2 0x3d75ff5 31 0x1942323a1938323719366435192e4b2b0128042701c8240a1d019619014302]⟩,⟨2,0x2268d95971edc29219c4,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x3433da190124ba818f60,0x1110010201111,[.raw 2 0x15f7f55 16 0x13c013b013a012f012d02220c013702]⟩,⟨2,0x1404257cf5259e604de2,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013f013c012b06]⟩,⟨2,0x603df93a30b4938d508,0x111001020011,[.raw 2 0x357dff5 10 0x13002013f013c013b06]⟩,⟨2,0xfb3b8c56c10912bf426,0x1001001211001,[.raw 2 0x1f7dd7d 19 0x141020a3d05360530052e052c021d0810140f]⟩,⟨2,0x2514390fb80ed6c286a6,0x1001001111002,[.raw 2 0x1f7d57f 10 0x1410201350224020b06]⟩,⟨2,0x856a44a338be0962034,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040140013c013406]⟩,⟨2,0xbe80eb6f371d551920a,0x110110000112,[.raw 2 0x35d7fd7 10 0x1350224020b06014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17937.length) := [(0x6c42d307f1b43e4182e6,13,50),(0x50fbcc5645ee956b6564,13,53),(0x81e2bf2fb0ae83d2ab96,13,66),(0xa437b31e8c113d5b80d2,14,64),(0x1b1127809f1b4109dd33c,15,36),(0x63ba625cea046b2cdd82,15,66),(0x541cd22cac3926813334,15,67),(0x18ca587fab57ce0d13198,16,53),(0x83539728780c8a02157a,17,67),(0x8fe487300875b26a1416,18,51),(0x15bfc7821c3bf1dcdbc0,18,64),(0xb8498ac5c959934c2d8c,20,36),(0x77495f6c16da0cf82198,22,66),(0x30c97dbe411a756064d68,24,35),(0xe7c6e98f3362bd612bc,24,36),(0x9c9b1788e9b15bfcc97e,25,47),(0x685c29c4cfd0492a8a22,25,53),(0xf2c815598d8e4d21947a,25,56),(0xfc766f580ca2bce546,25,66),(0x46765f2630f08da3a502,26,47),(0x753b73a0442f3303bbc6,29,54),(0x27bcfb273493dd23c6e6,29,62),(0xe14d2bd6e89ff4e44220,31,51),(0x1a50fc780f389518e784,31,55),(0x2888ba8af680dbd7b3e4,31,64),(0x1703afc2317b140cd2844,32,36),(0x153541849a412817a0ffc,33,36),(0x20a6c390b6fdd5af6ff4,33,64),(0x9648732f615f86d3a88,34,40),(0x313d9128d25fc3a36978,35,40),(0x3f7671e5ceebed1db70,36,38),(0x1abaa718a517c2fd9190,38,47),(0x26a170d48f838368435,38,66),(0xd65f65b51bbd63b7b42,39,47),(0x472d376e1a274a16b1d,39,53),(0x1492fb6c95bc9ad90fc,39,55),(0x89ed3ecd2158aa9fc9a,39,60),(0x898d6ecc9fdd39e6d97,40,53),(0x23a430adfc8974cb6513,40,58),(0x264b6b89b68be984d9a,40,61),(0x5682d157d6b4d86b145,40,66),(0x629f8661cd216b4ec7e,41,53),(0x9fa7f3d05d30d1fe44,41,66),(0x124ce7d33971b55233f1,42,64),(0x4552a57ba6a63f538a0a,43,43),(0x4d88bcaca689722a5fd,43,50),(0x577baa1b00887e5e5d9f,43,51),(0xdad68ded438bdd9553f1,46,46),(0xa25a5267e0a179819eff,46,55),(0x58ae37db398dfc6bea2b,46,62),(0x1213225900c4d173d633,48,54),(0x26e6316b7eb16648d178,54,54),(0x10b30b6c8406c4246ccbf,54,62),(0x30b57ee150e9be064ab01,55,55),(0x13d666aacff991495fcf9,56,61),(0x74c3cd62310ef7ca77c3,57,57),(0x11040ed8c499e314a3e83,57,61),(0x98b9786fabcfd2611f1f,59,59),(0x14a3ea38357f743a0b39,65,65),(0x159a259f069dc4dbca4eb,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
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
theorem conclusion : AffineWireTree.Solves t17937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17937

namespace W113Vega13.C00.N17939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,79731,0x11021000011,[.raw 2 0x3d7dff5 12 0x14302013f013c013b020b08]⟩,⟨2,0x27168,0x21011000011,[.raw 2 0x3f75ff5 8 0x14302013c020404]⟩,⟨2,78197,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f013c013b060143020b04]⟩,⟨2,41118,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f013c013b06013002]⟩,⟨2,0x1949c,0x1102111000,[.raw 2 0x3f5f57f 14 0x13a0137012f06013c013b012d06]⟩,⟨2,46500,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,25495,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,85273,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,25899,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,21600,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13902014201410136020108]⟩,⟨2,18558,0x110210001111,[.raw 2 0x35f7f55 21 0x13a0135012f0224020b0a0142013b013701310209]⟩,⟨2,3316,0x2001010101110,[.raw 2 0x3f77757 10 0x12f020142013b013a06]⟩,⟨2,50423,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,68437,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,14370,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,61686,0x1001010120110,[.raw 2 0x1f777d7 19 0x142013f013e013b0133012f0204020f013a02]⟩,⟨2,35393,0x110110200110,[.raw 2 0x35d7fd7 19 0xa3d05360530052e052c021d0810140f014102]⟩,⟨2,22169,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040140013c013406]⟩,⟨2,551,0x110110000112,[.raw 2 0x35d7fd7 10 0x1350224020b06014102]⟩,⟨2,14183,0x10110201110,[.raw 2 0x3dd7f57 12 0x13902010401420141013606]⟩,⟨2,43418,0x110101201100,[.raw 2 0x35ddf5f 12 0x140013c013406013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17939.length) := [(2528,0,0),(5570,0,1),(5824,0,2),(5443,0,3),(6254,0,4),(4790,0,5),(5431,0,6),(5191,0,7),(5293,0,8),(4465,0,9),(4491,0,10),(5641,0,11),(6146,0,12),(2814,1,1),(5720,1,2),(5063,1,3),(4388,1,4),(4916,1,5),(5891,1,6),(5179,1,7),(5251,1,8),(5097,1,9),(4673,1,10),(5827,1,11),(5230,1,12),(2775,2,2),(5217,2,3),(4112,2,4),(4735,2,5),(5599,2,6),(5509,2,7),(5172,2,8),(5045,2,9),(5137,2,10),(6083,2,11),(5178,2,12),(2744,3,3),(5569,3,4),(5032,3,5),(4732,3,6),(5528,3,7),(5157,3,8),(4876,3,9),(5358,3,10),(5326,3,11),(5467,3,12),(0x94b46,3,54),(2371,4,4),(5469,4,5),(3751,4,6),(6247,4,7),(5238,4,8),(5671,4,9),(5823,4,10),(5639,4,11),(5130,4,12),(0x126498,4,36),(2683,5,5),(4747,5,6),(5076,5,7),(4911,5,8),(5462,5,9),(6009,5,10),(4375,5,11),(4821,5,12),(2929,6,6),(5164,6,7),(4797,6,8),(5325,6,9),(5780,6,10),(5448,6,11),(4621,6,12),(2629,7,7),(5525,7,8),(4654,7,9),(4276,7,10),(5624,7,11),(6059,7,12),(0x3f6e2,7,47),(2439,8,8),(5070,8,9),(5899,8,10),(5113,8,11),(5226,8,12),(2702,9,9),(5343,9,10),(4373,9,11),(4935,9,12),(1966,10,10),(4620,10,11),(4997,10,12),(3126,11,11),(6251,11,12),(2933,12,12),(18688,13,64),(0x27b6b,14,47),(79126,14,66),(73211,15,47),(1343,15,66),(0xa621e,18,35),(3029,21,66),(0x128697,24,35),(0x1ccde6,24,36),(13599,26,36),(0x1d327,26,47),(0x20a9a,30,66),(0x337aa,31,35),(4832,31,47),(58771,32,66),(0xfb868,33,36),(0x2a9e7,33,54),(0x372f0,33,59),(0x6d640,33,66),(0x1b4fdd,34,63),(0xccbef,35,53),(0x1d14ad,35,60),(0x1b6d8b,36,48),(0x6eb13,36,50),(0x10d2a3,36,53),(0x37c52,36,62),(0x192989,36,66),(19025,40,46),(4607,40,53),(10631,41,66),(80283,43,66),(17744,44,51),(0x1eced,45,64),(0x70506,46,54),(19505,46,63),(35172,47,47),(0xc4be0,47,53),(0xac78b,47,62),(0x223f7,47,64),(0x79fa4,48,64),(0x7721c,50,64),(0xbacf5,51,54),(0x2bd30,51,59),(48664,53,54),(0x2f897,53,59),(0x94726,53,62),(36448,53,65),(0x58489,55,65),(0x1be52,56,59),(0x38d36,56,63),(0x51fca,56,65),(67539,58,58),(0xab2e0,58,60),(0x6b2e5,59,60),(0x24768,59,65),(20489,62,64),(0x336a7,64,64),(0x54250,64,66),(27155,65,65),(0x42aa8,65,67),(37933,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80,![6,-13,-22,0,-40,23,6,-7,13,26,-6,-1,-29]),(378,![27,-27,-13,0,6,1,-40,27,-8,7,15,0,5]),(998,![22,4,15,11,32,-23,-21,28,-5,-26,-6,28,40]),(755,![12,10,-8,-3,-27,-13,-14,18,-16,4,40,6,-8]),(59,![2,-36,-29,6,26,19,-40,10,2,13,11,-21,-1]),(3164,![2,6,-15,-40,2,0,-2,-2,-10,30,-13,16,17])]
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
theorem conclusion : AffineWireTree.Solves t17939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17939

namespace W113Vega13.C00.N17940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1756deda541184337b90,0x1100100111200,[.raw 2 0x17df57f 34 0x1430205a3410ac64001af3608813503f4331b270d2602ca1b3c1a4618461113dd17]⟩,⟨2,0xaae49161f08697e4900,0x1100100121100,[.raw 2 0x17df75f 28 0x143023c3f0a390a3619355f330a2b012801270a1f0a19180d018217]⟩,⟨2,0x121fcc60492a683fe07c,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f013c013b06013002]⟩,⟨2,0x798cc6a8d771920b858,0x2100100111100,[.raw 2 0x37df55f 6 0x14302012b02]⟩,⟨2,0x27cb783df2a1ffd1ff60,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,0xafc6284950246acb604,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x1b8bef98446d18d943c,0x1102111000,[.raw 2 0x3f5f57f 14 0x13a0137012f06013c013b012d06]⟩,⟨2,0xfbb4c4acabbb21d1e60,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,0x1e18f5931e3506676c7c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13902014201410136020108]⟩,⟨2,0x36704881b3425d87a48,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x142013b013701310209013a012f012d06]⟩,⟨2,0xf00e94a36ac694b25b8,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x821491686fc00092a6c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6f7469b7fb50f203c4c,0x110101011002,[.raw 2 0x35ddd7f 15 0x13a020142013b012f012e0200020b]⟩,⟨2,0xd6afc57fd74b9870a5c,0x1002010101110,[.raw 2 0x1ff7757 27 0x12f020f421e3a0f37053614350534041d04180412040e040d2817]⟩,⟨2,0x2fb4dc751dde06bb8e0,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f0237420a3d783a322e052c022914231220021d161902137817]⟩,⟨2,0xec140b14a90131f1cb8,0x1001010120110,[.raw 2 0x1f777d7 29 0xa43054205400a3f143e0a3b1933052f021904180210020f1e19013a02]⟩,⟨2,0x11cde6c9189e9f78710c,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x199852f3004788b5f18,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x29dc552fc2aa2c94a20,0x120100111100,[.raw 2 0x37df55f 10 0x13f013c013006012b02]⟩,⟨2,0xbe3a597c8efa6d40bcc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1430135013106012d02]⟩,⟨2,0x156bdcc79bf7a7a65ce0,0x11011000211,[.raw 2 0x3d75ff5 34 0x5a3410ac64001af3608813503f4331b270d2602ca1b3c1a4618461113dd17014302]⟩,⟨2,0x11f1f4264624afa9a780,0x11011020011,[.raw 2 0x3d75ff5 28 0x3c3f0a390a3619355f330a2b012801270a1f0a19180d018217014302]⟩,⟨2,0x783eaad06470ab0c258,0x11211000011,[.raw 2 0x3d75ff5 29 0x143a05390a380f370f361935052f052e192b01273224021d2819014302]⟩,⟨2,0x4385411ea344dc5807c,0x110110200110,[.raw 2 0x35d7fd7 19 0xa3d05360530052e052c021d0810140f014102]⟩,⟨2,0xa44a255bb1245ccf230,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,0x1221e10049baa0860c64,0x1110010201111,[.raw 2 0x15f7f55 16 0x13c013b013a012f012d02220c013702]⟩,⟨2,0x2459883574403cd6fc8,0x110110000112,[.raw 2 0x35d7fd7 10 0x1350224020b06014102]⟩,⟨2,0x48daf712d341df77010,0x111001020011,[.raw 2 0x357dff5 10 0x13002013f013c013b06]⟩,⟨2,0x4a3a9e36f843ce57220,0x1121001010011,[.raw 2 0x177ddf5 10 0x13c013b013006013902]⟩,⟨2,0x33b8208b941b34b08dc,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040140013c013406]⟩,⟨2,0x11f341859a6b3ba4f538,0x1001001111002,[.raw 2 0x1f7d57f 10 0x1410201350224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17940.length) := [(0x115bd25c57794e659040,3,38),(0x20a10c9393268408404,13,53),(0x4c4e14fc32c5d3802268,14,64),(0xa52bfee30f9c9dba6e98,15,36),(0x3e026962829b39f1d868,15,59),(0xcb4c004556f89afd7748,16,53),(0xbd537989b194b69478,16,63),(0x1d1e054af0303aad55bc,18,51),(0x196b8217acb975f78948,18,55),(0x46195f335a7e97bdc8f8,20,36),(0x5cabbe95619b89d9d40,22,64),(0xa005f1533ea5228208c,23,47),(0x160373be06679c36cd858,24,35),(0xfe54deacba0f56cffb8,24,36),(0x4c183ba9e40d2553830,24,47),(0x1192971fb78c8486bc80,24,67),(0x2dad86ffb4250306fe08,25,47),(0x4a1881879417c1089ffc,25,53),(0x6feee158bd6bfe73c2e0,25,56),(0x198ba82b907597146890,26,47),(0x1aa5fa78c66027ccb088,26,59),(0x445fb649909de937b228,29,54),(0x10c15d7d1def56cf60d8,30,53),(0x58f2af0f838065c2c798,31,51),(0x2942563dbfba039da0e0,31,64),(0x59b196c6350aa1b126c,31,66),(0x2d7ee59646fb0642b81c,31,67),(0xc96e690808c60b1ac268,32,36),(0xa40697eaa37ba0e78398,33,36),(0x19437df36d6de0b660c8,35,40),(0xd4ac328584e9822a77c,35,53),(0x1f4a49c9436482b77c98,35,56),(0x4f1ca0bbfd295831c80,36,38),(0x11194cf348dcd85c2406,38,47),(0x97436bac7ccfce6494,39,47),(0x1a5c2de30bf135a06c,39,53),(0x348a896ea8db570c34,40,51),(0x983d969191afc20c59e,40,53),(0x12e3ac00d0f527502960,40,58),(0x582a0d01602d97d358a,40,63),(0x255e675f7ca322a95a,41,58),(0x68e5d32fea403fcaeca,42,64),(0x2fb10a324a2313d9d58f,43,43),(0x71304c42759911648084,43,51),(0x4e61769d810eaf03b22e,46,46),(0x66459119ea3bc2a6650,46,54),(0x5810a59700116accc68c,46,55),(0x8e9d630d75a6d3126c4,53,54),(0x9649db3c63153b5fc214,54,62),(0x52f28d07a8008abf98e,54,67),(0x14134ef1e1b55bac1baa6,55,55),(0x9d0cf698184bd6f9e6e2,55,66),(0x4badf3e6b46721cb46b4,56,61),(0x56823f58b7e7055973a,56,63),(0x38e1856ecf94f156fb03,57,57),(0x5bdd0d0396d9a0a3bcfe,57,61),(0x781b65aba025b339738f,59,59),(0x219cc61896529fead6f,63,63),(0x878d999d421d354b862,64,64),(0x3663a7b44f268c03c56c,64,65),(0x12126abd84f6301ad6bfc,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17940

namespace W113Vega13.C00.N17941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a2d3,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1bd54,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,36780,0x1000110121100,[.raw 2 0x1fd775f 8 0x13f020c04013002]⟩,⟨2,3404,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,48336,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,81783,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,66149,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,38034,0x1021010100110,[.raw 2 0x1f777d7 27 0x541193e1e3d233c37331932232f01260c190810020d5517013a02]⟩,⟨2,61574,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,86163,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013f013c013006]⟩,⟨2,40945,0x110210001111,[.raw 2 0x35f7f55 14 0x141013a012f0200080137020c04]⟩,⟨2,29023,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,18605,0x100102111100,[.raw 2 0x37df55f 10 0x13a012f012c06012b02]⟩,⟨2,18515,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,67616,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,54831,0x110101201100,[.raw 2 0x35ddf5f 12 0x140013c013406013b022204]⟩,⟨2,61483,0x110210001110,[.raw 2 0x35f7f57 14 0x141013a012f060138012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17941.length) := [(4399,0,0),(9441,0,1),(9178,0,2),(9604,0,3),(7977,0,4),(7480,0,5),(9530,0,6),(8664,0,7),(7920,0,8),(8769,0,9),(9449,0,10),(8556,0,11),(9729,0,12),(4281,1,1),(9129,1,2),(7973,1,3),(8864,1,4),(9191,1,5),(8723,1,6),(8795,1,7),(7469,1,8),(8228,1,9),(8704,1,10),(9861,1,11),(8726,1,12),(4378,2,2),(9398,2,3),(9029,2,4),(7271,2,5),(8116,2,6),(9386,2,7),(8875,2,8),(8831,2,9),(8607,2,10),(9030,2,11),(10407,2,12),(0x1c0ab2,2,65),(3633,3,3),(8523,3,4),(8981,3,5),(9270,3,6),(8488,3,7),(7925,3,8),(7537,3,9),(9401,3,10),(8260,3,11),(9043,3,12),(0x2e16f,3,47),(0x639fa,3,50),(0x198982,3,59),(0x10b8c1,3,63),(5013,4,4),(9103,4,5),(8701,4,6),(8525,4,7),(9157,4,8),(8204,4,9),(7178,4,10),(9471,4,11),(8550,4,12),(3697,5,5),(8002,5,6),(8301,5,7),(11685,5,8),(9775,5,9),(7769,5,10),(7646,5,11),(9877,5,12),(3792,6,6),(9538,6,7),(8536,6,8),(9197,6,9),(8929,6,10),(9494,6,11),(9727,6,12),(4235,7,7),(8391,7,8),(7997,7,9),(8955,7,10),(8052,7,11),(9053,7,12),(4074,8,8),(8107,8,9),(7895,8,10),(8732,8,11),(5015,8,12),(4180,9,9),(9012,9,10),(8561,9,11),(7556,9,12),(5221,10,10),(7799,10,11),(9190,10,12),(5294,11,11),(10803,11,12),(3737,12,12),(0x114ced,12,53),(29066,13,36),(0x9952f,14,65),(0x3d888,15,47),(92209,15,58),(33979,16,65),(0x9b752,18,35),(39229,22,58),(25718,22,65),(0x23f62f,24,35),(0x137e94,24,36),(18165,24,47),(57345,24,64),(0x38a3b,26,65),(37066,28,60),(0x43202,30,60),(0xc14f3,31,35),(0x2231b,31,65),(124,33,40),(29773,33,58),(0x1e6ab,33,59),(81721,33,63),(0x58f01,33,65),(0x8056c,34,60),(0x1f4971,35,46),(0x14d577,35,60),(43284,35,63),(0x33b752,35,64),(0x46e48,36,51),(0xc3d31,36,53),(0x1bd814,36,58),(13627,39,51),(7225,40,51),(34085,40,53),(256,40,64),(2417,45,53),(0x1b475,46,63),(0x7c8ae,46,65),(0x15786e,47,50),(0x3d28b,47,65),(92134,48,60),(0x1578fb,51,54),(0xd7b64,51,60),(0x2daa8,51,62),(0x8fa7b,52,60),(0x1089cf,53,59),(0x27799,53,63),(0x91c94,53,64),(0x30267,54,60),(0x5ee70,54,64),(0x203f7,57,60),(0xc769f,58,58),(0x4c93d,58,60),(0x14b4ef,58,64),(1833,60,61),(0x5b7c0,60,65),(0x78d3d,63,64),(0x10809d,63,65),(0x10d5b0,64,65),(0x3f261,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(215,![6,3,40,0,29,-16,4,-3,-15,-14,-18,18,16]),(688,![34,-21,-9,0,8,-4,-40,33,-3,-3,10,2,16]),(638,![20,15,2,0,-35,-28,22,-10,-29,13,40,7,33]),(262,![8,-15,16,0,-6,27,5,6,-40,-10,16,4,-36]),(93573,![2,1,2,1,2,-1,0,1,-2,-2,-1,4,4]),(61,![16,14,18,6,20,-14,4,13,-23,-16,-12,40,35]),(168,![34,-23,12,20,-16,-11,-15,35,-28,-14,40,-33,3]),(1598,![8,-5,7,-40,-6,-6,20,-19,3,-13,13,-13,22]),(13,![9,-16,16,-20,7,40,4,0,-25,-25,-9,12,-37])]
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
theorem conclusion : AffineWireTree.Solves t17941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17941

namespace W113Vega13.C00.N17943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,53930,0x1120100111100,[.raw 2 0x17df55f 21 0x5400f3c0a33052c0221021a060f0a0c1911014102]⟩,⟨2,83814,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,34251,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,38259,0x2101110000,[.raw 2 0x3fdd5ff 14 0x13702013c013a01360132012f0a]⟩,⟨2,98300,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,86744,0x21011000011,[.raw 2 0x3f75ff5 21 0x1410205400f3c0a33052c0221021a060f0a0c1911]⟩,⟨2,0x1bbca,0x12011000011,[.raw 2 0x3df5ff5 23 0x141020f40053c0535052c0221021a02180211020e1413]⟩,⟨2,82666,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f020c040141013c013606]⟩,⟨2,47388,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,93420,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,68110,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,49893,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,11801,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c04013a0137012f06]⟩,⟨2,7115,0x1110210001111,[.raw 2 0x15f7f55 16 0x13c013a01360132012f02240c013702]⟩,⟨2,72753,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,57945,0x110101201100,[.raw 2 0x35ddf5f 16 0x13c013a0137012f012d0a013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17943.length) := [(1298,0,0),(1144,0,1),(2010,0,2),(3517,0,3),(2407,0,4),(1690,0,5),(1276,0,6),(3344,0,7),(1354,0,8),(1318,0,9),(3309,0,10),(1437,0,11),(470,0,12),(1187,1,1),(2366,1,2),(1331,1,3),(1763,1,4),(2240,1,5),(2498,1,6),(1216,1,7),(2492,1,8),(2460,1,9),(1325,1,10),(2243,1,11),(1866,1,12),(0x5198b,1,63),(1183,2,2),(1061,2,3),(2401,2,4),(2026,2,5),(2742,2,6),(1060,2,7),(2047,2,8),(2045,2,9),(1237,2,10),(1991,2,11),(3924,2,12),(1621,3,3),(1936,3,4),(2187,3,5),(1795,3,6),(2583,3,7),(1214,3,8),(1220,3,9),(3748,3,10),(206,3,11),(1541,3,12),(0x52358,3,45),(6915,3,47),(0xd56b8,3,60),(0xc9b22,3,63),(1456,4,4),(1671,4,5),(2011,4,6),(2235,4,7),(1592,4,8),(1626,4,9),(1878,4,10),(2026,4,11),(3387,4,12),(996,5,5),(1870,5,6),(2106,5,7),(2267,5,8),(2271,5,9),(1879,5,10),(2539,5,11),(1192,5,12),(1308,6,6),(1354,6,7),(2258,6,8),(2228,6,9),(1273,6,10),(2739,6,11),(1756,6,12),(1464,7,7),(1441,7,8),(1397,7,9),(3341,7,10),(715,7,11),(2428,7,12),(1270,8,8),(2641,8,9),(1286,8,10),(2514,8,11),(2196,8,12),(1281,9,9),(1284,9,10),(2516,9,11),(2186,9,12),(1866,10,10),(1154,10,11),(687,10,12),(773,11,11),(3859,11,12),(0x132f07,11,47),(997,12,12),(0x1d191b,12,36),(0x40408,12,47),(0x3fcbe,14,35),(0xba6d3,15,36),(72648,16,60),(0x9d652,18,35),(17176,18,51),(0x48b59,18,64),(0x1bc464,24,35),(0x161ea6,24,36),(57513,24,64),(0x53fda,26,36),(0x19560,26,47),(42665,26,62),(0x5bf88,32,36),(0x356c7,32,60),(0x90754,33,36),(84486,33,45),(0x4610b,33,59),(0x1fd59,33,62),(0x63e32,35,44),(0x10a39a,35,46),(0x4b2a5,35,53),(0x111113,35,60),(0x2ce37,35,61),(0x287e2d,36,44),(0x27a9b5,36,50),(0x9b37d,36,51),(0xa3b3d,36,56),(0xd7171,36,58),(52382,36,60),(0x105db4,36,63),(9400,39,60),(11709,40,51),(22560,40,53),(68665,44,51),(0x37952,44,64),(0x34895,45,45),(0xa1cac,45,53),(0x2480f,45,58),(0x3504a,45,60),(34883,46,55),(0x38d6f,46,59),(0x655e4,46,61),(0xb8372,46,63),(0x6265d,46,64),(0x7568b,47,47),(0xf10c4,47,50),(0x587ef,51,59),(9825,51,61),(0x744ff,51,63),(0x8318e,53,59),(0xa0a8f,53,62),(0x593df,54,60),(0x5b1ba,58,60),(52715,58,63),(0x114149,59,64),(0x22258,60,63),(0x25358,60,65),(13035,61,64),(41895,62,64),(0x164c53,63,64),(0x3805f,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(916,![17,-14,21,14,40,-24,-13,29,-20,-20,0,16,34]),(276,![9,-21,-31,2,-9,8,-40,39,5,5,25,-8,-18]),(509,![31,13,-2,17,8,-14,1,7,-11,-11,-7,25,40]),(310,![17,3,-28,-21,-15,20,16,-27,2,2,8,-40,35]),(11981,![2,-1,-4,-2,0,-1,-4,2,3,3,-1,0,0]),(634,![32,-13,-17,40,-4,-1,-8,20,-19,-19,39,-29,-27])]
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
theorem conclusion : AffineWireTree.Solves t17943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17943

namespace W113Vega13.C00.N17944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x2841ce42c7c6e8e4fc,0x1100100111200,[.raw 2 0x17df57f 8 0x141020135020604]⟩,⟨2,0x2cda44bb2abc928f24,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0xbe675740204777d54,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a0137012f06012d020c04]⟩,⟨2,0x24c42656003b73f234,0x1201110000,[.raw 2 0x3f7d5ff 16 0x13702013c013a01360132012f02240c]⟩,⟨2,0x25e54bd156b9410ec,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0xb53600739f93debd8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x252fcd4aecf6b9b368,0x120100111100,[.raw 2 0x37df55f 10 0x13f013c013006012b02]⟩,⟨2,0x14eef4638b4f7529ac,0x2100100111100,[.raw 2 0x37df55f 6 0x14102012b02]⟩,⟨2,0xbfdd4c3b6b3eccc6c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1410135013106012d02]⟩,⟨2,0xe65b280ffb9176f7c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014102]⟩,⟨2,0x2084ebdcfa7e60a40,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013a012f012d0222020c0a]⟩,⟨2,0xeba3d982d93546998,0x11011020011,[.raw 2 0x3d75ff5 28 0x3c3f0a390a3619355f330a2b012801270a1f0a19180d018217014102]⟩,⟨2,0x136c57e72917b56be0,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x248d51e5c96613dd40,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x12131086d27ae2c440,0x1001010120110,[.raw 2 0x1f777d7 31 0x14410a3f193e0a3d143b233305320f2f052c021902180210040f2d1b013a02]⟩,⟨2,0x61b4f4b531954a7c,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0xe9f2fe36a81d7e6ac,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013a02]⟩,⟨2,0x9b4679db3988940a8,0x1021010100110,[.raw 2 0x1f777d7 34 0x19417d3e01af3d01963c0293337d3201af2f0127042632192810140d03a919013a02]⟩,⟨2,0xac31ce1e18098f95c,0x1002010101110,[.raw 2 0x1ff7757 27 0x12f020a40053d143a0a370a350532052c021d0212040e020d1917]⟩,⟨2,0x7696dcfe6b6f228b4,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f02283d053c323a05330a2c32230e13060d14003c13]⟩,⟨2,0xbb78d13f9409f91d8,0x1000110121100,[.raw 2 0x1fd775f 8 0x13f020c04013002]⟩,⟨2,0x81d3ea0df5e318fd8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1b34fe2d6d9e2df52c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1344f13de67f3a8bb8,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,0x1eb00c924c2c2f61f8,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020136020c04]⟩,⟨2,0x1fd335722bf0066680,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x1228465ebc8a12b710,0x11211000011,[.raw 2 0x3d75ff5 29 0xf400f39053819370a360f35052e2d2b1e240c1f061d02143719014102]⟩,⟨2,0x11ba52c69dab1c0c68,0x1110010201111,[.raw 2 0x15f7f55 14 0x13a012f012d0222020c0a013702]⟩,⟨2,0x18b0dc4378a3a3ad94,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0139013606]⟩,⟨2,0x4d39dcdd8ade6c378,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13b02013f013c013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17944.length) := [(0x7f2c2d30d3b376b04,3,40),(0x881e69d1d51d5f5bc0,13,59),(0x8d32e020f6491afff8,15,36),(0xd90ebf25199a0f49cc,16,53),(0x4e7dd0d566babb19b0,16,63),(0x14c7b49af607150a7b0,18,35),(0x87da80058ac52b3dc8,18,51),(0x2d72bf40b74d5d97c,18,61),(0x8e5ba5988a25150220,20,36),(0x1c0489d010441041f8,21,36),(0x31355ed8c9a000a8f4,22,47),(0x92c64ef8debaa0f0e8,23,36),(0x2f3a7460e4f17a56f38,24,35),(0x15a9ef0157233139958,24,36),(0x4ddadc553b859fd920,25,47),(0x7aaa515e138861ebd8,25,53),(0x57ba93558e265c2024,25,56),(0x12430d0b4e8df05d40,25,63),(0x25e503ec4491266a44,25,64),(0xabc447de7b26d39bf8,26,36),(0x75db03a9e358c56e14,26,47),(0xe3a76293a96d7ee44,30,46),(0x14a2693591cb08d5600,32,36),(0xe8354dd89e52539c8,32,54),(0x110c4f2c37c9d1b6448,33,36),(0x2608c0051d2a27b010,33,45),(0x3c0df275043312c7d8,33,54),(0xf6bac01ebc5dff284,35,40),(0x995d1650ab7008a538,35,46),(0x1a52265098cb875cb24,35,53),(0x8bd480dc4cacc5815c,35,56),(0xa2adf28e738e89a28,36,42),(0xe0d5ff44b519e750c,38,47),(0xed0858b9eca89ed32,39,47),(0x15efb1c4041f4a31a,39,51),(0x4f9925f1666c4a7cc,39,53),(0xebb3102aece902f8,39,55),(0x286d358e42934902e,40,51),(0xe7380f1210f894798,40,53),(0x923b3f939f21b61a,40,56),(0x10b422f2b1fab6cefa,40,58),(0x6b4b716a98684ce0a,40,63),(0x53d0d67240ce07886,40,64),(0x4c08b2533679f8a3a9,43,43),(0x1eaf2a192f15226dc,44,54),(0x10c3e56770be3476af,45,45),(0xa49ed8d70a01f7cca,46,46),(0x3138fe2bb3d9600f06,46,52),(0x2cd1651104d20ffc8,46,54),(0x1c155cbbf4d3b2dccf2,46,61),(0x3c0d7406cb8e4fd6b6,52,55),(0x189e61d9de6dcd4fac2,53,54),(0xb81d160dda6655c609,54,54),(0x176f3368b1a7bc1ab5c,54,65),(0x16acf75aadf9819c318,55,55),(0x67fbb4e8553a067dc8,55,64),(0xdb504af552180beb8c,56,63),(0x29fb25f1658af49490,57,57),(0x45c884feb0d6cc2941,59,59),(0x12a6df4708412eed100,63,64),(0x142e9b07b811b99054d,64,64),(0x16c73abaa3d16648185,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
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
theorem conclusion : AffineWireTree.Solves t17944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17944

namespace W113Vega13.C00.N17949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1d4f347002f719f356c1e,0x1001020111000,[.raw 2 0x1f7f57f 31 0x142021941193b7d2d192c032a022901fa241421281f461b0a1a140f03a919]⟩,⟨2,0x7713100094eb3a0c5feaa,0x1001010121000,[.raw 2 0x1f7777f 33 0x142020a41053c053301b93201c32c062928241422019021081d0213080d038619]⟩,⟨2,0x14719880538f6e59de3e2c,0x1001010211000,[.raw 2 0x1f77d7f 27 0x142021e41053d1e3c0f2e052d04210220041e021d041c0e132d17]⟩,⟨2,0x3b7ac6f373193cc9c4130,0x1000120111100,[.raw 2 0x1fdf55f 8 0x140022404013f02]⟩,⟨2,0x8a8ad531dca6e6ca27b0c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x7a41b937b8346cbfbec,0x101102110000,[.raw 2 0x375f5ff 12 0x137020b040141020c020306]⟩,⟨2,0x592217b7cd97ad06f83ca,0x1101102110000,[.raw 2 0x175f5ff 12 0x137020c020b060141020304]⟩,⟨2,0x21ebb745d3358cce98a3a,0x1000110121100,[.raw 2 0x1fd775f 8 0x140022404013002]⟩,⟨2,0x2a50c4d0c39556325eaf4,0x101101210000,[.raw 2 0x375ddff 14 0x137020b0401410222020c020308]⟩,⟨2,0x183904aaabc84a16542b4,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x14e805f99cf7b72268860,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013a02]⟩,⟨2,0x16e5dea7894f07ebb2e90,0x100120111100,[.raw 2 0x37df55f 16 0x1420135012c0224020b02030c012b02]⟩,⟨2,0x531fb446e61b44fb60a62,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,0x20607e66ece65f89b0514,0x1001010120100,[.raw 2 0x1f777df 12 0x1420132012c06013a020104]⟩,⟨2,0x9d7cdb28471e41c8ffa6,0x110101021011,[.raw 2 0x35ddf75 12 0x13a02010401420132012c06]⟩,⟨2,0x374b3b6dfbe953b7fac4c,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x9fb92901ecd60cca92772,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4248a7a8a623b05b8d30,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x6abf98e9d482ff12de68,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x17c59a1d635ac16638304,0x10021000111,[.raw 2 0x3dfdfd5 21 0x141020f420a24021d021b021802120210140b0f11]⟩,⟨2,0x627d8782e5901ea3ed5a,0x1101210001,[.raw 2 0x3f5ddfd 29 0xa3e053d0a3705320a2e052c021d0219061219130142013c012d020108]⟩,⟨2,0x2bc22e94493b4097a2f76,0x111021000011,[.raw 2 0x357dff5 8 0x13f020140022404]⟩,⟨2,0x251d5bb98ebf1df2a43da,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xbb0dc04f859d035f7392,0x1101021110000,[.raw 2 0x177d5ff 16 0x142012c012b020b0801350224020306]⟩,⟨2,0x2481c775e77a5e9a6d372,0x11010200011,[.raw 2 0x3d77ff5 20 0x142013f013c0133012e02240c012c020c020306]⟩,⟨2,0x1bbbac7088b746f145ada,0x1110010201110,[.raw 2 0x15f7f57 29 0x142013c012d0201080a3e053d0a3705320a2e052c021d021906121913]⟩,⟨2,0x695f8cfcf597c5bfdf70c,0x1010010201100,[.raw 2 0x1df7f5f 32 0x1420141013c06053a0537053637343c2e02290a221621021e021d1c13018217]⟩,⟨2,0x109a0774916da7dae0bd40,0x1020010101100,[.raw 2 0x1ff775f 26 0x1420141013c06012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17949.length) := [(0xe83aab49a5226b9dc531c,14,14),(0x530394a2793e384b20f08,15,46),(0x1186560cfd5f9c1e999280,15,47),(0x19225820f91d16125b368,15,56),(0x5c13a3c81ed56dbee2ae4,15,60),(0x89d8eca5d96af4a86ee2,15,62),(0x22b9e296c38d150a6db78,16,18),(0x8951e17d6f0f718a9cf40,16,31),(0x4be5233000fa9e4e4850c,16,33),(0xe574cb9f0bdcaaff31b2,16,47),(0x11743f311a3058fee0b43c,16,56),(0x1751c28f8d3083ebf6f90e,16,60),(0xe0519649c7e955e7d21a8,17,44),(0xbe6500c9ff2ffed5e1088,18,25),(0xb8dc50a67b847e576f9b6,19,44),(0x6a9e677f3198a17b36458,20,44),(0x2e9a00f68c08a0dfb3d43e,20,65),(0x5f4913e39e43be762dbac,23,60),(0x170b0f8eea603a23d57bdc,24,35),(0x9001a58b9d39cda480654,24,44),(0x703abf6c62e56385501ce,24,60),(0x105dc9d73b67dd26218260,25,47),(0x82c551507d2481058814c,26,26),(0x1e7f32f95602cba0eb10c,26,35),(0xbf92516a615d765fa2060,26,60),(0x58fe8e77c0772d8ba3356,26,66),(0x8795d6a24d67732ba09b2,27,45),(0x8d2f0fcc343f8899be9e6,27,65),(0x1da72d6856749dd46fa4e,28,44),(0x6c84d9e3b746b6c90456,28,45),(0xfe2b09a17d435f3225c90,29,29),(0x117995cafd3a16b4d5de4e,29,44),(0x94e972decd2ff9d3728c,31,31),(0x150e5130db0742f91343f4,31,45),(0x94f43cd270486ed818540,33,33),(0x693163a59ebe6034f485e,33,60),(0x32d0c6e008ec679a9dc20,36,39),(0x55838c45f87b6a0e5aab6,36,40),(0x5f4e4f28264be8eed240,38,46),(0x371b640656ef402a11998,38,60),(0x9b05ac428a23feb85cd8,38,66),(0x99c3f52e812bf3ec3946,39,47),(0x4b9e1b73032c5d36ca01,39,53),(0x74526b0585ed83a71ba,39,61),(0xcb03b1a3d02c5e26418,39,65),(0x40f0371e23ccc044a55e,39,66),(0x12ae7e77ddf4462dfa0f4,40,46),(0x3109cfc231125007ea35,40,54),(0x2a820c6982f9715e361f3,40,62),(0x1c0cfb76ae5200af89e3d,40,65),(0x1c0bbda66ae70b75a37f2,40,66),(0x6b72eb38b7b8564d950b,41,46),(0x4cb0ca97abf57428b2b1b,41,47),(0xe0bb029c8acc22e03858,41,53),(0x3b23583c40ce6d51d709c,41,60),(0x26df8c63feae5d73428e3,41,62),(0x274b66d38adbbf360fd3a,42,44),(0x2563d510890c59427d22f,42,46),(0x63e2966cedba0eca5375d,42,66),(0x30f3c0695ae153bc688be4,46,61),(0x61fc8f31b9522a4c8499e,53,61),(0x67c479cb178dc65de92ca,55,55),(0x105ae4e765abbd58720f2,61,61),(0x2a095d0c909a9a72843409,63,63)]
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
theorem conclusion : AffineWireTree.Solves t17949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17949

namespace W113Vega13.C00.N17951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,67386,0x1000120111100,[.raw 2 0x1fdf55f 8 0x140022404013f02]⟩,⟨2,0x2561f,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,22287,0x1000110121100,[.raw 2 0x1fd775f 8 0x140022404013002]⟩,⟨2,13084,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c013b013906013002]⟩,⟨2,29526,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,23879,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c013b012e06013a02]⟩,⟨2,81555,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,60526,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2d9c8,0x21011000011,[.raw 2 0x3f75ff5 8 0x14302013c020404]⟩,⟨2,0x1c06f,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,5735,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13c013b013706013a012f012d06]⟩,⟨2,49468,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,11868,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013b020b04]⟩,⟨2,46214,0x110101000211,[.raw 2 0x35ddff5 6 0x14202014002]⟩,⟨2,47354,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,15543,0x110210001111,[.raw 2 0x35f7f55 18 0x13a0135012f0224020b0a013c013b013706]⟩,⟨2,26884,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013a0132012f020b08]⟩,⟨2,31565,0x110101201100,[.raw 2 0x35ddf5f 12 0x141013c013406013b022204]⟩,⟨2,12382,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040141013c013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17951.length) := [(1922,0,0),(3688,0,1),(3929,0,2),(4005,0,3),(3569,0,4),(4897,0,5),(3925,0,6),(4028,0,7),(4461,0,8),(4224,0,9),(3699,0,10),(4003,0,11),(2507,0,12),(1027,1,1),(4683,1,2),(3945,1,3),(6225,1,4),(4317,1,5),(3077,1,6),(4658,1,7),(4013,1,8),(4144,1,9),(3341,1,10),(3851,1,11),(4013,1,12),(0x4e89f,1,65),(1288,2,2),(3988,2,3),(3016,2,4),(4534,2,5),(5214,2,6),(2689,2,7),(4652,2,8),(4881,2,9),(3682,2,10),(4038,2,11),(5048,2,12),(0xe4d89,2,47),(1729,3,3),(3862,3,4),(4478,3,5),(3700,3,6),(4297,3,7),(4956,3,8),(3349,3,9),(3802,3,10),(2746,3,11),(0x78076,3,12),(84,3,65),(574,4,4),(4353,4,5),(6244,4,6),(2129,4,7),(4829,4,8),(4595,4,9),(4148,4,10),(3896,4,11),(3700,4,12),(1328,5,5),(3304,5,6),(5523,5,7),(2855,5,8),(3196,5,9),(5502,5,10),(4614,5,11),(5001,5,12),(1650,6,6),(4695,6,7),(3773,6,8),(3446,6,9),(3886,6,10),(3516,6,11),(5218,6,12),(1506,7,7),(4820,7,8),(4877,7,9),(3451,7,10),(4329,7,11),(2379,7,12),(1675,8,8),(3379,8,9),(4857,8,10),(3773,8,11),(4630,8,12),(1723,9,9),(4694,9,10),(4576,9,11),(4874,9,12),(1363,10,10),(3796,10,11),(2664,10,12),(2537,11,11),(3954,11,12),(0x9f9b4,11,65),(841,12,12),(67720,12,33),(0x8e2d9,12,62),(0x4d872,15,47),(11163,15,60),(39250,16,44),(26428,18,62),(1347,21,47),(0x20321,22,47),(0x1a0760,24,35),(0x1c241,24,47),(0xb1aa7,26,36),(34508,26,47),(0x55429,26,54),(0x1e5db,31,35),(0x2e6f9,31,60),(0x65859,32,60),(0x6a643,33,36),(487,33,40),(48937,33,45),(0x378a1,33,59),(64204,33,65),(18930,34,40),(0xb04b7,35,36),(0x2100a,35,44),(0x1b2bde,35,46),(0x2744e,35,52),(0x110d27,35,58),(0x191c40,35,60),(0x2a892,35,62),(0x254c64,36,44),(0x73fe1,36,51),(0x2da28f,36,53),(0x68d4fe,36,60),(0x2771d9,36,62),(0x251342,36,64),(4956,39,46),(16332,40,46),(9247,40,62),(77334,44,51),(32792,44,60),(0x27151,44,62),(7248,45,47),(0xd118d,45,60),(0xb5bba,46,47),(0x7b2e5,46,61),(60609,46,67),(0x83e49,47,50),(0x24b31,47,61),(0x3368a,48,65),(57683,53,65),(0x7dbf4,54,60),(0x1162d3,54,65),(6780,58,60),(0x998db,59,60),(0xd4790,60,64),(0x6c856,61,62),(0x3d0cc,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(534,![14,-28,-2,1,20,-9,-30,40,-10,-7,15,0,14]),(0x293e4,![2,0,1,0,-3,-1,1,-1,-4,1,4,0,0]),(355,![8,0,26,1,38,-35,-15,20,-23,-24,19,1,40]),(404,![6,40,-20,1,-36,-18,29,-17,-2,-1,22,2,37]),(160,![16,-14,-36,3,20,17,-12,-7,13,12,-21,-1,40]),(899,![4,-6,-5,40,7,-7,9,-6,-17,16,4,16,-8]),(650,![2,-1,-3,26,4,-5,6,-2,18,-18,1,-40,-5]),(199,![20,-29,-16,9,-4,22,-39,40,0,0,3,7,-38]),(932,![24,22,21,20,-1,-40,-8,28,-24,-24,31,19,13]),(15196,![2,0,-4,4,2,1,0,0,1,1,-3,3,4])]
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
theorem conclusion : AffineWireTree.Solves t17951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17951

namespace W113Vega13.C00.N17952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xd53e57e541f5e7526a7a4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x143013b013906013f02]⟩,⟨2,0xdbc7ae968f9628b7b74f6,0x1100100121100,[.raw 2 0x17df75f 23 0x14302053e0539053605350a33021e02190218040d1413]⟩,⟨2,0x10322c7a2dafa666cdd49c,0x1100100112100,[.raw 2 0x17df5df 10 0x14302013f013e012f06]⟩,⟨2,0x9e8eeda7101c7154563b4,0x1000110121100,[.raw 2 0x1fd775f 10 0x143013b013906013002]⟩,⟨2,0xbfda877dfcd2b05a4754c,0x1101210000,[.raw 2 0x3f5ddff 16 0x13702013c013b013a012f012d02220c]⟩,⟨2,0x313d45caea1266832dddca,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,0xc9bc0c92b467c7a657ec3,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13702013c013b013a012f012d0a]⟩,⟨2,0x71f8541fdf39de164af29,0x1102111000,[.raw 2 0x3f5f57f 17 0x13e01370134012f0209013c013b012d06]⟩,⟨2,0x1950c758d02febbec9003,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13c013b013706013a012f012d06]⟩,⟨2,0xb96c7ed5aad6810f45433,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5069c406b4fab8a6253a,0x101102111000,[.raw 2 0x375f57f 10 0x134020141013c013b06]⟩,⟨2,0xc953fab3dd9d08941cbd2,0x1001010111200,[.raw 2 0x1f7757f 6 0x14002014202]⟩,⟨2,0x3a98660b85fbff95c210c,0x110101000211,[.raw 2 0x35ddff5 6 0x14202014002]⟩,⟨2,0xbb72eb94869f263e3784c,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,0xda6ab8fca5a927fec684,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1430137013206013a012f012d06]⟩,⟨2,0x7509e4df90423f8e18c0c,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13702013a0132012f0224020b0a]⟩,⟨2,0x14f1ecd525f500be26c2d2,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0xf32a8ca06bbabcf86f50,0x111021000011,[.raw 2 0x357dff5 10 0x13f020143013b013906]⟩,⟨2,0x8f283485f133d2288a38c,0x11011020011,[.raw 2 0x3d75ff5 23 0x53e0539053605350a33021e02190218040d1413014302]⟩,⟨2,0xeb2dc7eb3fcc882df69b0,0x11211000011,[.raw 2 0x3d75ff5 29 0x1e3f053e0a3819370f35052f192b3224081f041d041804143719014302]⟩,⟨2,0xd2d0d8990b0ab6063d88a,0x1001010120110,[.raw 2 0x1f777d7 27 0x1e43143d0a3b053605350f331e2f052c021d0219060d1e17013a02]⟩,⟨2,0x26effd3d59d8679e2c4f8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,0x464fdcb8f8849860274a,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13b0201430139013006]⟩,⟨2,0x699af103e0bab750bd4c0,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013902]⟩,⟨2,0x3a2515283e795ff030262,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a0132012f0224020b0a013702]⟩,⟨2,0x105e508593a6f33239afc,0x10100121100,[.raw 2 0x3ddf75f 12 0x1430139013306013b020b04]⟩,⟨2,0x1f0fbc3a2bb2200f97fe4,0x110100121100,[.raw 2 0x35df75f 10 0x1430139013006013b02]⟩,⟨2,0xa7cc8bed4cee0293d894a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x538f90de5c3ec8c12fe08,0x1110010201111,[.raw 2 0x15f7f55 16 0x13c013b013a012f012d02220c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17952.length) := [(0x119e5aeb9d7783adcbcf90,13,13),(0x44d7e514a51f00b72c6f7c,13,59),(0xf20c6e4434bb3d1456ae0,14,14),(0x31e84bebe7905edbb0ce4,15,62),(0xd733d37742cb0144c2dc0,16,24),(0x1afb93e462905dd84d4fba,16,46),(0x5e92bf74e62c2448c5b3c8,16,53),(0xbb935505f3af05a87562a,16,57),(0x126a0b8ccbc943faa29d6e,16,61),(0x16b035755a0be5a2807cee,16,62),(0xc0bfb8dc43daae379741c,18,32),(0x61e0b9c9fc8228b29e758,18,44),(0x1ace14629cdec5a452f57c,18,55),(0x1539ae58c852acb30eec84,20,47),(0x6bbc7ea55ef791e076394,20,62),(0x23a903dd3a9dddc431692e,21,62),(0x1a56fe1f9948615310ad54,22,62),(0x137872ec704c47c90d5292,23,47),(0x16e21ba7b37c21a6ec753a,23,62),(0x1166638d9c4227278438788,24,35),(0xed4a6981572891bff0980,25,47),(0x55138b145c5cd9d9e28078,25,53),(0x2a68e370240f66cb3da8dc,25,56),(0x4834a56b1c1f3d559d61a,25,60),(0x55bac7e0650e358c6dae14,26,36),(0x4888d6e48c03df112c3abe,26,47),(0x775746511fd939a104862c,27,35),(0x29cb83d1ac0fdae218cae0,29,54),(0x2551d696a669cda5b1a992,30,46),(0x19470b4ee3b1378060ecec,30,60),(0x68f8dfd53aafa3863d056,31,45),(0x1155a0f819529ea0182c98,31,65),(0xd71d367ad076a5dc73ccb4,32,36),(0xe46efcac45994e1980e9c,32,60),(0x78928c1ff8a896c1d621d4,33,36),(0x326022a43d874e0e7ca40,33,60),(0x1feef4c2bb55b0bf22abf4,33,62),(0x12e160e4e453d0e137c0e0,34,40),(0x1390ecd755c2e37b1b36ae,35,40),(0x69f7ba5827350544a368a,36,41),(0xae327d4c902f2abd00544,36,42),(0x8ac275cdff314038bc9ca,38,47),(0x2e1d53dcdb4ba33a65308,39,47),(0x1d79b0bce14f654f16c67,39,51),(0x2c24c0884a9608638ef0e,39,55),(0x17a0e0e2412d1132d3c5f,39,65),(0x573b0ec06420b759dfb7b,40,47),(0x30ea2dfcfa1ff5013f30c,40,53),(0x739c82ece7cf01004a3bb,40,54),(0x3dfa620c719a657d145fb,40,61),(0xf7e70d7358d1c28dde5cd,40,62),(0x75e28640061fe09d7e60e,40,67),(0xdd66c31c21961aac31c89,41,47),(0xa3046826656e42cfec7d6,41,62),(0x2ace0cd074a587ca75ff,42,65),(0x6de369c487aba710950b72,46,46),(0x83208e7460838378e310fd,46,61),(0x55ce9f40a8f048700f842,53,54),(0x2291aa356168e83ffd9532,53,63),(0xaf079d6eba36e783328380,55,55),(0x195e786699e12b0bdd75b3,61,61),(0xc325e2fc3d2f85c13d0ea6,63,63),(0x1a9f8107933ceea961314,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17952

namespace W113Vega13.C00.N17953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28f71,0x1000120111100,[.raw 2 0x1fdf55f 8 0x140022404013f02]⟩,⟨2,0x2b29e,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,1347,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a012f012d020c08013702]⟩,⟨2,94891,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,75319,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,27216,0x110012001111,[.raw 2 0x35f7f55 12 0x13a012f012d060137020c04]⟩,⟨2,38135,0x1001010121100,[.raw 2 0x1f7775f 8 0x140020130022404]⟩,⟨2,75397,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,34346,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,3882,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02012e020c04]⟩,⟨2,0x1e5ba,0x112011000011,[.raw 2 0x35f5ff5 14 0x13f020141013e0132012f012c0a]⟩,⟨2,72894,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,14116,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f02283d053c323a05330a2c32230e13060d14003c13]⟩,⟨2,36634,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,1678,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0139013606]⟩,⟨2,4025,0x1001010210011,[.raw 2 0x1f77df5 19 0x13b022204013e023c01370134012f022d020d]⟩,⟨2,39405,0x110101201100,[.raw 2 0x35ddf5f 19 0x13e023c01370134012f022d020d013b022204]⟩,⟨2,11777,0x110121010001,[.raw 2 0x35dddfd 12 0x13d013a0136020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17953.length) := [(1163,0,0),(3105,0,1),(3017,0,2),(2552,0,3),(1933,0,4),(2204,0,5),(3086,0,6),(1843,0,7),(2293,0,8),(2219,0,9),(2587,0,10),(2575,0,11),(2221,0,12),(1167,1,1),(3086,1,2),(2789,1,3),(2618,1,4),(1742,1,5),(2219,1,6),(3306,1,7),(1723,1,8),(1670,1,9),(3096,1,10),(2738,1,11),(2876,1,12),(1763,2,2),(2729,2,3),(2304,2,4),(1538,2,5),(3037,2,6),(2462,2,7),(1589,2,8),(1660,2,9),(2972,2,10),(2734,2,11),(2838,2,12),(0x2b3f12,2,36),(1448,3,3),(3089,3,4),(2141,3,5),(2554,3,6),(2165,3,7),(2234,3,8),(2305,3,9),(1979,3,10),(2893,3,11),(2729,3,12),(2094,4,4),(2606,4,5),(2725,4,6),(1256,4,7),(2929,4,8),(2894,4,9),(596,4,10),(3138,4,11),(3158,4,12),(1543,5,5),(1736,5,6),(2670,5,7),(2903,5,8),(2945,5,9),(2096,5,10),(2099,5,11),(2147,5,12),(1150,6,6),(3299,6,7),(1830,6,8),(1760,6,9),(2995,6,10),(2631,6,11),(3075,6,12),(638,7,7),(2729,7,8),(2714,7,9),(2548,7,10),(2210,7,11),(1520,7,12),(1435,8,8),(2879,8,9),(2042,8,10),(2281,8,11),(2416,8,12),(1441,9,9),(2043,9,10),(2237,9,11),(2432,9,12),(1880,10,10),(2008,10,11),(1646,10,12),(1483,11,11),(2742,11,12),(1531,12,12),(0x1955e0,12,65),(0x1de0d,14,35),(0x5abc6,15,47),(0x32f04,15,60),(0x1eaaf,15,62),(40335,17,60),(0xef75d,18,35),(0x2b7a8,18,62),(0xf77fe,24,35),(0x184ab2,24,36),(0x2b883,24,62),(0x410ab,26,36),(0x3a298,26,47),(0x23175,27,47),(9964,30,47),(0xaad84,31,35),(0x688fe,31,60),(32796,32,36),(0x10223e,33,36),(958,33,45),(24959,33,47),(0x2682a,33,59),(35552,35,40),(0x2100b4,35,61),(0x332b9,35,65),(0xb2079,36,44),(0x227f4,36,46),(0x172e90,36,51),(0xed277,36,56),(0x48e9d,36,60),(0x16b606,36,61),(0xa9b21,36,62),(1028,38,60),(35795,39,60),(23765,40,53),(1303,40,60),(22382,40,62),(0x1dd98,44,44),(0x4f526,44,46),(39093,44,47),(92089,44,60),(0x57e87,44,61),(0x72c12,44,62),(0x119a74,44,65),(0xfb663,45,45),(0x2bdf4,45,48),(0x1e942,45,51),(0x3885e,45,53),(0xcba9b,45,58),(0xfd68d,46,47),(0xae70a,46,61),(0x21a86,46,62),(0x276bd,46,64),(0xc18c6,46,65),(0x7bf36,47,54),(0x77f7c,47,57),(0x907ad,47,64),(0x1c571,53,54),(0x276b2,53,64),(0x905e7,54,60),(0x591df,54,62),(25100,55,60),(0x83d74,57,62),(0x5ddf3,58,60),(0x57510,62,64),(0xb724c,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(851,![22,-20,3,11,26,-12,-27,40,-15,-15,8,11,18]),(372,![1,10,29,4,23,-19,29,-23,-10,-10,-17,4,40]),(1049,![14,19,28,-4,-40,-20,15,12,-22,-22,40,-4,-9]),(257,![19,8,22,31,40,-23,-6,13,-20,-20,-10,31,23]),(9774,![3,3,-4,2,-4,0,-1,2,-1,-1,3,2,1]),(187,![28,-23,11,6,-1,37,-14,10,-11,-11,-19,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t17953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17953

namespace W113Vega13.C00.N17954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x27786,0x111012000011,[.raw 2 0x3577ff5 14 0x13f02013e013c013b012f012c0a]⟩,⟨2,54322,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,30297,0x11012001011,[.raw 2 0x3d77f75 14 0x13f013e012f06013c013b012c06]⟩,⟨2,0x1c572,0x110201000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,46399,0x110101000021,[.raw 2 0x35ddffd 8 0x14002012f020404]⟩,⟨2,68532,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11014002]⟩,⟨2,51216,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013c013b013006]⟩,⟨2,0x1df8d,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c013b013906013002]⟩,⟨2,16864,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,82244,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b020139020b04]⟩,⟨2,7614,0x1110012000111,[.raw 2 0x15f7fd5 17 0x13c013b012d06013e01370134012f0209]⟩,⟨2,0x215fe,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,77596,0x110101201100,[.raw 2 0x35ddf5f 19 0x13e023c01370134012f022d020d013b022204]⟩,⟨2,27698,0x120101000011,[.raw 2 0x37ddff5 21 0x14002053e053c0535052f0a2302200418040d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17954.length) := [(3456,0,0),(6848,0,1),(6883,0,2),(6921,0,3),(6876,0,4),(6939,0,5),(6887,0,6),(7009,0,7),(6927,0,8),(6934,0,9),(6949,0,10),(6908,0,11),(6875,0,12),(3741,1,1),(7655,1,2),(6933,1,3),(7570,1,4),(6569,1,5),(7231,1,6),(6007,1,7),(6743,1,8),(6764,1,9),(6667,1,10),(6926,1,11),(7387,1,12),(4155,2,2),(6976,2,3),(7699,2,4),(6288,2,5),(7310,2,6),(5936,2,7),(6524,2,8),(6619,2,9),(6788,2,10),(6971,2,11),(7284,2,12),(3473,3,3),(6911,3,4),(6911,3,5),(6898,3,6),(6962,3,7),(6897,3,8),(6907,3,9),(6930,3,10),(6913,3,11),(6900,3,12),(0x1c7a4b,3,35),(3763,4,4),(6540,4,5),(7217,4,6),(6015,4,7),(6716,4,8),(6782,4,9),(6677,4,10),(6910,4,11),(7401,4,12),(3626,5,5),(6722,5,6),(7382,5,7),(7139,5,8),(7044,5,9),(6960,5,10),(6885,5,11),(6749,5,12),(3535,6,6),(6462,6,7),(6816,6,8),(6843,6,9),(6808,6,10),(6911,6,11),(7154,6,12),(4161,7,7),(7132,7,8),(7125,7,9),(7346,7,10),(6927,7,11),(6132,7,12),(3513,8,8),(7016,8,9),(6918,8,10),(6897,8,11),(6865,8,12),(3499,9,9),(6915,9,10),(6888,9,11),(6871,9,12),(3551,10,10),(6935,10,11),(6626,10,12),(3454,11,11),(6885,11,12),(0x7b40c,11,33),(3703,12,12),(0x13b29b,12,60),(0xb44e9,13,45),(0x40fad,13,62),(0x4c820,15,47),(0x2cf59,15,60),(52443,16,45),(0x33dfb,16,46),(0x32a34,16,47),(0x3bf12,16,60),(0x569ad,16,62),(0x1d5a0,17,44),(86485,17,64),(0x5ed00,18,35),(4120,18,51),(1900,19,62),(0x4ba91,21,47),(47411,21,62),(17884,21,64),(98298,24,35),(0x21ba0,25,62),(31379,26,54),(0x1a88c,27,47),(92026,28,47),(0x28c9b,28,62),(0x2cc84,29,47),(0x1c04f,29,62),(0x974e5,31,35),(0x94866,31,64),(0x1ba53,32,47),(0x2a195,32,62),(0x39d2e,33,47),(0x6809c,33,58),(0x1953f,33,59),(0x32674,33,60),(0x69b07,33,64),(21394,34,40),(0x162129,34,45),(0x4345ac,35,36),(0xedf8e,35,46),(47867,35,60),(30828,36,40),(0x31471d,36,53),(0xaa598,36,60),(0x3b29a,36,63),(0x2ada3,37,62),(22721,40,53),(0x7349d,44,44),(0x47ba4,44,48),(0xbcf9c,44,51),(0xfe908,44,60),(0x126581,44,64),(0xd4e8d,45,47),(0x8778a,45,53),(0x21c25,45,57),(0x5510e,45,60),(0x320e1,45,61),(0x216de,46,47),(0x4efb9,47,48),(0x272c0,47,53),(65587,49,64),(0x7e7ef,50,54),(0x465d8,51,54),(43186,51,59),(0x30447,51,62),(0x42740,53,54),(0x402b6,53,61),(0x31bf4,55,64),(82120,60,60),(27885,61,61),(0x20ae2,61,62),(0x28b6e,62,64),(68247,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(487,![2,-28,-37,0,-28,18,-14,40,10,7,10,0,-20]),(825,![21,7,-14,0,7,-4,-6,21,-23,-25,26,0,40]),(2499,![2,-5,40,3,-5,-19,-3,24,-16,-10,21,3,-29])]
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
theorem conclusion : AffineWireTree.Solves t17954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17954

namespace W113Vega13.C00.N17955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x609025d31eb79cf5,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013a012f012d020c08]⟩,⟨2,0x2fec551c0f874b57255,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x9a6695d8dca56c081f4,0x1101210000,[.raw 2 0x3f5ddff 14 0x13702013a012f012d0222020c0a]⟩,⟨2,0xa7da15a610981a610fd,0x1102111000,[.raw 2 0x3f5f57f 15 0x13e01370134012f0209012d020c04]⟩,⟨2,0x6b35783a39f8088cdf1,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c04013a012f012d06]⟩,⟨2,0xd8ee5ff019d0a8cfb48,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13f020a3605350533021e021c020f040d140f]⟩,⟨2,0x4847b666de8fc9c38b6,0x1100100121100,[.raw 2 0x17df75f 23 0x13f013c0136060a3905360f33021f02190218040d140f]⟩,⟨2,0x3ce6255c19aac9f062,0x1000110121100,[.raw 2 0x1fd775f 8 0x13f020704013002]⟩,⟨2,0x1c9e75c0ac97017ca67e,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x26178a856998576ac56,0x11011020011,[.raw 2 0x3d75ff5 23 0xa3905360f33021f02190218040d140f013f013c013606]⟩,⟨2,0x18ae92551724f81b6ca,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0x5fb6f73c89531a3fc8,0x111011000211,[.raw 2 0x3575ff5 28 0x3c363c35192e012718200a1f041e0e1c041b041a340e01be17013f02]⟩,⟨2,0x547de34bae845cd6,0x110120100,[.raw 2 0x3fd77df 16 0x13f013d013606013a0130012f020c08]⟩,⟨2,0x339de497ac4160bcba,0x1000110120100,[.raw 2 0x1fd77df 16 0x13f013d0136020c08013a0130012f06]⟩,⟨2,0x65d85db0c61e89596b4,0x1001100110200,[.raw 2 0x1f5f5ff 18 0x13f013c0137013601320a013a012f012d06]⟩,⟨2,0x42cb62ae7584aad361e,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0132012c06012f02]⟩,⟨2,0x778ff46cd2644e8f3cc,0x111211000011,[.raw 2 0x3575ff5 30 0x4b3c323a193819377d364b35192e322b012804270196240a1d7d19013f02]⟩,⟨2,0x2f925c696e14c3e25aa,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x11477bbb42edbfeefc0,0x1001010120110,[.raw 2 0x1f777d7 23 0x143f0a3d05360530142f052e052c021d080d1413013a02]⟩,⟨2,0x3e28ab5b594ac6ac26a,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x41d1a5356ec910ab2ce,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xdf199a26da04ca8daee,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x13f020a3a0a36192e0a2d0a2b012801270a243c230a1d04102d17]⟩,⟨2,0x4d2714cf906f90182fe,0x1110210000111,[.raw 2 0x15f7fd5 19 0x13c01360132022408013e01370134012f0209]⟩,⟨2,0x49032c9c2c1c00ce9ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1c233d8bd92f6f1093e,0x110012001111,[.raw 2 0x35f7f55 12 0x13a012f012d060137020c04]⟩,⟨2,0x1ad773da4fe791f0578,0x1000210101110,[.raw 2 0x1ff7757 16 0x12f022404013c013a0137013601320a]⟩,⟨2,0x348be07242bb564224e,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013402]⟩,⟨2,0x1d0fead120d91fecde,0x1010010201111,[.raw 2 0x1df7f55 18 0x13e012f012d0222020c0a013c0137013606]⟩,⟨2,0x6bfcd04dfd5fd4275b0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b02013c0139013606]⟩,⟨2,0x2c0af7aec63868a1e9c,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013902]⟩,⟨2,0x87c718b7e86190479f2,0x1001020101110,[.raw 2 0x1f7f757 12 0x12f02013d013a0136020c08]⟩,⟨2,0x1da7984ec8924c1f96c,0x1000110201110,[.raw 2 0x1fd7f57 25 0x12f0224040f3c0f3a0f3705361435052c28230412060d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17955.length) := [(0x122a012dea3a5996098c,13,14),(0x6230223807f36606d4e,13,54),(0x4435ab94638eb29adaea,13,59),(0xadf502cdb821b75d684,16,16),(0x5614abe40520ede6078,16,24),(0x2264c5b673f787ee45f8,16,46),(0x1c6ac44e20b3a860b7c2,16,53),(0xc4164ecda7f2a70aa94,16,56),(0x113fbfe07f818d10177c,18,35),(0x26c19c5130d3c98a7e6c,18,44),(0x1344399d43f495d4066,19,63),(0x1b1f771b54435a29270,21,62),(0x7ddcf9333ee4d61038e,23,62),(0x848276744a4e79398c4,23,63),(0xcac79390dc6918d2c430,24,35),(0x158467818f50e644d6aa,25,47),(0x1d106121333c8b0bed02,25,53),(0x4f69cc80c527e7479a2,25,56),(0x131d6ba6dab42540c5bc,25,63),(0x2f9637a317ab560024cc,26,36),(0xc3a265c97c07072f42,26,47),(0x8736aaf007f75b96e8e,26,63),(0x2f9cf7965961ddf94ac8,27,35),(0x19cb06e20b8b490d09f0,27,62),(0xd126430ea6532f97dc,28,36),(0x4c1599dfb01143b795a,28,62),(0x24b4152876bc7f1e23be,29,54),(0x3a4a09bd87b9509f038,30,31),(0xe48701a88938624c89e,30,46),(0xdf5c816471b3b4fec1c,30,53),(0x75716beb0316d8457b0,30,62),(0x41e7aabc6af381875e0,31,31),(0x5d701395e2db3dfc2a2,31,45),(0x113dcd9de8d4121d9924,31,46),(0xaeb12e39076d6cbd008,31,61),(0x8cc251f27d459b259f6c,32,36),(0x260763ca3191d2c058c8,33,36),(0x147f4e6a9952dfcabf58,34,40),(0x58924bc2e8ff4e37f4a,35,39),(0xc461f883de2a64ffcaa,35,40),(0x6304bec0cac794be8f8,36,41),(0x1da7d60d2e008ffae21,38,47),(0x34cfc7b5531d0d3f94c,38,60),(0xf767bb519a501c9884,38,62),(0x2eab2d50ea25cd8b181,39,54),(0x3e19c67963379d8948e,39,55),(0x720ec79ee91ba5dcbc8,40,47),(0x7adc893ec4ed3c2d282,40,54),(0xafcc2e6093c8e2208b3,40,62),(0x5576fe5fdd4da4c2dbd,41,53),(0x1973b056341fefdb362,41,54),(0x2615d64a64ff99703cb,41,58),(0x1ca4505556cdab883ed,42,60),(0x1a7847aab970f2f112,42,62),(0x53d000d6b43ab0ed999c,46,46),(0x72780d9090e59bf0a6a,46,57),(0x13cbfe0e70ac92beec3b,46,61),(0x71228129b768a6fba3ce,55,55),(0xadc7e5943f8b4dab97,57,57),(0x4d4cabc6c1c823e50ba,57,61)]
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
theorem conclusion : AffineWireTree.Solves t17955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17955

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17955 : AffineWireTree.Solves t17955 goal := N17955.conclusion
theorem solve17954 : AffineWireTree.Solves t17954 goal := N17954.conclusion
theorem solve17953 : AffineWireTree.Solves t17953 goal := N17953.conclusion
theorem solve17952 : AffineWireTree.Solves t17952 goal := N17952.conclusion
theorem solve17951 : AffineWireTree.Solves t17951 goal := N17951.conclusion
theorem solve17950 : AffineWireTree.Solves t17950 goal := AffineWireTree.combine t17950 l17950 goal solve17951 solve17952
theorem solve17949 : AffineWireTree.Solves t17949 goal := N17949.conclusion
theorem solve17948 : AffineWireTree.Solves t17948 goal := AffineWireTree.combine t17948 l17948 goal solve17949 solve17950
theorem solve17947 : AffineWireTree.Solves t17947 goal := AffineWireTree.combine t17947 l17947 goal solve17948 solve17953
theorem solve17946 : AffineWireTree.Solves t17946 goal := AffineWireTree.combine t17946 l17946 goal solve17947 solve17954
theorem solve17945 : AffineWireTree.Solves t17945 goal := AffineWireTree.combine t17945 l17945 goal solve17946 solve17955
theorem solve17944 : AffineWireTree.Solves t17944 goal := N17944.conclusion
theorem solve17943 : AffineWireTree.Solves t17943 goal := N17943.conclusion
theorem solve17942 : AffineWireTree.Solves t17942 goal := AffineWireTree.combine t17942 l17942 goal solve17943 solve17944
theorem solve17941 : AffineWireTree.Solves t17941 goal := N17941.conclusion
theorem solve17940 : AffineWireTree.Solves t17940 goal := N17940.conclusion
theorem solve17939 : AffineWireTree.Solves t17939 goal := N17939.conclusion
theorem solve17938 : AffineWireTree.Solves t17938 goal := AffineWireTree.combine t17938 l17938 goal solve17939 solve17940
theorem solve17937 : AffineWireTree.Solves t17937 goal := N17937.conclusion
theorem solve17936 : AffineWireTree.Solves t17936 goal := N17936.conclusion
theorem solve17935 : AffineWireTree.Solves t17935 goal := AffineWireTree.combine t17935 l17935 goal solve17936 solve17937
theorem solve17934 : AffineWireTree.Solves t17934 goal := AffineWireTree.combine t17934 l17934 goal solve17935 solve17938
theorem solve17933 : AffineWireTree.Solves t17933 goal := AffineWireTree.combine t17933 l17933 goal solve17934 solve17941
theorem solve17932 : AffineWireTree.Solves t17932 goal := AffineWireTree.combine t17932 l17932 goal solve17933 solve17942
theorem solve17931 : AffineWireTree.Solves t17931 goal := N17931.conclusion
theorem solve17930 : AffineWireTree.Solves t17930 goal := N17930.conclusion
theorem solve17929 : AffineWireTree.Solves t17929 goal := AffineWireTree.combine t17929 l17929 goal solve17930 solve17931
theorem solve17928 : AffineWireTree.Solves t17928 goal := N17928.conclusion
theorem solve17927 : AffineWireTree.Solves t17927 goal := AffineWireTree.combine t17927 l17927 goal solve17928 solve17929
theorem solve17926 : AffineWireTree.Solves t17926 goal := N17926.conclusion
theorem solve17925 : AffineWireTree.Solves t17925 goal := N17925.conclusion
theorem solve17924 : AffineWireTree.Solves t17924 goal := AffineWireTree.combine t17924 l17924 goal solve17925 solve17926
theorem solve17923 : AffineWireTree.Solves t17923 goal := AffineWireTree.combine t17923 l17923 goal solve17924 solve17927
theorem solve17922 : AffineWireTree.Solves t17922 goal := N17922.conclusion
theorem solve17921 : AffineWireTree.Solves t17921 goal := N17921.conclusion
theorem solve17920 : AffineWireTree.Solves t17920 goal := AffineWireTree.combine t17920 l17920 goal solve17921 solve17922
theorem solve17919 : AffineWireTree.Solves t17919 goal := AffineWireTree.combine t17919 l17919 goal solve17920 solve17923
theorem solve17918 : AffineWireTree.Solves t17918 goal := AffineWireTree.combine t17918 l17918 goal solve17919 solve17932
theorem solve17917 : AffineWireTree.Solves t17917 goal := AffineWireTree.combine t17917 l17917 goal solve17918 solve17945
theorem solve17916 : AffineWireTree.Solves t17916 goal := N17916.conclusion
theorem solve17915 : AffineWireTree.Solves t17915 goal := N17915.conclusion
theorem solve17914 : AffineWireTree.Solves t17914 goal := AffineWireTree.combine t17914 l17914 goal solve17915 solve17916
theorem solve17913 : AffineWireTree.Solves t17913 goal := N17913.conclusion
theorem solve17912 : AffineWireTree.Solves t17912 goal := N17912.conclusion
theorem solve17911 : AffineWireTree.Solves t17911 goal := AffineWireTree.combine t17911 l17911 goal solve17912 solve17913
theorem solve17910 : AffineWireTree.Solves t17910 goal := AffineWireTree.combine t17910 l17910 goal solve17911 solve17914
theorem solve17909 : AffineWireTree.Solves t17909 goal := N17909.conclusion
theorem solve17908 : AffineWireTree.Solves t17908 goal := N17908.conclusion
theorem solve17907 : AffineWireTree.Solves t17907 goal := AffineWireTree.combine t17907 l17907 goal solve17908 solve17909
theorem solve17906 : AffineWireTree.Solves t17906 goal := AffineWireTree.combine t17906 l17906 goal solve17907 solve17910
theorem solve17905 : AffineWireTree.Solves t17905 goal := AffineWireTree.combine t17905 l17905 goal solve17906 solve17917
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
    have v17905 : Valid t17905 x := by
      refine push_valid 38 t17833 ⟨negLinear l17833, true⟩ x v17833 ?_
      change 0 < evalLinear (negLinear l17833) x
      rw [evalLinear_neg, e17833]
      exact neg_pos.mpr (hneg 723 (by decide))
    exact solve17905 x (fun j => hw.nonneg _) (weights_mass w hw) v17905
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
