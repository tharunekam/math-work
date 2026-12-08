import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12736 := AffineClosure.negative t12108 l12108
def l12736 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12737 := AffineClosure.positive t12736 l12736
def l12737 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12767 := AffineClosure.negative t12737 l12737
def l12767 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12967 := AffineClosure.negative t12767 l12767
def l12967 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13007 := AffineClosure.negative t12967 l12967
def l13007 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t13008 := AffineClosure.positive t13007 l13007
def l13008 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13182 := AffineClosure.negative t13008 l13008
def l13182 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t13183 := AffineClosure.positive t13182 l13182
def l13183 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13184 := AffineClosure.positive t13183 l13183
def l13184 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13185 := AffineClosure.positive t13184 l13184
def l13185 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13186 := AffineClosure.positive t13185 l13185
def l13186 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13187 := AffineClosure.positive t13186 l13186
def l13187 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13188 := AffineClosure.positive t13187 l13187
def t13189 := AffineClosure.negative t13187 l13187
def l13189 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13190 := AffineClosure.positive t13189 l13189
def l13190 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13191 := AffineClosure.positive t13190 l13190
def t13192 := AffineClosure.negative t13190 l13190
def t13193 := AffineClosure.negative t13189 l13189
def t13194 := AffineClosure.negative t13186 l13186
def l13194 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13195 := AffineClosure.positive t13194 l13194
def t13196 := AffineClosure.negative t13194 l13194
def l13196 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13197 := AffineClosure.positive t13196 l13196
def t13198 := AffineClosure.negative t13196 l13196
def l13198 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13199 := AffineClosure.positive t13198 l13198
def l13199 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13200 := AffineClosure.positive t13199 l13199
def t13201 := AffineClosure.negative t13199 l13199
def t13202 := AffineClosure.negative t13198 l13198
def t13203 := AffineClosure.negative t13185 l13185
def l13203 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13204 := AffineClosure.positive t13203 l13203
def l13204 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13205 := AffineClosure.positive t13204 l13204
def l13205 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13206 := AffineClosure.positive t13205 l13205
def t13207 := AffineClosure.negative t13205 l13205
def l13207 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13208 := AffineClosure.positive t13207 l13207
def t13209 := AffineClosure.negative t13207 l13207
def t13210 := AffineClosure.negative t13204 l13204
def l13210 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13211 := AffineClosure.positive t13210 l13210
def l13211 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13212 := AffineClosure.positive t13211 l13211
def t13213 := AffineClosure.negative t13211 l13211
def t13214 := AffineClosure.negative t13210 l13210
def t13215 := AffineClosure.negative t13203 l13203
def l13215 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13216 := AffineClosure.positive t13215 l13215
def t13217 := AffineClosure.negative t13215 l13215
def l13217 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13218 := AffineClosure.positive t13217 l13217
def l13218 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13219 := AffineClosure.positive t13218 l13218
def l13219 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13220 := AffineClosure.positive t13219 l13219
def t13221 := AffineClosure.negative t13219 l13219
def t13222 := AffineClosure.negative t13218 l13218
def l13222 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13223 := AffineClosure.positive t13222 l13222
def t13224 := AffineClosure.negative t13222 l13222
def t13225 := AffineClosure.negative t13217 l13217
def t13226 := AffineClosure.negative t13184 l13184
def t13227 := AffineClosure.negative t13183 l13183
def l13227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13228 := AffineClosure.positive t13227 l13227
def t13229 := AffineClosure.negative t13227 l13227
def l13229 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13230 := AffineClosure.positive t13229 l13229
def t13231 := AffineClosure.negative t13229 l13229
def l13231 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13232 := AffineClosure.positive t13231 l13231
def t13233 := AffineClosure.negative t13231 l13231
end W113Vega13.C00

namespace W113Vega13.C00.N13188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x40254e86309bc9b557dc,0x110010001112,[.raw 2 0x35f7f57 35 0x13c0207e83501af331930192f082a022706a02401a01d01a01846173c144613099719]⟩,⟨2,0xf96d9717a693746e9d2a,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3e01293c240a210c1d550b013602]⟩,⟨2,0xb8f591d1c15315213158,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x4e2854a06185d704462c,0x110020001101,[.raw 2 0x35fff5d 26 0x13d0201af3e0329112702de241e21461d01aa1901aa1803a911]⟩,⟨2,0xab2a654a5fbf170a91e4,0x120010001101,[.raw 2 0x37f7f5d 19 0x13d02053e0535052e052c021d021906140a0f]⟩,⟨2,0x6cfb88b40408ea6bae4e,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x15bf5ca5f42218efd9062,0x120001010011,[.raw 2 0x37fddf5 37 0x13e0204bf3d4b3804bf357d337d3001c82e122a0a280c265020321d0284180580140dbd1b]⟩,⟨2,0x7f7ec2776ac482033416,0x1001010121100,[.raw 2 0x1f7775f 15 0x136021e3e01293c240a210c1d550b]⟩,⟨2,0x40e00d97a5865374c602,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x29e06c0589d28e725248,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020135020b04]⟩,⟨2,0x3750703376b46c3aed74,0x1001010100112,[.raw 2 0x1f777d7 27 0x13102053d0f390a38053705330a2f052e1e240420041d02182317]⟩,⟨2,0x13e86baae9ed0435ca94,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1b1a16b988e43e277d46,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x3e446e78cbff84181ea6,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x1350201040a3e373d1e38022750246e220c200c1e061d161802107317]⟩,⟨2,0x3031e1478117c779f154,0x110110201100,[.raw 2 0x35d7f5f 29 0xa3e373d1e38022750246e220c200c1e061d1618021073170135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13188.length) := [(0x1858149c0c63ac6ee0a32,13,62),(0x12e4a049a3d51fe3575aa,14,49),(0xf815e027fc0866bbb1d4,14,60),(0x14445114f012b9a2069ce,15,61),(0x8f5d98e4b87c0ee8ffa,16,39),(0x2d63fea0aa128938a96a6,16,47),(0xe3ca9669ca42245cea10,16,61),(0xd1dd79bd496d423e772e,16,62),(0x93fb6482ae086dee28c6,17,49),(0x6a77ce42e780039bede,18,39),(0x1550a360ca99c1093a618,18,53),(0x1c739c28720c50eda3a0,19,20),(0x33573437bb145138a164,19,29),(0x127f6c9055c10dbdc518c,19,34),(0x13c71159a1f5de97e96b2,19,46),(0x1ef2f7a973526536daa2,19,61),(0x495ac6e07a3f258c97804,19,62),(0x9accb2d395dea70e4b4e8,20,36),(0x1d45061beb802307f8f88,20,56),(0x28c74b4e7171242460b8,22,39),(0x6db2f119257021e8c5ec,22,60),(0xf708d2bd2a26d6c848aa,22,61),(0x1527a46f9a6683730f828,22,62),(0xf315d8722c4c17eb72e,23,56),(0x581a6eb3c0dcbafc147a,24,53),(0x13740971459fa0610cc04,25,43),(0x25660adc4657b6324441e,25,48),(0x25240addc2888d0513ba,25,54),(0x4f664be0e3f60b7630a,25,55),(0x3044b8cb0ccaf2885618,25,57),(0x197a9f847e19e1699df4,26,39),(0x131067911be1c7db014b6,26,49),(0x384773a72d964a0ec421e,26,53),(0x224877faf56bf0aa0d14,26,61),(0x18d87278822a6d0aeebba,27,53),(0x15f2cd0158a3e8583430,29,29),(0x5562a78fea49a986fba9c,29,36),(0x2887d69c3c52a02cb5bc,29,39),(0x1dccc06d993df526bf8,29,42),(0x5d793001c3f0b548e6e,29,46),(0x1f7d918d143f4b5768a22,29,47),(0x26c90c2a03b0f8b592b16,29,56),(0x9960e7cdd965d6cf09a2,30,53),(0x3e4513ff9d8f06508ce,31,39),(0x70b4baf270b642c4ccfa,31,46),(0x13f070ebb94a05eaaa416,31,62),(0x89576fbebf9c9b78cc68,32,36),(0x119760a5cfefe88c1b740,32,55),(0x2f893227d0474a637846,32,56),(0x345b6fd2d347a7a0cf82,33,39),(0x1761336604e756dd67d40,33,61),(0x4a6d1a575b0c2bfe62736,33,62),(0x69cfe9757a09a345cefe,36,38),(0x2806587b4a4e45a26b12,36,42),(0x44515bc6875574e07b9,39,39),(0x576b7c0b5e4bd864c8,39,40),(0x3090033fb9d798e1ffb,39,41),(0x42a74c64c1cda78e1a3,39,42),(0x1c01a9f44b3a91e54b1,39,58),(0x3118b6f9d78d3149b75,40,47),(0x8c5fe42e450b78c11bb,40,53),(0x1ab763cc8ca97ee4bea,41,47),(0x1c956022a510e995ee16,41,51),(0x8da374905f5e1c19e4e7,41,53),(0x32e64857e15bdf67fccf,41,61),(0x28753c4559aec84f0ba1,41,62),(0x276eccd38e6649555b4e,42,62),(0xb1d28ffcc8ccf9cd3ea8,44,44),(0x26a1204b6295374488b2,44,51),(0x41811ac109bbc14e957e,46,48),(0x282e25aaab103598e9ac0,46,51),(0x9e34427cc38016d105f1,48,56),(0x3c6ac7ff177d11416e82,49,54),(0x1ec1beb061df7c9be3005,55,55),(0x157cd658fc00b137036be,57,62),(0x21b89ee596b79258db73,58,58),(0xddfa3b8ca603fd1df022,58,62)]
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
theorem conclusion : AffineWireTree.Solves t13188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13188

namespace W113Vega13.C00.N13191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,87741,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,9979,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x19ae5,0x110101021100,[.raw 2 0x35ddf5f 8 0x13f020140022204]⟩,⟨2,48530,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,37303,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020140022204]⟩,⟨2,0x2ba07,0x112001010011,[.raw 2 0x35fddf5 6 0x13b02013e02]⟩,⟨2,48017,0x1002110101100,[.raw 2 0x1fd775f 6 0x13e02013b02]⟩,⟨2,0x244ea,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,58751,0x1001010120011,[.raw 2 0x1f777f5 8 0x140022204013f02]⟩,⟨2,7281,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x271a6,0x110010001112,[.raw 2 0x35f7f57 35 0x13c0207e83501af331930192f082a022706a02401a01d01a01846173c144613099719]⟩,⟨2,13142,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,96492,0x110110201110,[.raw 2 0x35d7f57 17 0x53c0a22041e021d021802100f0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13191.length) := [(1333,0,0),(3693,0,1),(5484,0,2),(3897,0,3),(3161,0,4),(4331,0,5),(3843,0,6),(3365,0,7),(4222,0,8),(2216,0,9),(2950,0,10),(3778,0,11),(3440,0,12),(312,1,1),(4243,1,2),(3180,1,3),(3550,1,4),(3874,1,5),(5414,1,6),(3726,1,7),(4300,1,8),(2096,1,9),(2821,1,10),(2011,1,11),(3127,1,12),(0xdb538,1,14),(1519,1,39),(0xc7843,1,56),(422,2,2),(2153,2,3),(3497,2,4),(2385,2,5),(3933,2,6),(4001,2,7),(2279,2,8),(5217,2,9),(4858,2,10),(3276,2,11),(3884,2,12),(54054,2,39),(0x2ca94a,2,61),(2063,3,3),(3824,3,4),(2878,3,5),(3092,3,6),(4562,3,7),(3455,3,8),(4723,3,9),(3649,3,10),(2371,3,11),(4115,3,12),(1781,4,4),(3402,4,5),(2240,4,6),(4140,4,7),(4134,4,8),(4852,4,9),(3435,4,10),(3345,4,11),(3725,4,12),(1376,5,5),(3904,5,6),(3760,5,7),(3450,5,8),(4224,5,9),(4317,5,10),(3331,5,11),(3799,5,12),(1841,6,6),(4416,6,7),(2989,6,8),(3407,6,9),(3803,6,10),(3255,6,11),(3865,6,12),(1377,7,7),(3388,7,8),(1762,7,9),(3353,7,10),(4133,7,11),(3967,7,12),(1089,8,8),(4922,8,9),(4085,8,10),(4216,8,11),(3219,8,12),(1042,9,9),(2739,9,10),(5014,9,11),(3113,9,12),(1480,10,10),(3526,10,11),(3074,10,12),(0x34277,10,39),(0x9aa73,10,61),(1418,11,11),(2966,11,12),(1863,12,12),(89500,12,56),(0x2dc34,13,53),(24977,14,36),(0x3e536,14,57),(76449,15,61),(41029,16,53),(102,19,20),(0x47226,19,34),(0x1e5c0,19,35),(0x458e9,19,43),(0x26635,19,46),(0x1a3387,20,36),(0x1b4f4,20,44),(57038,20,49),(0x4cd24,21,61),(80023,22,44),(0x57390,22,61),(0xd942b,24,53),(0x8e68f,24,61),(0x47fa1,29,46),(0x1fa9c,29,53),(32689,32,61),(0x3adc9,33,61),(0x86c3f,34,51),(0x127228,34,53),(0xf1c4d,34,55),(0x371c53,34,57),(0x469f5,34,64),(0x17a325,35,36),(0x77602,35,62),(0x12300d,35,64),(0x229141,36,53),(0x94b99,36,54),(0xecdd6,36,59),(0x82528,36,63),(20722,39,43),(16900,39,44),(20377,39,48),(24677,39,49),(60259,39,54),(5095,39,59),(0xac273,43,53),(0x2b43d,43,56),(0x12d107,43,57),(0x52ed0,44,46),(0x610aa,44,47),(0x32966,44,48),(0x2c731,44,51),(0xc5040,44,53),(0x9abf5,44,57),(0x10b40a,46,51),(0xe819f,46,57),(0x336b1,46,60),(0x4abb0,46,61),(0x2f82b,48,61),(71685,49,56),(0x805f4,53,56),(0x2a859,53,61),(0xd227c,53,64),(0x1383fd,57,61),(40088,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(275,![5,40,-12,1,0,-3,2,7,-38,16,8,9,1]),(22671,![1,2,1,-4,-1,0,1,-3,1,-1,1,4,-1]),(720,![9,17,14,-40,-13,1,6,-27,10,-7,15,37,-8]),(222,![40,30,-34,-21,-36,-17,33,26,-13,-16,27,-39,18]),(2518,![10,10,-17,-25,-4,9,22,-39,2,-4,31,31,-40]),(1271,![28,10,-40,-26,-18,-30,11,23,0,23,23,-27,14]),(1264,![6,35,-5,-4,2,-6,0,-31,4,-16,19,40,7]),(728,![28,11,-40,-10,-1,-3,-13,10,-25,27,15,-6,0]),(121,![5,27,11,-11,-21,2,40,19,-29,-21,-2,-14,9]),(740,![16,-40,-23,-1,27,-8,39,-24,-13,-20,5,2,-10])]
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
theorem conclusion : AffineWireTree.Solves t13191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13191

namespace W113Vega13.C00.N13192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe0e26c51a4886092b8,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x33b1050bb71dc68d68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xab410781bda6eac40e,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x3f38956117e2079894,0x110101011200,[.raw 2 0x35ddd7f 6 0x13f02013102]⟩,⟨2,0x15d1e1e99436185874,0x110121000001,[.raw 2 0x35ddffd 10 0x1380224040136020104]⟩,⟨2,0x2d2248e60894b9128a,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x4c56f5ba23b35aeee,0x120100111100,[.raw 2 0x37df55f 8 0x13f022204012b02]⟩,⟨2,0xa82d42aaaaa1c64f2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013f022204]⟩,⟨2,0x26313160a3714701fe,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201400136012b022408]⟩,⟨2,0x391c8f7272246cc0d8,0x112001010011,[.raw 2 0x35fddf5 6 0x13b02013e02]⟩,⟨2,0x13e6947f606f253ba8,0x1020110101100,[.raw 2 0x1fd775f 12 0x1400136012b022408013b02]⟩,⟨2,0x89e15a0dd13fffd362,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xbbc0eb31db5a1445a6,0x110010001112,[.raw 2 0x35f7f57 35 0x13c0207e83501af331930192f082a022706a02401a01d01a01846173c144613099719]⟩,⟨2,0x9d15bf525a384392b4,0x110110201100,[.raw 2 0x35d7f5f 27 0x14400f3d143814241e220c1e021d0a180210040f41150135020104]⟩,⟨2,0xda6de070368939dde,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11014002]⟩,⟨2,0x24f84433762fb22532,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13192.length) := [(0x19db0f8bc72dbc4ec50,1,16),(0x2c60a23dd376e10a56c,1,25),(0x4066433f0acf810b30,1,39),(0x4e20beff181a7aa042,1,42),(0x770a149e0ff6f41eae,2,39),(0x52283c4a929023f75c,4,39),(0x2541b336b5e20ef6c24,13,53),(0x2b84d181ccbd8892,14,39),(0x1d7329fdef337fd36d0,14,60),(0x6b0b4a682f7e01983a,15,64),(0x68c6cb9733197768b4,16,53),(0xaf6527a2f6ad00a892,16,64),(0x3fba46eeae145397c8,17,44),(0x6403241f63794e56b0,18,64),(0x3fba46eeae145397c8,19,43),(0x1b6d17adc1e46783652,19,46),(0x728d78a3c3bbf433fa,19,53),(0x7ebb50335995ed36c,19,57),(0x29dd87e5239b1062d0c,20,36),(0xd477e88174009618,20,39),(0x1bcd0b6b6e0b5feedbc,20,61),(0x15b911152d6d2a3c1e,22,61),(0x2fee936aadcd0f72dc,24,53),(0x33ca63aae4ebca3b8ce,25,48),(0x2c1aa69834cef8e3748,25,53),(0xc099851f5e0a342170,26,61),(0x69b8c878001c6eedfc,29,29),(0x9e9953886516110730,29,46),(0xbe79d576d84634dfd4,29,53),(0x206e4a0b1c21bb7b52,29,64),(0xa5148ed37e6d5964e4,30,64),(0x5dad68927dbec87afc,31,35),(0xf93b0bc044282afae,31,57),(0x31474975cf0cec73e56,31,64),(0x16efb39ed34f223f096,33,57),(0x46568d1242f2961948,33,64),(0x480735e4d0370e416c,35,48),(0xba901d6a156933835c,35,49),(0x2561639edd6f5012c48,35,51),(0x72cf30086a1d543624e,35,62),(0x138502a96fae94e97a22,36,43),(0x1725cc769deb0e856c6,36,46),(0xb0e9734f60e17d749ec,36,54),(0xde076f8b94ed0c492ae,36,63),(0x6f9a5bc3f1628290a9,39,43),(0x11cc9ee98d0c2f7f4,39,44),(0x15c3a75cf0601b9f9b,39,45),(0x1e7a9d6736d42b35a1,39,54),(0x3092a959cea1115865,39,59),(0x1095303beaf6fc9e73,39,63),(0x661d2f95edc525f24,40,57),(0x1d8eca1f05296ce381,40,64),(0x26c579c8e08434b32c,41,53),(0x25052fda12b90a68a5,41,57),(0x2d2d2939bec27713a6,41,64),(0x1f941a5a4287557dc0c,43,47),(0x261e0c8f17e473d1af2,43,55),(0x62174a7c9ba24efb4c9,43,56),(0x5277c63877bed7fdba7,44,53),(0x1aec1d314c514ff0ef0,44,57),(0x4c77e763067e581acbb,44,62),(0x4269c6ff2cfeb461c0e,45,57),(0x14c04f867988cef6b4b,46,47),(0x11126aad8bcd532b4d9,46,48),(0x1653eb54ae58367c5b,46,51),(0x128518374e573a1060f,48,56),(0x1b775fe079cec10e83f,49,49),(0x78b40b478b2e3904b6,49,58),(0x6ca9d31c376316cc63f,53,60),(0x969de2cf10755f68756,54,55),(0x2866fb7637cb9edd241,54,61),(0x23255b23e1c03398cf0,57,57),(0x695f0ead1c4e6118c4,57,61),(0x114b731a23d224a19c9,58,58),(0x309e8be22ad1fa8ca35,58,60),(0x54cdca19500cfae52fb,61,63)]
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
theorem conclusion : AffineWireTree.Solves t13192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13192

namespace W113Vega13.C00.N13193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x353bc5c8f1cf67b1ec016,0x112001010011,[.raw 2 0x35fddf5 6 0x13b02013e02]⟩,⟨2,0x1ac2650ebf5f05d612d90,0x110201010011,[.raw 2 0x35fddf5 8 0x13b022404013e02]⟩,⟨2,0x348c02558230b06b08c78,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x50869f98c8e99d45cfa54,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x2fcabc516d03d051c9848,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x85a8a7bd282bdc894d6,0x1001010101102,[.raw 2 0x1f7775f 17 0x13e013d013501310203020b013b022404]⟩,⟨2,0x107420df00861082f0fbc,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013f02]⟩,⟨2,0x46a02baeb8c7364936446,0x111001020011,[.raw 2 0x357dff5 8 0x13b020136022404]⟩,⟨2,0x1bcbb9ec6174bff3f8a4,0x110101011002,[.raw 2 0x35ddd7f 27 0x33d0439033803370133042f022e0c240220021d02030e17013102]⟩,⟨2,0x22577a98fa2285403f7b8,0x110101001102,[.raw 2 0x35ddf5f 8 0x13302013f020404]⟩,⟨2,0x170c6d55a0eabf1f6129c,0x110001012011,[.raw 2 0x35fddf5 6 0x13902013e02]⟩,⟨2,0xb8339a4b1ed60cf239ba,0x1001010100112,[.raw 2 0x1f777d7 27 0x13102033d0439033803370133042f022e0c240220021d02030e17]⟩,⟨2,0x562eff1faefe290e57dcc,0x2001010100011,[.raw 2 0x3f777f5 8 0x13f02012e020204]⟩,⟨2,0x179c0ba9dc8344b269658,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13f02012a012901280127012614214620141a01af11]⟩,⟨2,0x8ec65e7285266286ff87e,0x1001010100012,[.raw 2 0x1f777f7 42 0x13f0204a63d01af37079d3505d53301af3001af2c0828162606b421018c1d501b01961801dc0f148f1b]⟩,⟨2,0x243153bd9ae149d8f59ce,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x95162e85570cd147c2750,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x149fc2af51ecbea1db898,0x100120111100,[.raw 2 0x37df55f 23 0xa3f053d053c0539052e0a2c021e021d06180a13012b02]⟩,⟨2,0x4158b2307ee23a710d1a4,0x110021000101,[.raw 2 0x35fdfdd 23 0x13d012c012b060a3f0539052e021e021d06180a010a0f]⟩,⟨2,0x3696d5726af9182f283dc,0x210010001111,[.raw 2 0x3df7f55 31 0x13c0201fa3f193d1936193501962e01962c022703263c1d0a18281101fa17]⟩,⟨2,0x6f347e756fa620576afc0,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13193.length) := [(0xe52b6946ec8c07465ba,13,39),(0x697f92fb6edb00e2f3fe4,13,51),(0x104b172b1da652bb822a84,13,53),(0x6c602dfff5fc2407c4726,13,57),(0xce1046e0bae9dc4ef6376,13,63),(0xaf091affe51911b2970,14,33),(0xc6e5987591fd1bcc5068,14,39),(0x1f25c8b11254c10e5f524,14,55),(0x7abfebda1e6fdff1d754a,14,57),(0x92e33f9068a49d1b7bf6e,14,58),(0xca4e59f945a6cc2be72b6,14,60),(0xe3fa66db5135d5e11c3d6,17,44),(0x458f6d258b4564d301e62,17,58),(0x1fbf0d35e6b9c633df640,18,59),(0x900aff2c8cc2a3939f680,19,57),(0x22c8a53369ce2e7634314,20,30),(0xc0836202512bd1b52bfe,20,39),(0x7cdb996eb7961cb7d28de,20,44),(0xb5b28f71c50c6d86ab04,21,39),(0x92e33f9068a49d1b7bf6e,21,56),(0xacae165e4338d24fba5e6,21,63),(0x36ac1247dcca6bcca096c,22,25),(0xdf1e22d9c8b4476d8ca24,22,63),(0xbd6845de056ee01be90c,23,24),(0xfa1e951923cfe97601ed0,24,24),(0x62322989a6cf34dad65ac,24,32),(0x5df41f7bdac0a9743700,24,39),(0x49fb5e65771a620613c6,24,55),(0x782879338ab41013a323c,26,46),(0xd995a1180550ec94663dc,26,61),(0x75c004050526296275756,27,46),(0x57c5260a0a6b90eb0b704,27,51),(0x35663cb97a291fd13ab1c,28,44),(0x77e66bbafb6d0d8da4cc6,28,46),(0x35cfda87c2c7cbe9203a8,29,29),(0x1378ec55e4ea04b4cbf4c,29,30),(0x39e523242dbf16c6850cc,29,31),(0xca15745b7a273dc9f0f6,29,39),(0x780a5bccb82385323e6e,29,42),(0x112235f418361e144407e,29,44),(0x94fa89f1d244ae9abd0e,29,51),(0x7c2aed243286fcff22b14,30,56),(0x10797f8fff4d0eed37486c,30,61),(0x32149566f592a3609e1be,31,43),(0x2ef491cf4abb67ba7722,31,61),(0x521b770c3b41bd4c66b6c,32,32),(0xd83176724a931edadcf6,32,39),(0x7367b46edd457ecba00a,32,40),(0x76605c3304f316abd9c0,33,39),(0x25c0c9088855110d870fec,33,46),(0xa19c44294e446bfca46f4,33,61),(0x2ebe78bf0fabf6994ac66,36,38),(0x2d7094419a183b92a421a,38,46),(0x1bd7a6e03aefc861e19ff,38,53),(0x10ab31a9912def7405f0,38,55),(0x30103b023eaf2015f2c79,38,61),(0x5a3f064bbcc9fde163f28,38,63),(0xca86c0b0f5b69ae0d53f,39,43),(0xe17363c35bb38614944a,39,44),(0xc43e0adcbb53348741eb,39,45),(0xca7a58604b14556f730b,39,46),(0xb39ca836de673c6222b5,40,48),(0x1c37167209930f9512f8f,41,46),(0xb378798fffd9a3737636,41,53),(0x15d349e538d9b8054f898,41,57),(0x5e17b596fff38ab2ff62,41,61),(0x17d065e2350c2a774d301,41,63),(0x1ffb19b21a582d6082933,42,44),(0x4d75e1bb2ab8db57d99b,42,46),(0x119e6778aac4fb4f626c,42,48),(0x101cd018f800f4ee73836c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13193

namespace W113Vega13.C00.N13195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10bb46f4d04d0de613a95fca,0x201001010011,[.raw 2 0x3f7ddf5 17 0x13e0205380535053302180610020f0f0d]⟩,⟨2,0x1f09161dc999fc8e518a6b0,0x102001010011,[.raw 2 0x37fddf5 17 0x13e0205380535053302180614020f0f0d]⟩,⟨2,0x896ea2be7a94577b04e3a82,0x101001010012,[.raw 2 0x377ddf7 19 0x13e020538053505331e2402180616020f0f0f]⟩,⟨2,0x5ffea143548efd2a32c853e,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x3e6d39323d0114a961cf08e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xffd32ad373cd55e2d6c6a8,0x100101011102,[.raw 2 0x37ddd5f 14 0x13e01360133022408012b022204]⟩,⟨2,0x1a81a64a1f0de26f2577490,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x1a765141a141395322e4f84,0x100100111102,[.raw 2 0x37df55f 10 0x13c012f012c06012b02]⟩,⟨2,0x118826b62e4ff8ae5540952,0x1012110101100,[.raw 2 0x1dd775f 17 0x5380535053302180614020f0f0d013e02]⟩,⟨2,0x229da5aafdb2b58e9df73d0,0x110101001102,[.raw 2 0x35ddf5f 14 0x13302013e0136012b022402220a]⟩,⟨2,0x2cd4fa2e4ebf6eadb38de16,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x572afd59c7efc66e7a56780,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x1db08ea49574c98823be02,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5c0764863b6ace433caf04,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x7d9e74abfe80b5dd74c797a,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x4e0fcace0829bf3dccf2930,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1660a25d14145a3353fa620,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2bfc1dd8d15da8f4fc58984,0x100120111100,[.raw 2 0x37df55f 25 0xa3e0a3c0538052e052c14240a230a22021e08180f15012b02]⟩,⟨2,0x537fefd881b028e37ecaaa0,0x110010001121,[.raw 2 0x35f7f5d 6 0x13c02013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13195.length) := [(0x93ec8640f7a8e9f7c0e850,2,39),(0x200b7611d804b4acf544980,13,51),(0x4bdd3ec47d35b0fe444539e,13,56),(0x395ec413c81a9b89f2d5f9c,14,25),(0x1069b2c971a30bca3e8ad44,15,36),(0x19dbffa672321afbca9de13c,15,44),(0x330bf4cb24c4f243ee95ed6,15,60),(0xc3f462ee3b97d4c2f607754,16,16),(0x7843d1bb2a5982ecd4fd578,17,44),(0x26e2d8d966d13a91dcdacfe,18,44),(0x61acef3df286eaa2625e5a2,18,46),(0xc3f0e8fd0976ee43e390ad4,18,62),(0x1136bc58b782ecc75901378,20,39),(0x886d81384655cbaa9d3fd68,20,48),(0xc3611ed021753ab12bb946c,20,56),(0x6cc2ee537a84665267f1e42,21,49),(0x4882a5dbfdd056a51d51958,22,25),(0x189717bc3f74babe8630b88,22,30),(0x1103b4b54693844d31ae21c,23,29),(0xe986d65ada2357a96942f86,23,59),(0x69eee45a77103c504453008,24,24),(0x236ec952d5eaf2df205b840,24,25),(0x2a1de59b4024b471ecae5c0,24,32),(0x2ffdbf31a000734a63d41c,24,38),(0x22629b066b9b772fee4f3ea,24,53),(0x2dc4b5a4aaf0265c17d03a,24,55),(0xe26d9487329d971b0fb7d10,25,47),(0x39acd074feff110ccad1f80,25,51),(0x26a256812622d0e9787ca8fa,25,56),(0x8b2925b6379372299b59be,25,58),(0x24141e607124bdc4aa1169de,26,53),(0x61acef3df286eaa2625e5a2,27,53),(0x192fdab075fc8691b87517c,28,32),(0x38bac493907b4a50df1af3c,29,29),(0x7022df7d5f6f3fbb8c063c,29,39),(0xf6fcddc82e3be087d2269aa,29,56),(0x87d60fbaf9c698b424fdeb2,29,62),(0x29b23d86e9c146d2e3cbb2c,30,34),(0x59b0dfe404c60e0abd96f04,32,34),(0x5e61014a4802448ea52a88,32,39),(0x6b36aec43844617696adcd2,32,56),(0x165efc334356b65d445cc628,33,51),(0x30dbd9f4afa15b2c1d0d6f8,33,56),(0x81860f01239432ff7c13e6,34,40),(0x193536a5cfe1ec150aca96c,34,41),(0x51ce6dc8edaf0b54b1448e,35,38),(0x2a5d1dcaf7169638a41ffea,35,42),(0x3e6dcc8120ca598c956335c,36,38),(0x64c96133fd433fd70642452,36,42),(0x3084c1f2d14f650ac5618db,38,48),(0x3d93fa06ff2b2574ba176dc,38,53),(0xe7c88c5b45d0a1238ea1de,38,60),(0x2ad55f996bb037564da907a,39,43),(0x2f18c2f6ee8a041db61a340,39,44),(0x1ad9b327cd360e23d2c4875,39,48),(0x3fcfc21c9bbcaf05e551b63,39,62),(0x16e52641033a175796a8246,40,44),(0x4501763dd4d46ba6c629794,40,46),(0x3070bac1ce9bd47e6d8469b,40,48),(0x2b277f9a5e30eb366f27795,40,54),(0x1b76767d35a3c8efaf2d499,40,60),(0x1bbfc6c50812bf975e4418d,41,46),(0x13238c84213e4261890e794,41,48),(0x37076b598eac1d09a46cdff,41,53),(0x1b65602fd39c95aa150fb88,42,43),(0x9dfbb1c0b3d14e711f4338,42,44),(0x2a61aafe009e34f8c2af8c,42,46),(0x10de2e26f1383fe538b561a,42,53),(0xc5367677edc0d68bc04b08,42,57),(0x842a9b00ba1ea79c152a27,42,61),(0x1430290e849b700a285601b,42,62),(0xf1e4e68b80fdcc629b6c916,51,61),(0x315754713cea95bb0b032ede,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13195

namespace W113Vega13.C00.N13197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7a3ce36e13114495fbcdc,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3f01293c240a210c1d550b013602]⟩,⟨2,0x416daa74882bcf83ae720,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x25a5593d1cc1f2befca44,0x110010001112,[.raw 2 0x35f7f57 32 0x13c023c3d02c0353233462f052e062a01f02408210220321d34181e1703c719]⟩,⟨2,0x2986f596273d373a7b824,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x48eac34dc05b2e4b97d2c,0x110010001121,[.raw 2 0x35f7f5d 6 0x13c02013d02]⟩,⟨2,0x321577415442f57c6feec,0x120001010011,[.raw 2 0x37fddf5 34 0x13f0201c83e7d3832357d334b2f012a092664221e1d50182816019614140e05a31b]⟩,⟨2,0x37ae4193e86407e17aee0,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013e02]⟩,⟨2,0x25ace0a6057a9c1f6ac40,0x1001010121100,[.raw 2 0x1f7775f 15 0x136021e3f01293c240a210c1d550b]⟩,⟨2,0x2169e12ffcfad9e516848,0x110020001111,[.raw 2 0x35fff55 31 0x13c02193f193e01af3d01c838192e192c0127042602ac2446195a1802de17]⟩,⟨2,0x1cf2c5234bfbf4e10d3c0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13e02013b02]⟩,⟨2,0x16501dadd15919562f140,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x2562347f35dcee8c132a4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xd8673050973e3d1589b0,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x135020f3c052f0a24021f021d021b021802101411]⟩,⟨2,0x6ce39a24a222bf41ae18,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x5783e8885ea87dfff4a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13197.length) := [(0xb9d98647c2427cf2483c,11,51),(0xc73d8e9ba9ddf7bd1010,13,51),(0xef79f61a0471e5d4a4b0,13,53),(0x80b2214323a91dcceeeb4,14,49),(0xaf5afae5b6a766f429f78,16,34),(0x18fb30dedfb149182d62,16,39),(0x80ebc96736697dbdb895c,16,47),(0x3400195dc7e84b65318ec,16,51),(0xc004bcb02d469c64a054,16,63),(0x8700e22c05d1c1a769fd8,17,44),(0x28f0fc930307cebf6df64,17,49),(0x4a5789ce180a8c1f80ea4,17,60),(0x63623d6369c593388d9d0,18,34),(0x5c4005645c5266b3f74f8,18,46),(0x153e616b0fdc7046a847c,18,51),(0x2658014294394e32b86cc,18,62),(0x8c060ee3ff88a53f77988,18,63),(0x3b2fbe47c4bca6abbf290,19,34),(0x1960f9b3cf280470e7804,19,46),(0x591fe796a82045696d290,19,63),(0x3dc64b814c5ff16716f78,20,25),(0x3a54252ff33f464cad6ee0,20,36),(0x6ad23c0f5d353cdb8682,20,39),(0x30ac93481cf73873c8a50,20,56),(0x72565efcdf014c88536e,22,39),(0x5bc0bb90d37bf4a0aef4,22,56),(0xb2be8eec8b956579598ac,22,60),(0x3735b6ccd7199da83aa08,22,63),(0x903b7ebff89d36f8fdc94,23,56),(0x2b648ac653abeccd16f7c,24,44),(0xaa387ec4715200d7de6cc,24,48),(0x110af6185483d59d025ec,24,49),(0x55e9c84bdc39f646c933c,24,55),(0x25bfb0758e40225f69694,25,43),(0x42465e777c916142f3998,25,51),(0x13ed55f79d389241f3f4ec,26,53),(0x69b8e9cc5d9c5449db90,27,39),(0x651e79bd7146546935928,27,53),(0x200467c3b9b6f09c9d92,28,39),(0x542d32c7aaf795fb9934,28,56),(0x4bb903c6fbe6561b38298,29,29),(0x5c7f827f6283e146d142,29,39),(0x3243e6cc43a63de8559e0,29,44),(0x12edbafe9fa0e5126e770,29,56),(0x649285b53b41b2c33d840,29,63),(0x1b014f8677bf35e1175ff8,31,63),(0xb2ab7cf6b4595801fdc8,33,39),(0x5394cf5f40fe8149c1d4c,33,56),(0x1207282448f5f33c58acb8,33,63),(0x14dc35ac0981d7d4d07078,34,47),(0x3d790a63afac0e195b48,36,41),(0xa0c1d16290f5ecfa1cf48,36,46),(0x3777c6072bc18b57628eb8,36,62),(0xcbe39bfa651c4e4767,38,39),(0x678f37f1c64d0a879a40,38,53),(0x504830f3e3f547d6989,39,39),(0x758e90edf86b4c6774a,39,40),(0x156a80d9ac12e2e1e3b7,39,42),(0x595a46688463266de5b4,39,51),(0x11ea0e946fe02485c32f1,39,58),(0x58db38b40cf173b40536,40,51),(0x3abd94da206f2f43fe60,40,53),(0x2d03554c8574da57673b0,41,53),(0x215749714544ecfe25c30,41,63),(0x1a831514a0e8338a9d504,42,63),(0xf1a632479bfd20a3bbe9e,44,48),(0x18398c05c6ceb5bec360e4,46,51),(0x89089fe883a4387c9f53c,46,60),(0x62dea53ab02156937f5da,47,56),(0x2b2efccbc54e9866ce4444,48,56),(0xf7da11f95f0a19a0f2bd8,51,52),(0x141a6893c4192517e0f148,54,55),(0x19168a12517a2860ce71cc,54,60),(0x13673fc78b68bd1e32a626,56,61),(0x17f03ff0f8b27c9c529f5c,58,60),(0x27c11621e5c113f2b8efac,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13197

namespace W113Vega13.C00.N13200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x30cbc9498d0cb84be3f9f6a,0x2101001010011,[.raw 2 0x377ddf5 6 0x14102013e02]⟩,⟨2,0x196a0430cf038c82b6224ba,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x3821e986afc670109ef8b2,0x112001010011,[.raw 2 0x35fddf5 6 0x13b02013f02]⟩,⟨2,0x2ea841d9574992030c91808,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013e02]⟩,⟨2,0xc186b5a9f224f007d06918,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0139012c06]⟩,⟨2,0x16e672ef4b4ba451e9c72c2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xf7841138de9a9be4987a36,0x1001010101102,[.raw 2 0x1f7775f 12 0x13f013c013506013b022404]⟩,⟨2,0x201e6ea1e64150fa2bf94da,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020140022204]⟩,⟨2,0x8a198bae9c6523201d30f2,0x1101001010012,[.raw 2 0x177ddf7 31 0x141020f3f143e1e3819350a340a334b300f2c14241e233c2208200217501b]⟩,⟨2,0x6ef24be178ec7b631ab4e2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13e02014102]⟩,⟨2,0x67091d46bc3b716c7c0f6,0x1001210101100,[.raw 2 0x1f7775f 8 0x13f02013b022404]⟩,⟨2,0x127a5d0345f359d4e80197c,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x4b988038623886f020d400,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0xcbba63da5e71175b47613c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xa8970e4c53bbd88a6b29e6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x22301eb78bd5c4cdbd9da4,0x100102111100,[.raw 2 0x37df55f 10 0x13f0139012c06012b02]⟩,⟨2,0x5b27f5ef73488c3b0c6548,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x131cf2f3b9269add1ed116,0x110110201110,[.raw 2 0x35d7f57 17 0x53c0a22041e021d021802100f0d013502]⟩,⟨2,0x1185a0b5aef1a82340bf9d4,0x110010001112,[.raw 2 0x35f7f57 32 0x13c023c3d02c0353233462f052e062a01f02408210220321d34181e1703c719]⟩,⟨2,0x85e7b661ec9dce2110a07a,0x210010001111,[.raw 2 0x3df7f55 19 0x13c020141013f013d0138012e012c0222020f]⟩,⟨2,0x96d9b85260b1fa1d1297c4,0x110010001121,[.raw 2 0x35f7f5d 6 0x13c02013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13200.length) := [(0x25e464f47a6d9cc46f1bb36,13,53),(0x2e11efaeb6c77fee71df70,14,57),(0x2514bf8900faca3a9af1f32,14,60),(0x86292f6da4f2a9284d7512c,15,36),(0x4a66f1b9007ddccba4decc,15,53),(0x9397623272ef6c0709f2f0,15,57),(0x16689d2848331c26ced28ec,16,16),(0x1f35a9198ecc59a006163ec,16,36),(0x50d615e433602ecc05dee72,16,53),(0x8060d4d0913d58698d825d8,17,44),(0x2bea0e53e4c812ba8d9bb84,17,57),(0xe885764cb3da366db5b630,18,44),(0x6aa8c38effb6121308ff2,18,46),(0x64139d9477763812071b54c,18,57),(0x382bfa4a73f9cb374155168,20,36),(0x2494c6a5d22112802d9d23c,20,48),(0x414513f5802258aa72cca68,20,53),(0x2fb5d75ef685a49c012f9fc,20,56),(0x2a899164bbd343fab6e3a02,20,63),(0x2adfcbd00f66a070ad45a30,22,36),(0x1e79db0f6490d6aa76d1174,24,24),(0x3b8a4c4e2536e687be61b8,24,32),(0x9815d7e191c92c167b4d35c,24,53),(0x2bd0764442dbf3da394f830,24,55),(0x5add4504787a4fe4c0970f4,24,56),(0x1d468913b5e99d9e3072964,25,34),(0x221917eec956f1bfb19c454,25,35),(0x234623a46cef7f59d3d6fee,25,49),(0xdd7db21a52fd2bf508b76d2,25,56),(0x35ce84a02268b8298852c6,25,60),(0x414513f5802258aa72cca68,25,65),(0x6da1d81bca274f20ae35c38,26,35),(0x172850bc3e4c9dba6b8f45e,26,44),(0x2221c173f79bd468c99c816,26,53),(0xa9d5ce6a4467f04cab8288,29,29),(0xa6a8e4676ac49ddb9b0ed8c,29,36),(0x11b869a46f2963101bf33fa,29,46),(0x9c448129f4e5b00cfa60c84,29,56),(0x29f82894ffd43955d7981f6,29,57),(0x738064f5eb6d2b49ed582f0,29,61),(0x3601efb82db62e3cd1e3f12,30,60),(0xecae801756e7134cf0f48,32,55),(0x3ee19692ebd375e905e5df4,32,56),(0x371dc8ad3794852159e9eee,33,56),(0x1f2b8bcad9663b746c26,34,41),(0xcc065e5fb8d21577fd59a0,35,42),(0xd0671f3552bdfcc9a0ed70,38,60),(0x33fe13fd6c043ca4bce56,39,39),(0x140962cc7b472ad2aa9543,39,44),(0x1a2017470cdd07bed4bead,39,45),(0xa99c60ddc5b4682ed4064e,39,48),(0x451ed509c824f789f63ab9,39,49),(0xba967ae06a8ffb4126c099,39,61),(0x32968267eec4cb29e49e3f,39,65),(0x4c32dc32c6115046944296,40,46),(0xfd69fe3b6932cc78759eb4,41,53),(0x3f8eb22b781fea0f13ab84,42,43),(0xa7907e2aec0f5e2bef8c838,45,65),(0x6066f5e2e28d1c04ef6b3d,46,46),(0x1de59e7a40ab3607060275b,46,47),(0x2ff46048cae561985944e50,46,48),(0x8425bd7552c1433727b832,46,51),(0x63bf665923dc560f09d95b1,48,62),(0x17d1051218b4c9278eae3c0,51,64),(0x54272944c86be9614fc577b,54,55),(0x87265c746d69b1be843b1ab,56,57),(0x19d612fb599c050343a1353,56,64),(0x4c23286b6a413ce7f87b35b,57,65),(0x1a09c0ebc56706f53bd3aca,58,58),(0xa69de763fe045ccaab8d8cd,58,60),(0x942659e2713546418c8545b,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13200

namespace W113Vega13.C00.N13201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x12f42cf27f38ddf90,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x986822b1e2955012,0x1121001010011,[.raw 2 0x177ddf5 8 0x13b020c04014102]⟩,⟨2,0x16da303ead2f3a8a0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xa0c424e419ad288e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0139012c06]⟩,⟨2,0x59f86f83256f8a2e,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x41856fd37e762660,0x20110101100,[.raw 2 0x3fd775f 8 0x14102013b020c04]⟩,⟨2,0xe085566170d09906,0x10110201100,[.raw 2 0x3dd7f5f 15 0x14102013d013901350131040b020b]⟩,⟨2,0x9c2453218fa27eac,0x1101001210001,[.raw 2 0x177ddfd 12 0x135020b040141013d013c06]⟩,⟨2,0x58a74d4428213a74,0x1101021010011,[.raw 2 0x177ddf5 8 0x140020b04014102]⟩,⟨2,0xfd434f9740843d04,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013e02]⟩,⟨2,0x76125b0668bf2b08,0x110101001102,[.raw 2 0x35ddf5f 8 0x133020140022204]⟩,⟨2,0x14907d1b8206edc50,0x110010001121,[.raw 2 0x35f7f5d 6 0x13c02013d02]⟩,⟨2,0x17e1908ab1a30e51c,0x110010001112,[.raw 2 0x35f7f57 32 0x13c023c3d02c0353233462f052e062a01f02408210220321d34181e1703c719]⟩,⟨2,0x37454697bbb6feaa,0x1101001210011,[.raw 2 0x177ddf5 15 0x13d013901350131040b020b014102]⟩,⟨2,0xf2274e5573db1b32,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2653bf467d512010,0x100102111100,[.raw 2 0x37df55f 10 0x13f0139012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13201.length) := [(0x2528b62d0d17f33932,11,53),(0x1217e64a459ac9e52,14,60),(0x136c72166b3e1e33c,14,61),(0x52f246e80b4fc2d2,14,64),(0x4c9e17ffbff5e9130,16,49),(0x293b2ae48665b50b8,16,53),(0x2f6c2615174e5ff50,16,57),(0x2051cc89f0955c4f6,16,61),(0x448dc8156d81ce272,17,44),(0x1ac395ceff28e64,17,46),(0x481a5a707a5f84100,17,60),(0x24e22cd3523dc85dc,18,59),(0x254e3d9ea64491ac,19,29),(0x265274b1887a79f9e,19,59),(0x357c2a0456079382c,20,36),(0x3005aa621ea80879c,22,36),(0x1f589bae984f1ac58,24,53),(0x77feae7bb05e35052,25,53),(0x1890cfaa50f9cba6c,26,60),(0x32264011a398aac0e,29,53),(0xbb859a8274099f0c,29,56),(0x2f58c12485083b7c2,29,57),(0x444f12f1989667d24,29,61),(0x150ebd5b335d10e740,34,36),(0x352ca65fcd335182a,34,51),(0xfdc6ee8d832bb1216,34,53),(0x5db842037ef8869b6,34,57),(0x258da0e76c00da384,35,36),(0x473c101e3721feff6,35,48),(0x54e26393d21969900,35,51),(0x709eb32e623f6998c,35,63),(0xa47c5b28b17698d24,36,46),(0x55c287169de24183a,36,57),(0x4f485cc985e36c5b2,36,61),(0x34d23a7978771c7,39,39),(0x41f857d8a225f9a1,39,44),(0x22e69fd7161b47ac,39,45),(0x254cbb188d2dc4b3,39,48),(0x36ac93fd796c889a,39,54),(0x12cd1d0e75264825,39,56),(0x607963ad9d0d6aaa,39,59),(0x65e877fa19e10d7d,39,60),(0x311b17df5fb2e1af,39,64),(0x40d3d1bbb509164d,39,65),(0x585497b57e252e4d0,43,43),(0x1059a13df59fe8bb0,44,47),(0x2d942f5817baa369,44,49),(0x4188d97d93e417bdf,44,53),(0x5dbcf1e7c019da1b,44,54),(0xbee0a8cc81daf552,44,55),(0xbf21283799e500739,44,57),(0x11d183ee96883a1aa,44,60),(0x3b1088814834c4870,44,63),(0x1db2a5f8589e2dfa9,46,46),(0x91ff60fa8524f572b,46,47),(0x5ed4b11bfdd31d953,46,51),(0x566e61db1ac97331c,46,57),(0x29ec8eb7183ae3f22,46,58),(0x380f6078be188281f,46,61),(0x2f678413bf73ab926,46,63),(0xcb9c4795740dc3cf5,48,56),(0x9fdf993e676b94fcd,50,53),(0xa26425bffaaa0c4e,51,57),(0x2caf0978b6b0d5191,53,56),(0x93dda26a9f9e8b977,53,64),(0xf171977cb581fd788,54,55),(0x60debb7318ab59240,54,60),(0xaf4edee6d140354af,56,57),(0x18b93f5d52d97ba21,57,57),(0x123ad27d275439bf1c,57,60),(0x2d7005cdc9e0512af,57,65),(0xeb253c5feb1707b7,58,58),(0x8b055d3b5d310976a,58,60),(0x23a9a4065b4c8f5f6,59,64),(0x51dd0c135ec89aa5e,60,61),(0x961e540712712573b,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t13201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13201

namespace W113Vega13.C00.N13202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x78b909ef4417eaf2cc,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x5a4a5fbc32fd547d20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2690d8a974540fed8a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13e02013b02]⟩,⟨2,0x3fd4ca2bd0061a6602,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x12ad5209a894ced378,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ff0dbb27463552a7e,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x8c7f7f602c74eb70,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x4977e87cccc9669eca,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020140013d013706]⟩,⟨2,0x27dc96de590f9f2f46,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013e02]⟩,⟨2,0x3baccaea66a30ff12,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020140020404]⟩,⟨2,0xdb06628e8e659a28e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013d013706012d02]⟩,⟨2,0x1f293beb4e03c0e26a,0x120100111100,[.raw 2 0x37df55f 8 0x140020404012b02]⟩,⟨2,0x10bb0f9c35002c947a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1950e0a1c2a097b07c,0x1001011012011,[.raw 2 0x1f75df5 10 0x13d013c013706014002]⟩,⟨2,0x36793befcaaa381092,0x110010002111,[.raw 2 0x35f7fd5 10 0x13c020140013d013706]⟩,⟨2,0x56a6cb13992fbb9cc,0x110010001112,[.raw 2 0x35f7f57 32 0x13c023c3d02c0353233462f052e062a01f02408210220321d34181e1703c719]⟩,⟨2,0x2adb9c5e7b04bd69a0,0x110110201100,[.raw 2 0x35d7f5f 28 0xa40053c0a380a240a22041e0418020f1911013d0139013501310209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13202.length) := [(0x48e214c4b860c0bc9c,2,25),(0x302bdcda36e4328c2c,2,39),(0x218a739d9eb7b015504,11,53),(0xe2c087aa1ed5fb3d0c,13,53),(0x598c3fa9e7ef0a414,14,19),(0x39f9fd08e6768c076,14,39),(0xf784a2faa9e5efb2cc,14,60),(0xb1a2fe907e067f7764,16,49),(0x556d7c86b04d968c,16,53),(0x319be398986ac7394e,16,57),(0xc5820c2b2a49def60,16,58),(0x8d19f6d40580b92344,16,60),(0x1a46cc2631df9a2dc4,18,43),(0x18e5e03267ab601a7a,18,61),(0x491b6a42e67271eb88,19,53),(0xe513139907d0332ce6,19,57),(0x57ed2f1e8629cecc04,19,61),(0x226b9cc09642904e710,20,36),(0xc48e233a5a2409392,20,64),(0x803f7653320e75c794,21,36),(0xdfa0886af1206801f2,21,60),(0x163c58aa969554f016,23,64),(0xf465ebf0bafda1a03c,24,64),(0x256551220f79d0b0502,25,48),(0x1b9e8d7e50d7b86333e,25,53),(0xa4bd87ad764c4c4244,25,54),(0xdc1b5a1fc80705820,25,57),(0xf1274da53a7e8dca4c,26,35),(0x2cb75ab8545c124b14,26,64),(0xfa95fc164126b260a,28,64),(0x26107f8a041841f834,29,29),(0xa33f1278dfda525f8,29,61),(0xca6ea4a0e040081c14,30,64),(0x6dc2e80d160d163b6,31,43),(0xc7404db7340b693bf0,31,57),(0x240d7c3e55a08af19c0,32,36),(0x46ae385447ac34a0f6,33,56),(0x6fc837f7456c358806,33,57),(0x1200aa9a3243d3c5904,33,64),(0x16fb0baef1303d1944e,35,47),(0x214a929b5642cb9ba48,35,63),(0x364b952cbccad11bb2e,36,43),(0x3303d98fcd320b37578,36,46),(0x286f24e3fff44696fe8,36,54),(0x474f1faa57e62f131a,36,62),(0x11ab2ca5a8d250e575,38,64),(0x1a8bd5da6238ce2255,39,43),(0x14564c525bf214fad,39,44),(0x1800e86c63f71fe8a7,39,45),(0x145beb196ed3f2e53c,39,53),(0x3bcffa308c89471d7,39,57),(0xa109f61e13285697d,39,59),(0x21648b10d0f070765e,39,61),(0x2738309179fec3063,39,64),(0x1c0e15d7155e696c4c,40,64),(0x579af4ba7475ddce1,41,53),(0x1581006f7fb7294487,41,57),(0x64ea1330dd826b776,41,64),(0x854acd5f946b27ea2,42,57),(0x11c628af8cbddfca7,42,64),(0xd5a2a9ecab67c2c83e,43,50),(0x254679c61a5a0136c74,43,56),(0x41b0fe5f7caf01726a,44,44),(0x154a1ed01bee21b9784,44,49),(0x1d35bc442be73461fe,44,51),(0x6b345787ed0261ecc0,44,53),(0x1659b1c1f3ff347d22,45,60),(0x143401a0eb6a5ae68d,46,46),(0x1761441923ab1112cb8,46,47),(0xc38a0abc3167374bb6,46,61),(0x1133b0467c1c30a3963,48,56),(0x38b07d7415afc15794d,54,55),(0x106c35cf340e310f1c3,56,61),(0x1f7fdc320877b7df063,57,57),(0xf79a2527ae3d19979d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13202

namespace W113Vega13.C00.N13206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1e4d775a17c302806c04c5c,0x201001010011,[.raw 2 0x3f7ddf5 17 0x13f0205380535053302180610020f0f0d]⟩,⟨2,0x1275ffb2581e4fb9c785742,0x101001010012,[.raw 2 0x377ddf7 19 0x13f020538143505330f3002180610020f0f0f]⟩,⟨2,0x933ef7a1c340c11dcfeb78,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x9e64cb7ee2e8483423a34e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x28e3c5226022bd35c7892c,0x100101020011,[.raw 2 0x37ddff5 10 0x13f0224040136020a04]⟩,⟨2,0x12e5a6bcdca432ae56424,0x100201010011,[.raw 2 0x37fddf5 19 0x13f02240405380535053302180614020f0f0d]⟩,⟨2,0xcab1e7910cc95c52be93e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x117a54e201ad5c6b98f236,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4252774b03f438581d072e,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x5fb81136de8d2006ef2fda,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5555d77f6bbee40eb527ea,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0xddbe69810b5444fa2c05e4,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x87468a263a119100e98a3a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0xabf4122b2f26af70b4271c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0xcaa70da72e0e240f405eb6,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502053f053205300a220220021e021804100f11]⟩,⟨2,0x30690632c9af13457e43a4,0x1001001110002,[.raw 2 0x1f7d5ff 27 0x13502193f143d053a0f3805342d30021f021c041b0a10020f3717]⟩,⟨2,0x635a3d35d103dd09689d22,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x84f99eb5ba125a936ae36,0x1210100111,[.raw 2 0x3f777d5 42 0xbf53f08b33c06d2380bdc3112c73001e12f06d22c022a212703902410e622641e028e1810ff1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13206.length) := [(0x142158ccff8742ae4fe2e10,13,55),(0x28e3971dee32a612d0036a4,13,56),(0x7e3dc2a2cefc522caf45f4,14,25),(0x15daec2801521de8e47b0,14,31),(0x133e47cfb3b0cb86d08468,14,45),(0x1684599efbe196a0b7d8f4,14,55),(0x4989b7733df9715e114734,15,56),(0x167bd9355ab7e483da8fec6,15,61),(0x1824ef375aa548883cc4da4,16,16),(0x3d22b7427c70891df68514,16,32),(0x3d1fd9ddade56cd3b12b5e,16,45),(0x18ef7c5d4d17e7998e1f3aa,16,58),(0x2e48dd2fa807de8ea09ee8,16,61),(0xd7d109df4de5cd201715c,18,32),(0x5e0964f31a878258d7028a,18,44),(0x1a2a6962c37bb2ab4848bde,18,46),(0xf8fd91aafcef06fc9574e6,18,63),(0x5973659f6e98f9b384c23c,19,63),(0x1106da1f96cb384f0dacd2,20,39),(0x27bc722d91dd20057891ec,20,51),(0x15270f74a6b8800b01a3722,20,56),(0x78b54cfb0724ae3ae26f3c,21,22),(0x10d53e81f925ab63742afc,21,39),(0xa86608c6bcb561ee4bf3de,21,43),(0x13047d02a1dc83abd1f9180,22,25),(0x120999a5cf83e71a19bac70,23,59),(0xb62b2808fc212d02ba80c4,24,24),(0x8548641d9b61842176ad94,24,25),(0x5a9dc4793fceba71fbbd58,24,32),(0xc4bd234c2d3fcc9c8de326,24,54),(0x1e2194e6d638836a4715b90,25,47),(0x1e152e8f7c7e0fdf0d68ed8,25,51),(0x161a04c639202429f343d24,25,56),(0x4fd6722feaeb8f0d1f75ff8,26,53),(0x1503cd807c563c5dd02bb8,29,31),(0x683f703ea09d796056306,29,48),(0xa456626f8d79a3beca0a36,29,57),(0xf5725147b4a5b3d3594e52,29,63),(0xd7f6f61fd097196af2806,32,39),(0x18bf3b035416c9f9d7a20,32,40),(0x6d1b2fbe80d739dc11c300,32,47),(0x12699793ff899d6e0365830,32,56),(0x2708b6229448d985cb5b3d2,33,51),(0x79280bdf25563fd3bb772,33,56),(0x84c3d53688346818408c10,34,40),(0xbd63d504c96423d443eb14,35,38),(0x535c1472b6821aa1f92150,35,42),(0x125fd5d06200b73f64ce40c,36,38),(0x8c883ccbb1c2b5d348bc62,36,42),(0x357f8ea5896d28d6ab5cff,38,48),(0x3f71cce02877c518420dfc,38,53),(0x16fca4932bf77e3ade0c02,38,56),(0x780a551d72a766a26eb2d,39,43),(0x700f7346bcd8fb1f0dbe4a,39,48),(0x63877d9974bce65d25bde1,39,60),(0xca340444978083447d0a6,39,62),(0x9faa13a1a74ca28fdb3277,39,63),(0x2460ec742cd60e762ef307,40,44),(0x75b9480a1f359364e7164d,40,46),(0xa23d90e320123c635f0fd9,40,48),(0x4f5465b54a2768f2fa7761,40,54),(0x12e24a007b3c09256385b0,40,57),(0x381e65c872112d4cd1d3bf,40,60),(0x51a67acb5fdda7e6d6c806,40,63),(0xe2deeb96b1fc036d13fa2,41,46),(0x2506aec95535a4c4951e3c,41,48),(0x3f0cbb8eb184fda63fbecd,41,53),(0x1a79258dae0de041e57cb0,42,44),(0x1bdd4110a626c5d3ea22c4,42,45),(0x1a9159f41eaddec5b0ec07,42,53),(0x2b18a283b219873cd0c930,42,63),(0x991e1ea15b66f5f8757894,43,43),(0x49fc636046b113005f8c2d4,58,58),(0x7bf3924830dc8eb7b896e5,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t13206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13206

namespace W113Vega13.C00.N13208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1678c577f3f0f35b87a9e,0x2101001010011,[.raw 2 0x377ddf5 6 0x14002013f02]⟩,⟨2,0x3a2aafe48121b240cd04,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xb542cce9c587f5ed0b4c,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xe064306c49c9c8af3be,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x3e23325ba7600c7cec74,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x6a348f26429fd9611096,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x8c5abc32df01220ec022,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013f02]⟩,⟨2,0x51674a865766b4608344,0x2010110101100,[.raw 2 0x3dd775f 6 0x13f02014002]⟩,⟨2,0x1343c6d641110742ea5c,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x5d67a34278ec20d4b924,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0xb68388e367d26fef66c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0xb849be56ccee8d4107c,0x10110101102,[.raw 2 0x3dd775f 17 0x13f01380230012f012c0223020d014002]⟩,⟨2,0x20627f1ea05a2b62f834,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x77351df1b2e33cc3dd86,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x458a2852e6a8d5776e5e,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x40d48726f3c79fba9236,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13208.length) := [(0x7bc8666251314f9a707a,1,39),(0x1b546278b2a9f756e3a68,1,51),(0x13eb9f8cb07f2acf6f2a2,13,51),(0x3c9fb9c35e9f9625c5c2,13,56),(0x15fa9e0024cf360f05004,13,57),(0x2217ed94f73f60f6492ec,14,35),(0x502e02a8022a3a7fa848,15,34),(0x12d565ea38b2c08c5678c,15,36),(0xbdbf5596b9a2ec45edc4,16,36),(0x740ecc95cf13218337de,16,49),(0x1c0158fad628aa9db7cc,16,51),(0x2667dab2f80c1eff6764,16,53),(0x17df029d5ecf10fc0a6b4,18,44),(0x205bd1bcb3f352a6a56e0,18,57),(0x8d3240c3b4e52e48b41c,19,57),(0x3dedd92bb101fafd92e92,20,48),(0x2ecd141e91995e510eae8,20,53),(0x200f469ffedeabfdb210,20,56),(0x1dcfea8d759d8cb151e8,21,34),(0x563fe5cfb3342f45f97c,21,49),(0x17327353e26f2f936e544,22,36),(0x2c7ddcb8a285ef30e2e0,22,48),(0xd9355546b290117f11cc,24,24),(0x79c1978577c375c59168,24,44),(0x30a755162cebc77b323ea,24,53),(0xd17641c19bf8bc3661a8,24,55),(0x365a8b320a9b738e064b4,24,56),(0x3ebaa1d2b92a4546bf04,25,35),(0x29bf0c5bb1546c6d613ca,25,53),(0x278f9759a5110f292a26a,25,56),(0xbfc21e14cc04ab220b92,25,62),(0x662dce4f05923cacba72,25,64),(0x1391dd374299a7ae52ef4,26,35),(0xe6604b237419434a5610,27,57),(0xe56209dbb659eeff8e40,29,36),(0x53abe00f750577753dbc,29,48),(0x112bedb2940fbbd5710a4,29,51),(0xc1cbc8a45682785f8ee8,29,56),(0x1b87169e6a1d62cfc377e,29,60),(0x34f89e54d55b00304944,30,44),(0x2b32997b90e760aed2fd8,30,62),(0x3e22a6fb42d344754218,31,35),(0x6b0d62f46b2d567d6b12,31,44),(0x8ce402a822e979403764,31,57),(0xc5a3b42650442ae06386,32,48),(0x125cc3b379f8d9ff5050,32,56),(0x6ac0c2ef2c621a38c814,33,34),(0x269bbfdf7f3db53066be4,33,56),(0x8fb2d87e0cac9052b4c,34,41),(0x34fe3de75d0bef9cd94d4,34,63),(0x46bd481428f5fe6ef78,35,41),(0x16bec582a848f3590644,35,42),(0x39cfcda82ea63dc4b44c,38,48),(0x143689e503a98ab5b53,39,39),(0x185c282a3c9d97c02ce7,39,48),(0x3562168fed16a385b2d3,39,60),(0x5efead3da97f8bd0bc2,39,62),(0x333bd22954d228e1aaa,39,64),(0x316093a684dc947cfb11,40,57),(0x458aeda6db20e583978,42,48),(0x942c4ef108cc0e6b3a44,43,49),(0x13885c4d907783afa1632,44,61),(0xa1ee4dac7eab673ecfa8,44,62),(0x18439a039a1b7d2c544e0,45,49),(0xfa6dc6600de5b77c3b3b,45,58),(0x26b7433345c797cf1ffe,45,64),(0xd860687156f3aaba4acf,47,60),(0x31682a76e3e848a6b01d,49,49),(0x1775e50568af8d05a92d2,54,55),(0x2c9f957431ae7de2a309b,56,59),(0x638b801cd719ecd65a56,57,58),(0xc5e7250a648540450fd1,57,64),(0x15b8dafb5035e9e6336e4,58,58),(0x3414f5a4100c5798fce83,61,61),(0x66a9909d77b6267f59c79,62,64),(0x159dcf0ce084bd2bc97a7,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13208

namespace W113Vega13.C00.N13209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x833e91244568c300bfa324,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x430cd0253259058b41582c,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d013b012b06014002]⟩,⟨2,0xfe03144565018b257dbfe,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x1742290cbd928b4f751d46,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x6abe457cbe3abb0bc4714e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0xb5be7f6244e4c6afd5328,0x1100100111200,[.raw 2 0x17df57f 10 0x13d020140013e012b06]⟩,⟨2,0xd9c903b3778b313b70aec,0x121001010011,[.raw 2 0x377ddf5 6 0x13b02013f02]⟩,⟨2,0x2dbb1965c2ed97b650233a,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x4483908815dd4822888164,0x1101001210011,[.raw 2 0x177ddf5 12 0x13c01390131020b08014002]⟩,⟨2,0x129b442590646eae117ab8,0x20110101100,[.raw 2 0x3fd775f 10 0x14002013d013b012b06]⟩,⟨2,0x894219a50cdfc215463a9c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14002013c01390131020b08]⟩,⟨2,0x2d093775377453402f4dc4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0xaa2801bb2e28f62dbcf20,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x1c9c1390dfc6b0e2d48282,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x1fc05945c78307f1dff6ba,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x17738b252d48e55a562e82,0x1110010001211,[.raw 2 0x15f7f75 10 0x13a020140013e013c06]⟩,⟨2,0x55b70f18632cedd4b4757a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0xd9955d2e4130b218772ae,0x1001010100211,[.raw 2 0x1f777f5 10 0x131020140013e012e06]⟩,⟨2,0x9e1afd8fda2b40a47d8a2,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b040140020104]⟩,⟨2,0x12312a3eb8121a0edb89bc,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x17bbeea69321bfc97d0c42,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x135020140020b020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13209.length) := [(0xb38ce84941dbc5a999a76,1,39),(0x35870f72f0bfa830049940,13,48),(0x1121e35a6dd529eeb9d338,13,51),(0x11c12a212e067e8b7e6b41a,13,57),(0x330d7ac2408a52bb2def00,14,49),(0x721817f496061e51bbd5bc,16,51),(0x184f8754979299543aacb8,16,57),(0x60c68ca65ca88f3716e344,18,34),(0xd4270941aa78cc6684285c,18,57),(0x2169b84040c8231bbd9b54,18,61),(0x2e10a32b87649a286f51ba,18,62),(0xcfe4d0d885c7677ca5ff48,19,57),(0x112871922991008d8aee6a,19,61),(0xf3da279d7d26917c06eb00,19,62),(0x5bc93906be4fb15c540c10,20,48),(0x7cfb6c99b6501063dfb6ac,22,36),(0xf51c464ce6d731c6c80ebe,22,58),(0xafebef5f1b9f7e6cb9d8a,24,47),(0x11b6594347eb868d31309c6,24,53),(0x1adcb750f98cc57f7cc96de,24,56),(0x4ce360cd5fc96c63608338,25,47),(0x10d58cae6887d031c2d0d10,25,53),(0xc187915727c4ad2b3f8800,25,62),(0x7df3e36ca87fe23a3024ea,26,61),(0xc736c80979f3204093d5a8,27,57),(0x2068ca07a7a1dfb141d518,29,29),(0x734973b3e525ee0164b70a,29,51),(0x6f7208f016aa106a96ef4a,29,56),(0x8c333059920fae9a5bc64,29,58),(0x1e3e7aee016a6bd694d07fc,31,35),(0x387b0b6d7f66df8fcd04a2,31,57),(0xc66fe22287eb8cfb902216,31,62),(0x123664b52693f7e54d03ede,34,58),(0xdc5c41828d53098ca07bde,35,55),(0x1f60209356454f8124e0682,36,59),(0x70db9301f9498e34c4944,38,48),(0x55e6edc397e443cec113,39,39),(0x1f32d84afe4aa19a0b0ff,39,44),(0x16bc9154993327e551bb58,39,48),(0x196e99c893093cf42e2a9,39,51),(0x6edac15b7e4a807a5a0db,39,57),(0x396e945aad50f440ed67c7,39,60),(0x37e1a4f063a6ee1aea0e4a,39,62),(0x1ab0b2716e4ae0d08de61e,39,64),(0xa79e65778078a4a3da29a,40,57),(0xdf1ef4c7db7d1a04ced0bf,43,43),(0x91755742533b9540c13199,43,48),(0x2145c456ae6987ad92390b,44,51),(0x7ecc650325860d61d75f4b,44,56),(0xfdc4edc44cd2b6ee9747,44,62),(0x24a9ccb86b3274c6563d57c,46,48),(0xd6a36b0d4131e64b36e20e,46,51),(0x7020381d001e093988de8e,46,57),(0x3b8e2c91efe8079d9815b65,47,60),(0x26035a2778e73ecc9b1904e,48,56),(0x2526418f09a16d51ecb303e,48,59),(0x168704c4bf1749e67747ad3,49,49),(0x5191693a71f88aa7b99a01,49,58),(0x9f0b382555c16bbac03de4,51,60),(0xdf1365f9645d2da109d84,52,55),(0x7524c99e796174c2441362,53,55),(0x2e35d619d47a8690cf74ecb,54,55),(0x1081669759d761f4c60caed,56,56),(0x2df1c2705764317d413e6d1,56,57),(0x1dd21a1485c83db88bf9a9a,56,62),(0xfb0975a80e42fcf9b86acc,57,61),(0x5008238e19d1788e2e18cc,58,58),(0x783f4bd5ea039ec29bb1c1,58,59),(0x2bc631e6d12e9145a3ad0ff,61,61),(0x5d3ad58f1a1b3c76d4c157,62,62),(0x3ff6f2bbb083ade2a46bff5,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13209

namespace W113Vega13.C00.N13212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x7364fb8f95ce332b485ecfe,0x1001010121000,[.raw 2 0x1f7777f 10 0x14002013b0224020206]⟩,⟨2,0x6482c52724e28edeb7e51d2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x140021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x66a97871df586700436e5be,0x1001010112000,[.raw 2 0x1f775ff 8 0x140020133020104]⟩,⟨2,0x8b775aec2bb9e471392257e,0x110101020001,[.raw 2 0x35ddffd 10 0x13f0224040136020104]⟩,⟨2,0x20e90488a92a3e9918bda9c,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x88704cfa1c60eab8fe078aa,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013f022404]⟩,⟨2,0x30d1ac2544772b11395be5a,0x1001010100112,[.raw 2 0x1f777d7 31 0x131022840193f053d2839053732331430052f0a2e0f2c012850240c1d6e1b]⟩,⟨2,0xa6e3ad014b1126900dd0332,0x1001010200111,[.raw 2 0x1f77fd5 31 0x131027d4001c83e01c83901962c022803275a20141e321d1e1c141303f417]⟩,⟨2,0x424f42eacb5de04475ef4ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x30ac8847ccc29445a2259b4,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x6a06dce9a9f3e328a521512,0x1020110101100,[.raw 2 0x1fd775f 8 0x13e020204013b02]⟩,⟨2,0x3453aae8f06bc7eae9de102,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x78695370bb45ddb6cec392e,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x27b403381d328c396e7953c,0x110101001102,[.raw 2 0x35ddf5f 12 0x133020140013b0131022408]⟩,⟨2,0x9a15330187c396d68eb80c6,0x110101001112,[.raw 2 0x35ddf57 14 0x1330201040140013f0131022408]⟩,⟨2,0x10c2707394a899dedd378da,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3538cb123c744935d3579d8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x1b3ba4e5f6de3e580f84aa6,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x2008ff2ade0489008a74dee,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x6fcfd0bd34d865c60ce8748,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x3edde01bb57cf96ea9c16e,0x110101211000,[.raw 2 0x35ddd7f 31 0x7d4001c83e01c83901962c022803275a20141e321d1e1c141303f417013102]⟩,⟨2,0x9887c6db774e829313528e4,0x121001010011,[.raw 2 0x377ddf5 8 0x13b02013e020204]⟩,⟨2,0x6b2ac2346d51b9fc3105ea,0x1101101210000,[.raw 2 0x175ddff 10 0x13c020b040130022304]⟩,⟨2,0x35dedbd30a5234700aad4c0,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013c020b04]⟩,⟨2,0x612e5032d22f70a9ea74a90,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x1350214400f3b053905322830192c01272822041e08101e0b3717]⟩,⟨2,0x2989c3935c995ec294def16,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0xaf3b6b024af88dfcf5d342,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13212.length) := [(0x2269ec62dd30b2e14e692f0,14,29),(0x15dbf6d261cf45c205c6e0c,14,39),(0x335adbdec297ee6b2efde5a0,14,49),(0x55c3ed5c1c1d801a3e00ada,14,50),(0x47c6dfcd6bfa4a4dd19298d0,14,57),(0x1d5a778ca07fe15e482375c,16,22),(0x439cbbcdf6f4758243ae6d8,16,51),(0x1b77caa481081911d496b038,16,58),(0x10642809fc590968169a1612,16,61),(0xa67beb613a9ef952d68118,16,63),(0xb9c72d99e1519287523aa06,17,61),(0xd1172990bca642581069086,18,46),(0x5fea8dced3645c7478d5728,19,20),(0x19979ef862a0c359d09821ee,19,63),(0xdb348fcfe885863de597b8,20,39),(0xe57026ffb2698fd1fb92248,21,62),(0x435129f2415d76ec8fcd3c4,22,25),(0x654880c25a4c5770d2e856c,22,36),(0xdfe8eb36b24d336aa9001ae,22,58),(0x1e31aef59d086b261c54dfb6,22,62),(0x20fda35978bc3c5cddc9dcb0,24,35),(0x1889ebd3c205697522b88b8,24,39),(0x1121559471b9e144344e07e0,24,57),(0x13aca8d0f71422b9714231e0,25,49),(0x1a91ae412c11503979771754,25,53),(0x104bd24b3137d925080a718c,25,64),(0x16a453330e6e232c38eeccb8,26,49),(0x14f34c5f13cb377bb3e08262,26,61),(0x3e6f0654a2cc0a98ce1b038,26,64),(0x75403128968da425e2a2758,29,29),(0xa730b804e4da1c16fbfc1fc,29,45),(0x3529fa3c1270fe953aba5d6,29,56),(0x399451b49ef55b6c93e74a0,30,51),(0x63e84878759f4f4254755c8,32,51),(0x919d1926644ac322a931248,32,61),(0x7a12d4ce671f8ead1e323be,32,62),(0x4885fbdeaf840d1e2eed432,33,57),(0x58c9409a527b2f9f8848d6a,33,61),(0x25334bf70222e1c60aa916a,38,57),(0xbc1bb2080a33a1f7d0778,39,39),(0x921a83f92d9bf6206931ee8,39,44),(0x1c74cb206280fefcda0d0da,39,45),(0x41141fc27072aa3dd804837,39,48),(0xe5699e879eeecc87d89d05,39,49),(0x34f1287d8baa7e04b2f4240,39,54),(0x10521e92b863d52a8a78ca8,39,60),(0x122e6b5a2894d7af4053379,39,62),(0x6e5ffba075801fd8eee785,40,57),(0xfcf0476dcf390f24494961,40,62),(0x5d9a70106b8491fca197f48,40,64),(0xad97fa2bab742600ccc449,41,63),(0x16a65f006ec459bfa317a32,42,49),(0xd774de22290be2724bade45,43,53),(0x3d85acf17666ce1ec9dc8134,44,47),(0x5fe60efadf0d5dd458f6f3d,44,48),(0x338ca8342f4d7593f32eb6fa,45,51),(0x29afafdb2f2a96e1cbb6697e,46,51),(0x155ea18a14ceb6957d08229d,50,63),(0x54a36803dab16c7322ca7dfc,51,62),(0x7cf92c207bccaf414491fbf,56,56),(0x7142cd7eaa440f84edce54d,56,63),(0x15eadc8142ed3dc4d58c9608,57,58),(0x175251935b0ecb55f65f6782,60,60),(0x2c7d211ef28f0c80b40b99f9,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13212

namespace W113Vega13.C00.N13213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,93079,0x110101020001,[.raw 2 0x35ddffd 10 0x13f0224040136020104]⟩,⟨2,13841,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,14591,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,65833,0x121001010011,[.raw 2 0x377ddf5 8 0x13b02013e020204]⟩,⟨2,0x2dda6,0x110101000211,[.raw 2 0x35ddff5 6 0x14002013602]⟩,⟨2,61612,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013f022404]⟩,⟨2,70943,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x19c5e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,87444,0x1020110101100,[.raw 2 0x1fd775f 8 0x13e020204013b02]⟩,⟨2,28991,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x1b8b9,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402014002]⟩,⟨2,42980,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x1bf32,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13213.length) := [(996,0,0),(2035,0,1),(2336,0,2),(2320,0,3),(2550,0,4),(2279,0,5),(2499,0,6),(2013,0,7),(2969,0,8),(1839,0,9),(2319,0,10),(2369,0,11),(2207,0,12),(1016,1,1),(2177,1,2),(2307,1,3),(2545,1,4),(2366,1,5),(2474,1,6),(1986,1,7),(2862,1,8),(1930,1,9),(2302,1,10),(2274,1,11),(2216,1,12),(0x4d1c6c,1,35),(38167,1,39),(0x1ffbf4,1,48),(0x12187f,1,51),(0xd1eb2,1,53),(1281,2,2),(2982,2,3),(2508,2,4),(2130,2,5),(2055,2,6),(2629,2,7),(1860,2,8),(2021,2,9),(2045,2,10),(2199,2,11),(2621,2,12),(30163,2,39),(1516,3,3),(2370,3,4),(2104,3,5),(1759,3,6),(2683,3,7),(1764,3,8),(2089,3,9),(2009,3,10),(2583,3,11),(2583,3,12),(0x7c5dca,3,35),(0x14ce8a,3,44),(0x25a11b,3,46),(1036,4,4),(2155,4,5),(2177,4,6),(2685,4,7),(1693,4,8),(2609,4,9),(2301,4,10),(2315,4,11),(2459,4,12),(1215,5,5),(2372,5,6),(2236,5,7),(2348,5,8),(2483,5,9),(2367,5,10),(2241,5,11),(2278,5,12),(1195,6,6),(2096,6,7),(2358,6,8),(2648,6,9),(2460,6,10),(2344,6,11),(2014,6,12),(1059,7,7),(2720,7,8),(1700,7,9),(2128,7,10),(2512,7,11),(2292,7,12),(637,8,8),(3367,8,9),(2511,8,10),(1981,8,11),(2326,8,12),(885,9,9),(2334,9,10),(2256,9,11),(2080,9,12),(1206,10,10),(2232,10,11),(2128,10,12),(1023,11,11),(2512,11,12),(0x10cf9a,11,35),(0xe5f25,11,48),(818,11,57),(1161,12,12),(17415,12,39),(0x3bcd5,13,57),(5348,14,39),(0x3133f,14,57),(39604,16,49),(13683,16,51),(1441,18,63),(84312,19,35),(0x2f561,20,56),(33665,24,39),(0x4935e,24,57),(99509,25,35),(22361,25,48),(0x1aade,27,57),(0x365d6,29,57),(22795,32,56),(0x43bc5,34,44),(0x17382f,34,46),(0x1ee724,34,54),(0xbb341,34,61),(0x27a777,35,36),(0x205a4a,35,49),(0x11d46f,35,50),(51611,35,55),(0x2db0f2,35,62),(0x1d6f67,36,63),(46490,39,44),(17160,39,45),(37761,39,46),(9085,39,48),(2836,39,55),(12004,39,58),(0xa6c79,44,47),(0x36cc6,44,51),(77335,44,60),(0x5304a,45,57),(0x1335e4,45,64),(0x96702,46,49),(0x5cb84,46,57),(0x12ee08,48,50),(0x15db22,48,62),(0x82cbe,49,54),(13727,49,63),(0xd4428,51,62),(98659,53,62),(0x41e22,54,61),(78550,54,62),(0x40b3d,55,57),(0x7ce3b,55,62),(0x4f3c2,56,57),(22256,56,62),(0xfdd48,56,63),(0x52030,56,64),(26431,57,58),(0x102a86,57,61),(0xa8f40,57,63),(3285,58,58),(0x73ee7,58,61),(70107,58,62),(0x3cd3c,60,60),(0xa70d5,61,62),(0x29426,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78429,![2,0,2,-2,-2,0,1,-2,-1,-3,1,0,4]),(839,![3,5,-30,-40,-9,11,20,-18,19,18,15,-9,-15]),(1096,![6,11,30,-21,-2,-1,-26,-12,7,9,0,40,-24]),(2761,![21,18,-3,-6,-17,-3,-5,20,-40,31,3,-5,5])]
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
theorem conclusion : AffineWireTree.Solves t13213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13213

namespace W113Vega13.C00.N13214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdfb4c01e9c8ad8e1341814,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xd8911d54f21015002a219e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0xd447652b6d9a44b8e9080,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x93794cd8d13972d591c9f6,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0xf3ef689074060c48aacd06,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xe112796cb6ea999917cc22,0x121001010011,[.raw 2 0x377ddf5 8 0x13b02013e020204]⟩,⟨2,0x25cfa3de0f1841c9dbc05a,0x1020110101100,[.raw 2 0x1fd775f 8 0x13e020204013b02]⟩,⟨2,0x5233f89a910acd46691830,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x139dd0eb92998ddc5bdeb8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x948f1bdeb8b06dbab944a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x9061d08bdc0f61b5262de,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x4f2b692d09c74d95105d78,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x9c1118553eb7de218906dc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0xa4369206afc79de7f05d92,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x7618087dd17af08ca9ff42,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13214.length) := [(0xc0293c1da6e75ba189c118,13,51),(0x17da6d3981aa7813b84de0a,13,57),(0x3d1501c9ab19ba79f73b034,14,35),(0x5286934b87d4c7d68b0f58,14,49),(0x1d909b6dc150c217d217f14,14,63),(0x30c4b868a724cfb75b02f84,15,34),(0xe20c5ad460bce6de17caf4,15,53),(0xee06b9f7b2d6c53b38fc12,15,63),(0x18e9ea820f9f75a7e8b5990,16,51),(0x48672568b20c4bf16cc3dc,18,57),(0x61836de6b4113092ef09cc,20,53),(0x349ada9a257853abbd236ec,20,63),(0xc57ec9228af5067754acf8,21,35),(0xec943ff06242ff86b2276c,21,53),(0xa941d54a5439b41d65d9b0,21,56),(0x5298956e9dab7aa8103ed8,21,62),(0x13e97bdb8617369a69c2804,21,63),(0x62c89d4e7327b2f3a7d714,22,44),(0x271c4566049f8b8f9074c0,22,45),(0xab286747d1c2a16d9a7164,22,53),(0x4a324fe335f57aaf39de60,22,62),(0xb3363ad8c5e6f9085bb908,22,63),(0x681ffc6845dd7c6810b58,24,24),(0xb53c57a12d8d2727fd9474,24,52),(0x5894c3ff050c95a397c96c,24,55),(0x5e9ab4e0500576d1894271a,24,56),(0x47b7d8d8bab06821b47db72,24,63),(0x10ffe335e1515f8cc199160,25,53),(0x1c9ddff961342dedaf2ceb8,26,35),(0x1600d01d0dd060f6d04f06,27,56),(0x116fa764575c515580e57ec,27,57),(0x169b228dd7cac3da5e5a534,29,29),(0x17c941db85af9efe29dc06,29,39),(0x301fbee6cd939323d25c9d8,29,56),(0x1800562708acfc0f8b2975c,29,57),(0x210ad7d7c5ac5862330a678,29,63),(0xb7e8107054ceef850e61fe,32,56),(0x8d77284453908984e41106,32,61),(0x33e6bad8c59901f9436798a,32,63),(0x1679e712da354ac44157e24,33,35),(0xef124d895723a6b5de99d2,33,57),(0x189608ebdc27a64f33e1d82,33,62),(0x206c070c1e682b17d22c0a,34,40),(0x305940c35fa9be3181914,34,41),(0x36a679d6c57e4e9bd0e73c,35,42),(0x623339d0e6194543546dc0a,35,48),(0x174f23f397fd8e0acc9927,38,53),(0x11af0428b29fe10c9a772f,38,56),(0x2ee1aaf827488f437652f,39,43),(0x289636d53a51d8cb5217aa,39,44),(0x5fc48c4a256567ebdf1451,39,45),(0x1370b0f310f1928f42ded3,39,46),(0xb538fc1e799f0ef5d7214,39,48),(0x1866fba22d319aa74c5168,39,51),(0xf1914adced0a774f5e707,39,53),(0x6077b0be5c88b2ae640fa9,40,57),(0x4b5af57e59c5921bb6ff3,41,53),(0xca64d0a4f039cc9b25b7,42,62),(0x1cee1f745d6bb2ce25b5aaf,43,43),(0x3338e1d5feee6a61b5faac7,44,47),(0x2141f6fe9aade007e93b2b9,44,51),(0x1fa9d597a983c92ab1c3632,45,49),(0x462c1e08a7f10d3957c2f6d,45,51),(0x4825f59544ff82ffad8daa,45,58),(0x183729784d04e3bbeb9f8ad,46,51),(0x49045e63e485e5dba190b32,47,60),(0x6a4c9250cb6de61d91e601a,48,56),(0xd4f14466bd47cd6bebfdc,49,49),(0x28f12fdf732b7bb8ebf3885,51,62),(0x2fe4aee87c1e252c2e7a803,54,55),(0x39e131b8884ef67df2a7ad8,54,56),(0x2a1f070efae741d226dc593,54,63),(0x7ba4a6ccf480bd989bf1ef,56,56),(0x1c2305977a5ccf9e36eaced,57,58),(0x3ebf6dffc2fc6d1e771a18e,58,58),(0x2f9cb41e579a9e50a04e5a0,61,61),(0x24dc921287603b942092a77,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13214

namespace W113Vega13.C00.N13216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42861,0x11012000011,[.raw 2 0x3d77ff5 21 0x13d02053e0539053705350a2c0a24061104101411]⟩,⟨2,0x36574,0x110101020011,[.raw 2 0x35ddff5 19 0x53e0539052c1e240a23081d020d190f013602]⟩,⟨2,5376,0x1001010121100,[.raw 2 0x1f7775f 19 0x13602053e0539052c1e240a23081d020d190f]⟩,⟨2,77429,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x25402,0x2010010001111,[.raw 2 0x3df7f55 8 0x13e02013c020b04]⟩,⟨2,35190,0x1010010001112,[.raw 2 0x1df7f57 10 0x13e020132012f012c06]⟩,⟨2,986,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1c7d0,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,26149,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,62583,0x101101110002,[.raw 2 0x375d5ff 10 0x132012f012c06013e02]⟩,⟨2,27961,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13216.length) := [(6829,0,0),(12180,0,1),(12500,0,2),(12352,0,3),(13960,0,4),(12052,0,5),(12174,0,6),(11876,0,7),(12230,0,8),(12008,0,9),(11943,0,10),(12699,0,11),(12636,0,12),(0x37826,1,1),(13101,1,2),(12739,1,3),(12284,1,4),(12373,1,5),(12306,1,6),(12323,1,7),(12862,1,8),(12202,1,9),(12545,1,10),(13417,1,11),(13051,1,12),(24021,1,39),(0x16acad,1,44),(0x3f41e,1,49),(0x3cce4,1,58),(0xbc343,1,62),(6048,2,2),(11828,2,3),(11490,2,4),(12578,2,5),(12672,2,6),(13224,2,7),(12382,2,8),(13201,2,9),(13140,2,10),(12392,2,11),(12072,2,12),(6076,3,3),(11834,3,4),(12848,3,5),(12924,3,6),(13300,3,7),(12234,3,8),(13351,3,9),(12918,3,10),(11580,3,11),(11824,3,12),(0x13a4a8,3,46),(7020,4,4),(12392,4,5),(12594,4,6),(12516,4,7),(11570,4,8),(13072,4,9),(11661,4,10),(11473,4,11),(12194,4,12),(6432,5,5),(12814,5,6),(12390,5,7),(12591,5,8),(12554,5,9),(12432,5,10),(12171,5,11),(12748,5,12),(6354,6,6),(12234,6,7),(12531,6,8),(12407,6,9),(12317,6,10),(12248,6,11),(12890,6,12),(6238,7,7),(13100,7,8),(12021,7,9),(12440,7,10),(13294,7,11),(12798,7,12),(6361,8,8),(12754,8,9),(13289,8,10),(12507,8,11),(11906,8,12),(6076,9,9),(11739,9,10),(13107,9,11),(13559,9,12),(6746,10,10),(13120,10,11),(12118,10,12),(6696,11,11),(12324,11,12),(0x157d59,11,34),(0x26a39,11,44),(6545,12,12),(3899,14,39),(79112,14,61),(14743,16,29),(0x62c86,16,34),(0x6a077,16,48),(0x46e1f,16,51),(45430,16,61),(0x43565,16,62),(0x362ca,19,61),(0x7cd14,24,56),(0x419e3,24,57),(0xfc598,25,34),(0x73066,29,35),(0x7efa7,29,36),(17953,29,39),(0x8b18e,29,44),(0x2ae5d,29,56),(0x2c054,29,57),(0x57c16,32,36),(0x6a7b4,34,34),(0x90a32d,34,36),(0xaa6ce,34,44),(0x143100,34,54),(88254,34,56),(0x2e2a05,34,57),(0x5d82a,34,58),(0x181f96,35,49),(0x127e5d,35,51),(0x104886,35,62),(0x306f43,36,44),(0x4ae4de,36,46),(0xe3107,36,54),(0x4e22dc,36,59),(0xfaf9f,36,60),(0x3f8a46,36,61),(0x1d5d2c,36,62),(678,39,39),(64835,39,44),(7066,39,53),(70072,39,57),(34371,39,60),(13324,39,62),(0x48349,44,47),(0xdb094,44,49),(15638,44,50),(0x663bb,44,51),(0x117020,44,57),(0xb682a,44,62),(0x9beae,45,61),(0x1416a1,46,49),(0x4a5db,46,51),(0x105976,46,57),(0x60239,48,56),(0x137a0d,49,59),(0x780be,49,60),(0x67f6f,49,61),(0x576a8,49,62),(0x198ab,51,54),(0x19ce12,56,57),(0x1afb0,56,60),(0x81411,56,61),(0x34ffa8,57,59),(0x17027b,57,60),(0x21a4d8,57,62),(0xc2f01,58,61),(0x1beb6a,61,62),(0x8b2b7,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(424,![1,7,3,-18,-24,17,21,-40,-5,-10,17,-9,25]),(1290,![14,22,5,-23,1,-14,-10,3,-10,17,-18,40,32]),(1466,![4,-12,-14,7,34,14,15,-10,-23,19,-40,-32,24]),(2085,![18,21,-36,-40,-25,4,11,30,-22,39,16,-28,-27])]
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
theorem conclusion : AffineWireTree.Solves t13216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13216

namespace W113Vega13.C00.N13220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x13c45499c84d54e0462a6,0x11012000011,[.raw 2 0x3d77ff5 34 0x13d02018c402d3a733769353c331e2e018c2c0427282414200a180215101002931b]⟩,⟨2,0x1181fb4d98acbe8c58a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xb96af88e64ad841f398,0x21011000011,[.raw 2 0x3f75ff5 10 0x13d02012e0222020206]⟩,⟨2,0x1d8ee680d3acd83341a10,0x1001020111000,[.raw 2 0x1f7f57f 21 0x141021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x1917741be83ca95eb9e2,0x1001010121000,[.raw 2 0x1f7777f 10 0x14102013b0224020206]⟩,⟨2,0x170ccdb27e3fd4b6507f4,0x110101020001,[.raw 2 0x35ddffd 12 0x13f0224040140013d013606]⟩,⟨2,0xf9d14d42e9d85c05f02,0x1100102111100,[.raw 2 0x17df55f 34 0x18c402d3a733769353c331e2e018c2c0427282414200a180215101002931b013d02]⟩,⟨2,0xc56d4012f19fd5d4fd1c,0x1100120111100,[.raw 2 0x17df55f 23 0xa41053e0f3a0a2c0a24021f04180213020f1413013d02]⟩,⟨2,0x94a5c18458640918fee2,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013f022404]⟩,⟨2,0x472923eb39f770fc7be8,0x110101002111,[.raw 2 0x35ddfd5 10 0x140013d013306014102]⟩,⟨2,0x2a510e4acf35e9972eb2,0x110101001112,[.raw 2 0x35ddf57 16 0x140013d0133060141013f0131022408]⟩,⟨2,0xe27454a1ba47b40e7c8,0x1001010200111,[.raw 2 0x1f77fd5 41 0x1310204bf4105bc3e05bc3d01963c09e23919337d2f03a92e1b2821270f9e240da42206822017ea1b]⟩,⟨2,0x16b0586ee14789e35e9a,0x1001010100112,[.raw 2 0x1f777d7 21 0x1310223411e3f37393c33012878240c1d0a187311]⟩,⟨2,0x1dcd2491a68c9c511df6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x16b2a71b87dc12ee6e54,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013b02]⟩,⟨2,0x162a6d80906e420e8376,0x110101011002,[.raw 2 0x35ddd7f 21 0x23411e3f37393c33012878240c1d0a187311013102]⟩,⟨2,0x27ecb16d10c0e0344cbe,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013e02]⟩,⟨2,0x684432657d09335e405e,0x101101210000,[.raw 2 0x375ddff 10 0x13e0201300223020c06]⟩,⟨2,0x812491cefac2874a5d70,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x4b8d3cef32d6c9b4252e,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13e0135013006013a02]⟩,⟨2,0x32bf2d7ae50adca071d2,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13e02013a02]⟩,⟨2,0x60eea2fb67059cbe0a42,0x110210001111,[.raw 2 0x35f7f55 10 0x13e013a013006013c02]⟩,⟨2,0x3b91c5274e70a494a39c,0x1110010001112,[.raw 2 0x15f7f57 10 0x13a02013e0135013006]⟩,⟨2,0x73a9261fd1a8e69c666,0x111001020011,[.raw 2 0x357dff5 8 0x13b020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13220.length) := [(0x1ad5373663add351fd71c,2,39),(0xf803b1302bd0fa95338,13,57),(0x7255d0218281cef3994,14,39),(0x12e50654873a54e15a6f0,14,49),(0x29b4e5affbc4f4d607c38,14,64),(0x206e7ed9257949cc589d0,15,34),(0x2e59d1a8abb17ea285ff4,15,57),(0x1b567fabe4e68af96660,16,29),(0x10095a8ea7875a63c4fc4,16,47),(0x2a6aa0007641187ce738e,16,48),(0x21404e9d4e925e9cedb10,16,51),(0xda81f4a46c06055fa312,16,56),(0x5c867a6798bf3002be74,16,63),(0x1ebca09a0d0d4aaf6ead0,17,64),(0x22e91b90abd7c83052380,18,46),(0xaf35ff2a6e579a346d3a,18,61),(0xcfdf0bcb094f80fa3f84,18,65),(0x1c74ad6e814b976970a6a,19,59),(0x45199bd24ae2997b1112,19,63),(0xd288fbd290d7bf4abddc0,20,36),(0x1a6197b718965dea201a,20,39),(0x90a14c64afd02f0349da,20,53),(0x250f3e4480518a66980c,20,56),(0x463ee5fcb91c1ac926d92,20,65),(0x2d3baccd9e2cb014bc94,21,57),(0x47dfac2e3bcb08cc331d4,22,36),(0x37d9e900647d0cfcf335a,22,53),(0x328c5d09914d073d33110,22,58),(0x4cc4ba680cef527dd57a,23,65),(0x798d7f2ef7513c06f682,24,65),(0x30a0364579356aedf4e90,26,49),(0x3fa37ca99e7105e8e2598,26,65),(0x283107a0b50908790fb7c,28,34),(0x20c41138dd3b6951225cc,29,34),(0x17311887e2e4b0f06f6fc,29,49),(0xc92e574267613c10cc14,31,61),(0x4d71b9de8040cf3cb12a,32,51),(0x9aa01f108ba892edfdd8,32,53),(0xd203e006d6697c3aa88a,33,53),(0x5418e7a74b9171a16ed6,34,38),(0x3d916370e1236d39c81c,34,42),(0x3b265fed3b0681201b29c,35,47),(0x2fcf1fe5bfa072474e926,35,48),(0xa50b598abcd5254b61c,36,38),(0x2097bf47ae62203f2196,36,63),(0x78fff0ed9f247faf9bb0,39,44),(0x152e68ef448ebfd7f2e3,39,49),(0x4000e2768fa03e58b16f,39,61),(0xce9f0ba6ba73196c8cc,40,61),(0x2f187b692e96a61d532,40,65),(0x7f38af96c9e2aacb2f8f,42,61),(0x3738859652ea8287d0566,43,57),(0xcaa7a8b78de9a7dce6879,44,47),(0x5913aa7c97977f9a88937,44,64),(0x1d0f491a20eba844d25d1,45,47),(0x4c1312bda98832dcc75d1,45,51),(0x28967851dfebc2cb41996,46,46),(0x18736b88153318d2b07db,46,47),(0x24a6c17de75a9c302521f,46,51),(0x186498c500f40edff06b4,46,55),(0xabddd204941f4999e4f6,47,65),(0x2dcfbb88dfced17605c89,48,53),(0x2a64e18fd78d2112f2975,48,57),(0x1eb5ddab19abb85fb70e,49,49),(0x66cbb4f9bdc85ab187e29,53,60),(0xb6d6caa78dcc28c02169,57,57),(0xea443205493dcd86c422,58,58),(0x6127d54eff7904f71bd47,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13220

namespace W113Vega13.C00.N13221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3a3ebe1,0x110101000211,[.raw 2 0x35ddff5 6 0x14102013602]⟩,⟨2,0x984ca2b,0x11012000011,[.raw 2 0x3d77ff5 34 0x13d02018c402d3a733769353c331e2e018c2c0427282414200a180215101002931b]⟩,⟨2,0x157b8e7,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xd3b71bb,0x110101020001,[.raw 2 0x35ddffd 12 0x13f0224040140013d013606]⟩,⟨2,0xdf7e8d,0x110101000112,[.raw 2 0x35ddfd7 6 0x14102013402]⟩,⟨2,0x5834694,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x24734c4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402014102]⟩,⟨2,0x180b852,0x1001010121110,[.raw 2 0x1f77757 12 0x140013d013606013f022404]⟩,⟨2,0x5118171,0x1100102111100,[.raw 2 0x17df55f 34 0x18c402d3a733769353c331e2e018c2c0427282414200a180215101002931b013d02]⟩,⟨2,0x26faab0,0x1100120111100,[.raw 2 0x17df55f 12 0x13e013a0136022408013d02]⟩,⟨2,0x3f54fae,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x14fdf34,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x5bb4c8c,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013e02]⟩,⟨2,0x2d42e88,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013e02]⟩,⟨2,0x166c56,0x110110001112,[.raw 2 0x35d7f57 10 0x13e013a013006013502]⟩,⟨2,0x47f4ad,0x101101210000,[.raw 2 0x375ddff 10 0x13e0201300223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13221.length) := [(0x27efe,0,0),(0x4f436,0,1),(0x4f3c4,0,2),(0x4fada,0,3),(0x4fd39,0,4),(0x4f948,0,5),(0x4f5ab,0,6),(0x4fa04,0,7),(0x4f9a4,0,8),(0x4f5bd,0,9),(0x4f96f,0,10),(0x4f33f,0,11),(0x4fb0a,0,12),(0x27b05,1,1),(0x4f88c,1,2),(0x4f640,1,3),(0x4f8f1,1,4),(0x4f87e,1,5),(0x4fbb9,1,6),(0x4f65e,1,7),(0x4fc07,1,8),(0x4fdf4,1,9),(0x4f989,1,10),(0x4fda1,1,11),(0x4f26c,1,12),(0xd704419a,1,49),(0x30e93eb7,1,58),(0x27c0b,2,2),(0x4f94e,2,3),(0x4f9e3,2,4),(0x4fa7c,2,5),(0x4f979,2,6),(0x4f79a,2,7),(0x4fb13,2,8),(0x4fc16,2,9),(0x4f8bf,2,10),(0x4fb9b,2,11),(0x4f4b0,2,12),(0x27d0d,3,3),(0x4f97d,3,4),(0x4f5b8,3,5),(0x4f79f,3,6),(0x4f9e8,3,7),(0x4f899,3,8),(0x4f986,3,9),(0x4f9bd,3,10),(0x4f991,3,11),(0x4fa84,3,12),(0x1b4a6671,3,46),(0x3ea6188c,3,64),(0x27fe5,4,4),(0x4f603,4,5),(0x4f554,4,6),(0x4f841,4,7),(0x4f6e9,4,8),(0x4fdac,4,9),(0x4f308,4,10),(0x4f98c,4,11),(0x4f99b,4,12),(0x27c3c,5,5),(0x4fbe5,5,6),(0x4f85a,5,7),(0x4f8af,5,8),(0x4f9a4,5,9),(0x4fa5b,5,10),(0x4fa71,5,11),(0x4f788,5,12),(0x27e66,6,6),(0x4f81d,6,7),(0x4f97d,6,8),(0x4f782,6,9),(0x4fa88,6,10),(0x4f944,6,11),(0x4f887,6,12),(0x27d32,7,7),(0x4f93d,7,8),(0x4f79a,7,9),(0x4fb47,7,10),(0x4f7bd,7,11),(0x4f998,7,12),(0x27e10,8,8),(0x4f2a7,8,9),(0x4f9bc,8,10),(0x4f8f5,8,11),(0x4fc0d,8,12),(0x28353,9,9),(0x4f14b,9,10),(0x4fdb4,9,11),(0x4f412,9,12),(0x27f34,10,10),(0x4f618,10,11),(0x4fccb,10,12),(0x27edb,11,11),(0x4f599,11,12),(0x24360ef9,11,61),(0x27df6,12,12),(0xc9a587c,13,57),(0x485164c,14,57),(0x14c10034,16,48),(0x128931fd,16,57),(0xc7e66e1,16,58),(0xa64c3f,16,65),(0xc0fde48,18,64),(0x750c2ccb,20,36),(0x2acbe68,20,56),(0xf60e848,20,57),(0xc3535ce,20,62),(0x110f0f,25,48),(0x4e7c5e1,29,57),(0x96323385,34,44),(0x6c11be6c,34,45),(0xecafae7,34,46),(0xfc11a1b,34,55),(0x12dbbc41,34,58),(0x100ef5db9,35,47),(0xb67e8b,35,48),(0x6db78602,35,58),(0xba89506,35,61),(0x58299c4a,35,65),(0x6e7c6351,36,46),(0x1a34aafd,36,48),(0x5f5730b4,36,54),(0x70c43654,36,59),(0x74c7b30b,36,61),(0xf0c588cc,36,63),(0x1a7d0cd,39,44),(0x9ff08e,39,46),(0x414410f,39,54),(0x206ba9c,39,63),(0x83ebfe,39,64),(0x9a9707c,44,47),(0x7507fc50,44,57),(0x16b696aa,44,65),(0x4233774,45,58),(0x1554ef26,46,47),(0x746a9f03,46,49),(0x3486da74,46,51),(0x76240aa0,46,57),(0x29a309df,48,56),(0x3e905539,49,54),(0x8d7816c,49,59),(0x7beb5003,49,61),(0x6016557,51,64),(0xeb98c46,53,64),(0x18d6335a,54,57),(0x812172c,55,64),(0x2bfcb3f9,56,59),(0x5a69fa6f,56,61),(0x6efa66c,56,63),(0x53dedec,57,59),(0x4c844b7,57,60),(0x80a9964d,57,61),(0x359c27ac,57,63),(0x421b57b,58,58),(0x121e06fb,58,61),(0x3261b06,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x98620d3,![2,-3,0,1,1,0,-2,0,-4,2,0,1,2]),(0x10cea7,![19,40,19,8,4,5,-13,8,-18,-13,-21,-10,26]),(0xf1210,![16,-7,-11,-17,3,15,14,-6,-40,33,-8,-16,-7]),(0x300c3,![33,-4,-8,-12,7,-3,4,-4,15,-40,-2,-25,24]),(0xf5c52,![20,-1,-16,22,37,4,-40,14,-17,19,-22,-21,-4]),(0x91ecc,![15,-30,-30,31,-7,3,-19,24,-1,-40,33,-39,32]),(0xf1aea,![40,18,30,-18,-10,-23,-10,6,3,-36,2,18,7]),(0xe22b2,![14,-2,-1,17,40,-10,-26,-5,-4,9,-27,2,14]),(0xdfe28,![14,4,-2,-14,-13,16,-7,4,15,-40,17,-7,-13]),(0xc3f28,![6,7,35,-40,-28,-23,37,-16,3,6,1,32,-3])]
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
theorem conclusion : AffineWireTree.Solves t13221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13221

namespace W113Vega13.C00.N13223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,41924,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,28327,0x1001010121110,[.raw 2 0x1f77757 10 0x141020204013f022404]⟩,⟨2,0x366e6,0x110101020001,[.raw 2 0x35ddffd 10 0x13f0224040141020204]⟩,⟨2,0x4690c,0x11012000011,[.raw 2 0x3d77ff5 12 0x13d0201410133012c020c08]⟩,⟨2,18369,0x1001010121010,[.raw 2 0x1f77777 10 0x14102013f0224020206]⟩,⟨2,22024,0x110101020101,[.raw 2 0x35ddfdd 10 0x13f0224020206014102]⟩,⟨2,10399,0x110101002101,[.raw 2 0x35ddfdd 6 0x13302014102]⟩,⟨2,930,0x110101001102,[.raw 2 0x35ddf5f 12 0x133020141013f0131022408]⟩,⟨2,8533,0x1001102111000,[.raw 2 0x1f5f57f 10 0x141013c013306012d02]⟩,⟨2,78787,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,29468,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013e02]⟩,⟨2,28215,0x1110020001111,[.raw 2 0x15fff55 23 0x13a0205410a40053e052c0a24021e021d021904180f13]⟩,⟨2,51039,0x1001020111010,[.raw 2 0x1f7f577 36 0x141024140373f413a01a5382d373733019b3001dc2c042a02de241a18120f2c0e03811b]⟩,⟨2,58283,0x1100120111100,[.raw 2 0x17df55f 25 0x5410f3e193a053705340f2c142406180210020f1e15013d02]⟩,⟨2,11484,0x1110010001112,[.raw 2 0x15f7f57 10 0x13a02013e0135013006]⟩,⟨2,0x18736,0x101101210000,[.raw 2 0x375ddff 10 0x13e0201300223020c06]⟩,⟨2,84,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13223.length) := [(1496,0,0),(2679,0,1),(2394,0,2),(2624,0,3),(2074,0,4),(3053,0,5),(3565,0,6),(2041,0,7),(2820,0,8),(1460,0,9),(2944,0,10),(1396,0,11),(3373,0,12),(857,1,1),(2539,1,2),(2635,1,3),(3495,1,4),(2152,1,5),(928,1,6),(3064,1,7),(2069,1,8),(3657,1,9),(2285,1,10),(0x5ba1b,1,11),(1916,1,12),(86969,1,44),(0x21ffd8,1,49),(75203,1,56),(0x2f3fdf,1,62),(1321,2,2),(2566,2,3),(2708,2,4),(2471,2,5),(2293,2,6),(2685,2,7),(2546,2,8),(2876,2,9),(2488,2,10),(2924,2,11),(2363,2,12),(0x92713,2,49),(0xa47ac,2,62),(1296,3,3),(2410,3,4),(2747,3,5),(2883,3,6),(2409,3,7),(2676,3,8),(2244,3,9),(2682,3,10),(2186,3,11),(2827,3,12),(1041,4,4),(2515,4,5),(3361,4,6),(2611,4,7),(2884,4,8),(2488,4,9),(2536,4,10),(2342,4,11),(2457,4,12),(1473,5,5),(2704,5,6),(2206,5,7),(2563,5,8),(1915,5,9),(2817,5,10),(1929,5,11),(3172,5,12),(652,6,6),(2376,6,7),(2145,6,8),(2551,6,9),(2715,6,10),(2903,6,11),(2858,6,12),(1517,7,7),(2521,7,8),(3307,7,9),(2345,7,10),(3199,7,11),(1974,7,12),(1230,8,8),(2622,8,9),(2578,8,10),(2786,8,11),(2569,8,12),(1913,9,9),(2112,9,10),(3636,9,11),(1447,9,12),(1380,10,10),(2166,10,11),(2981,10,12),(1759,11,11),(1489,11,12),(0x844d6,11,20),(0xf03aa,11,59),(1792,12,12),(0x2869ec,12,57),(0x54a32,14,49),(0x1d06b,14,57),(0x35855,15,64),(0x89d6f,16,57),(0x2a9e2,18,63),(0x251cca,20,36),(38388,20,58),(0x4677e,24,49),(0x1cf97,25,64),(49799,26,58),(0x29f3a,29,35),(68544,29,58),(0x2badf,29,64),(0x30723,29,65),(92383,31,64),(0xb7514,34,34),(0x41a798,34,36),(0x272272,34,44),(0x16f4bf,34,53),(0x38f494,34,58),(0x37f329,34,64),(0x2b40f,35,46),(0xf657a,35,47),(0x2d6caf,35,48),(0x452dd,35,63),(0x2bfe8d,36,46),(0x11cdd9,36,48),(0x2b820d,36,59),(0xda6ae,36,61),(0x187c41,36,63),(23191,39,44),(21228,39,49),(39617,39,54),(39610,39,63),(9084,40,64),(0x64688,43,58),(0xe0481,44,47),(20296,44,53),(0xef870,44,57),(0x44a38,45,49),(0xd3f1d,46,49),(0x1076d4,46,51),(0x4f9ed,46,57),(0xfaa20,47,65),(0xb6cc2,48,58),(0x83d28,48,64),(0x79a84,48,65),(0x452a1,49,59),(0x6373e,49,65),(0xaa945,53,53),(84690,53,54),(0x4b024,54,57),(3458,57,60),(0x1ec746,57,63),(11390,57,64),(0x68f5b,58,61),(0x54d7f,58,65),(0x1bdb63,61,64),(0x849eb,64,65),(0xe89ba,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(310,![29,-24,-8,9,-4,21,11,-22,1,-40,14,-38,35]),(63277,![4,4,-2,-1,3,-3,-1,2,1,-2,-2,-2,-1]),(29647,![2,2,-1,-3,-2,3,-2,-2,1,-3,4,3,-4]),(926,![19,-39,-5,7,23,-1,-40,1,-13,9,0,18,0])]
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
theorem conclusion : AffineWireTree.Solves t13223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13223

namespace W113Vega13.C00.N13224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc142555,0x110101020001,[.raw 2 0x35ddffd 10 0x13f0224040136020104]⟩,⟨2,0x396c3de,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x6a56c5d,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02012c020c020306]⟩,⟨2,0x3769450,0x110101000211,[.raw 2 0x35ddff5 8 0x141020104013602]⟩,⟨2,0x10dd078,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013f022404]⟩,⟨2,0x515fa90,0x1100120111100,[.raw 2 0x17df55f 12 0x13e013a0136022408013d02]⟩,⟨2,0x34bc859,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x13cfba8,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013d02]⟩,⟨2,0x974dac3,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x30308a9,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020104]⟩,⟨2,0xa29261,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x4ed6fc7,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013e02]⟩,⟨2,0x14994f9,0x101101210000,[.raw 2 0x375ddff 10 0x13e0201300223020c06]⟩,⟨2,0x3966cbe,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013e02]⟩,⟨2,0x3f69cb,0x110110001112,[.raw 2 0x35d7f57 10 0x13e013a013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13224.length) := [(0x4d5a3,0,0),(0x9aac4,0,1),(0x9a6aa,0,2),(0x9a787,0,3),(0x9a81a,0,4),(0x9b22c,0,5),(0x9aa00,0,6),(0x9a8d4,0,7),(0x9aca8,0,8),(0x9a214,0,9),(0x9acc0,0,10),(0x9a4ee,0,11),(0x9a69c,0,12),(0x4d72e,1,1),(0x9ad70,1,2),(0x9aa15,1,3),(0x9a822,1,4),(0x9a61e,1,5),(0x9afce,1,6),(0x9aa62,1,7),(0x9a680,1,8),(0x9aa80,1,9),(0x9a6b6,1,10),(0x9a7fa,1,11),(0x9b10c,1,12),(0x7367722,1,18),(0x52bad5dc,1,35),(0xe7cbf140,1,36),(0x30d7f69,1,39),(0x11c2d06e7,1,49),(0x29cfc0a4,1,56),(0x7e3790b3,1,58),(0x645e0606,1,62),(0x4d5f5,2,2),(0x9a6f1,2,3),(0x9a580,2,4),(0x9abb4,2,5),(0x9afc8,2,6),(0x9a74e,2,7),(0x9a998,2,8),(0x9ab12,2,9),(0x9aa96,2,10),(0x9ac08,2,11),(0x9a9ae,2,12),(0x4d772,3,3),(0x9ad3f,3,4),(0x9a90f,3,5),(0x9a723,3,6),(0x9ade5,3,7),(0x9a983,3,8),(0x9abe5,3,9),(0x9a8a5,3,10),(0x9a71b,3,11),(0x9a733,3,12),(0x2109c3b1,3,46),(0x4d6f5,4,4),(0x9ac62,4,5),(0x9a540,4,6),(0x9abe0,4,7),(0x9ab1c,4,8),(0x9ab40,4,9),(0x9a9c2,4,10),(0x9a81e,4,11),(0x9a3d6,4,12),(0x4d2b7,5,5),(0x9a69e,5,6),(0x9aa00,5,7),(0x9a8d4,5,8),(0x9a6ce,5,9),(0x9a878,5,10),(0x9a8f2,5,11),(0x9b0e0,5,12),(0x4d98f,6,6),(0x9a7a0,6,7),(0x9a5fc,6,8),(0x9abb2,6,9),(0x9a730,6,10),(0x9aaee,6,11),(0x9b18c,6,12),(0x4d6e1,7,7),(0x9aa36,7,8),(0x9a866,7,9),(0x9a9ce,7,10),(0x9a5c0,7,11),(0x9a8d8,7,12),(0x4d58f,8,8),(0x9a81a,8,9),(0x9ab4e,8,10),(0x9aaa8,8,11),(0x9aa6a,8,12),(0x4dbcd,9,9),(0x9a6e2,9,10),(0x9b216,9,11),(0x9a4ee,9,12),(0x4d603,10,10),(0x9ab44,10,11),(0x9ab72,10,12),(0x5435fe98,10,57),(0x4da15,11,11),(0x9a540,11,12),(0x4d456,12,12),(0x96f7066,13,57),(0x12c9f8b2,14,57),(0x4b34e55,16,57),(0x4f12660,16,58),(0x1817b279,16,64),(0x2bbef682,16,65),(0x6f60cd2,19,54),(0x7078d842,20,36),(0x36af9d7,20,62),(0xca559ba,25,34),(0xd71be53,25,65),(0x6780db0,29,57),(0x15ace43d,29,64),(0x11835964,34,36),(0xc44cba75,34,44),(0xbd40c89,34,54),(0x544ce52,34,55),(0x919266dc,34,58),(0xf3fb5555,35,47),(0x6f882b4,35,48),(0x79a7da91,35,58),(0xa3333496,35,61),(0x960d237c,36,46),(0x4617fe7b,36,54),(0x5146b588,36,58),(0x154f6f8dc,36,59),(0x1b6f589,39,44),(0x1b835a4,39,46),(0x3d12872,39,54),(0x1563143,39,57),(0x20840a8,39,59),(0xf8051a,39,61),(0x1a11d8f0,43,64),(0x9531a49,44,47),(0xac10408,44,49),(0x4f5fa802,44,57),(0x3a6abf28,44,65),(0x1510972f,45,57),(0x1bb1f120,46,47),(0x6bba0490,46,49),(0x25370f7c,46,51),(0x432a8f10,46,57),(0x8a76aba,48,58),(0x44f16458,49,54),(0x1d21b4f,49,59),(0x8f37e677,49,61),(0x1d8a0605,56,61),(0x2ec43c4c,57,59),(0x17600dc6,57,60),(0x2770d678,57,61),(0x269ee552,57,63),(0x233ad328,58,58),(0x22283d7d,58,61),(0x6e1ea4e,59,62),(0xdcbaf10,61,65),(0xe38ec5f,64,64),(0x5a442000,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x114614,![20,-11,-19,15,17,1,-33,25,13,-40,9,-36,1]),(0xbff4b,![40,5,17,-3,18,-20,-14,3,-31,16,-27,-1,32]),(0x1458de,![19,4,18,-40,-17,7,17,-26,6,-12,3,15,9]),(96003,![31,3,-11,2,9,20,-4,3,-8,-29,-11,-40,16]),(0x29aa1,![17,-40,-10,-5,10,5,-38,-6,16,-13,19,16,-13]),(0x8b15f,![22,-17,4,-2,28,-7,-8,-18,-33,40,-25,13,26]),(0x35879,![9,12,11,-11,-27,4,22,-1,1,-40,15,-15,29]),(0xeed19,![5,15,29,-40,-6,-20,20,-16,8,17,-15,31,-7]),(0x2e59b,![36,-27,12,5,18,-40,-22,5,-7,-3,-8,6,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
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
theorem conclusion : AffineWireTree.Solves t13224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13224

namespace W113Vega13.C00.N13225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf06620a31ad3af228,0x111001020011,[.raw 2 0x357dff5 8 0x13b020136022404]⟩,⟨2,0x3628b59d5e0f265c,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x1bb1e8f07efb98d68a,0x11012000011,[.raw 2 0x3d77ff5 30 0x13d02323f373a05371935232e3c2c04210e200819021706121a11018c19]⟩,⟨2,0x13f517ee4c909e09b2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xfbd7226620444f852,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x6bdcfbd622b9d0e32,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x869e43d8c93e1e4e,0x1100102111100,[.raw 2 0x17df55f 30 0x323f373a05371935232e3c2c04210e200819021706121a11018c19013d02]⟩,⟨2,0x24a1892f3aa04bf22,0x110101211000,[.raw 2 0x35ddd7f 39 0x1aa3f01a53e01a53d019b392338053514340a2f01b92e0428142402d42201802003d61b013102]⟩,⟨2,0x43b16029c6f4ae7ec,0x1100120111100,[.raw 2 0x17df55f 29 0xa3f0a3e143a053905380534052e0f2c0a240a220818020d1919013d02]⟩,⟨2,0x36c9ddb7278a17da0,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x3ab1d35c47c526c7e,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013d02]⟩,⟨2,0x2fd80323a4773ab12,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x2a1eedb625cebff66,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x97f520f715cb7f39c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13a02013c02]⟩,⟨2,0x6f17ea05f96e7641e,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013e02]⟩,⟨2,0x6831197a122755bb0,0x1110010001112,[.raw 2 0x15f7f57 10 0x13a02013d012f012c06]⟩,⟨2,0x201440c13bec663ba,0x1000110101120,[.raw 2 0x1fd775f 6 0x13f02013b02]⟩,⟨2,0xdbbde813ca8e5a76,0x101101210000,[.raw 2 0x375ddff 17 0x13e02013f013a013501300223020a020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13225.length) := [(0x18a52a188f371e40d78,10,63),(0x8d514739f7d254c2a,13,58),(0x23c43668beccfaeff8,14,35),(0x88229832c2a8d3bc,14,39),(0x32326d0e6d7d30b220,14,49),(0x128cabb7d45077faf2,14,57),(0x9ddd88ea551b55564,14,58),(0x14fd36e66b142c3af4,15,57),(0xa7566f0272c5557c4,15,63),(0x4126e0beb14f20fa0,16,51),(0x58d3d7d74a298597c,16,57),(0x298c1730b5ac4f95f2,16,61),(0xe717807a09c3d798,18,46),(0x36f3d6ef25cc009bc,19,29),(0xc4ecb1527ac927a7a,19,53),(0x1f423ee6b11404f50a,20,53),(0xb433352b624dc7a86,20,56),(0xe1a51db10cafbd44a,20,57),(0x2e97e045524dd37f30,20,63),(0xfd585065b72d7d208,21,63),(0x257c303ec1afad1db8,22,35),(0x5ae87bfd54e2a4f0f8,22,36),(0x26cce1921beb7e45a0,22,44),(0x14d1111361d3fe2e5c,22,56),(0x106151aacaebf468d8,22,57),(0x2699f5e3f71c064c8c,22,58),(0xa46d38b2e2c3c2fe4,24,47),(0xad9c9b501feee9db0,24,52),(0x31c75c211a8bcd5246,24,55),(0x3bc5db879c5541d042,24,56),(0x6afaef640328c9051a,24,63),(0x2df11a636d9ba14e10,25,53),(0xc4991fb9963bc5a04,29,29),(0x244e2386300f056328,29,36),(0x1402a87a8050ac2c72,29,53),(0x63e11252a1e899898,29,56),(0x4635ea97aaac2da10e,29,57),(0x37ebf9d447bc91fd7a,29,62),(0x484d9e40f1d51c38e2,29,63),(0x2940f56e462f551db8,31,34),(0x1d383c7944087d378,31,46),(0x26852642a163a9158c,32,34),(0x46b0d1206e609d6e,32,63),(0x29d0aa482c2690cca4,33,34),(0x49d93378f9783224e,33,53),(0x46e002697ff133c968,33,63),(0xaaed8041831936190,34,40),(0x38403a34bf8ef1d170,34,48),(0x453c10817395af35c2,35,51),(0x69947e3ed6858e36d8,36,47),(0x259b8f812753050e1e,36,48),(0x4770aac1cda876283,39,44),(0x1c45a7c3f3f054c48,39,58),(0x2abf2e7c35e5062ce,40,57),(0x1417d9cf5223b0493,41,53),(0x1bd074a2a3d8e134f,41,57),(0x7150d478e19db137,42,53),(0x9e433cd5da4c4943,42,57),(0x3e44273c0e69193243,43,61),(0x7949bbe8102bf0aee,44,49),(0x7be23d6d4d9d655ce5,44,51),(0x225757424227acc51b,44,53),(0x1e8bb11786cb5dc22,45,58),(0x10068f2381e9195dc2b,46,51),(0x249a327ea39cd0209b,46,55),(0x5a23eb01e8afdce3d2,46,57),(0xf783a2150990da549,46,61),(0x3cb32e38c08a19b49,46,63),(0xc3fb1ba8dec1ecb1b5,48,56),(0x2ed6795dd5ec23e8d7,51,59),(0x37f0acf511d2a78add,51,61),(0x7c337cb32cb1e9b6ab,56,61),(0x3ab81ff3cb0cc1a290,57,58),(0x625965a6d236be3996,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13225

namespace W113Vega13.C00.N13226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe5176f8c3c332eab9c0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x2f7167e5ecd3c223ce24,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x28c0e5df5232fbf8649c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x251c4ec189c6b5f5b8bc,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x3237c47492930a20cb8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x53feda0773fa7b98a0e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19c003aaef39394468e2,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x20cb4333d2a58995dcd2,0x110101211000,[.raw 2 0x35ddd7f 23 0x193b0a3905380a2e28230220021e0c1d04181413013102]⟩,⟨2,0xa6b332f3dc1154de398,0x1000010101112,[.raw 2 0x1ff7757 21 0x13b0139013106053805350533061d0218020f0f0d]⟩,⟨2,0x115e44a0caecde49c326,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x44a586897112ad17466,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x49515a84421a012c880,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102193b0a3905380a2e28230220021e0c1d04181413]⟩,⟨2,0xfbab05ce0ef906c94ec,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13226.length) := [(0x8d779af140d8aa05ac8,1,17),(0x2eb2c54b381959860,1,24),(0x50757dbaad4de52271ec,1,26),(0x39890358e18bfe53a9a,10,39),(0x536857a97c255397c1ae,11,46),(0x10e94f601c7b17dafe20,14,14),(0x7b26bcdc4f4c22c65680,14,35),(0x495f4b9b4081975ff4a,14,39),(0xabe319547596893a52e,14,44),(0x4f198993dad37a562bc,14,45),(0x2b359c317047d454cfbc,14,49),(0x628e4f5dc9da24155732,14,59),(0x84fef1f8debe90990ba,15,53),(0x542c1bfac84a3c1505be,15,57),(0xf50a087198f012071c54,15,59),(0x6ef60412b79e21d654a,16,51),(0x2a407e3999a635b46986,16,57),(0xf1873d1c6ffafecc000,17,24),(0x3ec64c081aa3dce4e1cc,17,44),(0x38b464857e33ae7e39d4,17,57),(0x180881f6761e7e049ec,18,46),(0x17707377cba8875a645a,19,46),(0x370f3a9005ad65a51486,19,54),(0x41239bd319a8f352e0c,19,58),(0xf21afaa514579221aa,20,39),(0x633ddb7b751ebf5c40ae,20,59),(0x345e92d065bf2c4195a,21,59),(0x824737a63351e6a5c18,22,34),(0x4404fe063d61e736ff14,22,35),(0x7f5664b8cfef1a4a7a,22,50),(0x47b680add2489d6ffc72,22,57),(0x9b7a6ce95987ed5adb0c,22,59),(0x4ef7f0c211fc123ae3c,23,29),(0x1eade13c3f302f5535b4,24,24),(0x33f861ad262d51763a92,24,47),(0x105846b836b6e1586658,26,29),(0xe3872fb9fd132f667d0,26,34),(0x4946e3c159c7def7dd5e,26,49),(0x5a41d238a15b52ebf64,27,35),(0x1981605c5ca1af2c8cec,28,29),(0x2c5cf944c6b124b23d70,28,34),(0x3ebcb8c5c1039a0013e6,28,57),(0x3c34980c05d7ed59f49c,29,32),(0x3f98366cfef382e623a4,29,33),(0x8c068761911bf35a908,29,39),(0x147af2e1fa4941f9cdb8,29,47),(0x4117bebb0245f2b829a2,29,51),(0x5b651c881302ba8d8ef4,31,34),(0x2294c6c987b13e010a4,31,53),(0x163fb316d5da3a7d8624,32,34),(0x1cfbe0088738d4839b50,32,35),(0x3def352c41ee8da519c,32,39),(0x1c2a12644ec29fc8cb58,32,56),(0x85470c9969c9a1d834ec,32,59),(0x3c3793fdd83e5f3160c,33,34),(0x1d1a733f66ce1743f748,33,57),(0x77697affbe6693ef31c0,33,59),(0xcaec344ea79e49c2194,35,38),(0xd58e2f709846562ad7c,35,42),(0x2c1ea075aeb0c31ccae0,36,51),(0x1825ecb0a88b16e11b1c,38,57),(0x1ceb187304df75703b99,38,59),(0x2748f730a8153593db1,39,45),(0xd8a7aa47a8865a388a,39,46),(0x527a807f900ec7235e,39,54),(0x4c2c83cfa8d9099977b,39,56),(0xbd7fea2d9b07f8974d,40,57),(0x345cf3b59e0f8384c31,41,53),(0x5d0148b3e49bd296230c,43,51),(0x27adde74b918e5111108,44,44),(0x370600a3e1afa609ee58,45,51),(0x239c5d4a1a6cc9edfa87,45,53),(0x5ef0ffd0e816e3df59c3,46,56),(0x43425919ed5c3ced14e3,46,57),(0x283d68dd06efb5d2472,51,56),(0x913553e340172a10ca,53,56),(0x4a2b5c84635d6094daff,56,56),(0x11af8b3a8b1aa859828f6,57,58),(0x14c7d5cee2cdc697e9d1,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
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
theorem conclusion : AffineWireTree.Solves t13226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13226

namespace W113Vega13.C00.N13228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x70494f02bfb65bf36b77f682,0x201001010011,[.raw 2 0x3f7ddf5 17 0x13b0205380535053302180610020f0f0d]⟩,⟨2,0xebf2f33d1d21487987f2ae8,0x102001010011,[.raw 2 0x37fddf5 17 0x13b0205380535053302180614020f0f0d]⟩,⟨2,0x36cdf33583ee57e727a0e082,0x101001010012,[.raw 2 0x377ddf7 19 0x13b020538053505331e2402180616020f0f0f]⟩,⟨2,0x280df403362ff79db510ba2a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1818c03b417cd3abc979d122,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224020a06013602]⟩,⟨2,0x1a431c86667db4d9d2383c1e,0x110101211000,[.raw 2 0x35ddd7f 32 0x1c33a01af39193819340a33192e052814240a23142242204a1002de19013102]⟩,⟨2,0x180c2fe18d270a4f59648100,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x4dc32f709d4e4195e3ea3d8,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x4385760cca7fa80d4c24b98,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x13bb1e5630976a2022da8114,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x894bcbed779c7b2e0c107c2,0x100100111102,[.raw 2 0x37df55f 14 0x13b01360133022402220a012b02]⟩,⟨2,0x2165ea5b578da5cef8a60a08,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x2173f40d58a906327419f42a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x5d8e562d4c5c7f42ce7993e,0x110101001102,[.raw 2 0x35ddf5f 14 0x13302013b0136012b022402220a]⟩,⟨2,0x34726f7b1694b5a53cb65cc8,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x135020f3b05380a3014220220061e021802140610020f1e15]⟩,⟨2,0xa8a5f9b6e14de53ab537aba,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0x147c76a36bb8a1e40263a2fc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xbf5da908c8bc6edc2bf4432,0x1011200111,[.raw 2 0x3f75fd5 31 0xf3b323a0f370a332d3114301e2d052c01273223061f061a4119012e022204]⟩,⟨2,0x289482c465fa34b8d46fbec4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x5a27f50d9aeab93a56c65d0,0x10110101102,[.raw 2 0x3dd775f 29 0x53a19380a350f3323303c2428231e2204200a1806163217013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13228.length) := [(0x7f4668986686b71ce9f618c,2,40),(0x5692c6de800a78581067eca2,13,51),(0x35f31142d2ffd8a9808a861a,13,55),(0x8852de086029969d759ee8ec,13,56),(0x134d27cb39171df361d6e4c4,14,14),(0x44300c71443356e403815658,14,25),(0x188bc5de30d01bf0c933006c,15,15),(0x44d41d678b13f56b45c7925e,15,52),(0x59b4b65e397cbd36e9524250,16,16),(0x4d1c6193ac7e61df37faa80,16,22),(0x3113f3bc71984cd061ccdf12,16,51),(0xa62ff5bcc041e668ca1acf8,17,53),(0x233632faeb8c0260b97f0c72,18,46),(0x8952de42ccec204631ec105a,18,57),(0x350e65583b64f1d96823cbfa,19,53),(0x1858fb07d5c8bab61bf650d8,19,59),(0x452ac98198ed66c63b96be6,20,39),(0x1dc62d42ef00fcde7981b47c,20,43),(0x62fefe3fb3dd0864157136a,20,48),(0xae22718fd22854dbf807dd2,20,51),(0xa245a892f086b46b38c0272,20,56),(0x3cf0e6ec1bebccf0ca35b6ba,21,56),(0x55ebb21bd3abf6adb11e584,22,22),(0x2fc7d447b4fc16edbc32b54c,22,25),(0x2d646a467c134e01f292bc,22,39),(0x35d24dda0f7e31c7a888374,24,24),(0x6ffcb3e2acfffa92923a4c40,24,53),(0x503547d7b5f3aced69037756,24,54),(0x21ce0abbc0aeb07bc5fc4bb4,24,55),(0xaf0effcba4b78600543652f2,25,47),(0xb37a47f6f1e946432fe934e,25,49),(0x6b400f6050064ee8b9b2570c,25,56),(0x35625ee0c9e44446288ee44,26,49),(0x17f08605d25f0955e8ed4e2a,26,52),(0x89a83aecb322e74df1f9ca58,26,53),(0x464f6e33402e7a66c513be1e,27,58),(0x979ab917b1bb91ec0b4fe1de,28,58),(0x72831aae0de6d62a31b6c40,29,39),(0x3d9f1d236f420d802457532,29,43),(0x7775c9758dc4cb618b9eeb3e,29,55),(0x117af1889d03508f4ba80bac,29,56),(0x57005b7fc8b05823ffd57f6,32,44),(0x25e0048a75908f340a5ea174,32,56),(0xd2569a0cfe7f7eceb64f5216,33,51),(0x5510f74c17fc022eeeb2d2c,34,38),(0x17f8f0c665a4130c764f02ec,34,40),(0x1fbe3eba1271d9bdc13b65b0,35,38),(0x178b91c897dbfc5991de5a28,35,42),(0x4eb9b25e3cda247e6f617c1c,36,38),(0x3b336f4dfd169c7ecbb1b98c,36,42),(0x2a7402fc8488f6b866c34fe,38,44),(0xc8bba5a92e027f7915281f1,38,53),(0x2e7f3718738c763ff5c83ae,38,58),(0x59e0bac485ccdf9a9d5069e,39,43),(0x5a9e93e115ca790636bc035,39,45),(0x719dc0967ffc9592b5ac2c7,39,48),(0x2ef5adb81d1a92f9a2f02a3,39,57),(0x9850c856d4069ede665725d,39,58),(0xdf2706be2d64146265378a5,39,59),(0x117527fceb83e28c9c041f2,40,44),(0x1a1e352773e58bc07b68e79f,40,46),(0x1828594dcb4a5ce2628b6557,40,48),(0x8245191ad83bbed17e6ad51,40,54),(0xa188a89df499d36b03e1da7,40,59),(0x84ce2facfbbc092418f4588,41,46),(0x35734ba9b4e682db19395a7,41,48),(0x693444357521b2dfb838fe7,41,51),(0x104c1513f7fb5e15035aa1d8,41,59),(0x6c3a23ea0ad89045fff8436,42,43),(0x6fcfc89f1ae2c7cc9f1d834,42,53),(0xb0c0e1a490aa4922896ce26,42,59),(0x5b049517deb5c7f55d7d7b1e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13228

namespace W113Vega13.C00.N13230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3bbc4685bcc10d5ea54118,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013b02]⟩,⟨2,0x1603274f190c59904a3456,0x1101002010011,[.raw 2 0x177fdf5 31 0x13c02553b4b3a1e390a3823370a360f333730232d1e2c02273c23041e6e1b]⟩,⟨2,0x2577d6339a8acab51c8f22,0x101201010011,[.raw 2 0x377ddf5 12 0x13c013a0130020b08013b02]⟩,⟨2,0x2f5d619339fd9597fa5adc,0x110101020011,[.raw 2 0x35ddff5 16 0x13c013a0130012e012d02220c013602]⟩,⟨2,0x189dc05a1b7a79f6ce63fa,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0xef8744ee70dcaef3793d8,0x110101211000,[.raw 2 0x35ddd7f 32 0x1c33a01af39193819340a33192e052814240a23142242204a1002de19013102]⟩,⟨2,0xe7ba20eab4641f6bef84,0x2010110101100,[.raw 2 0x3dd775f 6 0x13b02013c02]⟩,⟨2,0x3f044fb1de8d1611a2e4a,0x10110101102,[.raw 2 0x3dd775f 33 0x463b1e3a28381435283432330f31019b30322c012850236422022001af1b013c02]⟩,⟨2,0x18fe77c87479fbe69d174,0x1001010121100,[.raw 2 0x1f7775f 16 0x13602013c013a0130012e012d02220c]⟩,⟨2,0xe215b09e958626b5077aa,0x10112101100,[.raw 2 0x3dd775f 31 0x553b4b3a1e390a3823370a360f333730232d1e2c02273c23041e6e1b013c02]⟩,⟨2,0xb558449aeb960432bf668,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19ac84f2d11caf7bc2a93a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13c013b013a020308012d02]⟩,⟨2,0x789004be357e92da4082,0x1102110000,[.raw 2 0x3f5f5ff 31 0x13a02323c2d3b233919370f3619330f3105302d2d01270a24021a0a104b1b]⟩,⟨2,0x4100f2695c6c2b2248264,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x879f0038da4d952bb5b94,0x1110010201111,[.raw 2 0x15f7f55 31 0xa3c143905350f340f331431142d0a230a22061602121010060f371b013a02]⟩,⟨2,0xa8a15b58b2770caadb784,0x1110012001111,[.raw 2 0x15f7f55 31 0x323c2d3b233919370f3619330f3105302d2d01270a24021a0a104b1b013a02]⟩,⟨2,0x20a176dac8d312cf0bac20,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0xb6530597944f7a367bb34,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1f043b9631c4998ffc86e8,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x15f4fbfe140dc9364f04fa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13230.length) := [(0xe10e6b3fb2ffdf5dad7e8,1,39),(0x536569a53fa984e61f736a,13,51),(0x6c0af8cbfe2b25e858f048,13,56),(0x36155b29ade20acf9df6f4,13,57),(0xadb31744dd73b6b6efeb8,14,35),(0x48d3300d133e8e31c823a4,14,49),(0x496fb3cfc6f1c3d47c0032,14,57),(0x270e7ae98e001be1ca6fdc,15,36),(0xf08cf906fe4f27a4cb72c,15,51),(0x3442716aef2c5efa39c6b0,15,52),(0x10d81fa74cfe3216a14e68,15,55),(0x2efd5d84f623b99628b8f0,16,16),(0x862222d59b7727241d6fd8,16,51),(0xfe93fc1a21cda706b74d0,16,57),(0x211f4a5ff49fbe7ec75a54,17,44),(0x11146b060abdb10778d9eba,18,57),(0x13c3655dd2280533da4810,20,43),(0x20e1c93392bdda17a052e4,20,53),(0xee2a8683e47ea4c14673e,20,56),(0x300d2238c2720b5c73c7a4,21,49),(0x641f5eb871365fa5b85e74,23,34),(0x33e24d8ec239e35a218ba0,24,24),(0x2117fc6745a2d202ea91f2,24,51),(0xe7335f2632cd35ad535d94,24,53),(0x6aa43c3c13cc9d898a4e98,24,55),(0x4bfe170a9ff103527d9c0c,24,56),(0x3b56e42480f121dddc17dc,24,59),(0x5d886cdf57b387fdfbf208,25,34),(0x12540dcf97a583ed0233ba,25,51),(0x7a3df6be4406c98ab941a8,25,56),(0x81cdc602818a0868f77f58,25,60),(0x8546e8e0cf498e1060299c,26,35),(0x3e8a77b791f3eb5152d9dc,26,44),(0x1b006d7bdfe3200b3bd5ec,27,35),(0x854d1a8cce2121a2a99c0a,27,45),(0x5f6b74152033ae6dd1c676,27,57),(0x78fcf443d833ede3e3db0,27,58),(0x5d4a58006cbb0b9df8ed16,28,58),(0x126ae39420774b4eac11968,29,36),(0x3d16ffd955baf44faade0,29,39),(0x5162f35dcc8cfa2b44a97e,29,51),(0x2f60d0f68bb82775359746,29,55),(0x1cf5a0dd78cfb375a0ed9c,29,56),(0x57f973ca6f0740ef068ce6,29,58),(0x8f503255e4bb613c7d406,30,56),(0x166893890176112802d928,31,57),(0x5cdd121ceae3bc36a3fb18,32,56),(0x3d6f0c7648d41d9d6087fc,33,56),(0x46b934cd14ae7d12126c5a,33,57),(0x190f76b915c0d35e423b0,34,38),(0x1df994fe37cfda2755a18,34,39),(0x32f49d208498b42fd4d66,34,40),(0x7e58d39d2cae5a170bc86,35,42),(0x1f38cd65e909888120e4d0,36,38),(0x16c9df56b4685c09b02b6,36,40),(0x6865cc9e80e0ca4dae74f,38,48),(0x3206edfb9da7ab73950,39,39),(0x708a0563a91b064c7d89b,39,48),(0x13754770a73da1f75084fd,39,58),(0x51f16448ee1fcbe105029,39,60),(0x1cd396f00a4edf298a7b,40,48),(0x116642be7470a992535a9,40,57),(0x8760c73d282e09fd4c046,42,58),(0xe5007bd79dab556b0a4a2,42,60),(0x6072bd4d63cd3364dc1d7d,43,43),(0xb3f0f4a8ac6a0009614222,44,44),(0x250676d937ed4fc511cc3,44,51),(0x16b465311684b17e73334b,44,56),(0x4a9083531c10bbfe6ba691,46,46),(0x8544137823d41d74466fd9,51,58),(0x6e8912f636085ed7dff69,59,59),(0x1567f0da348b0e80d876a9c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13230

namespace W113Vega13.C00.N13232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x86b6792,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x5742dfa,0x121001010011,[.raw 2 0x377ddf5 6 0x13d02013b02]⟩,⟨2,0x15bd11b,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x3c31b13,0x1101001210011,[.raw 2 0x177ddf5 10 0x135020b020106013c02]⟩,⟨2,0x2d2770d,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x5e27018,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13c020135020b020106]⟩,⟨2,0x1f7b780,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d0131012e06013c02]⟩,⟨2,0x6697614,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0131012e020308012d02]⟩,⟨2,0x1a97f3b,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x32590ff,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a020131012e012d020308]⟩,⟨2,0x3eab836,0x1110010201111,[.raw 2 0x15f7f55 31 0x2339053805350a340f332831052d0a23021602121010080f020e371b013a02]⟩,⟨2,0x2421201,0x1110012001111,[.raw 2 0x15f7f55 12 0x131012e012d020308013a02]⟩,⟨2,0x826145,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013a0131012e06]⟩,⟨2,0xb92815,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04013c020104]⟩,⟨2,0x48449f1,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x5dc6dc5,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xee180b,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13232.length) := [(0x55d86,0,0),(0xabcf7,0,1),(0xaba22,0,2),(0xab776,0,3),(0xab619,0,4),(0xab881,0,5),(0xabac7,0,6),(0xabbfd,0,7),(0xab703,0,8),(0xabc36,0,9),(0xabb6a,0,10),(0xab8e6,0,11),(0xab96b,0,12),(0x55cd6,1,1),(0xabb41,1,2),(0xabb17,1,3),(0xab82a,1,4),(0xaba09,1,5),(0xab768,1,6),(0xabe18,1,7),(0xab661,1,8),(0xab7cf,1,9),(0xab9ff,1,10),(0xab8d7,1,11),(0xab8cc,1,12),(0x3ff0a881,1,35),(0x384ce6d9,1,49),(0x99d60b39,1,51),(0x2df6ece,1,53),(0x55dab,2,2),(0xabe20,2,3),(0xabe25,2,4),(0xab9a3,2,5),(0xab705,2,6),(0xab877,2,7),(0xaba65,2,8),(0xab7dc,2,9),(0xab642,2,10),(0xabaf8,2,11),(0xac04d,2,12),(0x4fe47b58,2,36),(0x435040ab,2,56),(0x55a45,3,3),(0xab64f,3,4),(0xab515,3,5),(0xabfed,3,6),(0xabbdb,3,7),(0xab7a1,3,8),(0xabe2a,3,9),(0xabab4,3,10),(0xabbf0,3,11),(0xab52d,3,12),(0x3b06ab16,3,35),(0x63645acc,3,46),(0x55d9b,4,4),(0xab62a,4,5),(0xabdd4,4,6),(0xab9c8,4,7),(0xabaf6,4,8),(0xabb17,4,9),(0xab7ff,4,10),(0xabf33,4,11),(0xab6e8,4,12),(0xc344715,4,51),(0x55bac,5,5),(0xabe84,5,6),(0xabb44,5,7),(0xab86f,5,8),(0xabd48,5,9),(0xabba3,5,10),(0xab9ed,5,11),(0xab636,5,12),(0x55983,6,6),(0xab70e,6,7),(0xabce7,6,8),(0xab49a,6,9),(0xab90b,6,10),(0xab909,6,11),(0xabd0e,6,12),(0x55c6b,7,7),(0xab7d0,7,8),(0xabab5,7,9),(0xab9a5,7,10),(0xab7d9,7,11),(0xabec8,7,12),(0x55ff8,8,8),(0xab6bb,8,9),(0xab8f5,8,10),(0xabb67,8,11),(0xab672,8,12),(0x55c69,9,9),(0xaba34,9,10),(0xab7e6,9,11),(0xaba9b,9,12),(0x55de6,10,10),(0xab544,10,11),(0xab9cf,10,12),(0x55e02,11,11),(0xabdb1,11,12),(0x3e1adbf7,11,44),(0x487f86f9,11,49),(0x678f8cef,11,53),(0xb0d4563f,11,57),(0x55942,12,12),(0xb30cdd7,13,57),(0x24fee646,14,49),(0x13906ea,14,56),(0x19e06041,14,57),(0x12c33440,19,57),(0x1aa45784,24,53),(0x34d5a62,24,57),(0xe1321d8,25,57),(0x169432,27,57),(0x5ca473e,29,53),(0xdf62ea1,29,57),(0x9b72d12d,34,36),(0x2a1b2f,34,39),(0x78eca2,34,44),(0x986e385,34,46),(0x22ebaee3,34,51),(0x1f8d07fa,34,55),(0x1b6456e6,35,36),(0x562efbf6,35,47),(0x4320cabe,35,48),(0x424f7501,36,46),(0x17e7360e,36,51),(0x41526255,36,61),(0x149d0bf,39,44),(0x14bcf44,39,57),(0xd4e8c70,43,56),(0x1bf33fa1,44,47),(0x4ffc799,44,51),(0xf124c0e,44,57),(0xf49f782,44,58),(0x19f646f5,45,51),(0x7ddb47b,45,56),(0x16dff87,46,47),(0x300cf558,46,48),(0x2e444e0d,46,51),(0x8d6e808,46,56),(0x80d6da7,47,53),(0x2a3c410,48,51),(0x177d860,49,49),(0x68a2b18,49,54),(0xb3312f8,49,55),(0x1769f670,49,57),(0x23a48d7,49,61),(0x6c6825,51,60),(0x1c8b073f,51,61),(0x14cf6048,53,55),(0x14cf0a2d,53,58),(0x22820ae,54,56),(0xdbf6e2b,56,57),(0xd07fe1c,56,61),(0x1ce43747,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x73ef2,![4,18,-2,29,-23,-19,-23,24,-4,-9,23,2,40]),(0xf994f,![1,19,-19,-37,-40,-2,18,-5,27,-3,28,-14,-23]),(0x935d0,![13,-33,3,40,21,12,-30,15,-14,-22,-8,-9,0]),(0x15d88c,![4,2,-19,6,26,-8,19,-10,-11,20,-26,-19,40]),(0x3d979,![27,40,16,-5,-15,7,-19,20,-31,-6,-5,6,22]),(0x557cc,![26,-37,8,10,40,-28,4,15,-21,12,-29,-19,9]),(0xc953a,![7,10,-20,31,23,27,-34,-25,10,-12,-8,-8,40]),(0x24970b,![7,21,-20,-40,11,12,15,-14,-16,28,-20,12,16]),(0xbb9d7,![24,20,-5,10,-27,3,-17,26,-40,13,18,-21,9]),(0x5d04c,![7,35,40,-3,0,-24,-5,16,4,-21,-19,28,29])]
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
theorem conclusion : AffineWireTree.Solves t13232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13232

namespace W113Vega13.C00.N13233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xbe2b8e49997774d04688,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d013d020104]⟩,⟨2,0xc606d758ab7366f54544,0x111001210011,[.raw 2 0x357ddf5 27 0x1939012a0229012702a2231420441d0a1c1e1a0a0e01c315013d02]⟩,⟨2,0x338cc77ba98488c22269c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x4fd8946b88e38758875f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x64ffb9be28d078b79692c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x138cd0065164fe2a40278,0x110101011002,[.raw 2 0x35ddd7f 17 0x13901380130012f012e012c020d013102]⟩,⟨2,0x1ffbcc960965dc142d988,0x110101211000,[.raw 2 0x35ddd7f 23 0x53d3c3a3c390538052e02280a22162016107313013102]⟩,⟨2,0x3267e8797eb1910a548dc,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0xe2403dddbf3cf0d6cb8c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2e58212335c651dcbf4b0,0x1001010100112,[.raw 2 0x1f777d7 17 0x13102013901380130012f012e012c020d]⟩,⟨2,0x7bfdff23295fec73d898,0x111012000011,[.raw 2 0x3577ff5 19 0x13202023d013a01390135012e04020201020f]⟩,⟨2,0x117124577b1f7819c45ae,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0131012e020308012d02]⟩,⟨2,0x39949ab17aa132c3984a,0x1101210000,[.raw 2 0x3f5ddff 31 0x13a022339053805350a340f332831052d0a23021602121010080f020e371b]⟩,⟨2,0x41d15758a2be4ed45db4,0x1110010201111,[.raw 2 0x15f7f55 31 0x2339053805350a340f332831052d0a23021602121010080f020e371b013a02]⟩,⟨2,0xbf2117afce1b4d16578e,0x1110012001111,[.raw 2 0x15f7f55 33 0x7d3d019b390537192e181f101a04190e15081206110a100a0f440e01c81b013a02]⟩,⟨2,0x2a57e378dff5cb97cd81a,0x100102111000,[.raw 2 0x37df57f 14 0x13d013a0139020b08012b020204]⟩,⟨2,0xc7c5e819b220517ce194,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102053d3c3a3c390538052e02280a22162016107313]⟩,⟨2,0xcad0b48e59cd723894ba,0x1010010201111,[.raw 2 0x1df7f55 12 0x13b0139013106013a020b04]⟩,⟨2,0x12438e7bac6e355cae4b0,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x2ad93f48ee77c338a2184,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13233.length) := [(0x6fcdae26bb99f2c27aebe,13,53),(0x333022d8a98c259cde404,14,14),(0x44db8c1e94a47d6b890cc,14,16),(0x123e1d03703bc8fb4a810,14,25),(0x494195a6957fbfcdbe6a4,14,43),(0x8847fe3daeca0ab594062,14,45),(0x70583d42767eb74e34ad8,14,57),(0x7fb530af9841b06d13896,15,57),(0x1b14b907ee11c71e4aa4a4,15,61),(0x6da848760285cc6fc5a8,16,16),(0x4ad3b1105152e17a9fe98,16,33),(0x87ab2969c471b648d1592,16,57),(0x2bbe3390744dc687c090,17,17),(0x13cd20f88b7ae20256c8,17,19),(0x1c4f03bf3e3cf65f42bd0,17,29),(0x61bb4b1230bd1b21a19a6,17,44),(0x2fb370184412851760500,17,57),(0x11ff37f719b02206524fc,18,29),(0x3e136ca8f6b7d73e17fd6,18,46),(0x1267023f2aceb5f5922b6,18,54),(0x178612a8f11edbc138e38,19,33),(0x4ecc5588e8f9389e6aace,19,54),(0x1dab25e298fee33b0d4a8,20,35),(0x4169d488073b8b95ec3e,20,49),(0x1f01e453e1a5356ca8300,21,49),(0x38fafc786d3c46ef60b02,21,61),(0x44827935b022fb77936a0,24,53),(0x3e60db19114e837962c88,24,54),(0x7739950e479528453c73c,24,58),(0x269253d29340f37f8c210,26,26),(0x66f1e41d186067e6df180,26,34),(0x504a390198c7c03056592,26,47),(0x104ef4645421df45c3f8,27,58),(0x36c0027fd5486b9f0449c,28,34),(0x9fff97b9e84f1cc4179a8,28,57),(0x2c0f7dee3468621f6f62e,28,58),(0x2ce44533c77f0736ea690,29,30),(0x150717e736c723701bd2c,29,31),(0x2219c5e5c4ecd93a25b8c,29,33),(0x424c0e78dfcad679313c,29,39),(0xfcf37c8067087d52d647a,29,51),(0xd8b0485d9c961934d4f58,29,58),(0x209de8c8a843be8b87f0,30,34),(0x1aabc2e75c9039c667fcc,30,51),(0x7253da8dcaec34300b50,31,51),(0x423934bc9583444092644,33,34),(0xa07bc1e93b133aef83d2,33,44),(0x45c99350738b1ac6ed328,33,57),(0x995e5a6fbafe225ebf7c,34,38),(0x8d6a08b58fd0c30e38e2,34,40),(0x1b5bb549078a1987485fc,34,41),(0x1030710190fa1fdbe97e6,35,39),(0x22d6cb58e61fcbdf84f14,35,42),(0x1a8d4d4f490097ca54dcb,38,57),(0x57f3541deb4f2e2bc19f,38,58),(0x3ac299781f8b626b0076e,38,61),(0x30c32e0a3021ef85f8d,39,39),(0x227b44f2ac16d8cd0369,39,56),(0xc72ffcdeafe2eb7a25f,39,58),(0x172d39a08755d8f9e5a57,40,57),(0x4cde1a2dea8b90f94e4a,41,51),(0x94191771a0bb878a8eb1,42,51),(0xd5f06b8cb15833da114,42,57),(0x13f9c47a8ba68bc642701,42,58),(0x40c4ff8556c4d00b96b8,42,61),(0x59f4eaeb30d31d5e99e86,46,56),(0x6b3dca721bb278d152bcc,56,56),(0x3591e8c9cdf659630ef8d,58,58),(0x16166fd3461d6a54b079d5,59,61),(0x7598d96623c6f698b1ba8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13233

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13233 : AffineWireTree.Solves t13233 goal := N13233.conclusion
theorem solve13232 : AffineWireTree.Solves t13232 goal := N13232.conclusion
theorem solve13231 : AffineWireTree.Solves t13231 goal := AffineWireTree.combine t13231 l13231 goal solve13232 solve13233
theorem solve13230 : AffineWireTree.Solves t13230 goal := N13230.conclusion
theorem solve13229 : AffineWireTree.Solves t13229 goal := AffineWireTree.combine t13229 l13229 goal solve13230 solve13231
theorem solve13228 : AffineWireTree.Solves t13228 goal := N13228.conclusion
theorem solve13227 : AffineWireTree.Solves t13227 goal := AffineWireTree.combine t13227 l13227 goal solve13228 solve13229
theorem solve13226 : AffineWireTree.Solves t13226 goal := N13226.conclusion
theorem solve13225 : AffineWireTree.Solves t13225 goal := N13225.conclusion
theorem solve13224 : AffineWireTree.Solves t13224 goal := N13224.conclusion
theorem solve13223 : AffineWireTree.Solves t13223 goal := N13223.conclusion
theorem solve13222 : AffineWireTree.Solves t13222 goal := AffineWireTree.combine t13222 l13222 goal solve13223 solve13224
theorem solve13221 : AffineWireTree.Solves t13221 goal := N13221.conclusion
theorem solve13220 : AffineWireTree.Solves t13220 goal := N13220.conclusion
theorem solve13219 : AffineWireTree.Solves t13219 goal := AffineWireTree.combine t13219 l13219 goal solve13220 solve13221
theorem solve13218 : AffineWireTree.Solves t13218 goal := AffineWireTree.combine t13218 l13218 goal solve13219 solve13222
theorem solve13217 : AffineWireTree.Solves t13217 goal := AffineWireTree.combine t13217 l13217 goal solve13218 solve13225
theorem solve13216 : AffineWireTree.Solves t13216 goal := N13216.conclusion
theorem solve13215 : AffineWireTree.Solves t13215 goal := AffineWireTree.combine t13215 l13215 goal solve13216 solve13217
theorem solve13214 : AffineWireTree.Solves t13214 goal := N13214.conclusion
theorem solve13213 : AffineWireTree.Solves t13213 goal := N13213.conclusion
theorem solve13212 : AffineWireTree.Solves t13212 goal := N13212.conclusion
theorem solve13211 : AffineWireTree.Solves t13211 goal := AffineWireTree.combine t13211 l13211 goal solve13212 solve13213
theorem solve13210 : AffineWireTree.Solves t13210 goal := AffineWireTree.combine t13210 l13210 goal solve13211 solve13214
theorem solve13209 : AffineWireTree.Solves t13209 goal := N13209.conclusion
theorem solve13208 : AffineWireTree.Solves t13208 goal := N13208.conclusion
theorem solve13207 : AffineWireTree.Solves t13207 goal := AffineWireTree.combine t13207 l13207 goal solve13208 solve13209
theorem solve13206 : AffineWireTree.Solves t13206 goal := N13206.conclusion
theorem solve13205 : AffineWireTree.Solves t13205 goal := AffineWireTree.combine t13205 l13205 goal solve13206 solve13207
theorem solve13204 : AffineWireTree.Solves t13204 goal := AffineWireTree.combine t13204 l13204 goal solve13205 solve13210
theorem solve13203 : AffineWireTree.Solves t13203 goal := AffineWireTree.combine t13203 l13203 goal solve13204 solve13215
theorem solve13202 : AffineWireTree.Solves t13202 goal := N13202.conclusion
theorem solve13201 : AffineWireTree.Solves t13201 goal := N13201.conclusion
theorem solve13200 : AffineWireTree.Solves t13200 goal := N13200.conclusion
theorem solve13199 : AffineWireTree.Solves t13199 goal := AffineWireTree.combine t13199 l13199 goal solve13200 solve13201
theorem solve13198 : AffineWireTree.Solves t13198 goal := AffineWireTree.combine t13198 l13198 goal solve13199 solve13202
theorem solve13197 : AffineWireTree.Solves t13197 goal := N13197.conclusion
theorem solve13196 : AffineWireTree.Solves t13196 goal := AffineWireTree.combine t13196 l13196 goal solve13197 solve13198
theorem solve13195 : AffineWireTree.Solves t13195 goal := N13195.conclusion
theorem solve13194 : AffineWireTree.Solves t13194 goal := AffineWireTree.combine t13194 l13194 goal solve13195 solve13196
theorem solve13193 : AffineWireTree.Solves t13193 goal := N13193.conclusion
theorem solve13192 : AffineWireTree.Solves t13192 goal := N13192.conclusion
theorem solve13191 : AffineWireTree.Solves t13191 goal := N13191.conclusion
theorem solve13190 : AffineWireTree.Solves t13190 goal := AffineWireTree.combine t13190 l13190 goal solve13191 solve13192
theorem solve13189 : AffineWireTree.Solves t13189 goal := AffineWireTree.combine t13189 l13189 goal solve13190 solve13193
theorem solve13188 : AffineWireTree.Solves t13188 goal := N13188.conclusion
theorem solve13187 : AffineWireTree.Solves t13187 goal := AffineWireTree.combine t13187 l13187 goal solve13188 solve13189
theorem solve13186 : AffineWireTree.Solves t13186 goal := AffineWireTree.combine t13186 l13186 goal solve13187 solve13194
theorem solve13185 : AffineWireTree.Solves t13185 goal := AffineWireTree.combine t13185 l13185 goal solve13186 solve13203
theorem solve13184 : AffineWireTree.Solves t13184 goal := AffineWireTree.combine t13184 l13184 goal solve13185 solve13226
theorem solve13183 : AffineWireTree.Solves t13183 goal := AffineWireTree.combine t13183 l13183 goal solve13184 solve13227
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12736 : Valid t12736 x := by
      refine push_valid 38 t12108 ⟨negLinear l12108, true⟩ x v12108 ?_
      change 0 < evalLinear (negLinear l12108) x
      rw [evalLinear_neg, e12108]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e12736 : evalLinear l12736 x = signedMass w 3405 := eval_mask w 3405 l12736 (by decide +kernel)
    have v12737 : Valid t12737 x := by
      refine push_valid 38 t12736 ⟨l12736, false⟩ x v12736 ?_
      change 0 ≤ evalLinear l12736 x
      rw [e12736]
      exact hpos 3405 (by decide)
    have e12737 : evalLinear l12737 x = signedMass w 3398 := eval_mask w 3398 l12737 (by decide +kernel)
    have v12767 : Valid t12767 x := by
      refine push_valid 38 t12737 ⟨negLinear l12737, true⟩ x v12737 ?_
      change 0 < evalLinear (negLinear l12737) x
      rw [evalLinear_neg, e12737]
      exact neg_pos.mpr (hneg 3398 (by decide))
    have e12767 : evalLinear l12767 x = signedMass w 3470 := eval_mask w 3470 l12767 (by decide +kernel)
    have v12967 : Valid t12967 x := by
      refine push_valid 38 t12767 ⟨negLinear l12767, true⟩ x v12767 ?_
      change 0 < evalLinear (negLinear l12767) x
      rw [evalLinear_neg, e12767]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e12967 : evalLinear l12967 x = signedMass w 3395 := eval_mask w 3395 l12967 (by decide +kernel)
    have v13007 : Valid t13007 x := by
      refine push_valid 38 t12967 ⟨negLinear l12967, true⟩ x v12967 ?_
      change 0 < evalLinear (negLinear l12967) x
      rw [evalLinear_neg, e12967]
      exact neg_pos.mpr (hneg 3395 (by decide))
    have e13007 : evalLinear l13007 x = signedMass w 4825 := eval_mask w 4825 l13007 (by decide +kernel)
    have v13008 : Valid t13008 x := by
      refine push_valid 38 t13007 ⟨l13007, false⟩ x v13007 ?_
      change 0 ≤ evalLinear l13007 x
      rw [e13007]
      exact hpos 4825 (by decide)
    have e13008 : evalLinear l13008 x = signedMass w 4414 := eval_mask w 4414 l13008 (by decide +kernel)
    have v13182 : Valid t13182 x := by
      refine push_valid 38 t13008 ⟨negLinear l13008, true⟩ x v13008 ?_
      change 0 < evalLinear (negLinear l13008) x
      rw [evalLinear_neg, e13008]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e13182 : evalLinear l13182 x = signedMass w 3163 := eval_mask w 3163 l13182 (by decide +kernel)
    have v13183 : Valid t13183 x := by
      refine push_valid 38 t13182 ⟨l13182, false⟩ x v13182 ?_
      change 0 ≤ evalLinear l13182 x
      rw [e13182]
      exact hpos 3163 (by decide)
    exact solve13183 x (fun j => hw.nonneg _) (weights_mass w hw) v13183
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
