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
def t13234 := AffineClosure.negative t13182 l13182
def l13234 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,1,1]
def t13235 := AffineClosure.positive t13234 l13234
def l13235 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t13236 := AffineClosure.positive t13235 l13235
def l13236 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13237 := AffineClosure.positive t13236 l13236
def l13237 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13238 := AffineClosure.positive t13237 l13237
def l13238 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13239 := AffineClosure.positive t13238 l13238
def t13240 := AffineClosure.negative t13238 l13238
def t13241 := AffineClosure.negative t13237 l13237
def t13242 := AffineClosure.negative t13236 l13236
def l13242 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13243 := AffineClosure.positive t13242 l13242
def l13243 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13244 := AffineClosure.positive t13243 l13243
def t13245 := AffineClosure.negative t13243 l13243
def t13246 := AffineClosure.negative t13242 l13242
def t13247 := AffineClosure.negative t13235 l13235
def l13247 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t13248 := AffineClosure.positive t13247 l13247
def l13248 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13249 := AffineClosure.positive t13248 l13248
def l13249 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t13250 := AffineClosure.positive t13249 l13249
def l13250 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13251 := AffineClosure.positive t13250 l13250
def t13252 := AffineClosure.negative t13250 l13250
def l13252 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13253 := AffineClosure.positive t13252 l13252
def t13254 := AffineClosure.negative t13252 l13252
def t13255 := AffineClosure.negative t13249 l13249
def t13256 := AffineClosure.negative t13248 l13248
def l13256 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13257 := AffineClosure.positive t13256 l13256
def l13257 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13258 := AffineClosure.positive t13257 l13257
def l13258 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13259 := AffineClosure.positive t13258 l13258
def l13259 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13260 := AffineClosure.positive t13259 l13259
def l13260 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13261 := AffineClosure.positive t13260 l13260
def t13262 := AffineClosure.negative t13260 l13260
def t13263 := AffineClosure.negative t13259 l13259
def t13264 := AffineClosure.negative t13258 l13258
def l13264 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13265 := AffineClosure.positive t13264 l13264
def l13265 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13266 := AffineClosure.positive t13265 l13265
def t13267 := AffineClosure.negative t13265 l13265
def t13268 := AffineClosure.negative t13264 l13264
def l13268 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13269 := AffineClosure.positive t13268 l13268
def t13270 := AffineClosure.negative t13268 l13268
def t13271 := AffineClosure.negative t13257 l13257
def l13271 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13272 := AffineClosure.positive t13271 l13271
def t13273 := AffineClosure.negative t13271 l13271
def l13273 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13274 := AffineClosure.positive t13273 l13273
def l13274 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t13275 := AffineClosure.positive t13274 l13274
def t13276 := AffineClosure.negative t13274 l13274
def t13277 := AffineClosure.negative t13273 l13273
def t13278 := AffineClosure.negative t13256 l13256
def t13279 := AffineClosure.negative t13247 l13247
def l13279 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13280 := AffineClosure.positive t13279 l13279
def l13280 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t13281 := AffineClosure.positive t13280 l13280
def l13281 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13282 := AffineClosure.positive t13281 l13281
def l13282 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13283 := AffineClosure.positive t13282 l13282
def l13283 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13284 := AffineClosure.positive t13283 l13283
def l13284 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13285 := AffineClosure.positive t13284 l13284
def l13285 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13286 := AffineClosure.positive t13285 l13285
def l13286 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13287 := AffineClosure.positive t13286 l13286
def t13288 := AffineClosure.negative t13286 l13286
def t13289 := AffineClosure.negative t13285 l13285
def t13290 := AffineClosure.negative t13284 l13284
def t13291 := AffineClosure.negative t13283 l13283
def t13292 := AffineClosure.negative t13282 l13282
def l13292 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13293 := AffineClosure.positive t13292 l13292
def l13293 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13294 := AffineClosure.positive t13293 l13293
def l13294 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13295 := AffineClosure.positive t13294 l13294
def t13296 := AffineClosure.negative t13294 l13294
def t13297 := AffineClosure.negative t13293 l13293
def t13298 := AffineClosure.negative t13292 l13292
def l13298 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13299 := AffineClosure.positive t13298 l13298
def l13299 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13300 := AffineClosure.positive t13299 l13299
def l13300 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13301 := AffineClosure.positive t13300 l13300
def l13301 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13302 := AffineClosure.positive t13301 l13301
def t13303 := AffineClosure.negative t13301 l13301
def t13304 := AffineClosure.negative t13300 l13300
def t13305 := AffineClosure.negative t13299 l13299
def t13306 := AffineClosure.negative t13298 l13298
def t13307 := AffineClosure.negative t13281 l13281
def t13308 := AffineClosure.negative t13280 l13280
def l13308 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13309 := AffineClosure.positive t13308 l13308
def l13309 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13310 := AffineClosure.positive t13309 l13309
def t13311 := AffineClosure.negative t13309 l13309
def t13312 := AffineClosure.negative t13308 l13308
def t13313 := AffineClosure.negative t13279 l13279
def l13313 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13314 := AffineClosure.positive t13313 l13313
def l13314 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t13315 := AffineClosure.positive t13314 l13314
def t13316 := AffineClosure.negative t13314 l13314
def t13317 := AffineClosure.negative t13313 l13313
def l13317 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13318 := AffineClosure.positive t13317 l13317
def t13319 := AffineClosure.negative t13317 l13317
end W113Vega13.C00

namespace W113Vega13.C00.N13239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1bf65a25057d6ffd1f67982,0x110101011002,[.raw 2 0x35ddd7f 12 0x13e0130012e022308013102]⟩,⟨2,0x1a2d2d0205d593b2329a3aa,0x110101011200,[.raw 2 0x35ddd7f 6 0x13d02013102]⟩,⟨2,0x4ecd21acd0f46653e4c03ba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x242f3161e0dcd3f6f8c54fa,0x1001010112000,[.raw 2 0x1f775ff 8 0x13c020133020104]⟩,⟨2,0x19340c2e6d4810d90fb985e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xfd40d2f0d96be0e296d12e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10b79c4eccd0db15cf8684e,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013d02]⟩,⟨2,0x219e43a98ce5d5eee657052,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013e0130012e022308]⟩,⟨2,0x74f5d47da655863a0b088,0x120100111100,[.raw 2 0x37df55f 8 0x13d022204012b02]⟩,⟨2,0xc09a272b8eda92065a1f4a,0x1001010211000,[.raw 2 0x1f77d7f 25 0x13c0205390f330531052c14241e23061d0215021014011415]⟩,⟨2,0x1b0487f748326131648bb00,0x1010210101100,[.raw 2 0x1df775f 14 0x1390130012e022308013e020104]⟩,⟨2,0xb3d4e36a3c5ada43cf9ab8,0x101201010001,[.raw 2 0x377ddfd 14 0x13e0201390130012e022302010a]⟩,⟨2,0x24449497e0eb44a26e72750,0x101201010011,[.raw 2 0x377ddf5 14 0x13e02010401390130012e022308]⟩,⟨2,0x14d42d67db1532fef7bee6,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xfd5c97f0df9fbc57c9c33a,0x101101010002,[.raw 2 0x375ddff 12 0x13e0201310130012e022308]⟩,⟨2,0x435592023ccc16a56323c6,0x101021010011,[.raw 2 0x377ddf5 18 0x13e013c012d02010801390130012e022308]⟩,⟨2,0x570d784192acdffe1b34ca,0x1010010101112,[.raw 2 0x1df7757 12 0x1310130012e022308013e02]⟩,⟨2,0x26e65d15a431cc489860d8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x199451fafd32d9d497e8faa,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13239.length) := [(0x8debeb76e463261892da9a4,1,17),(0xe7ebfcfaf6f810842036400,1,26),(0x1d3810d1009b95f152ab070,1,33),(0x6457a448f7a025b0fbdc6,1,39),(0x1c6b9ad824083d512937c86,4,39),(0x3fc9e952469997a6c1a94c,10,39),(0xab2c09a07435bc1ff1ab9c,13,51),(0x238271fb455063992716fb8,13,53),(0x2a31ba86b9a85f6d6f852d8,14,35),(0x80a39dc563caa99634546f8,14,49),(0x2e2c491dc23e06b2238e0b0,15,35),(0x91a54b7fed964dc21d888b6,15,59),(0x28ee93c4ec0b9674eda66cc,16,16),(0x786753a3452b9524e75e20c,16,48),(0x22bac393084343d72b9762e,16,51),(0x27652738fea2bec483dcd7c,16,59),(0x50dde798010f40c50c6d594,17,34),(0x55b298eb86efc9bf99d9f64,17,44),(0x247c1958715a4a0e2c3ab80,17,60),(0x5eee6aad04a8d50aefb96cc,20,60),(0x1b5131ac90bdb47a5a8574c,21,57),(0xb50612e5962a8e33470b5e,21,60),(0x71283c312b47118e29cbda8,22,44),(0x45c15a0e299bf180fb354ce,22,60),(0xb21086c5754634a19854a8,24,29),(0x186fbff743bf96ba6497f0c,24,34),(0x96cd35c6bbb2cc4b54b49c,24,35),(0x5a4bb96c6c3cdc5c16cb73c,24,53),(0x2f967b94af2f8a96fc53674,25,29),(0xa6c711eb88bdfc93a7f6cb8,25,34),(0xbefe2c9e76c90e8ec2b96e,25,57),(0x805ecb5c694ad0e278a528a,25,59),(0x6421c409ad058d9269c1bf8,26,34),(0x2db0c5a93730d7e661dbf58,29,29),(0x86e7d30dc188e93844ecd8,29,39),(0x2e5e280cd3d65d4f2d11928,29,48),(0x3cc63c3afa3e7fe586b3a76,29,53),(0x60081dc3bd1fc0d97325f7e,29,62),(0xc2ff2a8fd70a4b198106f88,31,36),(0x3d2ff6cf7b08b609343d2c,31,46),(0x7463e437efcb03509378082,32,44),(0x1f7cb3524bc3d6c95ed8892,32,60),(0x9d1ed303b346d636f8e139c,33,59),(0xb54ed89636f06e1b8b88e8,34,38),(0x206cfacf0fb4a8ec495d95c,36,38),(0x73e91f2cc63291b75129a0,36,39),(0x3ef10c262e555fa52b7094,36,40),(0x37fe6e584c7a12f7c16a54c,36,51),(0x3ed8b7dbb311bc129d61c8,38,53),(0x1437181ee98432dae2ee043,38,60),(0xa2476645f5eda82aca71ed,39,43),(0xc7037c824acc4e2b334762,39,44),(0x1a19a511856d48f042d9ccb,39,45),(0xe37d7312462f5dbd944538,39,46),(0xc0654def6b07b31fa1da5c,39,57),(0x7f34177ea79b8d68036dd4,41,59),(0x43b770142400b67053b0ab,42,45),(0xb4d460fc0e52c1842b83c6,42,49),(0x3ecb6882fe25aab72db7c6,42,57),(0x88f3ffe68445a340e30ff0,42,60),(0xab31cf2cc5dc83e879d17c5,43,56),(0x883b20eb1b6e68d62d12e6f,44,47),(0xc2674c3c4267860a5b5de01,45,51),(0x74efe717cfeb32493e14ec3,46,46),(0xf74394f26e98834a96a879f,46,48),(0xd5a47e1fab645c6c5870a0,46,51),(0x15eb03e62588481573d7564,47,58),(0x6abb16340dc1603990062c5,48,56),(0x19e90fbc65a9cf016db4070,48,58),(0x2f5a4528585af0a23b5ba95,53,58),(0x1feca35dc0e0f59f068017a,53,62),(0x21281636fc254d3938b6f05,56,56),(0xa36fc575632c040e3c91d80,58,59)]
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
theorem conclusion : AffineWireTree.Solves t13239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13239

namespace W113Vega13.C00.N13240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb2d8bb638581c9184a09e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13c023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x597bb54247dee2cb5d9a4,0x1001010112000,[.raw 2 0x1f775ff 8 0x13c020133020104]⟩,⟨2,0x446cf46d8fc9b8593c8b6,0x1001010211000,[.raw 2 0x1f77d7f 31 0x13c022d3e053537331e310f30232c012a282446230a22061e1a1d0a135a1b]⟩,⟨2,0x4b74b01a28c624be60a3e,0x1020010101110,[.raw 2 0x1ff7757 17 0x13e02053805350533061d0218020f0f0d]⟩,⟨2,0x34fb751b8e531ad1730ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6ee007888328dcb550dee,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013d02]⟩,⟨2,0x21ab1d19e883a80a352c8,0x110101011200,[.raw 2 0x35ddd7f 6 0x13d02013102]⟩,⟨2,0x4853a14250570dc6e1e50,0x101101210001,[.raw 2 0x375ddfd 10 0x132012f012c06013e02]⟩,⟨2,0xb310d4142a732e8d17e2,0x101121010001,[.raw 2 0x375ddfd 29 0xf3c143a143919380f370a30052f232c1424061f0c1d02192d19013e02]⟩,⟨2,0x772a60f4b7720f90662aa,0x121101010001,[.raw 2 0x375ddfd 17 0x53805350533061d0218020f0f0d013e02]⟩,⟨2,0xc5fed831901aa7348fe,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0xfe2c7f5a0785a05971da,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x29d70e42de85f1441aad8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x217bd85af1f15dc0ccd16,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xf73e17e605205aaebdde,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13240.length) := [(0x10f7acf4e6cb2a7813221c,1,14),(0x1a29620a9af7b12d740e70,1,15),(0xfe1b62ad77d2206006be,13,59),(0x69906320f99ac74fe3334,14,29),(0x1b54efad8332da602e4750,14,49),(0x6b7ed6cd7a6260310eb30,15,34),(0x14315ad6f08846787b73b2,15,59),(0x2876d7a07586dd19acc254,16,36),(0x42639af188657f7c6941c,16,44),(0x7fb0e046af8d4cbe6b05e,16,48),(0x3a22772e88ec39687bd36,16,51),(0xbd07f34a54f38b031b416,16,62),(0x149806f284964d0b3b8c10,17,44),(0xcf3b3bc6ba16d22ab5d9e,17,60),(0x4cf144cbda7735dc4880c,18,62),(0x4cf37cd7762795a6560e,19,54),(0x989d4ebcdab8e40137842,19,59),(0x57eeb126f2421f71c8062,20,44),(0x24559c85b2c955989a09ba,20,60),(0x1bd3ebf94d7db99239638,21,29),(0x152c511fbb9104f0a06ec,22,25),(0xa0bd229785332c7b6e58c,22,36),(0x1bfb02ed4f08437603120,23,60),(0x50a1324b28f0dc07e9764,24,29),(0x92d10b81c6a3f77cf4ab4,25,29),(0x325c27b4342e9bdb73ea8,25,56),(0x88f21d67af0b30b7b8fb8,25,57),(0xac4974d7abb54f8b45226,25,59),(0xbaa3804d8a5014e9c0e5e,26,53),(0x453837b44335a04f4d770,26,59),(0x111e1533751c75e0f7e40,27,53),(0xe41bda8b8ae942259140a,28,44),(0x7e4a7855d5cbdd0faf76,28,57),(0x688b28639609cee688d7c,28,60),(0x647b526620b0255107a8c,28,62),(0x99ef114a7761d73091b5c,29,29),(0x119b29de0b8f80570aad2,29,39),(0x8da5cbaadc4167902c78,29,43),(0x11d08145df12b7e8a737c2,29,44),(0xb3f94c68e0ca6d2b0b1c,29,53),(0xad25b4719a2cd1a69df34,29,57),(0x5b9bcaa48cea80ed2e80a,30,57),(0x21b996c8d32bb68274c4e0,31,36),(0x3317267e88a2fdb7a50c6,31,56),(0x1178e508be7cd1c1ec872c,31,59),(0x9bdd4b0671d788f393450,32,36),(0x204778d57eb5b2b8431ca,32,60),(0xebaffcdd3dcc05e1fc532,33,46),(0x195dbdc9ed1ecd7cd52ba,33,59),(0x1a3ddf848ce7ccea44448,34,38),(0x125b29b9195452d492926,34,42),(0x70e1489bc9b6184a55d6,35,40),(0x59abe7ca637be47f0dfe2,36,39),(0xd1c79d25742c03ea94ca,36,40),(0x16af6ebdc8c0acdbf6a9e,38,53),(0x3e6e589183df7ec4badd,39,44),(0x5f2d5d795e75bb2284bca,39,45),(0x2c321cc433c26395e2134,39,46),(0x5c22011705795bb65d40,39,48),(0x1854b6ac0c3e316904265,39,53),(0x38b7e78cda59f8bba0645,39,57),(0x1feea10ca3d38a4a2c422,39,62),(0xfc3f851ba015d221b3be,40,53),(0x26ca2c93b8fddfa6bb2,40,62),(0x519030e725fda84f750c,41,48),(0x1b92019716c1d6da81534,41,59),(0x161615f92d71cca440b59,42,48),(0x158c24ae0fd2f1485718f,42,49),(0x2c5016a29f810261e5289,42,60),(0xcf99e51ae7870ff93cc99,45,47),(0x2bae87ee5fd19a70787bd4,45,51),(0xe96e494fbd3c0f68d4a50,49,49),(0x2b77387831e18e18502b9,49,56),(0x13253cda3b0a9336b8386,49,58),(0x865e8c80d8faf83d525fc,53,58),(0x1b805be64d76948aa76393,56,56),(0xfae0118ed2ef3a1312fb7,58,59)]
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
theorem conclusion : AffineWireTree.Solves t13240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13240

namespace W113Vega13.C00.N13241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc0a0e65c1389a1890e8a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13c0219391e2d01290a240a210a1f021b3c0f]⟩,⟨2,0x15c7f0541a81c9a48bc50,0x1001010100012,[.raw 2 0x1f777f7 17 0x13d0205380535053306210218020f0f0d]⟩,⟨2,0x2e645cfa06b5c3044c3c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x1e9d48747fecf9644ce8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xbf17d329f17f512da29e,0x1001010112000,[.raw 2 0x1f775ff 8 0x13c020133020104]⟩,⟨2,0x8f04ef45ed32662a982,0x1001010200111,[.raw 2 0x1f77fd5 17 0x131020a3d053c052e0620021f021d0a0d]⟩,⟨2,0x4316968e245b5ad9ebbe,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013d02]⟩,⟨2,0x5d34fe36d83be1426118,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x71981d134d7686016c4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x221a6a92be8d1afa6212,0x110101211000,[.raw 2 0x35ddd7f 17 0xa3d053c052e0620021f021d0a0d013102]⟩,⟨2,0x5cc5970a7fe8d652744,0x1001210100100,[.raw 2 0x1f777df 19 0x139020a3d053c052e04210220021f021d0a0f]⟩,⟨2,0x1d0d112588fb06710832,0x11010201111,[.raw 2 0x3d77f55 14 0x1300223020906013d012e012c06]⟩,⟨2,0x10d0a52d8f0c35bda19e,0x110101210110,[.raw 2 0x35dddd7 14 0x12c020a020106013d013c013306]⟩,⟨2,0x95f8cf8a9b689d07a424,0x2001010100011,[.raw 2 0x3f777f5 8 0x13d02012e020204]⟩,⟨2,0x341a6f61e61373090dc6,0x110101200111,[.raw 2 0x35ddfd5 21 0xa3d0533052c02210220021d021502100a11013c02]⟩,⟨2,0xbae80fec1495ed84a5f8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x259cbba99861e9085d12,0x1001110200100,[.raw 2 0x1f57fdf 21 0x139020a3d053c052e142304210220021f021d0a11]⟩,⟨2,0x41fc354ad833358c3256,0x110001211011,[.raw 2 0x35fdd75 21 0xa3d053c052e142304210220021f021d0a11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13241.length) := [(0x44aac4104802028665a4,13,22),(0x3846a8788cf254f9985e,13,53),(0x23764af3375cf4b3194c4,13,59),(0x182ba9b5d276ffccf8422,13,61),(0x508fc8beb525050ca250,14,14),(0x3ff4be983571bfc344ec,14,29),(0x37bf237d544db1242a94,14,31),(0x365f54e8443f7e2107d0,14,33),(0x3d8e6fe2beb9c7b1386,14,39),(0x73c7fdaaf7fdc481bc,14,42),(0x1353e622331f15a5f3288,15,51),(0xd1a25d318ffe3b95eea4,15,59),(0x2044d28b6433f6df86d4,16,20),(0x171c122966a1dd60896c,16,22),(0xf1ab65850f16d0749e14,16,26),(0x772108d517906b9cf9c,16,39),(0x9d593d759bc59b373844,16,48),(0x56291c0806ddf2417240,16,59),(0x1107133db557347e29838,17,24),(0x1783994fd6d3369144c,17,29),(0xd9f86c71913d15a84e06,17,44),(0x9a94ba3c41107ba10250,20,24),(0x9b7ced3bf50deed4ba4c,21,46),(0x651294fd0ed3463d9fe6,21,56),(0x5e0e1f340a325ec7c63a,21,61),(0x48b716b5e455f573250c,22,44),(0x6393100e1b30f1c5e0b6,23,57),(0x3da87bf0fc313777698,24,24),(0x3760e4b4cad5d4401040,25,29),(0x5407e38514dbea090e3a,25,46),(0x751a937636d5a0bbc966,25,61),(0x1e34298d2cac2926e156,26,57),(0x1b4a875cbcdd63c829e4,26,58),(0x72d1f4e2f947375ae42c,26,59),(0x5efb82131fd535d7b364,28,44),(0x661daf150507b5f6d4c0,28,57),(0x4e87e9636f45e031f00c,29,33),(0xf6bdea0102c63c00cf0,29,38),(0x179940776513c609df2c,29,39),(0x41f03b73257cfa5561a,29,42),(0xbc845df76d4e2a570d38,30,46),(0x35beb227ebc8983d9756,30,56),(0x73c6890a0fe3d489db50,30,57),(0x86c5abcf8185921975e2,31,48),(0xe276efbc830d2e3a1294,31,51),(0x1c1a9c03a633554a0df4,32,38),(0x3827e7d334669e106ab8,32,46),(0x711cdf1904780ad87928,32,56),(0x1007761f87e39ba2a7ac,33,33),(0x54325f2e5a642035f7d28,33,46),(0x18573ecd2d96c8cc1035e,33,58),(0x3567191bbc132f5558c8,33,59),(0x5a54aad201aba3a0df12,34,38),(0x2f6e520adbbaf020f8d8,34,39),(0x50eaaa3941a2e4af2b06,35,39),(0x52d37b015caf88179283,38,46),(0x64187f01231b57a1139,38,57),(0x2c2475f87971fe98c95e,38,60),(0x80b66758f8ee4a46932a,38,61),(0x145abaa0c34cd11e669d,39,44),(0xa05d602180a5a2625c5d,39,45),(0x53a00b8370d512301251,39,46),(0x44876cef824cc367d5d,39,56),(0x3108a94700ad67f510bf,39,57),(0x17edd00a7bcd4f323bbf,39,60),(0x17f1eb47f967258f49cd,40,60),(0x7e2e7f4d4d718a864bc,41,43),(0xef27c7e9300478c9377,41,46),(0x68623bf603f66bdd132,41,59),(0x425f76e7a1a457061d8,41,60),(0x149379b0736995b837fd,42,48),(0x48e14eef5e254cf3718cd,45,51)]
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
theorem conclusion : AffineWireTree.Solves t13241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13241

namespace W113Vega13.C00.N13244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2af432d208e6f4d6bf35a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013c02]⟩,⟨2,0x1d3c8f2986d10d6ee286a2,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x29ac4c8c8c596cd47f346a,0x110101000211,[.raw 2 0x35ddff5 6 0x13c02013602]⟩,⟨2,0x183c6d6f1be8e5a593fa98,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0xe24b52da485385cbbdbce,0x1001010101102,[.raw 2 0x1f7775f 14 0x13b01390130022308013d022404]⟩,⟨2,0xaea354e604cc7a2185ece,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x260b7c9be91defa99f764a,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013c02]⟩,⟨2,0x1ee39045a929dfe578ccc0,0x121001010011,[.raw 2 0x377ddf5 12 0x13d0201390130012e022308]⟩,⟨2,0x235da88429a76a2a8f0aae,0x2101001010011,[.raw 2 0x377ddf5 12 0x13e0201390130012e022308]⟩,⟨2,0x476a868572d3d538aed14,0x112001010011,[.raw 2 0x35fddf5 8 0x13d020139020304]⟩,⟨2,0x15bccbb877dfd13106bc64,0x2010110101100,[.raw 2 0x3dd775f 12 0x1390130012e022308013e02]⟩,⟨2,0x38a2d8f2513172dcf036c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x59210c7f3a2d982b9a154,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13244.length) := [(0x138a566b0f28833c12235e,1,39),(0x153c78b1862ddb887e89b4,13,51),(0x152eab96b4b988230c97ee,13,56),(0xa58c01e07b28a6dd74b08,14,48),(0xb1137466c006254189b58,15,34),(0x73fe3f4f2e71205842a0e,15,57),(0x28c2d2c1e250d68af0546a,15,59),(0x4985b35a17d77243c8e1c4,16,35),(0x21dd24d7d6109fe2f357a,16,43),(0x3d07e0525fd4a71bba8e52,16,45),(0x499cd1368545a211268d76,16,46),(0xd44a84d3287a214bef4ee,16,51),(0x989565929fffd8b2d31c0,17,44),(0x1d2da8de5c50b3330787e8,20,56),(0x1fc7ea3ace16a484672644,20,57),(0xd503e0892dbc4da673aca,21,57),(0x9115b51859eb3cc2596790,22,36),(0x31519d117086b8558cb7c6,22,48),(0x75ad93efee2b67a4dba3cc,23,35),(0x8451c97a2acf65ccc37a4,24,24),(0xe06f0a8fa54c29a0f52da,24,56),(0x63a9bf82a8fea052be6128,24,57),(0x1e95b3af4653bd5629eec8,25,34),(0x51e880bf7c05b8d92b836,25,39),(0x15303fd68d74ff27ac1de8,25,47),(0x21bdd9166ef09fe6166548,25,50),(0x27b24ab89dfbc5f3d6189a,25,51),(0x2a0cfc45cc557cbf157a26,25,56),(0x83e609da7f3dbcca583954,25,59),(0x15a0b999c0262a3d7b31e0c,26,35),(0x2dba2d3f040861e5f86a90,26,59),(0x1aff9b807065fbd5c3b300,29,29),(0x8b6abd609b79bb1e6692,29,39),(0x5a2c0a2f0a4a33cc3d8d80,29,43),(0x61e083e3385d0ed94d23fe,29,44),(0x23b2bf7a9fb939e1a6ec4c,29,46),(0x69fa85a55400cc86c533ac,29,53),(0x3108badf4f4601b5731f16,29,56),(0x2606281f93b72ac7f1878,29,62),(0x778627e4cee74fe363eb0,30,30),(0x21eb0294f062c3bf1de94c,30,35),(0x134ea9f17e51fb7306cd36,30,56),(0x369fab35fef463ed150382,30,59),(0x1b44093b006aba217eedae,32,44),(0xc9fb37fdfbdac0d40ba38,32,56),(0x1ac03866c850e250901d96,32,59),(0x1d19d7a8192c84e6639c3e,33,56),(0xeccf230655ef3602f204,34,38),(0x6a72ce45f9b880c4789de,35,39),(0x24e89f23e77a346774c5c,35,40),(0x12189824051846afd18286,35,41),(0x806dd14e6d026f98cca3be,35,58),(0xb90e12bf9d3df524941b0,36,39),(0x17cee14523a41a452abd8,36,40),(0x161365763b151e7bf5446,36,42),(0xf7d53d6fddeed9003c74,38,56),(0xfbc897267697e77d49c8,39,48),(0x12ccfdf92337bccbb7a5d,39,50),(0x1ed459961bb6d7eb69cf8,40,46),(0x35799b90432b7714b8c9a,40,48),(0x44c1e94c4ff77a41a5a1b,42,43),(0x1db02944ca5acabe0badfd,43,43),(0x2efdd3926d89671c88d346,43,48),(0x1cf3042a700c9b9fd7e803,44,44),(0x8869bf5c929559489c4aa0,44,59),(0xa01730ec1d995971ae94ed,45,49),(0xd1ff4fd1d0652c4fceb842,45,51),(0x2b094b69f753ee5300faac,45,60),(0xd42a3cffc1011c94811777,45,62),(0x9b5b36a87f3c5a950638c7,46,47),(0x636ef8bcc4373086d1cb50,46,48),(0xae4f2999d6250e6f86eab8,46,51),(0x987481d70bfac41e578ce,47,54),(0x49fb9e530539dcb2fa9286,54,57),(0x38804a95df4d585d4bc6a9,54,59),(0x1051c55d365e559426e6ef,57,57),(0x7ec471633f83dc015992ba,58,59),(0x16ad8b3f8a5160418fb617,60,62),(0xc5d81aa9e6bf9c829d29f2,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13244

namespace W113Vega13.C00.N13245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x72724a3efac535a2706e42,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x1f03f25bd0e27c0e53d5a,0x110201010011,[.raw 2 0x35fddf5 10 0x13d0224040139020304]⟩,⟨2,0x2b54da55f6c722026a3cc4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013c02]⟩,⟨2,0x2946db111904ef8245e32c,0x110101011002,[.raw 2 0x35ddd7f 12 0x13e013d013b022408013102]⟩,⟨2,0x75a21d325a68a4b6784fc8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x4fbe87eaec03cf61bac12e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013c02]⟩,⟨2,0x19b151d82056bcea893898,0x1001010101102,[.raw 2 0x1f7775f 12 0x13e013b013106013d022404]⟩,⟨2,0x5a1701e4cabf956e8ea532,0x110101000211,[.raw 2 0x35ddff5 6 0x13c02013602]⟩,⟨2,0x5550123daa1ced5af4d730,0x121001010011,[.raw 2 0x377ddf5 10 0x13d02013e0131012e06]⟩,⟨2,0x458c88a7a6fb31b52af974,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13e020a3d0a3b05350531052c0a230219041304100a011915]⟩,⟨2,0x2655cd09bfa59d696e045c,0x20110101100,[.raw 2 0x3fd775f 10 0x13e02013d0131012e06]⟩,⟨2,0x1e700de9e2d3bd46c38a7c,0x10120101100,[.raw 2 0x3ddf75f 10 0x13e02013a012c012b06]⟩,⟨2,0x189883f7b42d91dafd3f40,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d0131012e06013e02]⟩,⟨2,0x1894475c2d40f03d076356,0x110101000112,[.raw 2 0x35ddfd7 6 0x13c02013402]⟩,⟨2,0x3bd98f8a93d723ab61cd26,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a012c012b06013e02]⟩,⟨2,0x1987f2a25d5cc240003a04,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x30ef25f7a4fde129fcd37e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x16aa3a56aa98aa8dd3faae,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013e020b020106]⟩,⟨2,0x1195b0e331a5edf70bb71e,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x135020104013e020b04]⟩,⟨2,0x17546ce35a28256556ad26,0x1101001210001,[.raw 2 0x177ddfd 27 0x233b0f382835192c0a23322206130610040e040d4b15013e020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13245.length) := [(0x2289c223879f35f4d89ee6,1,39),(0x1146f081ad91f7edc89e59a,13,59),(0x202c0f174578f24548cb88,14,45),(0xb889c714504b0f4cff0da6,14,49),(0xea42c19e58ec2ae080a68c,14,60),(0x12ca9512fb6062bf554c2cc,15,59),(0x3b3cee38e998663516a9a8,16,16),(0x2fc7edd3d60b8a50b9bd18,16,45),(0x7ad500b987441f6133f378,16,46),(0x4c69dbedf9c50d4733a7aa,17,44),(0x8449c0887015f535d1a156,18,44),(0x2ef6c9ca850ca9f2dc1256,19,44),(0x2e49f89035ff0a30eaa3ad8,22,36),(0x24a8593150460cf1ed0d28,22,43),(0x7a1d5527989b15f99a18a,22,45),(0xa423a1bf477edd259fe4e8,24,53),(0xb8c2fb91e9ebe4b8f6f802,24,57),(0x71ef92abb36f21a691a8cc,25,29),(0x14e4ef6a12c742f49a60870,25,35),(0x1327c619dcd59ba6b603e8,25,39),(0x23e8cdcf5311208683baee,25,47),(0x4434405da7bd7a198dddda,25,49),(0x2bf781a8f8b68510179b6a,25,53),(0x3a59dd8654a6f3abcc0078,25,56),(0x250280ff2a78cfe6658e7ea,25,59),(0x5461f41c798ff17427eab20,26,35),(0xf5bc138ef4482f430d3e06,26,59),(0x7faa4c7f2f7fa762f39330,29,29),(0x47c203a2028d682a6c4d2,29,39),(0xe301192ff6b28f2e45f9e,29,43),(0x17548b4cf3f9c7cdf7942,29,44),(0xc1e6cc0571b354073f3220,29,46),(0x184c8b1a36f8abefc92eb50,29,53),(0x43255923fa0190ee05839e,30,44),(0x9c01d1d4cbc5b2aa37ba8a,30,59),(0x32d1477a3dbb03ee44c1e04,31,35),(0x619f2fed9208a88ac4af72,31,59),(0xaf67839032c5138bc9c860,32,36),(0x3f9fcd26e9ad0e7c548572,32,57),(0xb341b7cca3369ac6526c,32,58),(0x158866aec9ebaeeeff6ba70,33,36),(0x1599b7ca681072dc3d19254,33,59),(0x23935642d7fcc5f8364532,35,40),(0x22ee881b5400f58f18f9e2,35,41),(0xab0e7ab9de0ddaa0d09472,35,58),(0x1564aaacdee190fc82d326,36,39),(0xd51ae34d1baca628d618b,38,59),(0x33b335df0f02645d983ae,39,44),(0x590b0fd173a2e82cbf1ba,39,45),(0xa555f7156b7f4305005c4,39,46),(0xe8e4ffc6f59ed15dcb7e8,39,50),(0x34a7e942bd1aad7e2d779,39,58),(0x11c1d8525deb54efdfa4db,39,61),(0x26a29d292e4ada71f60bfd,39,62),(0x354dd64ed98642f4ce14e,40,59),(0x881ee28a40e9518d94be9,40,62),(0x1548cc1a5297f4cc44aa80,42,43),(0x16f767491f4da708e38593,43,43),(0x1c62d58511536d73b5a9bc1,43,48),(0x693ce0ddcd1053047c7bd7,44,44),(0x29173de01a046658d8f7a8,45,45),(0x1efd814eab67326fe42807,45,60),(0x21e648c38d042bf2174c8c6,46,47),(0xb0d62ecc1696fd5a0e3288,46,48),(0x13eba5fcf5b43d9d6694849,46,51),(0x41a96a5999e2cbebfd8c2f9,54,57),(0x196337a7cc51ef37a5d90cb,54,58),(0x3c31b2c360eb6906c7aca,55,56),(0x4bf03141fba94599d0a236,56,56),(0x88fbd708bf4fc870981500,58,59),(0x5350150162274706b2ba34,60,60),(0x1caef296f6764157bc46f7a,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13245

namespace W113Vega13.C00.N13246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4144636e4c24f5f10,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013c02]⟩,⟨2,0x5a77fe76e98d39f8,0x1000210101110,[.raw 2 0x1ff7757 19 0x13d020104053805350533061d0218020f0f0d]⟩,⟨2,0x253b84a4562790acc,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13d020132020404]⟩,⟨2,0x9e4f73a75bba68f0,0x111001210011,[.raw 2 0x357ddf5 25 0x3232012902842328203e1d141a141614130a0d01cd13013d02]⟩,⟨2,0x68427fcc27d8e6ec8,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013d02]⟩,⟨2,0xc3ef43162f167588,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x2d515095dedb0e3d4,0x110101000211,[.raw 2 0x35ddff5 6 0x13c02013602]⟩,⟨2,0x14e04630486584d28,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x4fa8d623e680d2330,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13246.length) := [(0x4bab9fcd2146da428,1,15),(0x38d8588a4181333e0,1,16),(0x8f89ae85bb4533b50,1,22),(0x10d9130e5eeef5778,1,38),(0x70b4a1535b5d279c,1,40),(0x6268e8a0dc2306f0,3,32),(0x1222eec36a89ce9d4,3,55),(0x414a70eb83f9746af2,4,59),(0x1027b8cad37de4d4f8,13,35),(0xfd2559806a446670,13,59),(0x2c9387953ad6a1034,13,61),(0x26b2b1aa0849eacf0,15,29),(0x1d190fbebce3046998,15,35),(0xbc3f131228c113d02,15,59),(0x3318588a1a2aecbe0,16,46),(0x58133d26723d93200,16,60),(0x3fe6b8ce584aceb8,18,48),(0x40326c2e421dccf8,19,48),(0x67cb9ec1d9ee4bf8,20,44),(0x38ae72da644f024d0,22,25),(0x2e1100defc53512ac,22,61),(0x1e7ba20c7a33fa6b8,23,29),(0x11c75285039eeac98,24,24),(0xa2670960d58da3008,24,53),(0x271c100ba482d0d88,25,29),(0x2160a85bfc440828b8,25,35),(0xe34e981593a91f3c,25,39),(0x419b86621e2f4352c,25,48),(0x172dbb663017098f50,25,59),(0x84a52fc23f259d6b8,29,33),(0x572ffb66442f32a4,29,41),(0x26d6c3f658f2c914,29,42),(0x157542cdb91ccafd80,29,44),(0x19c2a3a4fc25b0220,29,53),(0x14ed227b481ec80324,29,55),(0xa7777006d30bb6c50,30,35),(0xa9778cfcb4a955920,31,35),(0xeefcdf1d93bbed2,32,59),(0x4d565f57522de72f0,32,61),(0x2a726f6d60314eff88,33,35),(0xb52e81dcf78446c26,33,59),(0xd8e6024f2a871ba4,33,61),(0xaf58dc5267eb385c4,34,43),(0x570c825c30a22c398,34,45),(0x108600c9cd829eef70,34,46),(0x146b20ec935f90720,34,48),(0x11d1cdc9ccebf7ad7c,34,60),(0x3d508fdc5662d20fc,35,40),(0x1005c19b22c1b11b28,35,58),(0xad5f9957eb4d9deb8,36,48),(0x37525ba48f1e06400,36,60),(0xec9af72a71e61214,38,61),(0x1f48547fe4da51f4,39,45),(0x42f0ac5f2f3a730c,39,46),(0x16c6103b4c3e642a,39,50),(0x5f5105bc800260dc,39,54),(0x265fc447d751338a,39,58),(0x11a1e68367fe379d2,40,61),(0x53c163536a64a82a6,43,50),(0x8dc6b631274f912b4,43,56),(0x22418fb809801a518c,43,60),(0x513f4b7d51218bb8e,44,54),(0x701dd41314767a918,44,57),(0x1945766535599f1,44,59),(0x16426e01417bbe24f7,45,59),(0x34221d8b71b3315f3c,45,60),(0xeb56e36cc1b606d46,46,46),(0xf8a042de663bfd7a8,46,48),(0x1335a046bde1bf260a,46,50),(0x11412b85405adfd458,46,51),(0x7d81b07be630c635d,46,59),(0xfaac34fa3165ca090,46,60),(0xb7cd281a05d6b3c88,46,61),(0x3eebeae47fc2622c8,47,48),(0x1407560cfb3e85edfc,48,50),(0x1bb57fc0cdcc50810,48,58),(0x4708f1618c4948788a,48,61),(0xe2169d28c431c4928,50,50),(0x2f7ec8f6b5495ab56,51,58),(0x57ac6e2933f59c2e2,53,53),(0x4eb01086c0a2779cc,57,57),(0x3fd7f8e02ac48b143,58,59),(0x8ff90dc9f76501e60,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13246

namespace W113Vega13.C00.N13251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,48725,0x1001010112000,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,78443,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x3845b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020c04012d02]⟩,⟨2,14503,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,34221,0x1001010101102,[.raw 2 0x1f7775f 12 0x13d0133013106013f022404]⟩,⟨2,0x1eb38,0x110101020011,[.raw 2 0x35ddff5 8 0x13f022404013602]⟩,⟨2,66673,0x110101011002,[.raw 2 0x35ddd7f 12 0x13f013d0133022408013102]⟩,⟨2,26542,0x1121001010011,[.raw 2 0x177ddf5 12 0x13f020c04013d013b013306]⟩,⟨2,90117,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,83043,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013f013d0133022408]⟩,⟨2,11537,0x1011010001211,[.raw 2 0x1d77f75 6 0x13e02012c02]⟩,⟨2,33314,0x20110101100,[.raw 2 0x3fd775f 12 0x13d013b013306013f020c04]⟩,⟨2,0x1f583,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d013b0133060135020b020106]⟩,⟨2,7864,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013c02]⟩,⟨2,3016,0x121001010011,[.raw 2 0x377ddf5 12 0x13f02013d013b0133020c08]⟩,⟨2,17372,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13251.length) := [(10590,0,0),(20756,0,1),(21355,0,2),(22349,0,3),(21953,0,4),(20855,0,5),(22208,0,6),(20634,0,7),(22491,0,8),(21165,0,9),(21306,0,10),(21414,0,11),(22487,0,12),(11456,1,1),(19907,1,2),(22339,1,3),(22763,1,4),(21241,1,5),(22008,1,6),(20068,1,7),(23009,1,8),(21751,1,9),(21092,1,10),(21864,1,11),(21717,1,12),(0x11daed,1,46),(0x17429f,1,53),(0x885b7,1,58),(11234,2,2),(22464,2,3),(21372,2,4),(20904,2,5),(22173,2,6),(20931,2,7),(22276,2,8),(20756,2,9),(21355,2,10),(21261,2,11),(22844,2,12),(11340,3,3),(21418,3,4),(22635,3,5),(20540,3,6),(20349,3,7),(21732,3,8),(21104,3,9),(20851,3,10),(21623,3,11),(22228,3,12),(0x2c7acd,3,34),(0x48150,3,36),(0x9dbdc,3,46),(0x1656b4,3,61),(10764,4,4),(22387,4,5),(20645,4,6),(21375,4,7),(21027,4,8),(21734,4,9),(21249,4,10),(21681,4,11),(21036,4,12),(10408,5,5),(22400,5,6),(20219,5,7),(23029,5,8),(21186,5,9),(21153,5,10),(21533,5,11),(22436,5,12),(10206,6,6),(22556,6,7),(20017,6,8),(21708,6,9),(21688,6,10),(21462,6,11),(20547,6,12),(11397,7,7),(21209,7,8),(21713,7,9),(22188,7,10),(21270,7,11),(20939,7,12),(10414,8,8),(21541,8,9),(21139,8,10),(21691,8,11),(21298,8,12),(10868,9,9),(21659,9,10),(21555,9,11),(21036,9,12),(10913,10,10),(21398,10,11),(21091,10,12),(10784,11,11),(21479,11,12),(11106,12,12),(0x124719,12,61),(34451,14,56),(0x3e1eb,16,61),(54316,17,35),(0x4cbb0,17,53),(94457,18,61),(0x55477,24,35),(0x1c6cf,29,35),(0xf2b3d,34,35),(0x3036d5,34,36),(30241,34,39),(0x18e66e,34,44),(0xd70a7,34,46),(0x6c780,34,51),(0x3f653,34,60),(0x581fe,35,47),(0x29f9f,35,51),(0x200fb4,35,57),(0xa727f,35,58),(0x1a325d,35,60),(27604,35,61),(0x152687,35,62),(32867,36,39),(0x21b70e,36,51),(0xaa9bf,36,60),(0x4531a,36,61),(0x1ab90c,36,62),(0x13d5aa,36,63),(5449,39,46),(2928,39,53),(1858,39,57),(13380,39,59),(0x55e96,44,49),(0x25636,44,51),(63855,44,53),(0x2cb43,44,58),(0xf8a05,44,60),(35606,45,58),(20971,46,46),(0x99a5c,46,47),(0x2fc97,46,58),(0x9438d,46,60),(0x13be20,47,61),(0x908a1,49,49),(0x2ed13,49,53),(0x8e3b5,49,57),(0x126151,49,61),(0x154c3c,49,63),(0x29d9a,51,59),(0xa99e3,51,61),(0x34ff5,52,61),(0x32f1f,53,53),(0x35572,53,57),(0xa580b,53,58),(72015,53,63),(0x1c336,56,62),(0xe6b43,56,63),(0x386d5,57,57),(28039,58,58),(37066,58,61),(62965,58,63),(0x57058,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c5be,![1,-1,-3,1,-2,2,-1,-1,2,-1,3,-4,-2]),(36390,![1,2,1,4,1,2,-1,-4,2,-1,-2,0,2]),(930,![13,25,11,37,9,21,-14,-40,21,-9,-18,5,24]),(230,![10,12,-13,-15,-12,-15,-17,8,7,7,14,0,40]),(802,![11,-40,38,9,-18,-3,1,4,-5,-16,1,-8,22]),(417,![28,28,25,-15,-23,38,-40,17,-38,5,-1,2,-19])]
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
theorem conclusion : AffineWireTree.Solves t13251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13251

namespace W113Vega13.C00.N13253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x94a3cb960797fd9753e,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102014002]⟩,⟨2,0x22e10e3d122c715c2c,0x1001010200111,[.raw 2 0x1f77fd5 27 0x131020f3d143c0a38232e28243c2328220a20061f041e0a1d4617]⟩,⟨2,0x2aabcb73d5de01d07c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x525daa9a4df667dd3a2,0x1001010112000,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0x79c5d6425f8351995ec,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014002]⟩,⟨2,0x49350ece6b2cf8dfd6c,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020131012e012d06]⟩,⟨2,0x342d86fedc3bc828202,0x1001102111000,[.raw 2 0x1f5f57f 30 0x233f233e053d693c0a394135462e012708180c130211500101aa19012d02]⟩,⟨2,0x20e3859b545fdec9a86,0x1000210101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1bdfe50cf6fa648320a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x31ba9fffe284edb38f6,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13f021e3d0f381e2d0420021f061e161d0a1a02190218020f0a0d4119]⟩,⟨2,0x2c3fcdd4601ddf9b9da,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x459a1e31ec4083ceaa4,0x110101011200,[.raw 2 0x35ddd7f 6 0x14002013102]⟩,⟨2,0x1f111110653486a5a6c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x10778b458b0136427fe,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d013b0133060135020b020106]⟩,⟨2,0x1a8edefb219f7b3cca,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3805b6966f2db6a6ac8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013f02]⟩,⟨2,0x3dcb187fc983845b7be,0x1011010001211,[.raw 2 0x1d77f75 6 0x13e02012c02]⟩,⟨2,0x78f83f7f854ed279b14,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13f02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x7eb03649b1107cf568,0x1110010200111,[.raw 2 0x15f7fd5 12 0x131012e012d022208013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13253.length) := [(0x3f7345702d907d3e5dc,1,14),(0x46e10dda9eccc9843d8,1,17),(0x8c2d56a63e859bc76d0,1,24),(0x6d976d67057bf36cae,1,39),(0xe3c7b6050ccab0e684,13,58),(0x3d0e7e703862d203c04,14,14),(0x48e787133f6a0f0abb2,14,43),(0x907b910b71ddbb0033a,14,49),(0xa24128336a1256fa5c0,14,58),(0x7f32f935ab7f2f07d92,16,51),(0x20e38dd1da88b0fc1c6,16,58),(0x107366bbbfdf3bac68a6,17,44),(0xf8468499af9cf7c6628,17,46),(0x16b2e32ff663464ad14,18,29),(0x15311e5f526f1caf5022,18,61),(0x1133eccaa5d2d226e0c,19,58),(0x8028a70e53dd336d0fc,19,62),(0x7991b98ab25c5e8c566,20,61),(0xc35720382d178652588,22,34),(0xc73cc6298d31c3b2892,22,58),(0x6d2ef824df3464b2e0e,22,61),(0x8a9c9c40483f5db1b3c,22,63),(0xe2dd7076e0ebe56c0c,23,63),(0x25e1fe2a7096c5555a8,24,34),(0x33f72112cd5475604078,24,35),(0xe3c666fbb224ab37282,24,63),(0x512a6ec07ed71406e7c,25,58),(0x6e8027a659f5c23a768,25,61),(0x8722b04a419b67c5294,26,29),(0x90289b8e6da708e5baa,26,58),(0xe948927bcf45daa59c6,26,63),(0x88d377f154a281ea61c,28,34),(0x27de314128f084492f8,29,29),(0xd2f9d30249c9a65a508,29,35),(0x24497a6af5c0d1dba6c,29,44),(0x28d60f4184e6a82a1d0a,29,49),(0xa1f81d2ba473edd7a26,29,50),(0x1929421eea7c7672634,29,58),(0x14f2a494b865e55e43ec,29,60),(0x1450b150d7d40763136,31,63),(0x1369cbdad64d8c9f32,32,46),(0x1e4dc3ad87632c7f1e6e,33,46),(0x56b3f62cdb2ba1a1286,33,63),(0x168bf600ca28e3793e06,34,51),(0xf42a66d813765e6aaae,34,56),(0x2cfb3d650578aefee2ae,34,60),(0x76add9015e90c12e838,35,38),(0x173b9ce4c6548ace9f9,38,63),(0xa9c73e2de713851641,39,44),(0x42ed30fe36441c5bf9,39,49),(0x153b8183b26639d7e09,39,53),(0x1e6f997340ab1040038,39,59),(0x18c6761a5e8f8e03a43,39,61),(0x92f7620c3c1c0dd8cd,42,58),(0x5b2562b718d3252e3e6,43,43),(0x2137603f0b821a77ac78,43,56),(0x4520e69bc263f0925ff,44,46),(0x94d1b719fd43d72e54,46,64),(0x2c06edbe83dcf5ff9df,47,47),(0x14343386cc87966db04,47,48),(0x11e573e8e50c31ac129d,47,60),(0xc36cdb30089fdc59d6,47,62),(0x90785546a9a212384ed,48,51),(0x2cc99aeec326a6c4bfd4,49,49),(0xb423aaa79ba7b7e1b70,49,58),(0x1bbf96960a5bf36863ff,49,62),(0x131acfb9580c8632d187,51,59),(0x1003ac745f61a21751a5,53,55),(0x5330d372561ea5560e3,53,62),(0x7b611b9d28d7af3ada,56,56),(0xe8249de949f10a8e727,58,58),(0x5a2f6554f9e7b68fa03,59,60),(0x3cc6513dbd4f16fae06,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13253

namespace W113Vega13.C00.N13254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x156cbcf34716e31c85040,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x9b03e904826515b46552,0x1001010112000,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0xa87c039799b5da887872c,0x1001010100012,[.raw 2 0x1f777f7 17 0x1400205380535053306210218020f0f0d]⟩,⟨2,0x23ed51708edc208f6052,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x6f0a012a8f48a4a1720ca,0x1001010200011,[.raw 2 0x1f77ff5 22 0x14002012a012901280127012614214620141a01af11]⟩,⟨2,0x3efd14edef7705554dc6a,0x1001010211000,[.raw 2 0x1f77d7f 31 0x13d0201fa40323b32354b33322c092a012764236e214620141d141002c519]⟩,⟨2,0x2e935bc998addd1427be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xea19cb8d1087f909e8e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x865a97f7120d15d68a5e,0x111021010011,[.raw 2 0x357ddf5 29 0x1e3d0f381e2d0420021f061e161d0a1a02190218020f0a0d4119013f02]⟩,⟨2,0x1db347622d4adce5d1ccc,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013f02]⟩,⟨2,0x9e0f104490ace1292b44,0x1001102111000,[.raw 2 0x1f5f57f 29 0x5400a3f053e1e3c0f35142e052b021802140213041114013219012d02]⟩,⟨2,0x1a1c3b5e15e2c666c0888,0x1000210101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x132b75c16268eb74c4c20,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d013f020104]⟩,⟨2,0x2db7f30afa8a3ae29df0a,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020131012e012d06]⟩,⟨2,0x16f00fd8828cd429216c8,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x615cc0e870fcbc7dfe222,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7be609d36c2593326cc,0x1001010201101,[.raw 2 0x1f77f5d 29 0x13d01330131060a40053d0a3b0f2e0a2c14230221021e061d0a011415]⟩,⟨2,0xd4d5d9a601721452a140,0x1000120111000,[.raw 2 0x1fdf57f 10 0x13d0224040132020204]⟩,⟨2,0x298d0635956e9ef2310b0,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020104013d02]⟩,⟨2,0x3c29d1a806687d9925b56,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13f021e3d0f381e2d0420021f061e161d0a1a02190218020f0a0d4119]⟩,⟨2,0x33092f5fe321cafa94472,0x1011010001211,[.raw 2 0x1d77f75 6 0x13e02012c02]⟩,⟨2,0x11040b14d95b90fffc608,0x110101200111,[.raw 2 0x35ddfd5 31 0x1fa40323b32354b33322c092a012764236e214620141d141002c519013d02]⟩,⟨2,0xa9101db94054a88b35c6,0x2011010001111,[.raw 2 0x3d77f55 10 0x13e020140012e012c06]⟩,⟨2,0x306befe4ad34882e40cf0,0x2001010100011,[.raw 2 0x3f777f5 8 0x14002012e020204]⟩,⟨2,0x4f6b3d8c8bab03d91e774,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13f02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x935d7a3b8795bd85832,0x10110201110,[.raw 2 0x3dd7f57 10 0x13b0203040135020b04]⟩,⟨2,0x149a98e1197c794e5d80,0x11001210011,[.raw 2 0x3d7ddf5 25 0x53e053d053c0a3b0a35052b1e230421061d1413013f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13254.length) := [(0x5f29523252279e56dab6c,13,14),(0x38f41ad5d16941d20cb4,13,17),(0x7a11b80e7df5e8179418,13,39),(0x771bbf72686de673a51be,13,46),(0x44fe107c75bffc064c4ac,13,53),(0x4afd5ef3a7863e67f0258,14,14),(0x10efa0965a32e2e91a4d8,14,19),(0x95c2cc4f24272c07cc68,14,25),(0x34ef0d88e30df53326128,14,31),(0x4816aaf3384929f6252d0,14,33),(0x4e43e28319c96707494,14,39),(0x6cc5d67e67377f6346470,14,58),(0x4ff882c660e9642cf0e8,15,32),(0x1d8d24cc0e86bbcedcf04,15,51),(0x293531c232f8f29cbb00,16,16),(0x27e252a32e0ab6b9a591c,16,26),(0xa44414230bd85fda69d0,16,31),(0x2caddcec9fcf838a31e68,17,17),(0x33196e9e9a177b7709f1c,17,24),(0x38c7fcd516d4d933d528,17,25),(0x3629adb1974a708f8479c,17,29),(0x11dd5d6766d220ec57568,19,58),(0x193403b43374450470418,20,24),(0x485bae49f404a7c1f744c,20,44),(0x5112c5c883ac9fd5ec850,21,29),(0x10ac853f5e98effde2804,21,56),(0x4b2f29cac78b8220744,21,57),(0x14a9a01822e38d964f3008,21,64),(0x211964cad4239a8acded4,22,24),(0x2f764733e67aeb329684e,22,57),(0x4f1d50663630543bcc38,22,59),(0x890b2335b7d3dd940446c,24,32),(0x5286ed5d350345c860e,24,39),(0x46176b92a0764cc361a6c,25,29),(0x3e281a694acecd4bc67c,25,62),(0x9af107df8e56eae3cb422,26,57),(0xee66497e835e33207dd1e,26,58),(0x6d1bcbe067d77a175cfd4,27,29),(0x4c33ebd638ec8bb0cc58,28,29),(0x218393495c974b8678bbc,29,29),(0x7d92c7e85996efaa4b2,29,42),(0x3e4df33a2250c27c9f3b0,31,46),(0xae4008cfdae5a5df5825c,31,51),(0x3e90cdef354405795e11c,31,62),(0x1eae1973570071b560e64,32,32),(0x24c5dc30fd0998490cb2,32,38),(0x2684b1cbe2fc2684ed50,33,33),(0x1229a661d68e8fe5957e6e,33,46),(0x7a72aafaaf0dcc86f97b6,33,58),(0x5dc5680bffecab4c6f056,35,38),(0x96f9073fd92cbe2eb1c5,38,51),(0x209be06943a67e528123e,38,63),(0x1a011f044dff7d7ed9f3a,39,44),(0x9b02505b2ef122f9deb4,39,45),(0x6d97cecbc24e47a33f57,39,46),(0x123c34ff5aaacb31b29dd,39,59),(0x42c57d035624458f99ca,39,61),(0xfa23f6b8ad4c97390c9c,39,63),(0x2d63c264d985ca7f954f,40,46),(0x103e46c9976f8b9b9fc45,40,61),(0x126d0ad4ee278aa5e1a0b,41,51),(0x270502d46c23d53b26ed7,41,61),(0x7e1473b9953fc532682e,41,64),(0xd1a8167c1f71cd2091b,42,59),(0xdb1be87bad90f1fb13c5e,51,59)]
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
theorem conclusion : AffineWireTree.Solves t13254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13254

namespace W113Vega13.C00.N13255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x199a5b664d86d0e49d3d4924,0x110101011002,[.raw 2 0x35ddd7f 31 0xf3e0a3d053a0a380a3505340f331430142e0a230a220621041d281b013102]⟩,⟨2,0x110342fda1ad1e80d29f1cea,0x1001010100112,[.raw 2 0x1f777d7 31 0x131020f3e0a3d053a0a380a3505340f331430142e0a230a220621041d281b]⟩,⟨2,0x40ffa7b3cc22a0c320705c6,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13102193e0f3d053c053b1430282e3c230620061e061d0a1c02105019]⟩,⟨2,0xbc16bff8a7a08e791746c72,0x110101211000,[.raw 2 0x35ddd7f 29 0x193e0f3d053c053b1430282e3c230620061e061d0a1c02105019013102]⟩,⟨2,0x6388391bf00c052c980cc0e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x13cb262408600349b91fb878,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3614e447cc9983db067a214,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020131012e012d06]⟩,⟨2,0xd3bb56ff9d5eaee8cf4485e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,0x853090b381891832582a9c4,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013d02]⟩,⟨2,0x7c19066a0366c6fb130ef52,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53b05350531021d0416020f020e0f0f013e020304]⟩,⟨2,0xe407d2c6071bc20b7efd72,0x110101210010,[.raw 2 0x35dddf7 27 0x53e053b052e0a230220041d021902100a010f13013d0133013106]⟩,⟨2,0x9239760a8fdbb710ff44e,0x1001210100100,[.raw 2 0x1f777df 23 0x139020f3e053a0530052e052b0421021d04160a030f13]⟩,⟨2,0x4e2fb3d1761f0ba86804684,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13d013b0133060a3e0a3a0a3505330f310a2e1e23041d02130211020e1e011e19]⟩,⟨2,0x494b47f2e02500fafd45ba4,0x100120111100,[.raw 2 0x37df55f 14 0x13e013b013a013601330a012b02]⟩,⟨2,0x61b55f5de893ff983f1e3b4,0x1101001210011,[.raw 2 0x177ddf5 33 0xa3e0a3a0a3505330f310a2e1e23041d02130211020e1e011e19013d013b013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13255.length) := [(0x27d7edfa51e9f74ce1392558,1,14),(0x3b11428597cc09eeb48f69c8,1,24),(0x5f8f3498c21937217aba295c,1,26),(0x806f3ab8c5e958a7afb5e18,2,39),(0xbb2a3a87dbc2f23c1feffc6,13,58),(0x10950efa8a2ce6d66acbb3e,14,39),(0x857aec2508727079de128644,14,49),(0x9009396ff4210975431c9c0,14,62),(0xab4382f956cf10b2fdad14a,15,58),(0x34d4dba83a41da1cc791f8c,16,29),(0x30dcb401836e42fe2d9d152,16,47),(0x196d5cf546f118e7b0ef7e2a,16,48),(0x25de4aedcb88575b4c62f1da,16,51),(0x1ba538b5afbdcc3e265c32a6,16,61),(0x43a18609708adabad5585b8,17,44),(0x59b8d244fe7c0a241b5bcf0,17,58),(0x302e3177f7a7a94091ceb2f2,17,62),(0x3796fc47927cb55784e36266,18,46),(0x604ffb3614c02febdc0cec8,19,29),(0x11706f671a279c1adc1bb0c0,19,53),(0x3367b7c273574e4c7dc9200,19,58),(0x165398fe611004d2ad6c3ddc,20,61),(0x12ece41c1d5d5d0ed5ad60ae,22,47),(0xedb0c7bf7b9be993f36fa14,22,48),(0xaa8296ac496b234aa05a374,22,57),(0x75449db6c3bcc6168a3f0ca,22,61),(0x5c22130f4d1013c6e27b0ba,23,46),(0x1145f205332bd7f73b321a9c,24,46),(0x18d6e52220b05b73e8c63cb4,25,57),(0x265e5a45999e5c6dc6e4704a,26,49),(0x1c045796a72fe5bc8faf0fb6,26,57),(0xa2c1cf2086092a171519de,26,58),(0x37b46c0d374b1106ecde8014,26,62),(0x57658b7288d1637cc3b58732,27,62),(0xb9710e08b477158df9de5c6,28,58),(0x149c96292ecade2a955cd674,28,62),(0x1a0303b2ed27a743805e6120,29,31),(0x2b1939d8d6765a1f47c6efc,29,39),(0x33c68960d0524ad5fbe45016,29,43),(0x590e8410411743575059fe4,29,49),(0x27a365639c355e2a223e0048,29,51),(0xe5eb7cb95ed5bb6cad2b252,29,53),(0xb2679e6ce979ef1f5729bd2,29,58),(0x117d3184a6e2f921ac3c8cd8,29,62),(0x156cbb72e84525c0bf56835c,30,57),(0x2f81636fbf08f81219782e80,31,46),(0x191b7dedf6c590d64a659a2e,32,57),(0x98b4e5a315f29323a754460,32,58),(0x1a26873118bc74914c78bb38,33,46),(0x372bd592dd5599c45f42069c,33,58),(0xc22d2a413530fd1d3120a28,34,39),(0x6dfc6d9ddfdc7dd3850ff06a,34,47),(0x662c868343f6b53d9999c9de,34,60),(0x1c8cb1791af1cd7a76bbb36,35,57),(0x5c550acca036727af7411e7,39,45),(0xa0913f26ff228bcf84b9296,39,46),(0x8c3867527c633650413bc1,39,48),(0x8c2f9bb0b4ebc8d251e6ce,39,53),(0x4e3684665909b304aa4e17c,39,59),(0xbaf903ff4d6811cdfb2c7c,40,47),(0x30e2084443f87f1b2316f86,40,61),(0x20b785c0beea54397da1b648,43,43),(0x9b36f497a8e641326b7714c,43,48),(0x304375a4559bb001a348a9bc,43,56),(0x151a0db10093a5ba7581522,46,46),(0x3bc3e08cbea12419676cec0d,46,51),(0xd53ef2e1f595c49ac5092b,46,55),(0x143f9c99edacb5e5ccd22b9d,46,60),(0x3239d440afdc33873ef46905,47,61),(0xa21f08733d88c8959c3b008,48,48),(0x54475918f9e33192f6e41443,48,51),(0x3296946b88a69d92ca916c28,48,56),(0x283951a853efebc7ef526434,51,56),(0x5d20b4071ba17b87aa980af5,51,59),(0x2791218c946534bd636f1ba6,56,56),(0x30df013fac9d948d6d669cf0,58,58),(0x82e57bee0575ca9fbc5a446,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13255

namespace W113Vega13.C00.N13261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xed3e91984b34b1ae0c,0x110101021100,[.raw 2 0x35ddf5f 10 0x13e02013b013a013506]⟩,⟨2,0x8a7cfbd01d4445e4c34,0x110101020001,[.raw 2 0x35ddffd 10 0x14202013f0136013106]⟩,⟨2,0x1589a387f798c8f517c,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0xd2eb56b1b9ec6a4594,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x246827e1cbe7e46baa4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,0x2ba5937c2979ee3c234,0x110101010002,[.raw 2 0x35dddff 8 0x142020131020304]⟩,⟨2,0x349549afa31d7249dc2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,0x50bf4792ba07cfed30c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x20eba8c4c19096a93e4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014002]⟩,⟨2,0x289c2d8a1154a0ebc22,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x64adcbc5735f56ff9c,0x121001010011,[.raw 2 0x377ddf5 12 0x1410201390130012e022308]⟩,⟨2,0x1e78bf55a996f2f5ba4,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020131012e012d06]⟩,⟨2,0x429cf477aac301696d2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308014102]⟩,⟨2,0x1dc0b03c16769955b7e,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013f0139013506]⟩,⟨2,0x2fe1c7d786e55e2ce56,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x33d6152f1bca96174b0,0x1101001210001,[.raw 2 0x177ddfd 12 0x1400135013206013b020304]⟩,⟨2,0x358b7c63dc19bfa1c2,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x135020540053f0f3b143a05380f30052d052c012732220620021f041e321b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13261.length) := [(0x17528a8e7e31c64fe04,16,35),(0x5c5192aafd03accb4a6,19,63),(0x1e38af03776b5be3cb90,22,36),(0x3198f361e85e526a226,22,56),(0xea40c730ef9b44993e8,24,35),(0x4b18e0d471cf3069a2,24,60),(0x9bd3fbca1940e47300e,26,35),(0x87be5bc0959cbf64560,26,58),(0x78c693f7c8b79cff28e,29,44),(0xf271a37e9d98fea8e6,29,63),(0x100a65b19c3e962741b8,31,35),(0x14d6a8be78c3dff0ae4c,34,34),(0x5629d4fb261490a8ad34,34,46),(0x106f4e9e0bbf77fe2398,34,48),(0x1d7599915b200d9c79b2,34,59),(0x59f5db69e69120ff89d0,34,60),(0xa11662d81970f3e6756,34,64),(0x168774d7928d0f3d4f0,35,40),(0x1191f7e31af46499cc7,35,42),(0x3c83fdfe7bc171587440,35,47),(0x1534cafc64be7b1d1398,35,48),(0x1c5a083202019ee77aeb,35,49),(0x250470596719f1465c70,35,51),(0xf82d1c29261f918e926,35,55),(0x2ad22d680ab4433cc8c,35,58),(0x1ae19b82d7237e58f974,35,64),(0x442f903685d72443f9e8,36,46),(0x3e6d14d7fcc6d6289d8,36,63),(0x4a799928190d5e72a1,39,44),(0x66cc0e5ab42f28592c,39,45),(0x13c088284b5ab3e6dc4,39,53),(0x1d38c297a04e938d685,39,54),(0x84fc01341a19f124c3,39,59),(0x462bc8e97e3675af4d,39,65),(0x12267eda7453ec284696,43,46),(0x851bd7ae657b7d985cd,44,49),(0xf3b245d2b7c647b2e6f,44,58),(0x84c197f5b13630363cb,44,60),(0xc502b614d9e85e8dc76,44,64),(0xf799003ffcaa0898956,45,58),(0x2b598ae86c3833af53a5,45,61),(0x57e9a64cad7ac0bb153,46,46),(0x450820c18d8b83d06c6,46,47),(0xd75ac005e0b45dd08b4,46,48),(0x285e9761cedac6316a56,46,51),(0x7ed836a34c62f3b56e8,48,56),(0x121391e8cb37c5b184e8,51,56),(0x99791728145ce3dd99,51,59),(0xf952ad481dc4633534,51,66),(0x295228ced16b34e8cb76,53,53),(0xd6de55a8f6f88828c81,53,54),(0x1cb4d2c78fa268658bf9,53,58),(0x894de10a541335752ce,53,63),(0xdee24348288074d0682,53,65),(0x228a1bf45dec12b3e331,54,58),(0x43582f6fe3e6bf4fdc,55,63),(0xdf84f71c679702a6df,56,56),(0xfd574a25218acb5d89a,56,59),(0x613f052a061e12ed3db,56,62),(0x2fd3abad5ba95b7e09e8,56,65),(0x19055a5e1b508559e616,56,66),(0x9ae6c133c262fb4f334,57,57),(0xdcc7f439582d2c7e156,57,60),(0x1282163e23764e824ea9,58,58),(0xf159c7c0462e619de8c,58,63),(0x1ef85b33df09ad8be57,58,65),(0x1777becbb086676b073,59,60),(0xbc8992bde272b5e6473,60,60),(0x3a7a317b4601d050d902,60,63),(0x15216f7207449f5989dd,60,66),(0x12b6823ad216d49dd13e,61,63),(0x5a381ba9cc30259b7f2,61,64),(0x207b5942cd6156b8495,61,65),(0x1e76742595f20d407766,64,64),(0x7b9c1bc8fb28c6c3253,64,65)]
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
theorem conclusion : AffineWireTree.Solves t13261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13261

namespace W113Vega13.C00.N13262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x5312d48fb08015aa48abc,0x110101012001,[.raw 2 0x35dddfd 14 0x140013f0138013501300a014202]⟩,⟨2,0x397b56c3c9d8670e8bdaa,0x110101010021,[.raw 2 0x35dddfd 8 0x141022404014202]⟩,⟨2,0x1ebfd7b7895569a8dc244,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020141022404]⟩,⟨2,0x3c6df7e8c7ef690386586,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x8e647679a4db01962d350,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x74ace26d5c6b6bdba78a2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308014102]⟩,⟨2,0x2984ee73afec50bb70fac,0x110101021100,[.raw 2 0x35ddf5f 10 0x13e02013b013a013506]⟩,⟨2,0x43fc11abd17c24f49296,0x1002010101110,[.raw 2 0x1ff7757 17 0x14202053805350533061d0218020f0f0d]⟩,⟨2,0x1b15637624ffce43330e,0x1001010101120,[.raw 2 0x1f7775f 8 0x142020141022404]⟩,⟨2,0x62b3e3d57a3af28b3572a,0x112101010001,[.raw 2 0x35dddfd 17 0x53805350533061d0218020f0f0d014202]⟩,⟨2,0xbc55cdb82fee31b60a2a,0x1001210111000,[.raw 2 0x1f7757f 10 0x13f0139013406013d02]⟩,⟨2,0xed332a6353e280413092,0x1100100211100,[.raw 2 0x17dfd5f 29 0x140020f3c193b193528320f30052f0f2b2823041e021c021902163c19]⟩,⟨2,0x1e4344b442fc9e2de485c,0x1000110121100,[.raw 2 0x1fd775f 10 0x140013b013706014102]⟩,⟨2,0x5709cd1b745c8beed5a8e,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x4a55dbfb681ad82b2bee,0x110101210001,[.raw 2 0x35dddfd 23 0x54105381e35192d012846243c220c200a1d3c13014202]⟩,⟨2,0x13fde3a234dbd89d6ea4e,0x121001010011,[.raw 2 0x377ddf5 12 0x1410201390130012e022308]⟩,⟨2,0x405d039bb747eb4745b08,0x111001020011,[.raw 2 0x357dff5 10 0x141020140013b013706]⟩,⟨2,0x269bad9cb58ab97680d08,0x11011020011,[.raw 2 0x3d75ff5 10 0x141013b013706014002]⟩,⟨2,0x1f5eceea14c5bb01d7102,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x96bfaf7a6f5c85fffb68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x5781b8104798796c5a2ba,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0xd28a247e8770a16476b8,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x1a6dd47322c3678f3288e,0x1001102111000,[.raw 2 0x1f5f57f 23 0x2342413c05393c351e30412e01270a180c137d13012d02]⟩,⟨2,0x1bf26b9389d00887ae5dc,0x1100120101100,[.raw 2 0x17df75f 16 0x142014001380224080141013b013706]⟩,⟨2,0x7ae52c26e7ddd6639adc,0x110110201100,[.raw 2 0x35d7f5f 31 0xa422840053f0a3c143b2d38053414300a23042006102d17013f0135013106]⟩,⟨2,0xfcc2953be43dbe8e0fde,0x1001102110000,[.raw 2 0x1f5f5ff 36 0x13f013901350628421e3f193a0538193728331430052e552d502306200c1f021601871b]⟩,⟨2,0x2120dbe0dd8ab98e2b806,0x110110021110,[.raw 2 0x35d7f57 10 0x13e013b013a06013502]⟩,⟨2,0x2c0fd29512c682d3875fa,0x110110001112,[.raw 2 0x35d7f57 25 0x5420f40053a0a381430052d0a22041f041d02101e15013502]⟩,⟨2,0x368f1e6455a14b42394e,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13402013f0139012d06]⟩,⟨2,0x256f96a2236b5d1ebc242,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x1350205420f40053a0a381430052d0a22041f041d02101e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13262.length) := [(0x419011fcd684039b6b9de,13,58),(0x1ff1007bf24a3280954fbc,13,66),(0x664c59bfc9512f515a5c0,14,61),(0xf93ba2163a26052c3071c,15,51),(0x10d4c185e7cf2d55cdac2e,15,64),(0x250bd6ae9f55d45e807ac,16,22),(0x8476bd623d3a73beab9fe,16,48),(0x18aaba0da3ac26cbb4f1e6,17,64),(0x4727993a7b914678eb70e,18,46),(0x5f5b8705ed7a8b1d38984,18,59),(0x152cd08f6b97b0712652c,20,53),(0xdd98f1d087c486c6c7bdc,20,56),(0xd996ab6df7c28c8581ba4,22,36),(0x3f3188628b1f86bf13fa0,22,43),(0x3f9c7eeb99e0f4b430d76,22,45),(0x39080626c3aa8de9815f8,23,34),(0x18ecc6b528592aac26c738,23,35),(0x7c03edc26b816e9e2caea,23,53),(0x1ecb6c80afa286a30d33e4,24,34),(0x1b707774e6aa42a865970,24,35),(0x42a43ac942e6a0fffd9da,24,44),(0x179b4cc78292578740d75a,24,60),(0x9ced271a1177e0fa7fef6,25,58),(0x36a6cad3f81630988c5c0,25,66),(0xf184dde51ee786c055474,26,56),(0xc55ddce2de547a7c3791c,26,58),(0x1802d4a538218d7c8767fa,26,66),(0x96837154e2b2a0d54d2ce,27,56),(0x8ac054506602782460cbc,28,46),(0x97ec59168ae003a59c1fc,29,29),(0x1574b32f8d82eb4966899a,29,44),(0x465c44a353e5fa577cd9c,29,55),(0x1677ca3281914f31a177a,29,56),(0x345b4c51a28219babe480,29,63),(0x691d36520063cf2da662,31,56),(0x1ccb695a20e94adad4992,32,60),(0x1839af0ed92d14d0fec18,32,64),(0x228f4ecc871b63f91c4e8c,33,36),(0x2053054db7870f6a596e8c,33,46),(0x11da144fd58468fc6da894,33,56),(0x83773452bc6e7960ab28,34,38),(0x2ca532a12cc7aa764eb46,35,40),(0x6b01ec3efb7f865a5c370,36,38),(0x23dce166f3f21f5297f4f,38,53),(0x2fc57b7e3eec86906b312,38,56),(0x10de2769952523e7c454e,38,64),(0x506af7a1fc1c14c3cec94,38,66),(0x15dfd6835aa401f8c314d,39,46),(0x42790a0ace7e45806f85a,39,59),(0x27bf60c795952fc90758d,40,46),(0xf5cd30412b6e7a2a355b,40,56),(0x1ca6c16b083c55b481dc9,41,53),(0x2d50014fab1f2f0cdd55c,41,56),(0x10bb56160ee19726b4c7d,42,46),(0x1a09bd5867cef9b39b47,42,48),(0x2c659e77dc7a8e62715f,42,64),(0x1ab4a32fca6b4a3a100ed,43,43),(0x3c7345c88994fc43726935,45,51),(0x8a6ee336466e207465d7c,48,51),(0x69a92f61ae79da69762e5,48,56),(0x54477b3fca099df941651,58,58),(0x1b6d452d19dfafb1ed9e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13262

namespace W113Vega13.C00.N13263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x56ebed66bd53e6b32a962,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,0x3a46446ee25ffcf8f008e,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x1550725b948ec07f7aede2,0x110101011002,[.raw 2 0x35ddd7f 14 0x140013f0138013501300a013102]⟩,⟨2,0x57ff72b43d0b748969da0,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0x171727beee42fcc4a05c24,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xac726018fb40065b91292,0x100102111100,[.raw 2 0x37df55f 10 0x140013c012d06012b02]⟩,⟨2,0x186840df7751a190f6f84a,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x6b4f18706df8d556dee0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x7f06cac439cc017e3a6ce,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x632b432fdfd22a7cabbc6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11014102]⟩,⟨2,0x7604fc9e5842dfa19a4da,0x111021010011,[.raw 2 0x357ddf5 31 0xf3f0a3b053a1e38052d052c0420021e081d0c1a021902180a0d321b014102]⟩,⟨2,0x5d75567c09226b5ecdda2,0x111201010001,[.raw 2 0x357ddfd 21 0x53805350533061d0218020f0f0d0141013f013106]⟩,⟨2,0xe8b7e5cf34e1f9541461c,0x1001010100112,[.raw 2 0x1f777d7 14 0x131020140013f0138013501300a]⟩,⟨2,0x1aa375103f2be88aad3638,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0x73b11bdab0db61a32330c,0x1001210100101,[.raw 2 0x1f777dd 8 0x139020004013f02]⟩,⟨2,0xc3c73ae2c47003aeeaedc,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x87a59f89a77399cb484e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014002]⟩,⟨2,0x1aba6bbca6020b38228060,0x1000210101100,[.raw 2 0x1ff775f 22 0x14102012a01290128012701261421461d141a01af11]⟩,⟨2,0xee5929ace7b5e80f6d1b2,0x1000120101100,[.raw 2 0x1fdf75f 31 0x141020f3f0a3b053a1e38052d052c0420021e081d0c1a021902180a0d321b]⟩,⟨2,0x6245186895f8580e4a4ea,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x487d8c4d6d10c9d4ee570,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013f0139013506]⟩,⟨2,0x7a19236dd57995ca3d5be,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13c02012d0222020c06]⟩,⟨2,0x230053734a3c32c06af14,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13263.length) := [(0x155fa926bec46e9d35513c,13,53),(0x1adce8a6c28edae78574c0,13,58),(0x13bbbcc0a9b66a3813009c,14,14),(0x4c72a4e47bf178c08a7e30,14,35),(0xc8f3c10ac412469a5bd2,14,39),(0x5339e9fe243fb7aad87508,14,49),(0x100e91352d2d52247bb8e8,14,61),(0x20073cc9b05446fb2ade00,15,58),(0x47b3002397ce39edea5708,15,65),(0x1369e09ff1a07217b4f190,16,51),(0x10b5494c65117584275af8,17,29),(0xeadb6f8db0261c422e8e4,17,34),(0x35f5d6aa5dffa58ba6258,17,64),(0x3facc0590376ccd5b2f166,19,54),(0x5181cacfecde0302d3494,19,64),(0x12e96e73efbd5bea0eede6,21,65),(0x4026193b1f6f5959e03a,22,22),(0x487c8e20d56fc796107a5e,22,34),(0x36d3ac30c9e53be8ef87f,22,47),(0x186c1db88d462b68e4bc51,22,56),(0xc5e011f1e1fd1a414bc7d,22,58),(0x22f450765f2ee0da16e7c1,22,65),(0x486b96bb121cf01eff6f20,24,34),(0x564bfcae8a09d87e5d207c,24,35),(0x31b6dc671031b8943cc9d0,24,60),(0x847d3aab437c7f89eb63aa,24,65),(0x11b74c5d78dcf9ab009430,25,53),(0xd0e9563ff0f5848dd3b0,25,56),(0x1445be160e0f7d902ad98e,25,57),(0x47b961bef9d1459c5a43c,26,29),(0x3278ded8001613ff4dbc88,26,58),(0x132347311bc0c15c9f9ad6,28,56),(0x2aa19e99787b0984f88114,29,35),(0xc01851912ba8f3fb7cb4,29,39),(0x2118362ee0830a1f8083f8,29,44),(0x3ff8fce3612c388c4e0640,29,51),(0xfd5aea4c2137f14cd9212,29,58),(0x6bc7ec59b329ba8fed86cc,29,60),(0x15a3c0351be7fd86858cee,31,56),(0x4e0bf45bac28fbe5a0cbba,32,64),(0x177cf04fc82fb597f7e964,33,46),(0x14279e6503d2f0d1b813a2,33,56),(0x2d14b9ed491f1f89dfd208,33,63),(0x2bcb2c7601698d92fcac96,33,64),(0x5124b5daf63aed1ba4639e,33,65),(0x1c8e1d2c580b067e43135a,35,38),(0x67e5c95876779ec8346ba,35,39),(0x4da34f2145edf05a2fd64,38,53),(0x5a3c621f857e7cab4e628,38,63),(0xf62163ab38b9e4b95dffe,38,65),(0xa367efbe7c8bdba6a548,39,45),(0x3169c4abf23f11e2d15e8,39,54),(0x3d145dfa6782182f7268e,39,59),(0x3714df6262d3913753bce,39,62),(0x135a78101afcba2b899c8,39,63),(0x1e7cbed9ba236dc5153c1,40,56),(0x136f3384741ffb741786d,41,53),(0x75a4c8668e8cb20a79f5b,44,44),(0x256f9fc370afc667c521af,44,57),(0x27588f09b64c3a7f0a65c,44,64),(0x37f48b08ac3466eaf4d9e4,46,46),(0x3b0fac26b4319d4cd60c26,46,51),(0x92a6755ebf2d4e060e80f,47,48),(0x27c31a21f667bb92eadcb,48,56),(0x9398fbbc6c00234e14cef,51,59),(0x211e7fbf7ff888d67af98,53,57),(0x328609bed35305b1cf6d87,58,58),(0x4f04cee6ee6b519109d0d,58,63),(0x2bc219fe0d86dd4b044d5,59,60)]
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
theorem conclusion : AffineWireTree.Solves t13263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13263

namespace W113Vega13.C00.N13266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x165c6b31313c1fd1e,0x110101020001,[.raw 2 0x35ddffd 10 0x14202013f0136013106]⟩,⟨2,0x3d9b593ca5b43706,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x6a0bb5f51f4a5af6,0x110101010002,[.raw 2 0x35dddff 8 0x142020131020304]⟩,⟨2,0x4cf1cb05bcd3b2a4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x5ec850c9eee602da,0x11012000011,[.raw 2 0x3d77ff5 12 0x140020131012e012c020308]⟩,⟨2,0xa714e70855de78e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x6dc674d6401355bc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x6e7864093ef9be0c,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0xf17136736c4099ca,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,0x6e5bd9fc4cda1706,0x101201010001,[.raw 2 0x377ddfd 12 0x14102013b0131012e020308]⟩,⟨2,0xdf01911f357c0b0,0x1101201010001,[.raw 2 0x177ddfd 12 0x1410131012e06013b020304]⟩,⟨2,0x3620c0f49ca1e770,0x1010010201111,[.raw 2 0x1df7f55 18 0x1310130012e0223080141013f0139022308]⟩,⟨2,0x190073577eca563a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0131012e06]⟩,⟨2,0xc64135922506d04,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0xac6e4e0e3d69668a,0x21011000011,[.raw 2 0x3f75ff5 12 0x14002013e0131012e022208]⟩,⟨2,0x2e28b251125b6662,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013f0139013506]⟩,⟨2,0x3a32a0a5b4a624c4,0x1010210101100,[.raw 2 0x1df775f 16 0x1390130012e0223080141013f013106]⟩,⟨2,0x13f5c3be380643e6,0x10110201110,[.raw 2 0x3dd7f57 10 0x13b0203040135020b04]⟩,⟨2,0x825d0ff1c2072dee,0x1100120111100,[.raw 2 0x17df55f 25 0xf3a053905370a3605340533142c14240610040f2315014002]⟩,⟨2,0x25e85ecebcfda74a,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13266.length) := [(0x1b3cfbde2b4aeeb54,12,46),(0x87be14716940e004,13,58),(0xd0d4563e11acc3bc,14,36),(0x69c109aa2031ac46,14,58),(0x8eadea2e183e8664,16,46),(0x22a68d18f0121f876,17,44),(0xcf43ea3798960a00,17,58),(0x142fd034e1d9bad2,19,58),(0x105ffa589c5623fae,19,63),(0x2c60f35e5cc95488,20,35),(0x79992c0c9567ec3b8,22,35),(0x139389e7e9ce860e4,22,36),(0x75a289996dfc00a,22,46),(0x3d6436bba4b658f40,24,35),(0x90eeb19b5e826e2,25,58),(0x162cd59d22f27d10c,26,46),(0x1b36b22a2d12a04de,26,58),(0x1d36718cc188f1a68,29,35),(0x5f53d7d7327033b8,29,36),(0x6eff33b22e3be1ce,29,58),(0x102eec020bc68e0ae,29,65),(0x3a956899433d515c,32,35),(0xea20070a6d9be270,33,35),(0x30fd1491dfe6446c0,34,35),(0x34e8aa4b1529fe05c8,34,36),(0x1016b3f2c3d42eec34,34,44),(0x9963d96a3ccc7430c,34,46),(0x5a842c613b7f732ea,34,55),(0xd722916646731b89a,34,56),(0x24ba163cd018f4bb8,34,63),(0x6955b66c1474fddd0,35,46),(0x9c2fe2232b48d6bd8,35,47),(0x1ab9845a5837a0d10,35,54),(0xab66347c3c444b72e,35,58),(0x84f186a9342585aca,35,62),(0x35b080bd24d202a6,35,63),(0x85430a53f87959536,36,46),(0x150466b4e2a3d15c62,36,54),(0x14690590c194e3099a,36,63),(0x5e0dc18582c68eeee,36,64),(0x65ca0837faf7d09,39,44),(0x6015d64e0324ddab,39,53),(0x4741048c8ed4cc20,39,54),(0x1855854fdb2dae42,39,57),(0xbcb7af795c78600,39,59),(0x57b73b7fa231ead1,39,63),(0x1c3d30e1cb2945749,44,58),(0x12a7de61baf1ec972,44,61),(0x2c4d95a6414610ee,44,63),(0x13805bac746f6e4b3,45,56),(0x9e355405660325c74,45,61),(0x494dd0f462b4f3fbb,46,46),(0x31e5b76141092429b,46,48),(0x8e56201168b6ead37,46,51),(0x2a528ae013e8b2596,46,66),(0x13291fd408aa9c18e,51,66),(0x9e62ec9ddb7f5767f,53,53),(0x30cdfcad5ca4d9428,53,58),(0x599fde371c57eca77,53,63),(0x10738a27c27e174b9,53,65),(0x483cbf5b8d06e7db4,54,58),(0x32f23e92902b6c78,54,60),(0x2e32885c982357011,54,65),(0x7f30104073092063,56,56),(0x6a4bc9d91847955d9,56,64),(0x18a4093a4d852a2d3,56,66),(0xe686639f5ac95c96,57,57),(0x11d3cb9a0e92b509a,57,63),(0x26f02f7102e71d672,58,58),(0xfbaf72104e7abeea,58,63),(0x2039d6d9dfd8da242,60,63),(0x5c168b3dedf1f4d3d,62,65)]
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
theorem conclusion : AffineWireTree.Solves t13266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13266

namespace W113Vega13.C00.N13267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x11570b233143faf474b11558,0x110101012001,[.raw 2 0x35dddfd 12 0x1410130012e022308014202]⟩,⟨2,0x60f2292d975c5332ae40a72c,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0xc5d9bf6ba1315d64951318e8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0xde247ae394eeaadce7af2a50,0x112101010001,[.raw 2 0x35dddfd 17 0x53805350533061d0218020f0f0d014202]⟩,⟨2,0x65acaa7d8e7bd2f79afd3bea,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0xadd90d88e4c6e75716785de,0x11021000011,[.raw 2 0x3d7dff5 25 0x140020a420f3a0539053705340533142c14240210080f2315]⟩,⟨2,0x31b88321d90607f46144d698,0x11012000011,[.raw 2 0x3d77ff5 23 0x140020a42053705350a330f2e142c041a021304101913]⟩,⟨2,0xcf7556fccd27ce244c0d2cac,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x4bbf761f57dfed7703803ea8,0x1002010101110,[.raw 2 0x1ff7757 17 0x14202053805350533061d0218020f0f0d]⟩,⟨2,0x410f50dd5bb0127b9f568910,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x55454c1a044dd541260f7360,0x110121010001,[.raw 2 0x35dddfd 14 0x141013b0134012e012d0a014202]⟩,⟨2,0xf16da8afd1bef3c59a6eac9e,0x1010210101100,[.raw 2 0x1df775f 16 0x1390130012e0223080141013f013106]⟩,⟨2,0x49cabc525bbad884f0b5024,0x21011000011,[.raw 2 0x3f75ff5 12 0x14002013e0131012e022208]⟩,⟨2,0x5226f2ad909ded8ed6af0ce8,0x12011000011,[.raw 2 0x3df5ff5 16 0x1400201420141013e0131012e02220c]⟩,⟨2,0xbdcf873e13d5cf8c596fad16,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x34a4a01576a0dfeec8517c5a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x303e64c09d56a72e2b8a68de,0x101021010011,[.raw 2 0x377ddf5 16 0x140013a012c0601390130012e022308]⟩,⟨2,0x64a8440996e7d6e06e4ef2ce,0x1001010100112,[.raw 2 0x1f777d7 12 0x1310201410130012e022308]⟩,⟨2,0x223a3096e87b514544811a7a,0x1001102111000,[.raw 2 0x1f5f57f 23 0x2342413c05393c351e30412e01270a180c137d13012d02]⟩,⟨2,0x16afdb46fa5ffca1eb94f1f2,0x110121001100,[.raw 2 0x35ddf5f 18 0x14201380130012e012c0a013b013a013506]⟩,⟨2,0x48a731d64f22d876a8e84996,0x110110201100,[.raw 2 0x35d7f5f 20 0x14201380130012e012c02220c013f0135013106]⟩,⟨2,0x1dd68f283cdddff976c7e568,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d022342413c05393c351e30412e01270a180c137d13]⟩,⟨2,0xc7a67cf1003c9f3b8a3ab90,0x110112001110,[.raw 2 0x35d7f57 30 0x1942503f053e053b0f390a380a2e412d052c0227201f1618019619013502]⟩,⟨2,0x1be62a28c8f61e6d901f6800,0x1001002110001,[.raw 2 0x1f7f5fd 30 0x135021942503f053e053b0f390a380a2e412d052c0227201f1618019619]⟩,⟨2,0x9ac3ab33352eddadd7b575a,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x135020a4205410a3b0a3a0538053014220620021f041e021d06102319]⟩,⟨2,0x1539136d3cba2c55100de858,0x1001001110002,[.raw 2 0x1f7d5ff 27 0x1350205420f41053e0a3a0538053319300a2d1422022108102817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13267.length) := [(0x4be6f9b6bb7aae68ef06e81e,13,51),(0x6391235531fab15dd9afbc0c,13,58),(0x127a5f15b39a7fe1b6b6e9408,13,66),(0x104217c8abd55dd6aedb31d90,14,61),(0x7aab6709f5c741a813404330,15,36),(0x27b863fec41f98c93d5583ca,15,51),(0xba8595917eabc07d6c7f909a,15,56),(0x7424f15c832d3ec951d1d012,16,45),(0x9024ac4b4f31288f9e6052a6,17,44),(0x9cec326a7efeba25f50cf0ca,17,53),(0x7c54210737ba961965df8a0e,18,44),(0xff997d40cdae96f69b8b7192,19,53),(0x3027a4096179536ff74265a4,19,58),(0x12b3ff4cfd57942a63d471c4c,20,57),(0x4dcb4bd6bdacea011ae5e0894,22,36),(0x16b0c5676f8e3977f85845f8,22,45),(0x18728a1ff2f0bfb47dac9bda,22,55),(0x212e375884768d6a64d0e9f64,22,56),(0x11d64dc3c459424e23b47cc20,22,58),(0x3c43ebe82ab53fd21f7d8c90,23,34),(0x1bae059f0f8a9cb869f22d2bc,23,35),(0x19943285150976e920b270100,23,46),(0xf0fe52a7f8ac8124b2dd998c,24,35),(0x993fc5994a10e5340f0c7702,24,53),(0x162d5dde27bb3cb9b97aba9c8,24,57),(0x13b1c4a87c446bac96254800,24,60),(0x2cffba7ff8626323ff392cac,24,66),(0xc6fede86c18fb156ee7a80f0,25,34),(0x7dee88cc34784c01e9769490,25,53),(0x4cf0676d9840ee7b595f37e84,26,35),(0x12afbacd433df9db39b9cb94c,26,58),(0x1885a21a83b2fb2c65feb20b2,26,66),(0x16e662b2bd0af1e796350a76,28,56),(0x1864768d72bb3d3f13bab725c,29,44),(0x33cb8c9b6ce64e3c40538dfe8,29,65),(0x23834f7ee6df8329d484fbfb8,31,34),(0x9178e35ae5ad19b9ecd74498,31,46),(0xc66b83d9c60b29f167355ad2,32,46),(0x67be327f09caaaa92a2bbc34,32,57),(0x3e06203bef60726f4997e3d16,32,65),(0x4e670c55e2669431f4a4d02a4,33,46),(0x6d71a4c267e3dd94d4eeb276,33,56),(0xed358ad719b42ee33e4d3c0a,34,38),(0x5aa1f1f265c856f100bad13a,35,58),(0x460aa4563014ea8eb0933550,36,38),(0x40129f9c7231f5ab8ad309db,38,46),(0x15d9905361aa5a905e1fa85b,38,56),(0x9419af13f5fa1d0fe280082,38,57),(0x574228f6d7723bd122b4ed1c,38,66),(0x5362a6722870f9ee82ed1e2,39,46),(0x32bd09d3b922ebae367f61fa,39,53),(0x268557d438df7355c52fe955,39,59),(0x4bea44d5a34c3c34a9b3321,39,62),(0xdd62dceb07472e614dd6d1a,39,64),(0x4ba497676ea5fe5ce0db6894,40,46),(0x2e6aae0185fc527439033974,40,56),(0xf01c8619a85fbd55fc4c82c,40,59),(0x289553c711f11aeb4eb4fee1,41,56),(0x26b5e310f06420fd7f6c9595,41,65),(0x5d38430df5d0cc9241896893,42,45),(0x3c8a3ee4573311933ce118fa,42,46),(0x6c03896696ea09927b7da08cd,45,51),(0xc76518716734b3839aaf9361,51,59),(0x179ba49bc31c1ef0c18031618,53,58),(0x12472ea44a50d58e9622b758c,58,58),(0x4eb6ae5cd825999485910a313,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13267

namespace W113Vega13.C00.N13269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x142e3eef8764b9e8517e528,0x110101020001,[.raw 2 0x35ddffd 10 0x14202013f0136013106]⟩,⟨2,0x28b548af59c777f6c56dda2,0x120101010001,[.raw 2 0x37dddfd 8 0x142020141020904]⟩,⟨2,0x12e1152c646f69668a3c422,0x11012000011,[.raw 2 0x3d77ff5 25 0x1400214410a3a053705350a33052e142c1424021308112315]⟩,⟨2,0x4b42deb3fa191b875a38fe,0x11021000011,[.raw 2 0x3d7dff5 27 0x1400205410f3a0539053705340533142c0a2402180410040f1e17]⟩,⟨2,0x21fcd6ca66534ab82e371c,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0xd28043bf09f61b8b80a526,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x1e74b19a718c8dbb995bdbc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x104dad336e488ff9519b84,0x110101021100,[.raw 2 0x35ddf5f 10 0x13e02013b013a013506]⟩,⟨2,0xba7d041e3459d94542602,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x3e24a0f4901435fb04670c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0131012e06]⟩,⟨2,0xeb86e61043b68abc07db46,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x64547d6085a0e06a6a9b94,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013f0139013506]⟩,⟨2,0x484e4ff3639b123696f762,0x1100120111100,[.raw 2 0x17df55f 27 0x5410f3a0539053705340533142c0a2402180410040f1e17014002]⟩,⟨2,0xe1eda357c6413f915bb82,0x21011000011,[.raw 2 0x3f75ff5 12 0x14002013e0131012e022208]⟩,⟨2,0x14d09b603d469610d803b96,0x101101210001,[.raw 2 0x375ddfd 27 0x53c0a3805340531052f0f2c0a22021f041d021302121917014102]⟩,⟨2,0xa178d12817efcd8a7689b8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,0x35f7c799b601f8672b18be,0x110210001111,[.raw 2 0x35f7f55 12 0x130020b04013f0139013506]⟩,⟨2,0x870c81f40f07ed7ec9b6,0x10110201110,[.raw 2 0x3dd7f57 32 0x3241143f2d3c3c3b053a05380f3655300a2c012750220c1e01b4190135020b04]⟩,⟨2,0x6dba8c7e97d3b8add78966,0x1010010201110,[.raw 2 0x1df7f57 27 0x14102053c0a3805340531052f0f2c0a22021f041d021302121917]⟩,⟨2,0x115a49ff21f89c545fdafc4,0x110110201110,[.raw 2 0x35d7f57 29 0x53f0a3b143a05381430052d0a2c012732220620041e02103219013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13269.length) := [(0x104c481f33ef003db11d13c,14,14),(0x627061c2aeab5b789120e,14,39),(0x16ab548d1c2fc197e6a11ec,14,44),(0x3923c0a8871c231af1929b2,14,58),(0x56ad7390537a65254f1e96,14,61),(0x659710a4271dfea254b40,15,58),(0x424a7e25cf6f306d12db6ea,16,63),(0x1cf1560db58622ba1686c2c,16,65),(0x2cbe51329dd7745194fb3ae,17,44),(0x31b30fb3fdd5f8cbb0b2688,18,35),(0x18d797222c15ad0112e60e,18,46),(0x5e724890cdadca864718fc,18,53),(0x3345df382e9dd58914d069a,22,44),(0x147a05315983fffab9621b4,22,46),(0xa728f07bb4ced94d7ba7b4,22,56),(0x58419228d94e1e9b973ea6c,24,35),(0x294798c8174fd64cc83a52e,25,53),(0x1c51b4b02c8622d8f1a356c,26,35),(0x31f0a849058387a96c63e2c,26,58),(0xb317ced546630cff064ec2,27,58),(0x5e267901fee7895ad6c0a44,28,35),(0x6ba70c5a2f20674ef393fe,28,46),(0x1b412eb1f485cd543b7bf98,28,56),(0x1d9e694ffcf1e35a4bc1ace,28,58),(0x616c21f0246c687accded08,29,36),(0x18ba776191855e690ad91e,29,39),(0x84f2f7eec17e5f7ec7dd5d8,29,44),(0x1a7304b4d4b3f8105152f16,29,46),(0xd5bcb420defc97151c961c,29,56),(0x1649069f7a4e9c0a7d10968,29,63),(0x169bcb0c873347dc86df004,31,65),(0x7f2e3a2f3f82272969b6b6,32,58),(0x3d9c4874c65860fd0a90240,33,35),(0x1f81cce668abda911fec2cc,33,46),(0x97d887c812be66645da74e,33,56),(0x321acb2d3f018c87b15d50c,33,58),(0x6c525335bfdd15ed1a4900,35,40),(0x7ad83bd86dd74f8e8ff982,35,47),(0x8016ecf83aac2a13e6bdec0,35,51),(0x106f2331809ce39265110ae,36,54),(0x176316be47e9a2c2470ec1c6,36,62),(0x115f61c7c4bb3186a66dce,39,53),(0x8284715c4221ea57617e55,39,57),(0x44fd398b008f573015914,39,64),(0x5739890f8c81c064e47838,39,65),(0x271e0d469bfc0470399a45,40,58),(0x56ffb5d863a48b12c0325,42,58),(0x63ef647e3da649d93986a7,42,65),(0xc7e26b5a1b28c6064cd346,43,46),(0x935be4f1b4d60e1b8ee96ac,44,51),(0x2a892835449e949512c615d,44,58),(0x17d20051b4dbcf6260614eb,45,51),(0xbd601ec3ec8d5186d4b86b,45,58),(0xa78dbd852b5cb6777a5624f,45,61),(0x12473c10bcce829b8074183,46,46),(0x57a07120e4ebacf467c1611,46,47),(0x9285e079f477400d1d2fdb6,46,51),(0x3d8a0f3b7c1c563a656095a,46,60),(0x1d4e7df51236de0f070786b,47,55),(0x59dd2f715b824f3155f70e,47,56),(0x747440655920d27a34b1e2,47,63),(0xcd800b75766f13782a499d9,48,56),(0x10ceb6948bf61fa8e6fc69bb,48,65),(0x8cc594a49df21f4789ed4c,51,55),(0x311e755182fa6ba727bbedb,51,56),(0x10db80a2f7195cdd3a08c07,51,65),(0x3a00119e23f288d073623dc,53,55),(0x667c63f4fd234ec8ac91ad,56,56),(0x5cb8931009051f894c60967,56,64),(0x4ff05719bd1836bc858fa8,57,63),(0x3e52aa6a7a4075e04a3e4a3,60,60),(0x6bae55c176fc046dca99030,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13269

namespace W113Vega13.C00.N13270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5858d4432501fe83eea224,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0xf5b23fae8859811f97acca,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x384da3d4d83d20e3a20c98,0x1001210111000,[.raw 2 0x1f7757f 10 0x13f0139013406013d02]⟩,⟨2,0xcd82e0feb1ac84920630de,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x12496d1ba72f925591997de,0x112101010001,[.raw 2 0x35dddfd 17 0x53805350533061d0218020f0f0d014202]⟩,⟨2,0x23cf6da32d5df08a213c00,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5b0db847dbf887969ce2ee,0x11021000011,[.raw 2 0x3d7dff5 27 0x1400205410f3a0539053705340533142c0a2402180410040f1e17]⟩,⟨2,0x9c87fd4ebafcde0d32a224,0x11012000011,[.raw 2 0x3d77ff5 23 0x140020a42053705350a330f2e142c041a021304101913]⟩,⟨2,0x6222de00cb6122da05fd1a,0x1002010101110,[.raw 2 0x1ff7757 17 0x14202053805350533061d0218020f0f0d]⟩,⟨2,0x62628f6558d3dfd37bffd4,0x1010010201110,[.raw 2 0x1df7f57 27 0x14102053c0a3805340531052f0f2c0a22021f041d021302121917]⟩,⟨2,0x951b626f96415c065e0cfa,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0x22be7423f1fb909ac27c80,0x1001102111000,[.raw 2 0x1f5f57f 23 0x2342413c05393c351e30412e01270a180c137d13012d02]⟩,⟨2,0x47f7f588afbbdd4b8da4be,0x21011000011,[.raw 2 0x3f75ff5 12 0x14002013e0131012e022208]⟩,⟨2,0x699e922f1cc2f08bc2ae5a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x71e3d5cdb8779a09f8eed6,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0x5d5b84b37da9df0258281e,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x4b5cf8e2da1bd400154754,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d022342413c05393c351e30412e01270a180c137d13]⟩,⟨2,0x896817b3984b8db81a623a,0x1010120101100,[.raw 2 0x1ddf75f 21 0x141013b013901340133012e020d0140013a012c06]⟩,⟨2,0xbfaf88a5e2ab219885e42c,0x110110201100,[.raw 2 0x35d7f5f 20 0x14201380130012e012c02220c013f0135013106]⟩,⟨2,0x1fb0f9485285e43273f91c,0x110110001112,[.raw 2 0x35d7f57 27 0x542053e0a3d193a0f380a3328300f2c1422021d08103717013502]⟩,⟨2,0xb05eccc630d526ba05e6a,0x110112001110,[.raw 2 0x35d7f57 30 0x14420541553f053e14390a38052e412d052c0227201f1618019619013502]⟩,⟨2,0x1287d727b910530807780c,0x1001002110001,[.raw 2 0x1f7f5fd 30 0x1350214420541553f053e14390a38052e412d052c0227201f1618019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13270.length) := [(0x13a80dfadb91ad2dc71e95a,13,58),(0x26e143f46295fbd61b3eb54,13,66),(0x1fa64e0ee6b6d1dfbf9aac,14,58),(0x32ee07bd66994f84e6d5390,14,61),(0x26b56d31437d199bfe73980,15,34),(0x665d09aed096049e71f306,15,51),(0xfeea78d13bb45f0d5465ec,15,56),(0xb7859db7f1ea6040499d86,16,48),(0x1aaa6ad890df8a44d5b4696,16,51),(0xdb89caa7274dd39466a3fa,16,62),(0xc6cb662ea9db52f3bc0582,17,44),(0x65c8785429068240c45c88,17,46),(0x4bf02551e7a4907df37152,17,53),(0x2aeda7baa0e55431f9dbc6,18,46),(0x73180a4b4475a848a14ccc,19,53),(0x8984fd146a344717af07720,22,36),(0x188c88f8252558d5c7f2b14,22,56),(0x261720b37b7bc1efeec7cc4,22,58),(0x21c7aa4c187755b7c807888,23,46),(0xd453a9aac2a70cda4e24d8,23,53),(0x1f0f48862ac8b8d6338b0d0,24,34),(0xd11f33b56c92a8fcbdeb0a,24,60),(0xf374173fedc84812e6feea,25,53),(0x29c556653634f2832a3bdc0,25,66),(0x1161ebfec378ede12ce8bbc,26,34),(0x9f3555660389e047d773ba,26,53),(0xeb41b38db51fd14d17969a,26,56),(0x76e450b2c9f3735e65f566,26,58),(0x2184ff7d3ada1dd48c3947a,26,66),(0x132c720b9c0b02ac4d5428a,27,56),(0x109a9ea776a65c9c72e9006,28,56),(0x57c6388ef8fc116aec8fbcc,29,36),(0x34f94de78ab0f469268ad5e,29,44),(0x5d107d6f2ae2bd2b9b4e2a,29,46),(0x193fbac19532c407b62776c,29,57),(0x1bea11848d191ad8b996e1c,29,58),(0x156b5f54f8c9bd61246ab64,31,34),(0x1f4befe6f4bb5c76e818db4,31,65),(0x1c341ffa64503842917ebc8,32,46),(0x112f8d854dbf44bbebf0d88,32,51),(0x65356ce1ca83422baa83f0,33,36),(0x35d9ff466b749038d8ecd70,33,46),(0xa1a2f7fbcdf9533567d0f0,34,38),(0xf02b1c1d067ee491ba796,34,40),(0x2e05ac65fe574b849747a9c,34,55),(0x1e6dff3e88a7ef9ce8e5d6,38,46),(0x10390022b7877827ac81c2,39,46),(0x1ed596828b00dbaa1073e4,39,53),(0x32e91e698f5aad959a7a8d,39,57),(0x1ab2ee23ba42cf3797d901,39,59),(0x1337fdc4bc631156e8aff,39,62),(0xbc00ca5362cc3bd12f0a,39,64),(0x5ffcb02c9c931909c865a,39,65),(0x2d7af9f024deea5871b138,40,56),(0x312fc64e10686c0d5b0fd5,41,46),(0x26f631e486c4f311d2f683,41,56),(0x237708349196547025900b3,44,47),(0xb913a7bbdc2bce7cc4103e,44,51),(0x29b51638b618e5a8afb0984,45,51),(0xeb4c7e4462ea7192213ed6,46,46),(0x394de92ccb018239986097e,53,58),(0x289391a6af9e9821b05f64d,53,60),(0x52240a82e335929361e2f1,53,63),(0x9163e4b7f9ce5106bbd3302,54,66),(0x17d621d6bdaff4ecab9a250,57,59),(0x56df0e4edf6248f6eee33c,57,63),(0x18ba3f1b3accc9922d901dd,58,58),(0x228759c1207b6a39beb23,60,65),(0x1a5225f40f453504615df0,61,61),(0x744ccab55cc3dd2ccae2622,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13270

namespace W113Vega13.C00.N13272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1877dd830e996a7f307641e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x54528bc11e4ad24707c3444,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0xf9395b2cad2bbf749dc024,0x2101001010011,[.raw 2 0x377ddf5 12 0x14002013f013b012e020308]⟩,⟨2,0x1cded39df7d4ecf3acbea22,0x1101002010011,[.raw 2 0x177fdf5 29 0x140020f3c413b05382d370a3628330a2e052c01271424322302203c19]⟩,⟨2,0x5542b2f39fd50bee2812272,0x1101001010021,[.raw 2 0x177ddfd 8 0x14002013b020304]⟩,⟨2,0x30049dea2ac42ff2116e976,0x1101001010012,[.raw 2 0x177ddf7 10 0x14002013b0134013306]⟩,⟨2,0x2b92166538b2e5bbac8eefa,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x137fd8b1b0962a332249c78,0x110201011011,[.raw 2 0x35fdd75 27 0x540053c053a0a300a2e14241e230221021f061d0a031917013902]⟩,⟨2,0xc134d5a3ab02dfc1a6231c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2da9e229bfcf4bbb8acb30,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x1127f31b552f63c3c96dea6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x2687a8de51ef632344a5878,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x480942c55f4f10635099280,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0x218572829b6d66ec7bf34b4,0x2010110101100,[.raw 2 0x3dd775f 12 0x13f013b012e020308014002]⟩,⟨2,0x412ec605252b48fa69a8cec,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0x1ec97f67f7e0114879c85a,0x1110010200111,[.raw 2 0x15f7fd5 27 0xf400a3f053b05350a2e192d0a24282204160410020f1e17013c02]⟩,⟨2,0x3d415b5f8e5e5333c2b36a,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013b020b020306]⟩,⟨2,0x1c71aa3e7b970cb4e65e72,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13f013d013b013a012e0a013c02]⟩,⟨2,0x979e71ed71cfb3975ec50c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xfc0c3324a8694bace79056,0x110110201110,[.raw 2 0x35d7f57 10 0x13b020b020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13272.length) := [(0x12612f94b1401aea9f67f322,13,63),(0x1828e86d98a8e59bb1af82e,14,64),(0x139405b1e9528b8c1c455be,15,46),(0xf1e37d815de9fa329a9ef0,16,48),(0x1bc3db8d12f99afbe184266,16,55),(0x7455b655e2fb48274c04b1c,16,58),(0x4e3151b7185fbeae5d4d72c,18,59),(0x5a7e88e4c40d3eb313b7fa8,20,43),(0x49a40b888222ede7b9adef2,20,46),(0xb7c997a93724c21fa1551ee,20,57),(0x7400ea77a4e953290972cd2,20,63),(0x35facb8ee46b661510a4500,22,24),(0x78e111a16790571eb374080,22,48),(0x1a55504d78bb8c64e191c8a,22,55),(0x27e753e537f0eb3a7032daa,22,58),(0x81e4a6d1d4916976b5322a,22,63),(0xbaf3e8aba370e0ce61de310,24,53),(0x500d8f6dc9e1a9c9f038576,24,54),(0x499647cc161f8d310fe4f74,24,63),(0x10ecb581877ad24370100d12,25,56),(0x609b69b497e9b6f832ae074,25,58),(0xa27ba28cd8907c9e05eab4c,25,64),(0x24d0ba5c6d074aeeacddb38,26,46),(0x2cfd49022bd90b0ac11f9cc,26,56),(0x33f0682a07b8bba88db4b96,26,58),(0x216fa7c1e5e487565bc3232,27,64),(0x73ade08ebabb3c1c62128ec,29,43),(0x24e370ae6ffa0fa95081c5a,29,51),(0x38cf13217dbaf60abcbad24,29,53),(0xce28651ea6d72c63c1116ee,29,55),(0x19dfe53d51b8eb8a3042104,29,57),(0x19d80c6f6e18b48c932e0d6,29,64),(0xeca5a94c71ec8850ce12dca,30,56),(0x37cefb3bae78f887ed56928,30,58),(0x1355724263805e764ab6e3e,31,56),(0x291072a2de3e02e98239baa,31,58),(0x6391243fed0b94712bfc648,32,44),(0xdc80044248dd7cfdea2f9ca,32,56),(0x42d64f7eabcce2c2c335c0,32,60),(0x19d332225a301dfea242ef2,32,62),(0xee9445b99647aa336d853f8,33,46),(0x10fa1da29c8f7c24b342612,33,64),(0x271641e923a576b71dcf22e,34,38),(0xbcd6f9bf8c4adb2aaa4c8,34,40),(0x40feabbbe0638f75b7cde7e,35,39),(0x481a0c0bb5751db70c1e78,35,40),(0x221ee5bb66692f23f7027f8,38,46),(0x1762302ce5121411e26ca71,38,60),(0x621a5a34a970e25011f85a,38,63),(0x19dbfc9bbee864a17a275ac,39,48),(0x49cf508361c126dff25ff6,39,54),(0x3978b148f18862614326b1a,39,59),(0xb54b853108007df29ccb86,39,60),(0x1cd3c436993ede308c3dfb9,39,64),(0x694cbd68acb0b8c134359e,40,48),(0x6c2d29b51f21cd475c39b,40,56),(0x14476f5c5398d7dedc592a,41,46),(0x6a599400eeb705e3ceb651,41,60),(0x1b8f4974b0793bd5cee2ca,41,63),(0x20a956c721106f1451a4e0b,42,48),(0xb4a58ee0d672227883c8ce,42,56),(0x41db443725b34028d42a36,42,64),(0x348e0d40c70637865e58fdf,43,43),(0x27bf35d13e9ffc293b53165,43,47),(0x11757b7be93ba505703012f0,44,44),(0x843d2d999a85e8666943fbf,45,51),(0x9df207dc7383f3536cbea31,51,59),(0xa8d23550494b197a4372f3f,52,52),(0x6e9a9618b6be0436b77fee9,53,57),(0x30a1bd537f20de7b5717d70,58,58),(0x42efecba2be115b8a09e368,59,63),(0xbbba1d99b210041e632a551,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13272

namespace W113Vega13.C00.N13275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,14995,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020141022404]⟩,⟨2,3178,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,53526,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x32216,0x110101020011,[.raw 2 0x35ddff5 8 0x141022404013602]⟩,⟨2,84434,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,12202,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,0x24c2f,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,43623,0x1121001010011,[.raw 2 0x177ddf5 10 0x1410131012e06014002]⟩,⟨2,0x229a5,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,31482,0x121001010011,[.raw 2 0x377ddf5 36 0x14102028942028e40783f01963923334b304b2f028e2e032a50240e170e151c0f05851b]⟩,⟨2,0x1bb19,0x10110201100,[.raw 2 0x3dd7f5f 10 0x140020135020b020106]⟩,⟨2,7445,0x101101210001,[.raw 2 0x375ddfd 25 0x53f053c053805340a2c0a22021f041d021302121415014202]⟩,⟨2,0x1c643,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,2716,0x1020010101110,[.raw 2 0x1ff7757 31 0x142020a4001823f7d3e1e3805370535142f0f2e0a2c0428721d040f02a219]⟩,⟨2,19034,0x1010010201110,[.raw 2 0x1df7f57 25 0x14202053f053c053805340a2c0a22021f041d021302121415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13275.length) := [(2101,0,0),(5150,0,1),(4839,0,2),(3939,0,3),(4496,0,4),(4464,0,5),(4889,0,6),(4474,0,7),(4518,0,8),(4816,0,9),(4479,0,10),(4881,0,11),(5009,0,12),(2271,1,1),(4747,1,2),(4877,1,3),(4334,1,4),(4522,1,5),(4221,1,6),(5118,1,7),(4594,1,8),(4172,1,9),(4621,1,10),(4755,1,11),(3505,1,12),(2407,2,2),(4544,2,3),(4355,2,4),(4515,2,5),(4472,2,6),(4899,2,7),(4543,2,8),(4393,2,9),(4594,2,10),(4752,2,11),(4030,2,12),(2070,3,3),(4773,3,4),(4617,3,5),(4938,3,6),(4143,3,7),(4573,3,8),(4975,3,9),(4536,3,10),(4538,3,11),(5610,3,12),(0x20ec7,3,46),(2451,4,4),(4593,4,5),(4859,4,6),(4186,4,7),(4573,4,8),(4648,4,9),(4545,4,10),(4229,4,11),(5279,4,12),(2348,5,5),(4453,5,6),(4610,5,7),(4629,5,8),(4723,5,9),(4615,5,10),(4603,5,11),(4603,5,12),(2432,6,6),(4355,6,7),(4571,6,8),(4331,6,9),(4522,6,10),(4104,6,11),(4910,6,12),(2482,7,7),(4538,7,8),(4714,7,9),(4599,7,10),(5129,7,11),(4039,7,12),(2304,8,8),(4635,8,9),(4613,8,10),(4633,8,11),(4613,8,12),(2237,9,9),(4653,9,10),(4443,9,11),(4283,9,12),(2301,10,10),(4654,10,11),(4550,10,12),(2552,11,11),(3438,11,12),(2684,12,12),(0x560b1,12,58),(83752,14,58),(0x6bd67,24,35),(0x25e77,26,46),(0x2444d,29,35),(0x17f062,34,35),(62019,34,44),(0x15804e,34,46),(0x30a23,34,51),(0x74561,34,55),(0xddd68,34,60),(0x4230f,34,66),(0xc5111,35,46),(0x254842,35,57),(0x206340,35,60),(0xc8036,35,62),(3702,36,39),(0x2ea11,36,56),(0xb21fd,36,65),(0x268608,36,66),(3865,39,44),(86,39,48),(14737,39,53),(9976,39,58),(4579,43,53),(0x9385e,43,56),(0x92fda,43,66),(0xd0947,44,46),(0x86be9,44,51),(0x970f1,44,58),(0x11ca38,44,63),(0x3691e,45,56),(0x47c28,45,58),(0xcf744,45,63),(0x22edb,46,47),(0xb3972,46,48),(0x4b22e,46,51),(0x287af,46,54),(41328,46,58),(0x976c0,46,60),(0x153497,46,62),(0x62357,48,56),(98170,51,51),(1047,51,62),(0x1d31b,51,66),(0xaa894,53,53),(0x3fca2,53,56),(0x22030b,53,58),(0x84c5a,53,66),(0x3d989,54,63),(0x44d43,55,58),(0x8dbf0,55,63),(0x38346,56,61),(0xb87bd,56,65),(0x104978,56,66),(0xb8757,57,63),(0x11f707,58,58),(0x78e0e,58,61),(0xdd9c4,58,63),(0x21b537,58,66),(0x50c6c,59,63),(0x3ee9a,60,60),(0xe5dc2,61,65),(0x1ca1d7,61,66),(0x157acc,62,63),(0x10163f,63,66),(0x125103,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(479,![24,-36,-15,40,4,7,-19,9,5,-15,5,-14,-30]),(32142,![1,2,-4,0,-2,0,4,1,0,0,0,-3,0]),(0x1e333,![1,3,0,0,0,1,2,-1,-4,-1,2,3,-4]),(23996,![3,0,2,-3,-4,-3,-2,3,0,1,2,-1,-1]),(8875,![0,4,3,-4,0,-2,4,-1,-1,-1,-1,0,3]),(494,![3,40,28,-35,0,-24,40,-8,-13,-10,-11,-2,31]),(746,![2,24,16,-18,-20,-1,-15,23,-1,0,2,30,-40]),(53,![32,-38,38,-39,-39,34,-34,35,-27,34,-34,-40,32])]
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
theorem conclusion : AffineWireTree.Solves t13275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13275

namespace W113Vega13.C00.N13276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x476fc44,0x110101020011,[.raw 2 0x35ddff5 8 0x141022404013602]⟩,⟨2,0xaeb549,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020141022404]⟩,⟨2,0x1feb16a,0x1101201010011,[.raw 2 0x177ddf5 12 0x1420131012e020108014002]⟩,⟨2,0x7d3037f,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,0x8fa69d9,0x110101011002,[.raw 2 0x35ddd7f 12 0x1420130012e022308013102]⟩,⟨2,0x23ad2e6,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x40f27dc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0xc0f70b,0x1121001010011,[.raw 2 0x177ddf5 10 0x1410131012e06014002]⟩,⟨2,0x2f91410,0x121001010011,[.raw 2 0x377ddf5 10 0x1410201400131012e06]⟩,⟨2,0x1068f4b,0x10210101100,[.raw 2 0x3df775f 12 0x1400201420131012e020108]⟩,⟨2,0x7b248ea,0x10110201100,[.raw 2 0x3dd7f5f 10 0x140020135020b020106]⟩,⟨2,0x397a15d,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0131012e06]⟩,⟨2,0x3153857,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x702f8bd,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩,⟨2,0x33c492d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13276.length) := [(0x327ea,0,0),(0x651a1,0,1),(0x65591,0,2),(0x652c5,0,3),(0x6520d,0,4),(0x6514a,0,5),(0x653f2,0,6),(0x65317,0,7),(0x6510f,0,8),(0x65437,0,9),(0x651b7,0,10),(0x65049,0,11),(0x6555f,0,12),(0x328ad,1,1),(0x64e54,1,2),(0x6513a,1,3),(0x65386,1,4),(0x653fb,1,5),(0x6521f,1,6),(0x6528e,1,7),(0x6540c,1,8),(0x65388,1,9),(0x65100,1,10),(0x64f24,1,11),(0x65420,1,12),(0x199747ad,1,53),(0x241ee7bd,1,56),(0x89f2d8d0,1,58),(0x22ac664,1,63),(0x32691,2,2),(0x65572,2,3),(0x65296,2,4),(0x6538b,2,5),(0x64f71,2,6),(0x653f8,2,7),(0x653bc,2,8),(0x65176,2,9),(0x653a6,2,10),(0x65064,2,11),(0x64ce2,2,12),(0x32a3a,3,3),(0x6529e,3,4),(0x65195,3,5),(0x65286,3,6),(0x6515c,3,7),(0x65187,3,8),(0x65248,3,9),(0x6521e,3,10),(0x6545a,3,11),(0x64f78,3,12),(0x10e0dd79b,3,34),(0x15794d27,3,35),(0x11e63d5b,3,44),(0x150ef23ca,3,46),(0x1e81659d,3,58),(0x3522c84,3,59),(0x32985,4,4),(0x654a7,4,5),(0x64fcf,4,6),(0x65190,4,7),(0x65486,4,8),(0x65062,4,9),(0x650c2,4,10),(0x65530,4,11),(0x651c6,4,12),(0x329b2,5,5),(0x65298,5,6),(0x64fc5,5,7),(0x65353,5,8),(0x652d5,5,9),(0x64f49,5,10),(0x65479,5,11),(0x65243,5,12),(0x3280e,6,6),(0x65507,6,7),(0x652a5,6,8),(0x64fef,6,9),(0x655f3,6,10),(0x65173,6,11),(0x65355,6,12),(0x328fd,7,7),(0x65026,7,8),(0x65310,7,9),(0x653f8,7,10),(0x65266,7,11),(0x65238,7,12),(0x329b3,8,8),(0x652da,8,9),(0x64f3e,8,10),(0x6548e,8,11),(0x6523e,8,12),(0x32776,9,9),(0x6550c,9,10),(0x654c4,9,11),(0x65246,9,12),(0x32a2e,10,10),(0x64ea2,10,11),(0x65448,10,12),(0x3273f,11,11),(0x6528e,11,12),(0x327eb,12,12),(0x16962d56,12,58),(0x546d363,14,56),(0xcbcf6ea,17,46),(0xf75d82,17,58),(0xb742c18,24,46),(0x2fa6e48,25,53),(0x31eb5b,26,58),(0x1ba38906,34,35),(0x8f7b2cd2,34,46),(0xb473186,34,55),(0x652c63c7,34,60),(0x1fa1555,35,39),(0x38e6c49d,35,44),(0x19cba361,35,48),(0x406e769e,35,49),(0x3d12e226,35,54),(0x6047fee9,35,57),(0x861e4045,35,58),(0x374b1b41,35,59),(0x2f067c15,35,60),(0x1215c638,35,64),(0x424bcc,39,45),(0x3056e6,39,48),(0x1e787e5,39,53),(0x387a09,39,55),(0x28efac2,39,59),(0x9a2069,39,63),(0x1bf83a3,39,65),(0xdcc16,43,56),(0x114bfb7d,44,46),(0x17b7b071,44,51),(0x943d2c8,44,53),(0x1a203c6,44,58),(0x94f56a9,44,63),(0xed89f17,45,56),(0xad17518,45,58),(0xef74857,45,63),(0x1925e86d,46,47),(0x1994f6e3,46,51),(0x1a03826c,46,60),(0xabe4996,46,63),(0x37b0c59e,49,58),(0x1653049c,51,59),(0xf3f9753,51,65),(0x2b8c13a8,53,53),(0x2b2e291e,53,58),(0x2c25b80,53,60),(0xdbf6d1f,53,65),(0x66d450b,54,58),(0x4b27cb94,54,63),(0x2aad0c6b,54,66),(0x127d882b,55,58),(0xcef1af,56,61),(0x2b82c583,59,63),(0x17e2daeb,60,60),(0x13442447,63,65),(0x1a59407f,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c4c808,![2,-3,-4,3,-1,1,-3,2,1,-2,2,-1,-3]),(0x2929e,![23,-27,-40,26,-8,13,-32,21,13,-17,18,-13,-32]),(0x20b9b,![22,28,10,-15,-27,-10,-9,3,-10,-36,37,40,1]),(0x7bfda,![28,0,-29,-35,16,-2,30,-30,-2,12,-3,12,-40]),(0xfad81,![6,-31,6,40,2,4,-20,9,4,-4,0,-4,-32]),(0x6db97,![18,-19,40,-16,2,-8,-9,-19,-8,-8,2,39,5]),(0x8a95cf4,![1,0,0,0,-3,-2,1,2,-2,-1,4,-1,0]),(0x8381d,![14,-4,2,0,-29,-22,8,21,-22,-7,40,-9,4]),(0x454aa,![14,21,-8,-4,4,-9,15,-6,-9,11,-1,16,-40])]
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
theorem conclusion : AffineWireTree.Solves t13276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13276

namespace W113Vega13.C00.N13277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bfd2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,80841,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,54107,0x110101211000,[.raw 2 0x35ddd7f 27 0x5400a3c053a05380f2e14241e230a220420021e041d1e17013102]⟩,⟨2,0x236c4,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506013e02]⟩,⟨2,81136,0x1000210101100,[.raw 2 0x1ff775f 22 0x14102012a01290128012701261421461d141a01af11]⟩,⟨2,0x218e4,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013e02]⟩,⟨2,11328,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,14878,0x111021010011,[.raw 2 0x357ddf5 23 0x53c053b053a0538052d0220021d021a040d0f13014102]⟩,⟨2,79543,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11014102]⟩,⟨2,2874,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x18ea8,0x1000120101100,[.raw 2 0x1fdf75f 23 0x14102053c053b053a0538052d0220021d021a040d0f13]⟩,⟨2,9812,0x1000102111100,[.raw 2 0x1fdf55f 12 0x141013e0135020108013202]⟩,⟨2,22243,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf41193c053a14350f2e052b021d0414041114012d15012d02]⟩,⟨2,61528,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,75398,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013c02]⟩,⟨2,7079,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13277.length) := [(5566,0,0),(11131,0,1),(11070,0,2),(10915,0,3),(11177,0,4),(11000,0,5),(11109,0,6),(11042,0,7),(11238,0,8),(11200,0,9),(10830,0,10),(10919,0,11),(11187,0,12),(6242,1,1),(11677,1,2),(10796,1,3),(10360,1,4),(10975,1,5),(10944,1,6),(10955,1,7),(11197,1,8),(11643,1,9),(11235,1,10),(10494,1,11),(11608,1,12),(0x601ff,1,46),(0xc6ef3,1,56),(0x18aa6,1,57),(0x44b9b,1,58),(0x87e68,1,63),(5687,2,2),(11137,2,3),(10655,2,4),(10960,2,5),(10989,2,6),(11026,2,7),(11198,2,8),(11086,2,9),(11360,2,10),(10991,2,11),(11411,2,12),(5798,3,3),(11034,3,4),(11077,3,5),(10956,3,6),(11155,3,7),(10793,3,8),(10409,3,9),(11693,3,10),(12008,3,11),(10902,3,12),(0x87fe0,3,29),(5923,4,4),(11187,4,5),(10934,4,6),(10931,4,7),(11473,4,8),(10985,4,9),(10499,4,10),(10902,4,11),(10660,4,12),(0x4f3fb,4,65),(5657,5,5),(11071,5,6),(11132,5,7),(10828,5,8),(11186,5,9),(11148,5,10),(11225,5,11),(10699,5,12),(5664,6,6),(11229,6,7),(10737,6,8),(11231,6,9),(11053,6,10),(10932,6,11),(11154,6,12),(5621,7,7),(10712,7,8),(11036,7,9),(11312,7,10),(11281,7,11),(11081,7,12),(6142,8,8),(11244,8,9),(10188,8,10),(10225,8,11),(11379,8,12),(6037,9,9),(10424,9,10),(9991,9,11),(11183,9,12),(6121,10,10),(12247,10,11),(11053,10,12),(6309,11,11),(10662,11,12),(5875,12,12),(0x837e1,12,58),(27056,14,63),(22446,15,65),(41049,17,44),(23138,22,56),(0x3d9b8,22,58),(0x3ba70,24,65),(73715,25,58),(0x3d8cf,26,58),(0x26c02,29,54),(0x2254c,29,62),(0x39efc,29,65),(0x34f5e,33,46),(0x1afc6,34,45),(0x1212d8,34,51),(0x27bb9e,34,60),(657,34,62),(25492,35,39),(0x3cde82,35,46),(0x2a88ac,35,54),(0x179f30,35,56),(0x24df5c,35,57),(0x242f5,35,58),(0x14be16,35,59),(32988,35,60),(1192,39,45),(13906,39,48),(7331,39,54),(6184,39,59),(1127,39,63),(0x260c8,43,43),(0x5e63e,43,56),(3712,43,58),(0x66e4c,44,46),(0x1e962,44,60),(0x40a82,44,62),(5285,46,46),(0x6f187,46,53),(0x6cdbe,46,58),(0x57b61,46,60),(0x12199a,46,62),(0x289360,46,65),(0xa161c,48,65),(0x39327,49,63),(0x28579,50,63),(0xb22f7,53,54),(0xc7808,53,58),(0x541e0,53,59),(0x24d7d,53,60),(0x55ef7,54,58),(0xa0873,54,61),(0x19d8a9,54,65),(65783,57,61),(0x9aba9,58,58),(0xae6f7,58,59),(0xd7554,58,65),(0x1d688b,59,65),(0xac6d6,60,60),(0x29667,61,63),(0x784d9,62,65),(0x14237c,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(240,![36,-3,-40,28,-21,2,-7,1,7,-4,28,-37,-9]),(1209,![4,-40,-21,1,33,5,-2,-2,11,-7,-22,2,-20]),(4206,![0,3,1,1,1,3,-4,-2,1,1,0,1,-4]),(553,![5,-33,-6,-11,-13,-32,36,18,-8,-11,-3,-7,40]),(926,![7,15,2,-22,5,-4,0,-7,24,25,-30,-40,10]),(369,![4,-2,2,-3,-2,1,-4,1,-1,0,0,1,0]),(167,![5,4,14,16,4,-19,-21,-12,40,-31,0,8,20])]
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
theorem conclusion : AffineWireTree.Solves t13277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13277

namespace W113Vega13.C00.N13278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb0088b471be223989550e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x3ff10cbb748f5dbee09fce,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x37e75b774fefbe3e28c8c,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0xd3fd44a895da1c6f3c094,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x401817952ece466ab6d722,0x1001010100012,[.raw 2 0x1f777f7 17 0x13e0205380535053306210218020f0f0d]⟩,⟨2,0x14ea1d032dfedff983c746,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x886f2ab6f5128117f5420,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x19c1089440a9bee114c866,0x2001010100011,[.raw 2 0x3f777f5 8 0x13e02012e020204]⟩,⟨2,0x15ba6e11d481156f0ebc18,0x1011010200011,[.raw 2 0x1d77ff5 25 0xf3e0a3b053805350a2e0a22021d0616020d1913012c020304]⟩,⟨2,0xe1b876e6cb67dc40399da,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x318e4662fcedcec61ffb36,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2eb754dbd198fdf8822ab6,0x110201011011,[.raw 2 0x35fdd75 27 0xa3e053c053a053205300a2e0a240a2306210220021d1417013902]⟩,⟨2,0x25e503301919b607d7a59e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013e02]⟩,⟨2,0x37c1cabf8bdd88c8188b4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013c02]⟩,⟨2,0x2f7a7dffe6dbde4d08a7c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0131012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13278.length) := [(0x417bda3ceee4773fb9bc58,3,29),(0xe18e864028f2a880b6ff6e,13,62),(0xe600d03b37f6ee17a4b1c,14,14),(0x47aaf393bb7dd4fe244c2,14,39),(0x3a71faea5c778d14d71bb0,14,45),(0x7b6fac940ede0c37434200,14,51),(0x53c420ff48ca7498970b5a,15,51),(0x27b566488b34aae421fe00,15,62),(0x170c3a04fb10af95341480,16,22),(0x5682196351b0aba54abbce,17,44),(0x2b04996c1063b2ece1cb0a,17,46),(0x1829be6549f89fea90763a,17,54),(0x344c33ce7982e9291e0a3c,17,58),(0xe211115325cbe3c99427c,21,46),(0xf941221b0f55024cbff92,21,56),(0x9fc8a0525432e574e79654,21,62),(0x6ab9f7156bcfedd75aea24,22,58),(0x7d5e80bbdaaa264055858,23,34),(0x2de88befb2225f0bc989ae,23,46),(0xb1cd10c7c28e7c1ee8e5c,23,56),(0xe8de4505e3043f986f4ca4,24,34),(0x2b9d5e9415d8cacc5cfa44,24,54),(0x587642b622c5f7dd98c5ee,24,57),(0x1093f3d0c86c0275b9fe32,25,56),(0x242481eb70411c923f8b92,26,46),(0x1f8562b1b3e36c08598584,27,51),(0x13b1f0385108b262ba570,27,56),(0x239eecbf029397c471f56a,28,46),(0x1a4cd206bb96bdf776a5ec,28,56),(0x3bbfb615a4dbff6e5c286,29,39),(0x9f2acdfec8a415415552e4,29,44),(0x31d16b738712ba4149b7a,29,45),(0x2a779661d5e0ee23bca2c,29,51),(0x89c2aad86720ef198455b6,29,55),(0x151222f1c9ddc6ccdca4f8,29,56),(0x2ca71a558394d5261e79c,29,58),(0x4ff1abcebca391ab54f598,30,34),(0x49092ad685e3774301bf04,30,46),(0x171613b3d46d88456abbf8,30,56),(0x13be0071765b9f43772f98,31,57),(0x3e91b6b025f007e22a1f20,32,34),(0x2c811a020b0a9c31fe1eb8,32,54),(0x8fd178b2d63ab0a43f4894,32,56),(0x16a108b965e474ad95382e,32,57),(0xf5405eb10fcdd39e09732,32,60),(0x28c4ffc3f1a3d5bc1b2c30,32,62),(0x15d3e0f7dde2d91d89b33b4,33,46),(0xba96f53038c6473edae3e,33,56),(0x30e4443476d19bc6143ec,33,58),(0x47bd5815a39849b3d7f2d4,33,62),(0x104880eb324be3f1e105308,34,60),(0x31e4ec0e0b9d094ac8930,35,38),(0x1dd9833d0405c8a4a30a0c,38,46),(0x16b9078bd74b31c1378e7a,38,54),(0x2022abedda230cf0ee6487,38,62),(0xc98e74d2e7ecd0accd7,39,39),(0xc1656cc20f1ffb8b25191,39,44),(0x5b0341293249de352a271,39,45),(0x48c4fa0f84c0cffc79dcb,39,46),(0x21a98db8dee09a711558c,39,54),(0x9eac522b0601dabdc1c9b,39,56),(0x12cd3bf551769a9b5873fc,39,59),(0x17e7698116093c73f9386,41,46),(0x336ac3bdd2c32b630d8b3,41,62),(0x23dcb8c9303bca3ff6c4c,42,46),(0x34d9edb036fbf701d68e,42,56),(0xfb92f62fe4cee71b3f082,44,47),(0xfb92f62fe4cee71b3f082,44,57),(0x12f9c036406684c2d8736e9,45,51),(0x33581f2fb25ffff686b17b,48,48),(0x244116e90d401872827151,51,57),(0x120afcdb3a2030f9c74ce28,51,59),(0x867d9ada813fa40094a4a1,54,60),(0x54246303f5092297f80de4,55,57),(0xb1b844d1169667d32b981,56,60),(0xba29a7a59e8ababeda51c8,57,60),(0x8c0f69683f746a8c0ed7f2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13278

namespace W113Vega13.C00.N13287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37197,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020136020104]⟩,⟨2,0x19354,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014102]⟩,⟨2,57018,0x110101010002,[.raw 2 0x35dddff 8 0x13f020131020304]⟩,⟨2,47129,0x110101011002,[.raw 2 0x35ddd7f 8 0x13f020304013102]⟩,⟨2,43873,0x110101021100,[.raw 2 0x35ddf5f 10 0x14102013b013a013506]⟩,⟨2,15073,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,24067,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020142022404]⟩,⟨2,31558,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104013f02]⟩,⟨2,0x1bff6,0x1101001210001,[.raw 2 0x177ddfd 36 0x234437404b3c373a0538019b35142e3c2c032701822332220213181201eb1b013b020304]⟩,⟨2,8108,0x1101201010001,[.raw 2 0x177ddfd 23 0x140023d013c013a023902350133022e0411013b020304]⟩,⟨2,56253,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,22257,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,35309,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013b020b020306]⟩,⟨2,74242,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,52359,0x110110201110,[.raw 2 0x35d7f57 10 0x13b020b020306013502]⟩,⟨2,89139,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13c020140013b0135040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13287.length) := [(1541,0,0),(2943,0,1),(2862,0,2),(2835,0,3),(2695,0,4),(3000,0,5),(3098,0,6),(3706,0,7),(2922,0,8),(2987,0,9),(3170,0,10),(2233,0,11),(3017,0,12),(1053,1,1),(2479,1,2),(4050,1,3),(2818,1,4),(3005,1,5),(2611,1,6),(2829,1,7),(3113,1,8),(3304,1,9),(4237,1,10),(3130,1,11),(1524,1,12),(0x17f579,1,56),(0x16d011,1,58),(0xce4d3,1,60),(1365,2,2),(2857,2,3),(2887,2,4),(3040,2,5),(2834,2,6),(3832,2,7),(3434,2,8),(2805,2,9),(3078,2,10),(1997,2,11),(2871,2,12),(850,3,3),(3534,3,4),(3644,3,5),(3761,3,6),(2975,3,7),(2814,3,8),(2716,3,9),(2021,3,10),(2936,3,11),(4034,3,12),(0x9cc8b,3,46),(0x182443,3,56),(0xb3c98,3,58),(0x3660a,3,60),(0x6ff45,3,67),(1736,4,4),(3278,4,5),(2939,4,6),(2269,4,7),(3238,4,8),(3044,4,9),(3049,4,10),(3740,4,11),(2698,4,12),(1636,5,5),(2730,5,6),(2614,5,7),(2772,5,8),(3603,5,9),(2656,5,10),(3763,5,11),(2909,5,12),(1421,6,6),(2602,6,7),(3158,6,8),(3165,6,9),(3800,6,10),(3275,6,11),(2227,6,12),(1658,7,7),(2258,7,8),(3007,7,9),(3562,7,10),(3265,7,11),(2967,7,12),(1676,8,8),(2451,8,9),(3182,8,10),(3745,8,11),(3199,8,12),(1639,9,9),(2861,9,10),(3240,9,11),(2996,9,12),(1042,10,10),(2123,10,11),(4363,10,12),(10217,10,39),(1111,11,11),(3128,11,12),(720,12,12),(0x2dda9,14,35),(2943,15,39),(6182,20,39),(6987,24,39),(34286,25,53),(418,29,39),(3059,33,39),(0x101246,34,55),(64112,35,44),(0xf2107,35,49),(0xbfd79,35,51),(0xb99c2,35,53),(0x1f094d,35,55),(0x71977,35,60),(0x1b2cbe,35,64),(14262,35,67),(1793,36,46),(49476,36,67),(0x3ff447,36,68),(3909,39,48),(6205,39,51),(31200,39,59),(23249,39,63),(7731,39,65),(10042,39,67),(36289,39,68),(0xa403f,43,56),(0x81c17,43,64),(14628,44,53),(47731,45,53),(0x4802c,45,60),(0x89a31,46,47),(0x5d1ae,46,48),(0x12ea06,46,51),(0x786b7,46,53),(0x6d431,46,59),(62396,46,61),(0x36e05,46,64),(0x72461,47,67),(0x2e154,48,58),(0xad3b1,50,53),(2766,51,58),(0x27482,51,67),(0xe8315,51,68),(0xa7c06,53,55),(0x7ac89,53,56),(0x57ecd,53,58),(0x3009d,53,67),(0x66fab,54,64),(0x6242e,55,58),(0x44fe1,55,60),(0x587ed,55,64),(0xc1301,56,66),(0x18bb8,58,65),(0x6fd98,60,66),(0x342da,61,68),(0x8e226,64,66),(0x6a47c,64,67),(0x99840,64,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c61d,![1,0,4,1,0,-1,1,-1,-1,0,-2,1,1]),(261,![7,-32,10,40,-9,-15,-27,-7,3,9,24,16,-28]),(594,![20,32,40,-12,-3,-17,4,-22,-22,-2,-16,40,36]),(913,![6,37,-24,-19,-3,-6,40,-7,-8,-2,21,-18,-3]),(2644,![3,-15,6,-6,-10,10,-3,-19,-19,-14,40,29,-30]),(1360,![29,-12,26,-11,-37,-32,-12,40,-13,-10,22,-32,6]),(102,![10,6,-9,3,-7,26,-6,16,-40,31,-11,1,-6])]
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
theorem conclusion : AffineWireTree.Solves t13287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13287

namespace W113Vega13.C00.N13288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2c9a497fbf21f721eecd0,0x110101011002,[.raw 2 0x35ddd7f 8 0x13f020304013102]⟩,⟨2,0x5e65b2d69a95a121d4eadc,0x110101010002,[.raw 2 0x35dddff 8 0x13f020131020304]⟩,⟨2,0x7cb11504568f9461c9abc6,0x110201010001,[.raw 2 0x35fddfd 8 0x13f020144020904]⟩,⟨2,0x4550e2aa24be0f2c0e48e,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014102]⟩,⟨2,0x44b2de341a1de2ff435c50,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013f02]⟩,⟨2,0x1005a107896a5a3f83019e,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020142022404]⟩,⟨2,0xc9d72fc23c3b04c24a48a,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020143020104]⟩,⟨2,0x501a94aba881156a9b5fba,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013f020304]⟩,⟨2,0xb55c10b622ba07167d910,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x42e3e5921dca82d949e07a,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102014102]⟩,⟨2,0x5cd8314a0485e8ee336406,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1d8c831db5acadd7a6c9ee,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x359255fe359d23a572be4e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3573d08768a200ebb93640,0x121001010011,[.raw 2 0x377ddf5 12 0x1420201390130012e022308]⟩,⟨2,0x86e6e4f3ede358e7f9062,0x110101020110,[.raw 2 0x35ddfd7 8 0x143020104013402]⟩,⟨2,0x443d98a3dd558ee9bb0be8,0x110101021100,[.raw 2 0x35ddf5f 10 0x14102013b013a013506]⟩,⟨2,0x41d3cabaee7d8a7240444,0x110101011200,[.raw 2 0x35ddd7f 6 0x14102013102]⟩,⟨2,0x275120cbdea82e4380afe,0x120100111100,[.raw 2 0x37df55f 8 0x141022204012b02]⟩,⟨2,0x75bcdd6632808d425a48,0x110110201110,[.raw 2 0x35d7f57 10 0x13b020b020306013502]⟩,⟨2,0x8b3e23593264dd0f3afce,0x110112001110,[.raw 2 0x35d7f57 10 0x1440141013206013502]⟩,⟨2,0x1fbd78b75a64d4ff626da8,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13c020140013b0135040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13288.length) := [(0x375495fd59476eb29331be,13,53),(0xfe403f0be8334525384eb4,13,64),(0x2c0e917089d677342ad83c,13,68),(0xc6f87ec9f1c598206a219c,14,35),(0x4e38f0bee46a60b6066e26,14,53),(0xf1c1803330babd7e381aa6,14,60),(0x9f465b1ea39ad080ed4ce,15,68),(0x51cd2525170a3defd2e9cc,16,55),(0x16b2eee2c23b9d4b9cfa294,17,35),(0x274911585e2d92b247da7e,17,58),(0x41dd929393dcffb8f5bc,20,39),(0x7257bd98ee41a3e54bc290,20,46),(0x1c12b65399ee344ab69510,20,56),(0xd9b5847d93d9099e7dd678,20,64),(0x1eb23c17f1afd892913661a,20,68),(0x58076b93f39d93ed9967a6,21,68),(0x20541c639a463325f358798,22,35),(0xbeca79b6b16cf90f663ac,22,39),(0x1b9bf5f77b7d4fbbb180d36,22,56),(0x25748ff91e8ebffe483d46,23,46),(0x263a63008779b29654f6d8,24,35),(0x1fddae55b148449b4b390,24,46),(0x71cab9cb4ba1aa337046e4,24,53),(0x5e820dd9b9572ae89578ce,25,53),(0x3e285d94fd10b7302b770,25,57),(0xbcd4ab86d8fbe122acc794,25,58),(0xcf4d4c1bf0889f68070ade,25,64),(0x71692d48a3cf880852eec4,26,35),(0x62a4b99eafca277a06be38,26,53),(0xca3a45216b56392a8a89b0,26,58),(0x136cb862eab0d196180e9b4,26,68),(0x288cabbcabdd27a9e31756,28,46),(0x395c586a31655e416cf834,28,56),(0x104bfe9897b342876d50bc,29,43),(0x17ae69c57fa836f143aa18,29,46),(0x126c55262d078846a37044,29,56),(0x1994682a640fc75c1ea5370,29,64),(0xa3856dc152f3a61c44c008,29,68),(0x7c4f20e900f2c844cd2794,31,35),(0x5796bb6dd4b8834228f3ba,31,46),(0x3711031a12a70d01ac1610,31,60),(0x23975e6867e19690c36c38,32,56),(0x85cfc02141f32ee37ed528,32,64),(0x982a7bdf0dd0d0ac3ce3f2,33,46),(0xe203c7afd32ed7d4343094,33,60),(0xd44aac2e5388bb65c34a0a,33,68),(0x49021180db1ab6b8c8dc04,35,38),(0x2ed87c45d6ca3551edbfca,35,42),(0x29981ebcc4abd1829f7c2d,38,64),(0x6eeaa9b803f2f76d3fdb64,38,68),(0xc0a65b452b27a87f3d83,39,39),(0x9bb2b55101386f9c8c141,39,43),(0x12f5749a802bf554134c1b,39,54),(0x9bf5ae415d2b5d7418b0b,39,59),(0xab01209c38f4088594263,39,60),(0x3f15328dfab116ad45e096,39,66),(0x23085de51c2df6d9246aed,39,67),(0x17b1d929fb9eb424e41daa,40,46),(0x1c9b1a69ad8590babaadd3,40,56),(0x7cc1d1bcadc44ba689086,41,53),(0x57e13081eab8ea9471855,41,56),(0x66d28b6c061e6dcea048d,41,64),(0x2196a20007fd0c2804fbd,41,68),(0x146d59610cbcad632620a8,42,68),(0x12b8a971d0926c51424cd76,43,43),(0xeba05b32ec7b52c569b753,44,62),(0xa2c02e7e2a2913fd301460,51,60),(0xa28b449f62d36a078d6e09,51,67),(0xcdbbe265fadf2c44b83734,55,66),(0x147c16030432c14d94c76e0,56,59),(0x928488bffd05e43a62287b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13288

namespace W113Vega13.C00.N13289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2cc1c2148d9c6e67babe5ab0,0x110201010001,[.raw 2 0x35fddfd 25 0x13f020f430f3e053a0f3905370f300a2c0127021832012d15]⟩,⟨2,0xae7bb66021fe183d2463bcc,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020136020104]⟩,⟨2,0x205d63af81783a62440a6350,0x110101010002,[.raw 2 0x35dddff 8 0x13f020143020204]⟩,⟨2,0xf0789e904d6fc131e7a72f0,0x110101011002,[.raw 2 0x35ddd7f 10 0x1430141013f06013102]⟩,⟨2,0x54305a41ffb6fe6937418b14,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x16637a1304b7619b38c6c080,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201430141012c06]⟩,⟨2,0x2f96b0da9574f7dab7bb2358,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102014102]⟩,⟨2,0x3b92898b29b82fb290275a4c,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014102]⟩,⟨2,0x353cf51fe4abad1cba32cc88,0x121001010011,[.raw 2 0x377ddf5 12 0x1420201390130012e022308]⟩,⟨2,0x103ce473b84000b7c4e5b92c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1e4fd193feab9c543725139c,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0x1104be25c3589015589c5bd4,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x1b407fb7aef314bb0c5bfd30,0x110101021100,[.raw 2 0x35ddf5f 10 0x14102013b013a013506]⟩,⟨2,0x3fc55f52e4ba724e23ef549c,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x3606139c6827db6cf1eb0b30,0x110101011200,[.raw 2 0x35ddd7f 6 0x14102013102]⟩,⟨2,0x1cd21eadc923dc57300618d4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x2be30e4ec9d4bb67bc43778,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308014202]⟩,⟨2,0xeb877705e31fb5f09674308,0x120100111100,[.raw 2 0x37df55f 8 0x141022204012b02]⟩,⟨2,0x11dbf024c0af8a9b8caba300,0x1101201010001,[.raw 2 0x177ddfd 35 0xf4341400f3e233d2d3c23390f371e350a33372e06130211020e781b01430141013b06]⟩,⟨2,0x807c73a84056449d92bbb14,0x1101001210001,[.raw 2 0x177ddfd 37 0x41403c3c1e3a19386e351e2e142c012701a02328220a1308120e1101c31b01430141013b06]⟩,⟨2,0x12e0f082edaf5660ed1559b8,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1350201430141013b020b08]⟩,⟨2,0x7b12afad0d4aa0f170bcd40,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x18e66a2af7688d13839d1fc8,0x1110010000112,[.raw 2 0x15f7fd7 14 0x13c02024302410140013b01350a]⟩,⟨2,0x39bd84f769bcf47b6dafc70,0x110110201110,[.raw 2 0x35d7f57 12 0x1430141013b020b08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13289.length) := [(0x1312a4761cd342d88b9958c0,1,39),(0x77b6beadf564237e76629a78,13,53),(0x3bb0cc238e3339767c394c4c,13,64),(0xe7c04c790bdd372d6cd13b2a,13,67),(0xc03e71413d30957f1a934c54,14,60),(0x4fe7d2ec583caa0dfd155450,15,67),(0x18bec78f78be894e050cca0,17,54),(0x81cb0495004a612a6340caac,17,60),(0x25d115e12191d912433aadc,20,46),(0x16de27074bd93377ffd0e970,21,46),(0x9f593cbceaf2b7593b52cea4,21,56),(0x42a0268ccea709ab164a2a00,22,44),(0x718f2e2db60339a368b9b530,22,56),(0x7a31f6111bf09ad2b536b4a,22,67),(0xa0cebf318e92dc2ac53cad4,23,46),(0x2c888804f346c4b327ef2c68,24,24),(0x1edda9887cf0a15229e0ecc4,24,46),(0x774de3f5f2b8f777ecd37e34,24,57),(0x268d98badf7ef1831b85a4d0,25,53),(0x1158fab572c3bf6ba9398de9c,25,64),(0x5b11b3e0c98d4f02ad08a398,26,60),(0xd2f91921d23b8b8a5857a174,26,67),(0x697199b6897ef1a4882e48a,27,67),(0x508054dc40fde2fefd566952,28,46),(0x7aaf5571709d97e104e51e8e,29,46),(0x3b1658a01fdd13c50b7add04,29,61),(0x8383c8d2f3a4cb9d9c5c22cc,29,64),(0x7d9036b19bc504ed411e985a,29,67),(0x5567e09be2a52c9546ffefdc,31,60),(0xab0351f6f4d73c0f32cea144,32,44),(0x72b110c4a1cf67be99f01502,32,46),(0x7837eb775eabb7c2a4e9c5dc,32,56),(0x118104f76fef17450bfbb2222,33,46),(0x172bc3a585dfc557c0a281d8,33,60),(0x804f29e1d05c402abdf429ca,33,67),(0x2057e3234192507583d3e642,38,44),(0x15ad7e06d05807d65f84d3ba,38,46),(0x28d90e982e2d2ccc6e102e12,38,67),(0x231ec50250e632100c355,39,39),(0xce081330263b0e86606a5e5,39,43),(0x8a65bd1e52336352d850640,39,53),(0x89600eb91f6f3ffdbbbfc0,39,57),(0x1e57348382d931c74131b267,39,59),(0x307df7e9479c699cdc29cc9,39,60),(0xf25b523bbc7b6f3c958b362,39,62),(0x1729dbccb3aa68e6e0719a10,39,66),(0x50298f110f33a5075423e4c,40,56),(0x13fb2f53a95835f2c00c9cc,41,46),(0x1761395a6f60494a41f0e7ee,41,67),(0xb215f45d0cb87d691246e55,42,46),(0xaae3316f61eb6d63ac84acde,43,43),(0x1c1b128f0b70842e674a8c024,44,62),(0x170ebf43acde4bf2c064b9b10,44,66),(0xd41d0a07362710076812660c,45,53),(0x4f4fc2805748d169cf6d6e1a,51,51),(0x1803c2dba62e05cb95b7f13e,51,56),(0xa411e35b811334a2f7006344,51,60),(0x36d4321a703c1645ad569502,54,58),(0x4e2a397720d3905719817d06,56,56),(0x112f44012bdeec17617046bf8,56,59),(0x39a7c9e7200077552d239c34,57,59),(0xdd29f0355028d908fe96c0e,58,58),(0x89c8296a32aa4a81bdc6fc68,58,62),(0x523bca48bff702d295edf28e,59,59),(0x9ad95fab69fda95720dc8c7,59,67),(0x7ca155a114e9c0787f5efe72,61,66),(0x1081bf0cd6902956157ccba72,63,63),(0x2106da2468d92da39ebaa8ab0,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13289

namespace W113Vega13.C00.N13290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x12d0df2ae0d22161eb9b460,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x10634c97e1ef1d66b394d80,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013f02]⟩,⟨2,0x1b0e21ffb739aa142d05330,0x110201010001,[.raw 2 0x35fddfd 10 0x13f0201390203020106]⟩,⟨2,0x27baa8094d81141700bf5d0,0x110201010011,[.raw 2 0x35fddf5 12 0x13f0201040142013e013206]⟩,⟨2,0x12a614a476d9f6ecbbd73a0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x144205410a3f0a3b053a05360a2e052c061a021902181e17013202]⟩,⟨2,0x19c0e6aaa3dbe84e93ff310,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014102]⟩,⟨2,0xc68833606ca3715aaa4830,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013f020304]⟩,⟨2,0x200257456b91c103e146480,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102014102]⟩,⟨2,0x60afe1138096496e105c10,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x120b25bbd1f5af93d8ae380,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe54d774a1170309da9710,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x1274ea3c3ea67ce694ab1a0,0x110101011200,[.raw 2 0x35ddd7f 6 0x14102013102]⟩,⟨2,0x14e31e1a8bbabef54ca77c0,0x110101021100,[.raw 2 0x35ddf5f 10 0x14102013b013a013506]⟩,⟨2,0x301535391abf9b9dc32f50,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x4d4376784b5b1ffb3f5570,0x111021000011,[.raw 2 0x357dff5 27 0x13202144205410a3f0a3b053a05360a2e052c061a021902181e17]⟩,⟨2,0x5186b60724e3ad27503080,0x120100111100,[.raw 2 0x37df55f 8 0x141022204012b02]⟩,⟨2,0x5367af74e1d87f541bc480,0x10210101110,[.raw 2 0x3df7757 27 0x13b0203040f4232400f3e0f3c053a0a35142e0a2b0613040e3c15]⟩,⟨2,0xd77d4183a2bcae640b0ef0,0x1000210101100,[.raw 2 0x1ff775f 22 0x14202012a01290128012701261421461d141a01af11]⟩,⟨2,0xda3213c0b1f64a721d58d0,0x1000120101100,[.raw 2 0x1fdf75f 29 0x142020a3b0a3a0538053705360a32052d0620061d021a0219040d1e19]⟩,⟨2,0x33c9af9f293dd8780fb7d0,0x1010210101100,[.raw 2 0x1df775f 31 0x19b42413f053c553b05390f3805355f2e0226062006183e1601f019013d02]⟩,⟨2,0xa0e90bd76e4020c81888a0,0x101201010001,[.raw 2 0x377ddfd 21 0x140020542053b052e022102190216021402100f11]⟩,⟨2,0x22f3b4ef37386469ce5250,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x16fab17ac6d552cef0a000,0x10110200110,[.raw 2 0x3dd7fd7 31 0x13b0205405f3a14374b354633192e0127029823081d241212110a0301eb19]⟩,⟨2,0x3a61ea48e7fba50deb09a0,0x1010010100112,[.raw 2 0x1df77d7 29 0x542193c143b19350a30052e1423022102190416021028170140020304]⟩,⟨2,0xe397862356b74f841a9d0,0x1000102111100,[.raw 2 0x1fdf55f 12 0x14201410135020108013202]⟩,⟨2,0x437412dd605931c0460e30,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13c020140013b0135040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13290.length) := [(0x1798f3572c32cc8b58f1b8,1,39),(0x7df17b28723d086a43c940,1,42),(0xecead73e32e01f7d85a190,3,38),(0x3ba2bd59fedd0a730bd472,13,39),(0x19ae2a86bbe81ed1f099a40,13,53),(0x3a8d43ecfa021bdaa2ceee0,13,58),(0x2948bceace72f99ea4b92c0,13,66),(0x446cdf268dd455319e33b60,14,35),(0x2959fd2aa6393cb981afa,14,39),(0x23bba4df1a7f1f478bcc0d0,14,53),(0x3f49985e9afd82c09a46910,14,60),(0x2866df82adb779bd8ecc940,14,66),(0x6955c4561a4c0e8628ce20,16,58),(0x73473516ae8f657baf1b60,17,17),(0xfb465f152f7c959db4bc30,17,44),(0xf29197f4745fdb9b21b0e0,18,58),(0xaea727c6cadbbeec6ef910,19,58),(0x3acfdc40bd37440ed43d5a,20,39),(0x359f0a4360a4c4c3ae8cce0,20,64),(0x9c7309eeb236c59db19c8a0,20,66),(0xd448de694c7d458c3a280,22,39),(0x42c5f65bf94cb2c22a764e0,22,56),(0x197c05b6efeb671aeb11fe0,22,58),(0xe748e4fad0927268f635d0,22,60),(0xcf54743c7a32f6cc7d880,25,25),(0x8e913eafd8d511cd259450,25,49),(0x479f493947bf86daee1e80,25,56),(0x231a04a015572b32fee4d90,25,58),(0xa9afa0a9c4e96df9c79930,25,64),(0xf92e269cc557d24021eba0,26,35),(0x5da619823d481f494bd7130,26,58),(0xc58c65489edd49b145b420,26,60),(0x4c14f60e906994d579db860,26,66),(0x9589eb1c9c605822a8ef26,29,39),(0x8a5eb3c01b02e62713c3f0,29,46),(0x1347889a8b6737531f31730,29,53),(0x45ced74b555695b7432de60,29,56),(0x4098cc75e33ead1f88c6060,29,64),(0x495f84a25347e386067fb40,31,35),(0x39fbf086bed9afdf9d62760,31,60),(0x77772bcca9ea515508157f0,33,46),(0x263ec9baa585ddb0a76bef0,33,51),(0xc8f981a1a4b455a96cd430,33,60),(0x3238a05496e99af279c89b0,35,38),(0xed0cfb9ad6ea13716347d8,35,39),(0x57a5d802a1548cafb86460,35,40),(0x1026a8576be6beb6b9e0fd0,35,42),(0x1211075bd2632959a4be18,38,46),(0xf2ac3e4c04ade136f3eb68,38,64),(0x2869360907561edecdcdbd8,38,66),(0x34874dd0e56d42d8ed073,39,39),(0x79a02aedd4fac86fae373f,39,43),(0xc1a77f2f69712ced5f0683,39,54),(0x7fdcd60184ee180494d450,39,59),(0x939531fe97a4ec054f358f,39,60),(0xb0e5d90a40a3b311654dac,39,65),(0x2225dc4bac149b24cae640,40,46),(0x431daa1aebbf8a6dcba610,40,56),(0x76a7b7624a2de5ff7954b0,41,55),(0xef4ced0b8ff2f67065328,41,58),(0x68f5e9d4952a06138ed848,41,64),(0x423bd50c47424b3408cb578,43,43),(0x1f0386560b2348e46529df0,43,56),(0x5c87976f95d752cd5658718,44,62),(0x1f3e16632dfd133758977d0,46,46),(0x57d55cdaf7346eb42638818,51,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13290

namespace W113Vega13.C00.N13291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x52ccca9d3f89153abece366,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0xc946aba435882a8b826d488,0x1001010200011,[.raw 2 0x1f77ff5 22 0x14102012a012901280127012614214620141a01af11]⟩,⟨2,0x9117042443f688df8e6aac,0x1001010100012,[.raw 2 0x1f777f7 17 0x141021e3f05361e3301260c210a1a3c0d]⟩,⟨2,0xcfa0deb3d6e1534dbd77a0,0x1001010110002,[.raw 2 0x1f775ff 12 0x141013f0136060133020104]⟩,⟨2,0x632028a1234b05c058fd0,0x1001010101012,[.raw 2 0x1f77777 10 0x141020304013f020204]⟩,⟨2,0x9578e9ccb10eb8353b7b3f6,0x110201010001,[.raw 2 0x35fddfd 23 0x13f020f410f3e053a05370f300a2c0127021814011e13]⟩,⟨2,0x12a27c30d698e62dd17623a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x273af418aff520a45199280,0x1011010200011,[.raw 2 0x1d77ff5 25 0xf410a3b053805350a2e0a22021d0616020d1913012c020304]⟩,⟨2,0x4b89dbb94d8ca06ce8cf488,0x2001010100011,[.raw 2 0x3f777f5 8 0x14102012e020204]⟩,⟨2,0x2aca6cb46af39e582194b6,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x56b56bd288c5622f9ddae86,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x23435a31f31d3934a5ab5ca,0x110211000011,[.raw 2 0x35f5ff5 8 0x132022404013e02]⟩,⟨2,0x201badecf335e3ce843e0ae,0x1001210110000,[.raw 2 0x1f775ff 16 0x1410140013b0136012e0a0133020104]⟩,⟨2,0x3d85564d3ebe301cf1633c,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x44ae40cb080963513137352,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x2b343b58c5b3a58f774a786,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x326a64ea0635ec27dd178e,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0x1c171e6e8ce83040f21d734,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x11284d856d850a35270a2f2,0x110021000111,[.raw 2 0x35fdfd5 16 0x12d0201410140013b0136012e02030c]⟩,⟨2,0x4bdb9774189f59cff23911e,0x110101001112,[.raw 2 0x35ddf57 12 0x1330201040141013f013606]⟩,⟨2,0xd06015f8d7d67ee9b6fa98,0x1101201010001,[.raw 2 0x177ddfd 33 0xf4132400f3e143d1e3c14390f370f350a33282e06130211020e5a1b013b020304]⟩,⟨2,0xbaf3e3fc32059f936673ae,0x101201010001,[.raw 2 0x377ddfd 30 0x140020f410f3e0a3c413b0a3523304b2e03275a242823181a0c16018219]⟩,⟨2,0x1a22b4af513b4fa2d6ede4,0x10110201110,[.raw 2 0x3dd7f57 34 0x13b0203040a412840283c0f3a19384135192e0a2c782314220a1304121011018c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13291.length) := [(0x144d3ada04151a5c5725b5e,1,39),(0xedfa9bf61ad33047b7abc,3,38),(0x6c56a588b3325d541c3d1e,13,53),(0x784d50d3e85bce6cafb73d6,13,55),(0x1a6d87370dc4c77a1c9df32,13,58),(0x3f0d9f0509fb35a5a56971f4,13,65),(0x294f82c7b47da3aa757ef28,14,14),(0x449643b5415e9c2e67cc8e,14,39),(0x57890170e13488b7a2c7556,14,58),(0x5ae5a57637d27312940ae8,14,60),(0x1618183efe245b731698ecc,15,51),(0x335765c43245022e3e78ec,16,24),(0x46e929da666e52b2736781e,16,54),(0x76dd82d21187cdf08d5184,16,55),(0x2a6b6378c0837f90db2f8b8,17,17),(0x6245244457e36d2e5731428,17,44),(0x72ca382e19e14c16b1ec5d8,17,60),(0x58327990d4cc50d027f2b10,19,46),(0x999171406c3f7a8c1a7734,20,55),(0x1f1d19c7669d4a0b0adf0ea,20,56),(0x9aeda7647a149bbef24fef0,21,65),(0x17a2a2883c72950ecfd258a,22,55),(0x4cba10d858e3d3ab92cc608,22,56),(0x9405f1ca5d17d8ce4366296,22,60),(0xae571a3df23ba5d572511e8,24,24),(0x750e040c0228f25de2b6800,24,32),(0xd723956bd8fbb3bb4e6028,24,39),(0x7910b7a600ba1629161d356,24,59),(0xa3059d4f31283820d7784,25,25),(0x34633c1d7b454f5c0d9c9f4,25,29),(0x5d64a23db1d9852b6ba6ba,25,53),(0x5e56037315317e9bea99cde,26,46),(0x95cdad27640fe2e58b80ff2,26,58),(0x243d78b27b3c75b7d857a18,26,60),(0x60a4054646bd9601037172a,27,46),(0x22b9dc73517778636d1c4c4,28,44),(0x4f34cb3f1a8b5f8a50269d0,28,46),(0xd048caf004ecf1885457be,28,56),(0x7b3bd3d6c22541988a25e0,29,39),(0x141b7f728f9ed040888c274,29,61),(0xc924fba2a0fd181055ca92e,29,64),(0x8fd3dcdf13adabf6fd0f038,31,56),(0x6719850a7c9466367a41680,31,60),(0x11cacdec94277466d967efce,32,56),(0x853737999a839b60dd6e0f2,32,57),(0x2b28e4893fda2010016d30,32,64),(0x10688dd3462a2029b3dcbc4,33,39),(0x22f3eee1cc4d855ea2487dc6,33,46),(0x49c1c010096c9e4418c9a62,33,56),(0xd954c037e38ede4ed8070d2,33,60),(0x14a97c9d435f75b8a5d1576,33,64),(0x57f4ed026465c367058b75a,35,38),(0x9dec79a1a3fcb50805e9e4,35,41),(0x37a7e7ff9c92c796f6e6584,38,46),(0xd33dd3d6ed4d364a6ac39b,38,65),(0x13b9496035d14d8fd48170,39,39),(0xa152fbbaa952caa6177380,39,44),(0x80b48c916e118830d9c603,39,46),(0x11d30264f7f314e315d35ec,39,54),(0x24feda68282b7b6f14a68ed,39,59),(0x412422757992ba71eb803b,39,60),(0x5a77b7276e7a1e650476a6,40,46),(0x37d2dde9c06efbd0738025,40,54),(0xfbeb4b38cf7d185cc26636,40,56),(0x24a5eca9b46e708bca0ee8,40,59),(0x13c194b461da4546734734a,41,46),(0x8730d23fccab773f42d4e,41,65),(0x18a71d123e630874a8592,42,46),(0x1b5cf68ab8bf5645570c94f,42,56)]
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
theorem conclusion : AffineWireTree.Solves t13291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13291

namespace W113Vega13.C00.N13295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x76760b9ecb96789494501b22a,0x2010010001111,[.raw 2 0x3df7f55 12 0x14302013d0139012e022308]⟩,⟨2,0x40e012991c071493c8e081e2a,0x1020010001111,[.raw 2 0x1ff7f55 39 0x1430201af42048d4104bf3904bf3803a93501962e0f290328162706d22204ec2004b01d0ea119]⟩,⟨2,0x17d1458273e880c1fbc4c1194,0x1010020001111,[.raw 2 0x1dfff55 35 0x1430206d241058a3d01c83b08b33808b32c0a2911280827039024641e028e180bf517]⟩,⟨2,0xb623a162f1e858a397ab2f3e,0x1001010101112,[.raw 2 0x1f77757 10 0x1410133013106013f02]⟩,⟨2,0x303c6461accd3ea4131e35af0,0x110101020001,[.raw 2 0x35ddffd 29 0x13f020f4319421e41053e0f3d0a360530052c012714230821041a3719]⟩,⟨2,0xe74be02288400900632614b4e,0x120101010001,[.raw 2 0x37dddfd 27 0x13f020f4305410a400a3e053b05380f3601271423081d04162817]⟩,⟨2,0x115237de3ada442bd3460e05a,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020141013f013306]⟩,⟨2,0x22116146505e9f20ee15af820,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x3bfbd4b42303975dcb8840b8e,0x1001010121010,[.raw 2 0x1f77777 25 0x1410246424b3f053c05392833052c012a1c21021d02157315]⟩,⟨2,0x410bf1a7fdab6f37ac7be2176,0x1001010110012,[.raw 2 0x1f775f7 25 0xa4305420541053f053d053a05391e22021d08191e15013302]⟩,⟨2,0x2100ea5cd9b9ee8ee160f7454,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x1af350ca49b637aa73aea5824,0x1001010110200,[.raw 2 0x1f775ff 8 0x142020133020104]⟩,⟨2,0x174f76140be1acde4141001aa,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0xa4a2e616018d5dd65898678c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201410133012c06]⟩,⟨2,0x14e82b0ca80331ca6a07aafba,0x110101001102,[.raw 2 0x35ddf5f 25 0x133020a4305420541053f053d053a05391e22021d08191e15]⟩,⟨2,0x5dda48b361d7c46ecd12ca30,0x101101210001,[.raw 2 0x375ddfd 25 0xf3d053b0f3805310a2f142c0a22041c021904122815014002]⟩,⟨2,0x1b27cebae4bb33ce593f25e0,0x101201010011,[.raw 2 0x377ddf5 28 0x13d02234378406e39323823302d2f282e01285a241e20021801be17]⟩,⟨2,0x3dc66efcb8d9c09330dac9636,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x85d80d2c739c6364c0f43274,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x34efc7cfd81a9a90d16c72dca,0x1010210101100,[.raw 2 0x1df775f 28 0x234378406e39323823302d2f282e01285a241e20021801be17013d02]⟩,⟨2,0x6d42ce33d884d811752ee7d6,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x135020141013b0133020b08]⟩,⟨2,0x133bac3b7e7e9b8e2e8e9e28,0x1101021010001,[.raw 2 0x177ddfd 29 0x141013d023c013a0139023802370135012e022c04150141013b013306]⟩,⟨2,0x42cf8b807b1c3d232b352d42,0x110110201110,[.raw 2 0x35d7f57 12 0x141013b0133020b08013502]⟩,⟨2,0x56abceba2e35bf8827be3b002,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x764a193390fdebb6e79a05de,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13295.length) := [(0x491014388cc89e5857eb18c6,13,61),(0x1e81f6af98a64071bdbf07648,14,61),(0x4cc20e8101d77e3a632388926,14,67),(0x1a297a59ef27490d2576adb6ee,17,44),(0xfe7ef8e643639f1384adbb196,18,44),(0x4b05e0d985234f1f32c10f6c,18,60),(0x1b59bf00218d4316258cfd7a58,18,65),(0xa25f532724b724f7e7f91d258,18,66),(0xc26e93663c75086dcc693f56,19,44),(0xd68f79ef75120cf35c2fcd89c,19,53),(0xfdbcea6fbbf63e91e255ee01e,19,60),(0x63afbcc71ee5596b00295b548,20,44),(0x29a45bfb9327570468b2df4de,20,57),(0x5ee6bcedba623d2f6e231d73a,21,56),(0xdea7a57450db571c47e1ef146,22,56),(0x3b6d84cb2594b7902bf28864e,22,60),(0xd4454cc201d4fbc9470da9e4,24,24),(0x405bd82fd37aa8d6fdce13c34,24,57),(0xfa499c2c9b2ca3bc6e0a3f3f6,24,65),(0x97acbf19728a9de985da1860,25,29),(0x3223adee5955264e72900ad08,25,34),(0x20df8c40a34ed285a4c9290ba,25,53),(0x1fa850819d1fc64253fdcbfe2,25,61),(0x42010e674d95b87e4336d78ec,26,44),(0x394893e614513309b154ae62a,26,46),(0x47b0e32d1886b5a33e98b3150,26,57),(0x2bc6fc84ca36d95b8161fc008,26,60),(0x68174139916d2f283d5f868d4,28,46),(0x1a7b68afed0e5e2287fa3f10b8,28,56),(0x1867415f09c7a4b5b8f0ce36c4,29,36),(0x1046a3ab62a5ec5221bc437d24,29,44),(0x56300334a194efd02433077c2,29,59),(0x1d92675da3ae75e9504a68aca2,29,61),(0xc3cdc376723681bd4f1e3d6a0,31,46),(0x93f659993f3f3b73003baa6,31,53),(0x5bb6a8339bde2cdfb3df904f4,31,56),(0x5ddb805eda320f36d4290ef20,31,60),(0x6a7b3739094500f59d061e1a2,31,64),(0x113db218df6653c32527d90a40,31,66),(0xb81be28dd5a918b3ad74fa760,33,56),(0x13c134126c56cb8b98e9c31be,35,40),(0x3c44dedb790bb144cfecd56a4,35,42),(0x1ec55c4dac9d140caade984b4,36,38),(0x5b1b30e4415710f5822101ad,38,57),(0x25f13e6a40353f655a1d8f8c,39,39),(0x4701d694d06f5a009dac7dd5,39,44),(0x1f736cf22ae28c3c9f09d67a7,39,48),(0xbdf5621b66b5062842f90aa9,39,49),(0x1891c010567408a0f4bf036e,39,51),(0x14f0c9d6b85227ead5c8bd387,39,57),(0xab72c419a77d0a36eadfc0ae,39,58),(0xcdc7aa530a3b07d21c4af78,39,60),(0x2f00bbafff096b12cdbeb7b6a,39,61),(0xe88eb762cdbeaf9c9b62acfe,39,62),(0x1e6469365b4881d3aded914c3,39,67),(0x1624505c2c48437fbc8dbc30f,40,65),(0x1472ac14d9e742a5f957f83c1,42,56),(0x634f4aae2bc4ada97a7ce607,42,60),(0x21cea80cbf606060a6c363561,42,65),(0x1784e548c55958c47e64e3814,42,67),(0x1a8eb877de3973f61bfaf0fed,46,47),(0x19683fa7fc9369ed2738e13b92,46,48),(0x47018d141b3a9902d677c1a8b7,46,51),(0x1d008eb40840a607ad7fa111d3,46,58),(0x14095f1b25c74957ee885141b2,53,58),(0x1b6a2028f952fcfa3f9106b7d7,58,60),(0x693a3d385d4afcba94b8e6cec,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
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
theorem conclusion : AffineWireTree.Solves t13295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13295

namespace W113Vega13.C00.N13296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x69fcf348ed65a0f8a3718,0x1001010101112,[.raw 2 0x1f77757 10 0x1410133013106013f02]⟩,⟨2,0x1357f27b3751e96404cd58,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0xbf30a5147403203e443a2,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020141020204]⟩,⟨2,0x3ca9ef1b58727333e988,0x1210010001111,[.raw 2 0x1df7f55 13 0x140013c013a01330209014302]⟩,⟨2,0x18b67a7161b8145841125c,0x1001010110200,[.raw 2 0x1f775ff 8 0x142020133020104]⟩,⟨2,0x3e45a608ba5c387d2ce3e0,0x120101010001,[.raw 2 0x37dddfd 10 0x13f020140013e013206]⟩,⟨2,0x267d19ffafe1ac5a0ed404,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0201430141013306]⟩,⟨2,0x1caec6ecd2bdd352e68662,0x1010010201111,[.raw 2 0x1df7f55 27 0xa40053c0a35053405330a300a2302210219021604101917014302]⟩,⟨2,0x1fd0db72e834724ab48dc,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104014202]⟩,⟨2,0x21847ef37078e14bdedd4,0x110101010002,[.raw 2 0x35dddff 10 0x13f0201410133013106]⟩,⟨2,0xc01bbeb59d7dc940a6480,0x110101011002,[.raw 2 0x35ddd7f 10 0x141013f013306013102]⟩,⟨2,0x305383ac665459cc11386,0x1001010121010,[.raw 2 0x1f77777 25 0x1410246424b3f053c05392833052c012a1c21021d02157315]⟩,⟨2,0x175d0892542a2e4dc6971a,0x1001010110012,[.raw 2 0x1f775f7 29 0x5420f41053f053d0a3c053a05390a350a301e22021d08192819013302]⟩,⟨2,0x4eafc04930939c8f1096c,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0xe7ee3b1fb1845fb4d866a,0x110101001102,[.raw 2 0x35ddf5f 29 0x1330205420f41053f053d0a3c053a05390a350a301e22021d08192819]⟩,⟨2,0xa3e1f2b39ac6d91aacc3a,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x39521983051f6aa62ed28,0x101101210001,[.raw 2 0x375ddfd 25 0xf3d053b0f3805310a2f142c0a22041c021904122815014002]⟩,⟨2,0xf1ca4e84045dbd658f4cc,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x135020141013b0133020b08]⟩,⟨2,0x8a5fc2f29e4205ffc7508,0x1110020000111,[.raw 2 0x15fffd5 14 0x13c0201430141013b013701330a]⟩,⟨2,0x51f08e09eb4a99023c014,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x8208fb63fac4a96c2ce34,0x110110201110,[.raw 2 0x35d7f57 12 0x141013b0133020b08013502]⟩,⟨2,0x7e3eac6730e52f69abe18,0x1110010000112,[.raw 2 0x15f7fd7 14 0x13c02014301410135013301300a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13296.length) := [(0x49d8d4e0c16a8f261c644,2,39),(0x476f6631d9915d15115c70,14,60),(0x5374d35580a3f076853f28,16,64),(0x3bff3f49473cdbb01aa774,17,44),(0x1e402ff7f480b419a79fd6,18,64),(0xd0d412be59482df17d686,18,65),(0x2ad0f99da549b6c9628e8a,19,60),(0x6accc1d926999bc4d85d40,22,56),(0x5f97bf2cffe57eea91776,22,60),(0x35d66531bacaf4cd0de4a,24,65),(0x260d91b72e00b4382979c0,25,43),(0x8a131f30e93f8ecdfdc7a4,25,53),(0x1381a73d92560998a9f78c,25,55),(0x58dc9308bc33a0171bc8c6,25,60),(0x2b1fec0085a94ebc69280c,26,46),(0x2fe38bf668ad2809bf0432,26,60),(0x542741290bca6c5d897508,28,35),(0x597f64daa4a55c2cd43e7a,28,56),(0x276d3dec03ce0cf022c5e4,28,65),(0xc2823afa6fd5866cf2ba2c,29,36),(0x14bc180aeb6c786218ba16,29,56),(0x1987cf8c71a3e5a88cfadc,29,61),(0x57cb72360dd1fb910c0926,29,67),(0x168054a9d351f76bf21094,31,43),(0x38a8e51a98a309d2f4cf60,31,46),(0x29d9f4d6f378a62c72a2a0,31,60),(0x3811d603d71af863b7f0cc,31,64),(0x5fe985939dafcd15fe988,33,46),(0x152c097df470651ad987a6,33,56),(0xf2fedf1f1835a306dad08,33,57),(0x78313ebc4f12e6dde9330e,36,46),(0x10458e4e7c4c0b553f37e02,36,66),(0x804240ddf9f6d4ba8671,39,39),(0x120dcc1177d666aa79c23,39,45),(0x6390cbc12258a6699404b,39,48),(0x265a9ee9587e80b4ede08,39,49),(0x84f2a47161b9dde9129f,39,51),(0x4b36a2c6e14273b6d1315,39,57),(0x9475b0bad63b4d9b796a5,39,61),(0x8d64f7171f1e7fe5e191b,39,66),(0x4cee3bf0a934a75677e0,40,53),(0x6f95f18b32ab2b6f43c5f,42,64),(0x1f8aa4438c7d9258c803d,42,65),(0x179bd3c343bc1739d47fde,43,43),(0x62ebd4906e660583384c9c,43,48),(0x11f4f665da00c6365caec9,43,61),(0x5aadb5117b39a70bb6d1a,44,46),(0x31491ce45ee653b9f7c655,44,55),(0x60bc2375b601e4583ebd36,44,62),(0x21f714f176425e6ba5b788,44,66),(0x3c6702d0844d7bcaea39e8,46,47),(0x2d9ca31af97245b1ac2d86,46,48),(0x111091dd31041a8273b5db7,46,51),(0x6ea39062c464b493f28c96,46,61),(0x528f2b17a57c50487c6da0,47,65),(0x62f35001441fcc64c1f5c,48,56),(0xe06082457f4da35f467381,48,64),(0x68e329e84356b720548cef,49,64),(0xb8cf18f5c720b56c18a2e,51,64),(0x7b95032bfac83956751768,53,58),(0x2f39f131012bffbee478d6,55,55),(0x913de25de85432950dcc6c,55,57),(0x78aca80cde7a65afd9dab2,56,59),(0x35e1f3ceeb21f8be09c709,57,64),(0x803c23493956801a59234e,57,66),(0xae31d48d82d05d78d1bae4,58,60),(0xa36deecac8f8a955387cb,60,60),(0x8c4b8356593a59a97cd61e,62,65),(0x75c1f131ac462841526fa,63,63),(0x43f4060c151e4c27144c9a,66,67)]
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
theorem conclusion : AffineWireTree.Solves t13296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13296

namespace W113Vega13.C00.N13297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x11f857d90bfe2db4005a5fbbe,0x110101010002,[.raw 2 0x35dddff 10 0x13f0201410133013106]⟩,⟨2,0x7fa320002f4f4265aca78f30,0x110101011002,[.raw 2 0x35ddd7f 10 0x141013f013306013102]⟩,⟨2,0xbf7d08cebcb8a46637fabf4c,0x110201010001,[.raw 2 0x35fddfd 31 0x13f020c421341103e043d033c023a0b3905370e3110300a2c01270224271b]⟩,⟨2,0x17394d0c7c8034ceab9f434dc,0x1001010121100,[.raw 2 0x1f7775f 25 0x136020542054105400a3f053c052c0a240221061d02191915]⟩,⟨2,0x8dd278ce3450fbae33b346a6,0x110101020001,[.raw 2 0x35ddffd 10 0x13f020141013e012d06]⟩,⟨2,0x135be676254d7cf2712b14cfe,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020141013f013306]⟩,⟨2,0x1277604723e966f45d5bf0788,0x120101010001,[.raw 2 0x37dddfd 10 0x13f020140013e013206]⟩,⟨2,0x16184898b4caa960719f2d3d0,0x1001010210011,[.raw 2 0x1f77df5 18 0x141013f01310601420140013e0138012c0a]⟩,⟨2,0x123a9fff2fd0d2e589a9be1a4,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13c0201420141013e0138012c0a]⟩,⟨2,0x1416c20156c4df24f448df10c,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x13f287abdd507ea23dfaa33ca,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x169cf1ff8e8267a2bba1d814,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0x738f1696db2d773c36fa59b8,0x110101211000,[.raw 2 0x35ddd7f 36 0x1e142029341643f4b3b193964384b35642e4b2c0428012701962201a020048d1b013102]⟩,⟨2,0x6fc10c4c977ee5091919a95e,0x1001010110012,[.raw 2 0x1f775f7 10 0x141013f013106013302]⟩,⟨2,0x168858e40c6a1dcf9119db256,0x110101001102,[.raw 2 0x35ddf5f 10 0x133020141013f013106]⟩,⟨2,0x8d91e58eb0daa3f4cf4ee2a6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xaa5883fdebd315530afe97b2,0x1010010200111,[.raw 2 0x1df7fd5 33 0x540193c0f3b1e350f300a230220021902160410281501420141013e0138012c0a]⟩,⟨2,0x24b589713c5670b5415eb694,0x1010210101100,[.raw 2 0x1df775f 29 0x2d42019b40503f553905380a342333052e012802201e18019b17013d02]⟩,⟨2,0x54a182a43f999f9f431d1c9e,0x10110201110,[.raw 2 0x3dd7f57 12 0x141013b0133060135020b04]⟩,⟨2,0x123bd8e9daa0d3004045de5a,0x1110010000112,[.raw 2 0x15f7fd7 18 0x13c0201420141013e013801350130012c0e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13297.length) := [(0x4a9ef176d351ff240e4cfde4,13,57),(0x132ef9874a8514a04ec0a9eb0,13,60),(0x4c9e34c017cd060733a6d3ea4,13,66),(0xf28baa0bb9d690b570f6abc,14,39),(0x3d55eb6ac93986a5599057ec0,14,60),(0x72c21ea94388a4f2b74a10b32,17,44),(0x18166b14134dd3b4d4d433fa0,18,46),(0x37da92d689c9d92884b7f18ee,18,60),(0x23cfc2c5e33002cc3a190580,18,64),(0xcc2d968926ef55380b126f24,19,53),(0x1cd7ad1e87b5e50c401296276,19,65),(0xf0623890f65c3adba32753b6,21,56),(0x19d71504fa2781d1815d6d21e,21,60),(0xbbcf965c4d72551a276fa598,22,35),(0x323a018b7d259a2a3d2703db2,22,44),(0x2c7f4a8f21816558ac867030a,22,56),(0x116301214561edf001e72bd90,22,64),(0x46dcfb1d34a7316cf6bec7978,22,65),(0xfa63564eab66ad86b5ce40c4,22,66),(0xa039f60a66b63ac21edd4ab0,24,24),(0x2197d36b56e40807bfa7d73e4,24,46),(0x1c24877f23ae401488a9200f4,25,29),(0x6c54ce78fa1f07d4a69878586,25,53),(0xdb65a673a4083fe9f0d88ffc,25,57),(0x413d150b02c423ffa291adbbc,25,60),(0x71f4de8838e65705f379e554,26,53),(0x24df265fd4ee1765c1daddd9a,26,58),(0x3754d69dd8fb066183591d4ac,26,60),(0x8f44dba8f934d8395cb502f8,26,65),(0x5a5b3ac492224961fb11b59c,27,46),(0xeb936fc1ca8e92132648d502,28,46),(0x56312dcc6565df896d9f933b0,28,56),(0x148c2d4ae32b6378135fa00a,29,39),(0x3e2509d14a52bc397398a6fcc,29,44),(0x2a2bb4e9099abb8eb295d9ede,29,57),(0x24cb97cb52544fe2393465006,29,61),(0x9bc0f0b8b7a5f4a3ca629c9f4,29,66),(0x21ab70c45570e0dbf53d062a4,30,53),(0x97e3752287225712b311df364,31,64),(0x171c760d06c56c7a1616ca4a0,32,34),(0x1b966dfee9376c345eb1b9aec,32,35),(0x5126cade34686ad5762c35ad4,33,46),(0xd2a4675edb121975a8bb6842,33,56),(0x5ee3cb4692baea25d63fb0cf8,33,57),(0x2f1b335a096f50b5950ab49ce,33,60),(0x655bd4e088402f317b1d1a72e,33,66),(0x1160621ee9a6ffca78506c9b,38,44),(0x92e14c53d960aac4915c4fc3,38,57),(0x9ec549350175fc7c3c5488a5,38,66),(0x35f500b46850da7e9bd5454,39,39),(0x1d175d662bd07caf0aa5da0,39,43),(0x694b880620544d231a69ff27,39,62),(0x1883cfa9173e004535eecc1e,40,46),(0x18b566f37f00ddc5af9cfc93,40,60),(0x10f94eca7508c68cddea315d,40,64),(0x35e977e9c957a53b7133cefa,40,66),(0x28944fb44b60dd30dac9e410,41,53),(0x33abafca2bb391a82a4a36d3,41,56),(0x5d30fa86aefb50413b9d61c,42,46),(0x5c0f4ff469b73c5620349314,42,56),(0x2fa3d40714e1edf26459a1ac,42,60),(0xc394e8e0acaa4eb22cbdcacb,42,64),(0x4093c1784c16c8d833a20ff4,42,65),(0x470a6579669f783958bd0afcf,43,57),(0x1832b77663d894675ae34ca10,44,62),(0x50168f0b61af888b01a584f9,46,47),(0x114688935491475c1143e4790,46,48),(0xf33a0cf831466507b6d94ef0,47,65),(0x1270cf848c8de5dbbfaf7ca4d,48,56),(0x2b219b0679007508c6a769b2e,53,58),(0x7e286001a4b0019ab1c52811b,57,59),(0x4d423f80038d7bbfef0ff06d0,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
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
theorem conclusion : AffineWireTree.Solves t13297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13297

namespace W113Vega13.C00.N13302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13153ce1,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020136020104]⟩,⟨2,0x108a8e9,0x1001010120011,[.raw 2 0x1f777f5 10 0x13b013a013506014402]⟩,⟨2,0x28783f5,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013f02]⟩,⟨2,0xf6d95d4,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020104]⟩,⟨2,0x3a1987f,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x853aa8a,0x1010010201110,[.raw 2 0x1df7f57 25 0x140020f3d053b0f3805310a2f142c0a22041c021904122815]⟩,⟨2,0x1fc2a0c,0x110101021100,[.raw 2 0x35ddf5f 10 0x14402013b013a013506]⟩,⟨2,0x15d3a1a,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0x1b1453,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x13f44ff,0x10110201110,[.raw 2 0x3dd7f57 36 0x13b0203045f424b3d413a0f3801b9351e2e3c2c032701d22332220e1d1812081102981b]⟩,⟨2,0x16082f7,0x1110010000102,[.raw 2 0x15f7fdf 12 0x14202013d013b0135040308]⟩,⟨2,0x37e46f5,0x1110010001102,[.raw 2 0x15f7f5f 14 0x142020304013d013b0135020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13302.length) := [(0x2fd9f,0,0),(0x5fa86,0,1),(0x5fdf3,0,2),(0x5fba7,0,3),(0x5fe16,0,4),(0x5fe93,0,5),(0x5f9ed,0,6),(0x5fa5b,0,7),(0x5fcf1,0,8),(0x5fb2b,0,9),(0x5fbaa,0,10),(0x5fe3c,0,11),(0x5fac1,0,12),(0x2fc93,1,1),(0x60001,1,2),(0x5fda5,1,3),(0x5fe4a,1,4),(0x6007b,1,5),(0x5f487,1,6),(0x5fcdd,1,7),(0x5fd1d,1,8),(0x5fd45,1,9),(0x5f808,1,10),(0x5fef6,1,11),(0x5fa37,1,12),(0xa4f48691,1,56),(0x2ff4f,2,2),(0x5fb42,2,3),(0x5fa6b,2,4),(0x5fb05,2,5),(0x5fbb2,2,6),(0x5fee6,2,7),(0x5fa69,2,8),(0x5ff08,2,9),(0x5f96d,2,10),(0x5fda1,2,11),(0x5fcfe,2,12),(0x2fe13,3,3),(0x5fc83,3,4),(0x5fe0d,3,5),(0x5feee,3,6),(0x5fa42,3,7),(0x5fb25,3,8),(0x5fb4a,3,9),(0x5fd7d,3,10),(0x5fc25,3,11),(0x5fc62,3,12),(0x1bff701c5,3,44),(0x193cd3087,3,46),(0xf692025,3,56),(0x3a6b0823,3,64),(0x26cb9e41,3,66),(0x2fe16,4,4),(0x5fab5,4,5),(0x5fd4b,4,6),(0x5fd9f,4,7),(0x5fb1d,4,8),(0x5fd83,4,9),(0x5fbe2,4,10),(0x5fb7e,4,11),(0x5fd59,4,12),(0x2fb59,5,5),(0x5ff75,5,6),(0x5fec1,5,7),(0x5fc56,5,8),(0x5fc74,5,9),(0x5fcb5,5,10),(0x5f90b,5,11),(0x5ff79,5,12),(0x2fb82,6,6),(0x5fd4e,6,7),(0x5fdb9,6,8),(0x5fb88,6,9),(0x5fd89,6,10),(0x5fbef,6,11),(0x5fa24,6,12),(0x2fba6,7,7),(0x5fd55,7,8),(0x5f8ba,7,9),(0x5fd97,7,10),(0x5feb1,7,11),(0x5fa8c,7,12),(0x6b99171,7,39),(0x2fd7a,8,8),(0x5feca,8,9),(0x5fc0f,8,10),(0x5fc71,8,11),(0x5fc75,8,12),(0x2fbe5,9,9),(0x5fe0b,9,10),(0x5fe3f,9,11),(0x5fa34,9,12),(0x2fe7c,10,10),(0x5f98a,10,11),(0x5fd79,10,12),(0x2fde8,11,11),(0x5fda9,11,12),(0x2fd25,12,12),(0x5c22d4,13,39),(0x76b0e9,15,39),(0xcc7f5a,24,39),(0x21213e,25,39),(0xfb038b7,29,35),(0x389698b,29,66),(0x66cfcdf5,34,35),(0x8bf6426a,34,55),(0x43a7e8d,34,67),(0x1a5c00ae,34,69),(0xd80575e,35,53),(0xbf660107,35,57),(0xbfbb6774,35,58),(0x21e9841e,35,62),(0x3b2fee35,35,64),(0x8fb505,36,39),(0x297b83c0,36,56),(0x20125e7c,36,64),(0x4c30b7bb,36,67),(0x426cfd8,36,69),(0x2130c,39,41),(0x486ce0,39,46),(0xc6dac1,39,56),(0x195ee6,39,58),(0x218f56c,39,59),(0xac61a3,39,66),(0x16d033a,39,67),(0x85f533a8,44,53),(0x5ee0754,46,47),(0x265766e6,46,49),(0xd4de7b6,46,51),(0x832715a,46,53),(0x539ee253,46,61),(0xcbaac4e,47,55),(0x9ac2e00,47,56),(0x77a42a,47,67),(0x229eeda5,48,58),(0x198f719,49,55),(0x1203f4cf,49,56),(0xb93b0cd,49,58),(0x870f49cd,51,56),(0xb5d5f39,51,58),(0x6c1b0754,51,64),(0x12d8ec8a,51,67),(0x1c5c78ac,53,55),(0x5f00ace2,53,56),(0x37fa806d,53,58),(0x43c95bcd,53,64),(0x3e3bbd8,55,64),(0x654c1a9,55,66),(0x49b3a5e2,56,61),(0xc2377cf,57,58),(0x9dffbc0,58,64),(0x166ed93d,58,65),(0x11b39fbf,61,64),(0x82899f2,61,66),(0x2fa83449,61,67),(0x6a4e258,61,69),(0x37179a7c,65,67),(0x148ba0e3,65,69),(0x3b19a9b5,66,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1282b7,![15,40,11,-10,-7,-19,20,4,-7,-10,-5,-9,14]),(0x4a7bd0,![8,5,-1,40,0,19,-16,29,-37,8,-17,-19,17]),(0x20be00,![15,-20,-9,-6,-23,-12,11,20,-25,-10,40,-5,-13]),(0x35d89a,![2,4,4,-2,-1,-3,0,0,0,0,-2,1,2]),(0xf029a,![16,39,40,-22,-6,-28,1,2,-2,-4,-19,7,20]),(0x8448d,![24,7,-24,6,-22,-17,7,40,-29,20,10,-17,4]),(0x3cc1ec,![6,7,0,-13,-10,-8,10,-8,-8,-28,40,12,-19]),(0xe6ac7,![17,39,-5,-10,-6,-38,40,-3,1,5,-2,-12,23]),(0xd76ed,![11,31,40,-12,-3,-4,-24,8,-4,9,-33,28,-11]),(0x91498,![12,-11,-5,25,-10,-18,-19,40,-9,16,-8,-16,13]),(0x74e9e,![7,0,-19,-14,-4,30,18,4,-40,32,-12,8,0])]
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
theorem conclusion : AffineWireTree.Solves t13302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13302

namespace W113Vega13.C00.N13303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xe3b253ab303d14551aca248,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x1eddc8fb527cb4741608970,0x110101010002,[.raw 2 0x35dddff 15 0x13f0201450136013301310201020b]⟩,⟨2,0x31e9ef907550b5912e978c46,0x110201010001,[.raw 2 0x35fddfd 25 0x13f020f450f3e053a0f3905370f300a2c0127021832012d15]⟩,⟨2,0x1eb3bd5e2f2b5790b747c38,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020104]⟩,⟨2,0xaf361be69901a2f3cb42bbe,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020141020104]⟩,⟨2,0x172285ff5ffcb9e83cfee3c8,0x1001010110002,[.raw 2 0x1f775ff 12 0x1450143013f060133020104]⟩,⟨2,0x31eac630f42687121cb382e,0x120101010001,[.raw 2 0x37dddfd 10 0x13f020140013e013206]⟩,⟨2,0x33cda1ac34cc86e6fa8a86e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x7962fead40ee7587d9d3c78,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201450144012c06]⟩,⟨2,0xf97621bb5770af2b8ab5638,0x1001010120001,[.raw 2 0x1f777fd 12 0x1450143013f060144020104]⟩,⟨2,0x12beeb11a086f34b5fd4a88,0x110101001112,[.raw 2 0x35ddf57 12 0x13302010401450143013f06]⟩,⟨2,0x498a9db107234512d5cfd9e,0x110101000112,[.raw 2 0x35ddfd7 8 0x141020104013402]⟩,⟨2,0x50bc380a45f8cbc1d57a15c,0x110101021110,[.raw 2 0x35ddf57 12 0x14402010401450143013f06]⟩,⟨2,0xeecd48ac6281d61fbf18ef2,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102014402]⟩,⟨2,0x458e5c5cb1399e02f56f2f8,0x110211000011,[.raw 2 0x35f5ff5 8 0x132022404013e02]⟩,⟨2,0x2dddd71ce404f80dc538320,0x110121001011,[.raw 2 0x35ddf75 12 0x14501440132022408014302]⟩,⟨2,0x102f2b6c9c9e409fa19d982c,0x110101011200,[.raw 2 0x35ddd7f 6 0x14402013102]⟩,⟨2,0x419a815dfd29717281ab2c4,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13e02012d02]⟩,⟨2,0xdaf636897ce564f0f3b66ba,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0xa0496cd3701f8a51b11684,0x1101201010001,[.raw 2 0x177ddfd 41 0x374501eb422d410a3e03e03d01a53905384b3701a035412f01fa2e0127201104b01b01450144013b06]⟩,⟨2,0x9d399b730c028e0f604bb12,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401450144012c06]⟩,⟨2,0x3eb7d47955525aa9c162b86,0x10110201110,[.raw 2 0x3dd7f57 38 0x1450144013b065f424b3d413a0f3801b9351e2e3c2c032701d22332220e1d1812081102981b]⟩,⟨2,0xb1619babaee56420dc2468,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x7baab11b6ab59ce847b2950,0x1010010201110,[.raw 2 0x1df7f57 33 0x140023c457d3d053b018738373101822f01fa2c02290a22301c0219041302fc19]⟩,⟨2,0x20d25344a243065183f6234,0x10210001111,[.raw 2 0x3df7f55 12 0x13002013d0139012e022308]⟩,⟨2,0x37e164fe7c121d2a71b4f14,0x1110010000102,[.raw 2 0x15f7fdf 14 0x1420202450244013d013b01350a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13303.length) := [(0x8aceafa4f72064b20e5646,1,39),(0x26fb0b558662c6683638e0,13,39),(0x1558e416011091003b413304,13,53),(0x584b296b4368c31ced6d8cae,13,69),(0x1bf1e14b91bc2aeb50b734c,14,14),(0x61611b8d0e8e9e0d2354be,14,39),(0xa635ef83d599c0a5e0a73e,14,45),(0x25c9dbb1bd176c37b051d150,14,60),(0x1291eaf02ba192bbbb4b6440,14,61),(0x9c2a71c55ed2df8fd11fa02,14,65),(0x19acf59917b3793176d5b6d2,15,69),(0xa3ae52bfb192cc2182b770a,16,54),(0x4734acec12d3818e78f6a95e,17,44),(0x1b90732c62422b250cb5d8fc,17,46),(0x28dac4c1020decaff793c1c8,17,58),(0x11d78a9d3aa219a3daeeb7ec,17,67),(0x677eaa6e2a3b56a89486ed2,18,46),(0x21b873a015f31d36cd3bc230,18,64),(0xc843096b050c6ef71547146,19,58),(0x21459e2b07fe815a514168ac,19,61),(0xd2da369bc9951ae1935492,20,44),(0x1070f79bbc06db3775109e4c,21,66),(0xfed2845abb0ba741362dece,22,44),(0x23139c0f9b8619b3c120cad2,22,66),(0xdff87852c5b2e289f3bd55c,23,46),(0x3fcde064d25cb3739c12eb8,24,24),(0x2aa84c37caac3138829bc86,24,39),(0x1ebfe37cb095007de6db6b8e,24,62),(0x9c441445276f58f78e6cb60,24,67),(0x716686c9a8f17492452e860,25,29),(0x1070f79bbc06db3775109e4c,25,53),(0x1da61ac5ad1beb432b6c9f0,25,61),(0x721d45918637c6d1c31ba6,26,39),(0x2196dd6bbce59ae05dc2e26,26,46),(0xcbfbdf9a5e3bb8c07c27c8c,26,58),(0x11d5cf1ccfa5d7fccba248cc,26,66),(0x2e92ef08dda061bb3329eb72,26,69),(0x117482f4661b07e6866d2a2,28,46),(0x63526e5f1b27c0f0cea2832,29,39),(0x14e58f331f980c3b4fd9668c,29,44),(0x6c543e9e1e0b4d23afe2b12,31,43),(0x1dd5f1cea6e63c415797bd58,31,64),(0x1a2ae89a5250e4578f802a9c,31,65),(0x1a3cd2165172e41ceb4d3470,31,66),(0xfde360294e13d7e2d5c34a8,32,57),(0x197c36b052938b60059eff2,33,39),(0x8fe0451b62794cf14714839a,33,46),(0xf6d93732101cb5f7b7977f4,33,60),(0x2e0ffd1d1bce144075b89c8,33,66),(0x117a3e93ff4632fc14ddada6,38,44),(0x9ed8479e3a82791931b842e,38,46),(0x3bb1ba3c94f4c1fdbfd6b68,38,57),(0x18dcd8b238cd458af1124ddf,38,69),(0x52d1c2ab1ffde3a947aa10,39,39),(0x349cb1f259af8a4b10352dc,39,43),(0x33c20b005080bd8af6f9ced,39,48),(0x3d4067827ae1b6bb1176c3b,39,59),(0x101cab728583afbed85e282a,39,64),(0xa82bd6b6915ffd991573c72,39,67),(0x894ce4b4851d4ef31e4efc1,40,56),(0x1c5a48672f62beaaf109408,41,53),(0x12cb221b89e3d2c41535ea0,41,56),(0x4485f06806f5cd03208957a,41,69),(0x40d6dca04ba7b2fdfd2e2bc,42,46),(0x55641d262c504febba8669f,42,56),(0x2ba34762ff4393c05010e95,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13303

namespace W113Vega13.C00.N13304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x122316ac8e87cadcbb4c20e82,0x1001010120100,[.raw 2 0x1f777df 10 0x14302013f0203020106]⟩,⟨2,0x1e4a6fd34faadd50c0e1a83ec,0x1001010110200,[.raw 2 0x1f775ff 8 0x143020133020104]⟩,⟨2,0x5522054b275eebc6c5bcbe49c,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020141020104]⟩,⟨2,0x4324978114b8140837d02178e,0x1001010110002,[.raw 2 0x1f775ff 15 0x1440143013f013402090133020104]⟩,⟨2,0x8a784091fc0c03dc4751af2c0,0x110201010001,[.raw 2 0x35fddfd 23 0x13f020f440f3e053a05370f300a2c0127021814011e13]⟩,⟨2,0xefa45da1581be541bfcc883a,0x1001010101012,[.raw 2 0x1f77777 22 0x1440203043c4355413c3f0129012622210a1a01910f]⟩,⟨2,0x448013260629f6b1e3b9da67e,0x120101010001,[.raw 2 0x37dddfd 8 0x13f020140020904]⟩,⟨2,0x3e18d4c4b6870d1652bd87e72,0x1001010100012,[.raw 2 0x1f777f7 26 0x1440223423c412337012801263e210e200e1c0a1a0e1801be15]⟩,⟨2,0x8d0a2957f39fed26b92d1210,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x482b506cc1031ce7c161a2e24,0x1001210100100,[.raw 2 0x1f777df 10 0x13902013f0203020106]⟩,⟨2,0x348aeb5c1bc8d36b802920bec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5f902a6f11bde49ce668c32e8,0x1011010200011,[.raw 2 0x1d77ff5 43 0x89a444b4302ac4207cf4001e13b01963802f7350129182801962203c21d01a0165a140ea11b012c020304]⟩,⟨2,0x13350f3ac14cc2ca965a329ce,0x121011000011,[.raw 2 0x3775ff5 10 0x132020140013f013e06]⟩,⟨2,0x3138e3263b7790e439099bc98,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x3e0eabcbe2f8649e70dc68868,0x110211000011,[.raw 2 0x35f5ff5 8 0x132022404013e02]⟩,⟨2,0x4ef969d81913760bce13b1048,0x110101001112,[.raw 2 0x35ddf57 15 0x13302010401440143013f01340209]⟩,⟨2,0x8592afaac35d20c5838093f08,0x2001010100011,[.raw 2 0x3f777f5 21 0x144020543054105400f2e042102180211020e1411]⟩,⟨2,0x95989c3d78cbb71f03930d70,0x1101201010001,[.raw 2 0x177ddfd 29 0xf441e420a413c3d14390f370f350a2f232e021d08115017013b020304]⟩,⟨2,0x115a3d99eea5756c03920d0a4,0x110101210100,[.raw 2 0x35ddddf 43 0x6b94301af4102de3c02de3b01af3501af2e048d2c132a1a29782107ac2001d21d4615158c1b0144020304]⟩,⟨2,0x5fa8beb00720b1b78f1f5eae,0x101101210001,[.raw 2 0x375ddfd 25 0x3c44553d3c383c2f01912c012a0128221c0a1a01e613014002]⟩,⟨2,0x7c8b78f1ec66782acf539250,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013b020b020306]⟩,⟨2,0x19e93c1941b4d75c94a141f24,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1881ddbd171d430a4b1fb27c,0x110110200110,[.raw 2 0x35d7fd7 10 0x13b020b040135020304]⟩,⟨2,0x123e6ee9f9d160fc76aaedce,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13304.length) := [(0x5ee4785c6adc26e3cb541d54,13,39),(0xfeac63195d4b2489c0687722,13,55),(0xb0259f73ce507922cee04e5e,13,58),(0x1db24bd791aaae9b24a1082688,13,68),(0x2b5338677500fdae8f0a647c4,14,14),(0x304b380eac738c38f4726a14,14,25),(0x368ba51eb7e5ca3f54f7749d6,14,55),(0x96585d4df843726017f0e1cde,14,60),(0x463b05ce37ce5881e34fe6cf4,17,17),(0xc57ac74255f427e9b657f4e44,17,44),(0x46c8e0f418b1eb7a2b0ccab06,17,58),(0xd6ddb15e883e9eb6a08908146,18,46),(0x10a566e161287663a06a13cb0,18,58),(0xc80058640362f08fba9043a6a,18,67),(0x1eae70524126cffa45015ebb6,19,58),(0x1f9cc8fc0920d0721c570ca56,21,66),(0x99e3d60fc21779c21e21ee04e,21,68),(0xe32a209b797bf2f8b8f8c0b0,22,55),(0x64b29135697820957fb0bc9c6,22,66),(0x18d5cca34f5a9f776240ea97c,23,29),(0x16d038c12c314c3b0cf6b027a,23,46),(0x6cf4fa67e287fa7fd51dda890,24,24),(0x72a87f36599e98c5d0b4deccc,24,32),(0xb2d9793315cb71ff555938ce,24,39),(0x51932033695080e9a0d352c1c,25,29),(0x4e30f412ba39faf2b49b12252,25,53),(0x67ffd2d7ef85e06205a1918fe,26,46),(0xa727daece92ff5e38e560ae56,26,58),(0x8bd069b83d264fe1a7927006,26,66),(0x4720a1f221e10c41334338b2c,27,46),(0x86e7c8d141f3bfd1bed152c78,28,46),(0xdb835fbc14aeec58dd5649b80,28,56),(0x1e00ad90be21342935ad7824,29,39),(0x528e572d15a5adaf04813ed2a,29,61),(0x25036ae9386082f79a5d566d0,31,33),(0x152dec09f441b9046230c40e0,31,48),(0x8276b955e2cc7d17f7a2d0c8c,31,51),(0x6d80d393e2e2d54729373c88c,31,65),(0x3d2eb83f50b7e4c668c4908f0,31,66),(0x18962a66ffda2f9fae492744e,32,57),(0x1ceb89756729d2d444614d442,32,66),(0x97a9cc96824c9e27cec8318a,33,39),(0x29be8e5df1ec3d51b71a5437fc,33,46),(0xdb0c4160b1d67a6c954dfd8c8,33,66),(0x85d294a3da2d19a0d1e73c1c,35,38),(0x1c6196a348a6d150ccb3ee784,35,40),(0xd18b1a13fd19f54492663c1,38,39),(0x1ce8215e829d0ab037519dd40,38,44),(0x1d85469d04c2dd126f135660c,38,46),(0xdad3a53b481c7580a1cc87e3,38,62),(0x58f3c9a2e9b19a036ed9ae3b9,38,68),(0x1bef4af4f3beac9aa5aa735e,39,39),(0x17607fe781f539edbe13f1b77,39,48),(0xf7a7dc630991e620786b969a,39,54),(0xf90638b18e2df6caa0713759,39,59),(0x5a7bb70cd21e4b887453af0c,39,64),(0xa14a64cb965cdfbf29373610,39,67),(0x591bd5512217b759e6548950,40,46),(0xfb1e0e924d87c3e8796531c2,40,56),(0x14f4d8c0b473f5dc8a66c4d40,40,64),(0x1613b8378759b55af550ff78f,40,67),(0x1e73264e6ba767be23e1f64c,41,55),(0xa0ce54b5204e89afa36a3564,41,56),(0x53eb93620f7503ced02da1ca,42,45),(0x6fe145d40597c3a371f263af,42,46),(0x9cfcd08699fce082867d3f4f,42,56),(0xdee4e4300a552a13f1a6ea70,42,64),(0x295a4493dc282af06a3229ea6,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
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
theorem conclusion : AffineWireTree.Solves t13304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13304

namespace W113Vega13.C00.N13305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf49fea38884d29486fbe34,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x2856c4e25e908eceeb4904,0x1001010101112,[.raw 2 0x1f77757 10 0x1430136013106013f02]⟩,⟨2,0x512a748674ab8f0344fb54,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020104]⟩,⟨2,0x14f9d47ae03b6ec6e6b6abe,0x110201010001,[.raw 2 0x35fddfd 12 0x13f02014301390136020108]⟩,⟨2,0x8439c2c6b4c2cbfc56c06c,0x110101000112,[.raw 2 0x35ddfd7 8 0x141020104013402]⟩,⟨2,0x3d347f639684ed00a73086,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x57b16d19a838fdaa72c23e,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020136020104]⟩,⟨2,0x31ce9348d5da14b12369e4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x243914428df267332f850,0x1001010210011,[.raw 2 0x1f77df5 18 0x13b013a01350601430140013e0138012c0a]⟩,⟨2,0xbbbccf88cf0fc071731226,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0x9c7e146ad491f2bc17e418,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013e02]⟩,⟨2,0x305a3124c86caf05516306,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020143013f013606]⟩,⟨2,0x5dc4a143f8e1fb8fc6a5d6,0x110211000011,[.raw 2 0x35f5ff5 8 0x132022404013e02]⟩,⟨2,0xadc8721be6508c97368fb2,0x120101010001,[.raw 2 0x37dddfd 10 0x13f020140013e013206]⟩,⟨2,0xa0001f9dfa498b8a51ab22,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x235e3b9193403c517748c0,0x1011010201011,[.raw 2 0x1d77f75 10 0x1400132012f06012c02]⟩,⟨2,0x595a6fbbd4fde4f844f344,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201430136012c06]⟩,⟨2,0x8c72f276eef1193cc265d2,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x6594d93992d7bc522dcffa,0x110101201100,[.raw 2 0x35ddf5f 18 0x1430140013e0138012c0a013b013a013506]⟩,⟨2,0x32c72d264dca6eda1061c0,0x110110201110,[.raw 2 0x35d7f57 29 0xa430542233b323a05381e30052d0f2c022750221020081e5f19013502]⟩,⟨2,0xa3bcb1ff7949c2a6de0716,0x1010010201110,[.raw 2 0x1df7f57 25 0x140020f3d053b0f3805310a2f142c0a22041c021904122815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13305.length) := [(0xd891d5812820bc4337e88a,1,39),(0x58a97b5a1b723f16a5cb24,13,58),(0x64cbdbe8baa81ca285438e,13,61),(0x93664468656d975eaeb64e,13,66),(0x224b9beaaaa8d0ea388d5c8,13,67),(0xfa19a26a3b176ac626e52,14,39),(0xcfb031c33fb511659d9d2,14,58),(0xaf4c2819eba425fcb32712,14,60),(0xabaf391e8044937d78890c,14,66),(0x4da01695b1a6a628dae6780,17,44),(0x4b98e70c642cc720a870,17,46),(0xd193df36791d928ab999d2,17,58),(0x26152bfb9493be6e1e1894,18,35),(0x19c0b85ce9a7e2cfbf90252,18,46),(0xbdbe6ad8942ea8aa4c2d6,18,64),(0xfe4459c9f4e7af22922786,19,58),(0x4e9644190a09dc7f81a7d4,19,61),(0xae07209f497b14f479b47a,21,66),(0x2a8f65693a94f33b4e3c922,22,44),(0x1355dedbf11ebb132a1eeb6,22,58),(0xd546e860f0b64991593930,22,64),(0xf24faf188317408f506c6,22,66),(0x1336ede5b550d5c67a3f478,23,64),(0x1ce1a6f7f0aa7e5bae48abc,24,24),(0x60dfe6aec756f6697e4c9a,24,64),(0xe6151cb8598840cd1a6568,25,29),(0x2bca8106aade9a31baaa914,25,53),(0x38e06569d40cec673a03730,26,35),(0x964567aec2004cfc55977e,26,46),(0xdfb1991f8a99ef0c38c63c,26,58),(0x1e9908a32a38cd9f68c7362,26,64),(0x20cf5b7a5f3b307c4ac711c,26,66),(0x5dbec8d2414c30a4a45492,28,66),(0xc8780c3e19e4f85ec9bae,29,39),(0x1282f23314b61dd74293d16,29,44),(0x1fc841dab92d7fd42b7fdc2,29,57),(0x5dbec8d2414c30a4a45492,29,61),(0x2541c8c89e0078d7af5565e,29,67),(0x32ec4db1a96650d9fe20e2,30,66),(0x77a1036396f610794e9a76,31,53),(0x2babccd1fc88ac4f7852fde,31,64),(0x4789314527f71f0fc15f90,32,57),(0x496dee80d1be6added59a,32,66),(0x3b51da7df86aaf2970edda,32,67),(0xabf104e304e400fee57802,33,46),(0x910d1bf744c1b91029a348,33,53),(0x388f631d7d0ff881367ca8a,33,66),(0x4f4b3555f2ae590a622a724,33,67),(0xb946527856dcaf9a82be80,35,40),(0x1c6626a46a6025e75233be,35,42),(0x38c8fec7eca5a92d7053b6,38,57),(0xa859a196349f60ee39ed3,38,66),(0xc4f084f7162fa42ccd0ef8,38,67),(0x332f90b8b6ababf6fbff58,39,43),(0x271a19cbd54908dd02203f,39,54),(0x16ce499ac363202d0b4c38,39,57),(0x13f85b605e17cc0215349b,39,59),(0x29c91e3c5275040f0979d7,39,60),(0x5a997d3439be23ef1a66f1,39,62),(0x5852eeaee3235f7cfd26a8,39,64),(0x57483e8e4b41273c3e60ed,40,56),(0x2428973f7b6b458a661c9b,40,64),(0xd3ad5f74ef5b147c98d09,40,67),(0x836a093c5853efedcfbc,41,67),(0x38c7e74a126e4a64f5fbe6,42,56),(0x20350200c34496257d2a84,42,64),(0x5c5bbbcbab3fa3fd45b4125,44,62),(0x239cc444dbe5c21bb78eb41,45,53),(0x3f21edfd23d963308305b76,46,62),(0x36b3a9f1df6b17d03d4ad7b,47,55),(0x2a9d8a31daeb1f9bc2d9da1,53,58)]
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
theorem conclusion : AffineWireTree.Solves t13305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13305

namespace W113Vega13.C00.N13306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa8711159217064dc5ae86de,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020104]⟩,⟨2,0x5550c45fb35c66b60eb6162,0x110101020001,[.raw 2 0x35ddffd 8 0x13f020136020104]⟩,⟨2,0x11045cfa2cbe2bf80f03e160,0x120101010001,[.raw 2 0x37dddfd 10 0x13f020140013e013206]⟩,⟨2,0x7090124f4a8a44a51c70d1a,0x2110010000111,[.raw 2 0x35f7fd5 15 0x13c02014201390135012e0203020b]⟩,⟨2,0x72fb5026cdf9d0779faedd0,0x1110010000211,[.raw 2 0x15f7ff5 10 0x13c0201420141013606]⟩,⟨2,0xadbf05cd7381bc975e7112c,0x110101010002,[.raw 2 0x35dddff 8 0x13f020131020304]⟩,⟨2,0x24b035d4fc4b333807c14ac,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0xf0b4fd433b9fbe026d84442,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020141020104]⟩,⟨2,0x2bc5e3204391717845f3e58,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013e02]⟩,⟨2,0x38d05e82401621cabc21112,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013202]⟩,⟨2,0x3eafe1dc8210018011e39e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xba9ac90ac55dbbfec495cf6,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02014201390135012e0203020b]⟩,⟨2,0x490a9dbab4972168839d2f8,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x1cb0ace9995b8435df33b28,0x1101201010001,[.raw 2 0x177ddfd 19 0x141013d013a01390135012e020d013b020304]⟩,⟨2,0xab926c7e469386c44d055c,0x10210101110,[.raw 2 0x3df7757 19 0x13b0203040141013d013a01390135012e020d]⟩,⟨2,0x1c9cc9715280acb86aa11c2,0x1010210101100,[.raw 2 0x1df775f 29 0x2341019b404b39323823302d2f282e01285a241020101801be17013d02]⟩,⟨2,0x50df1412b8909d975f9c906,0x1010010201110,[.raw 2 0x1df7f57 25 0x140020f3d053b0f3805310a2f142c0a22041c021904122815]⟩,⟨2,0x590e951e1679baeffb13c7e,0x10110201110,[.raw 2 0x3dd7f57 10 0x13b0203040135020b04]⟩,⟨2,0x4a1e4dc5c15000969084450,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13306.length) := [(0x497b47df1db37c754ec268,14,39),(0x1387e70b02c5ecdf97ab8448,15,35),(0x149f8fff0d8cecaac59a8776,16,64),(0x1831d717d1b0ddd296d96ece,17,44),(0x84b62167dc51b9504fd816c,17,58),(0x48b806ed525b99e8beeaff2c,18,35),(0x138d9e4d3637b03784b6f90c,18,58),(0xe9f3e2fe4cc940004332bbe,19,56),(0x1a703b1d1ab9e16f99849ab2,22,56),(0xfe00daa4d33ab331b738ac6,22,64),(0x96fb78e60632bdcab8e054a,24,64),(0xa88548c05a76e1774bd1ef0,24,66),(0x7cdc67b2f1f0f08a42936fc,25,51),(0x26287834c4a33a258d24b580,25,53),(0x3ef465d3cd829f0796335b4,25,56),(0x68e98a169376c49184ca5c6,25,66),(0x1f5350becdd00392897e711c,26,35),(0x162fc7c2069d1252558cb464,26,58),(0xaa79127e281a0bc964d9730,28,35),(0xd52a496ef43170315d784e2,28,56),(0xec20eab3855537b1af872fc,29,36),(0xbbf7f21bd9a07debfd439a,29,39),(0x1bec371c6ee6456a6de910b0,29,44),(0x6d0398d9bdf5e27a5e06fd4,29,59),(0x14dfba85237b1d85ef88a7b0,29,60),(0x115c77ce62e28dda05650296,29,61),(0x41d5782d52c06918d8658932,31,64),(0x4f70089eb6aa8ad4bd06fa6,32,58),(0x163b00f19f538c1f9451f754,33,58),(0x4a6c70111a3e147ea0a00fa,33,60),(0x1460ba99d078403efb5a8340,34,54),(0x481eb764d72ab6d63e0a1b58,35,35),(0x216c1156d64db45b53d4cb4c,35,58),(0x168757afb685a28244090f3e,36,46),(0x2d7395b604098f876fbd9fa4,36,55),(0x44ec919560d918d8e5f7116,39,43),(0x217f9a5cdf873cc044f12ee,39,44),(0xf15c63802f4db8a31fed0b,39,45),(0x6c0c37d2c94b8ddfa7e81,39,49),(0x241519ecbf089885ee611de,39,54),(0xe632dcb676f23f76f285b6,39,59),(0x13e8061695999e4faa76e28,39,60),(0x2d97152769d214fc5feab2,39,61),(0x15c9195c7907a4c55a7e871,39,62),(0x72d2f38c1ef2a0495f4104,40,56),(0x30d61468650b1e124bec34,41,56),(0xe48313715098ad083a1d04,42,56),(0x11b7a1027eabe681478b53d,42,64),(0x61e294c3f054802b9c3ca706,44,51),(0x2dde1a04fedb32bb0aeacf7,44,62),(0x39be569bcfe8def0c2444988,45,60),(0x17198a358b47beb0fb0e2ab2,45,65),(0x61ef7250970830548a1f7acb,46,47),(0x1cb944a8dc08da522d18b693,46,48),(0x6d7e31ace9142d7ecc6b7e8f,46,51),(0x25b8d057b6fd6d3db9a0a95a,46,61),(0x8b611acfef181edac702f31,46,65),(0x4a857f4557f550385d254d25,46,66),(0x15e79e52bd65dabc4ef5f5e,47,56),(0x17896e2de31f573075e1a6ae,47,64),(0x62974b8efe6bae213ac22bf1,48,56),(0x14de1c1211934191c9bd78bc,48,64),(0x1385296b63c503664880248a,51,58),(0x48d50ccfa57f9ab2d155143,53,53),(0x163cb54c84514303593711d9,53,55),(0x5938950f3b228d352b9dea5a,53,58),(0x2a2565cc4885c01ac0493bc2,56,56),(0x3c4108107481a9e1137b9745,57,62),(0xb85bee29c2b4838366c82f1,57,66),(0x382079e8c276e2ad09a762b8,59,66),(0x2695732c3c12b61305ee46d4,60,60),(0xf08822ad893fcb3b7b5a81d,60,61),(0xcf93bc1dc18a9b1a6cfc318,60,65)]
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
theorem conclusion : AffineWireTree.Solves t13306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13306

namespace W113Vega13.C00.N13307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4c2a5696c50da8ceef9ebb6,0x1002010101110,[.raw 2 0x1ff7757 17 0x13f02053805350533061d0218020f0f0d]⟩,⟨2,0x60f37a83e205fa8cfbc6db2,0x1001010201110,[.raw 2 0x1f77f57 30 0x13f02053c0f383c352d2d0228018c240a23782202211a20181d02197d19]⟩,⟨2,0x38d189974a5379b6e7ecefc,0x112101010001,[.raw 2 0x35dddfd 17 0x53805350533061d0218020f0f0d013f02]⟩,⟨2,0x4a99c0c1a037d7afe585da6,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0x4ae3ab14d5d60be1dea7f14,0x1010210101100,[.raw 2 0x1df775f 12 0x1390130012e022308013d02]⟩,⟨2,0x48daa19decb623a048c3cfc,0x110121010001,[.raw 2 0x35dddfd 10 0x1380224020406013f02]⟩,⟨2,0x42d26d3292df29ee503381a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d89ea66f81f6ae563be196,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x428bc89116351f118a510e2,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x90aab4aaa53a754e0b2f62,0x101201010011,[.raw 2 0x377ddf5 12 0x13d0201390130012e022308]⟩,⟨2,0xda07d8843cb0fa0c46249c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13307.length) := [(0x838b6cdd017bc336d7d913c,13,56),(0xa0b3960c825c947837a712e,14,63),(0x3d5f4b15bdeb4402887c16c,15,34),(0x1794db3a3390af20fdc9c5e,15,53),(0x6f708a93e330643e1e378ca,15,60),(0x9f85cd56a725a2612689f4,16,46),(0x3fa08d031fbd6f86364664e,16,55),(0x54ce56119b0415394631f83,18,46),(0x9df277830e0ae64a62ac97c,18,60),(0x3985ec25add5758454f89f6,19,53),(0x219d8804509b98407cd82c0,19,60),(0x55321c623b1e79dced35a04,20,36),(0x12720b63d5ba7f4ba6a78e7,20,46),(0x166c7874e3ff8e8ed4b777b8,22,36),(0x4cb68a1a943f3299583d2b2,22,55),(0x12b59205f2930a1608bbee60,22,56),(0x9fbfaaa58c6eb3382e8b4c4,24,34),(0x157efd2ceb535fd59451ff38,24,35),(0x53d074c91e9d5a5d4baf593,24,46),(0xe04cc8240978fdb394d6416,25,53),(0x879fbb6aacc64d92f81146a,25,57),(0x9e761f59e9410255bdbb116,25,60),(0x4e30ee0638cdfa9acaf4568,26,35),(0x1fdfc7b5868d0afabe613e2,26,53),(0x44eb64c66292b3d91a93aec,26,60),(0xa259c2a5ed751fc80d7f799,27,46),(0x1268a2efc5bf7e472967bd9a,28,44),(0xe9f3573b6aca7b25f96e7ea,28,56),(0x127566aaf90e4401dcf0d260,29,36),(0x479bc032b91d07a5e2c8ca,29,39),(0xdeb2abb877bce7c514d9e86,29,44),(0x51d5f29d0787de106959d41,29,46),(0xd297e6d91ec10fbb711c10,29,56),(0x93d883fb4d82177b4283aa,29,57),(0x379ebb1b548a575618b6cc8,29,59),(0x163782f22476377b4df90972,29,61),(0x588a7d981c6604979716d88,30,53),(0x21fd795096d77503822dbac,30,56),(0x7664ca90cf352527545377e,30,60),(0x4a9284b62a2a249e873dffc,31,48),(0x6133e42dcc1001663ede8a4,31,60),(0xa5c7fbea02feb7b9ef00d14,32,44),(0x16178ae579fa1366f4cc24d4,32,51),(0xb1c99f3cc363eab6c54da36,32,52),(0xa00ecde8449da2647b24242,32,53),(0x207ed450bfe69c2a761304a,32,56),(0x5f55ec9c5de8811bfa9d0dc,32,58),(0x18671dec584694dd16100e68,33,36),(0x6e96e2f399bdb22c2d8c6ec,33,46),(0x54a197336af279ee645416,33,51),(0x7251f8275abba7eb2e8f6c2,33,56),(0xd4ae124510f192ad507a02c,33,60),(0xc7856dd95972d58bfa3cb6,34,40),(0x920151ed332822db5376320,36,38),(0xf086a51f6b2d86c06ee68,36,40),(0x16c46f33eab49b7eb68a5b8,36,41),(0xb7dfa0bc42d920e0e3dc11,38,56),(0x295f20cc9d26fef4caff80,39,46),(0x62c19103057df29a69de8a,39,48),(0x62fb0dcfe4b3dc114aa3a5,39,55),(0xbf0a8266bf962ecdab252f,39,59),(0x8e8806f7f25a1fc02a549e,39,63),(0x1004590f44dbd934acd88a3,40,46),(0x3bfd13ab2e9883b15366a2,40,48),(0x913ecb06963763a6414342,41,46),(0xe36ce8fd6fbb99119ffab2,41,53),(0x338cd4b9e084be9f859762d,41,56),(0x8dcc3dff57bffe277aca04,42,44),(0x4107b9c1daa51a1513d136,42,46),(0x71eb23010fc61f98088478,42,60),(0x6323c6097b9b84cc710467,44,53),(0x3d461ab70524bb5d0867cc9,45,60),(0x2ff0ae3a343c21633b48b3c,47,52),(0x15646c53b5b4b3465e5b3028,51,55),(0x54b6d140d83132ddb565e68,51,58),(0xd6f7d3c17adcf37545767b3,52,52),(0x208af4d5614eedcc2efe7005,53,58),(0x53bab785fe04d3ccc681302,57,59),(0xdacbb3a92f47255be225773,60,60),(0x78ac72e362b112b5a31c12e,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13307

namespace W113Vega13.C00.N13310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1c72060ac18c70365e3eb472,0x110201010011,[.raw 2 0x35fddf5 10 0x1400224040139020304]⟩,⟨2,0x119d6ddf355a6afef5e3d8ae,0x112001010011,[.raw 2 0x35fddf5 8 0x140020139020304]⟩,⟨2,0xddd5eadc225ee14e898494e,0x121001010011,[.raw 2 0x377ddf5 12 0x1400201390130012e022308]⟩,⟨2,0x109394cd2709af9351a942c8,0x110101020011,[.raw 2 0x35ddff5 8 0x140022404013602]⟩,⟨2,0x5bfbc73b1804b406dc49a70,0x110101002011,[.raw 2 0x35ddff5 6 0x13f02013602]⟩,⟨2,0x1bedf0c09f32e55d9d35bb9c,0x110101001012,[.raw 2 0x35ddf77 29 0x13f0205401e3c053b143823350a300f2c0a220220021d0a1a10183219]⟩,⟨2,0x1372c8b0e4c4218c36ec7452,0x110121000011,[.raw 2 0x35ddff5 21 0xf3f2d3e0f3901291e240a1f061d06184611013602]⟩,⟨2,0x186995943e898b3dbad3f414,0x110021000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x4535076dc16e1f3ad4af196,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc411c9c2265551afe6eec22,0x111001020011,[.raw 2 0x357dff5 8 0x140020136022404]⟩,⟨2,0x23ae233e5641aa9777723abc,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020140022404]⟩,⟨2,0x26ac462fc9070c5297581cc,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x18c9884d684c27f1ffa9d382,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x363ea3271395cf071ef932e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x9a5da50f17e71d2183e800c,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x1d08a95dc72a9eb3f44d8f8,0x110121011000,[.raw 2 0x35ddd7f 17 0xf3e052e0220021d06180a030a0d013102]⟩,⟨2,0x2cf4f0dc9a7cc434ea92f40,0x1101201011001,[.raw 2 0x177dd7d 27 0xf3f143d233a19390f3714351e330a2f192e021d08114b17013b02]⟩,⟨2,0x5744f89a253b16bd8d19298,0x10210100110,[.raw 2 0x3df77d7 27 0x13b020f3f143d233a19390f3714351e330a2f192e021d08114b17]⟩,⟨2,0x94a284cfb30c0e449a626,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0x7967409207a1328d77812c8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13310.length) := [(0x8271e07ddc1bde2c5ca6f06,1,39),(0x4a1e41f3c5da8f498821bac,13,56),(0x38c58feea52a0d3a949b2e04,13,60),(0x1cd97f57752167e6d2dc206,13,63),(0x1cf3046bdfcf16ff1e76748e,14,60),(0x9ab6b7426553350c244a4de,14,62),(0x4f51517239277a840159dc64,15,35),(0x17df4940b15f06e713500c2a,15,51),(0x7c312d7ad3967c9913782f6,15,56),(0x307653681205c14df62195b0,15,63),(0xc1d1c6efa77f3a1fa3e1ee2,16,51),(0x42e9afa09c4dd9b9927750a6,16,60),(0x27e1f3b83624891bac0b4738,17,44),(0x33f034fdbb06f8b0ca675200,18,46),(0x8045cf8f42bf919ce33f5db6,19,64),(0x2db012f8317db36077503ff2,20,57),(0x39b37c92fab8999b8f1cabc8,20,63),(0x5a4fb5ddf300d58d9a1250a,22,48),(0x6756f7501133897f4b446832,22,62),(0x3f827b8547a48728f781a594,24,24),(0xc5c3221d86cec58a87c0d96,24,47),(0x2935a8ba9a84d51fe53ab522,24,56),(0x1a6f6dd08736e92d24bf9bc,25,53),(0x3a2c0dfc60c7282981013540,25,56),(0xec1da4a25386471dbca56a8,25,57),(0x4490a67da4c1484c64c34a62,25,60),(0xd0d60c4b71ebfe9c836c8998,26,35),(0x7195d645c78ee5a789cd8364,26,53),(0x22328aac43a0e39c9137e1a6,26,56),(0x501a90b0ba30f39e285b4e28,26,60),(0x1cf93fce1f9721b95c7cee3c,27,53),(0x464ad1a910c9f131a043e456,28,62),(0x34cb755e849cc7b50fb2c98,29,29),(0x1ec724516f0b5443f45b15a,29,61),(0x66273bde8df7074f88c7d9e8,29,62),(0x13a2ad0112113dac5362e944,30,35),(0x49c3555d34cc48edc750a730,31,35),(0xfbee88e00546fa84f62adda,31,46),(0x4dbb4415cab1738679faa6ca,31,60),(0x58d1e988bfe3f0c9c0317548,32,34),(0x2805dd1d1a145e6b9fbb350e,32,51),(0x859f08ffd98a67e8f6a8a18c,33,35),(0xc5a284271a06622fd612d0,33,39),(0x225e9ceedbe34c75a607bff0,33,51),(0x32daa70120d49244e5f17f68,33,53),(0x332e0b854b9446f6d7c3a78a,33,56),(0x9a36a9fcc81509189e75aeee,33,63),(0xb0688c0af0f106d707fb34,34,40),(0x76d217be6897dd799031eaa,35,41),(0xb25fad2f201128a0d885de6,38,57),(0xc13447cad79b7c806f7d819,38,62),(0x1df3668e90218f17a07e243,38,63),(0x52dd17ce3afb473511a3138,39,43),(0x46c6ea1720528e6ea66bd96,39,44),(0x53c1cbc39a7d6f3e31a49f1,39,49),(0x2c6803bc1b0a13ffdae7fbe,39,53),(0x59a0ecb752a37e94fbf31dc,39,59),(0xaa7084c3ecb304cdb6255a,39,61),(0x63f99f0064de6ddf0901800,39,62),(0xd3baa45b5fdbf54f351490b,39,63),(0x20c01a0c95c76e274cdce4f,40,46),(0x6e16b009d694a14c6eb6701,41,53),(0xeb18bab4de973ba64f86718,41,63),(0x9715a872a087227c6a14123,42,53),(0x29de253756e55a71accd0f7,42,62),(0x4cbde9258c7a57870eb0e3,42,64),(0x3128c2b31ca6205c7110e1b0,44,44),(0x2e4540e01f2128ce544123cb,46,47),(0x9bc5ec434c808b1acea915,46,51),(0x26fbddf0a2e1f7f94cea0c78,56,59),(0x4c0598dd162692398a0d89,57,59)]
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
theorem conclusion : AffineWireTree.Solves t13310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13310

namespace W113Vega13.C00.N13311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1fb57ce71b35b52c008d4db4,0x1001020111100,[.raw 2 0x1f7f55f 15 0x136021e401e3e01290a1f0c1d370b]⟩,⟨2,0x282b214176ea04cef30d88c8,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d0140020104]⟩,⟨2,0x1fd39c1c6ad00925029f7bfa,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11014002]⟩,⟨2,0xbf3fb057eb927f6ccb68f32,0x110101002011,[.raw 2 0x35ddff5 6 0x13f02013602]⟩,⟨2,0x12e1c45dac83024f709705ba,0x110121000011,[.raw 2 0x35ddff5 15 0x1e401e3e01290a1f0c1d370b013602]⟩,⟨2,0x14d6eaf0405f7b1be427b406,0x110101001012,[.raw 2 0x35ddf77 29 0x13f021e3c053b1438053623350a300f2c0a220220041d0a1a0e183219]⟩,⟨2,0x18983b806bf8df057cb08ff6,0x1001010200111,[.raw 2 0x1f77fd5 21 0x131020540053f053e052e14230220041d04180a11]⟩,⟨2,0x19a8dad7111b8a03e33332f6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x122198b93a4dbd358b86ab10,0x110101211000,[.raw 2 0x35ddd7f 21 0x540053f053e052e14230220041d04180a11013102]⟩,⟨2,0x7ef6b189dddc8f44e937c70,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2c9721088a764e7bdb9e6a54,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf6a01f1ec56835a23848342,0x1010210101100,[.raw 2 0x1df775f 23 0xf400f3b0538053505330f2e02180616020f1e13013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13311.length) := [(0x1d7492860316edb00d8395b8,1,39),(0x4c212d87407891b483fe0c46,13,53),(0x6a284686fa6385ffdbeab86,13,58),(0x2f9356a33fd82315a41c2076,14,53),(0x749a5daa541df3d7509e26,14,60),(0x3af382aee9ef0096c1a4e7aa,14,62),(0x3059b26fea664f01ab35458c,14,63),(0x9f9dd606f685c9c9de11b08,14,64),(0x73921f91af7c0faff1bf048,15,46),(0x2c3b9a08fc9d05ea1530ecca,15,62),(0x2522037e6b39308492fa4006,15,63),(0x245c678b241daf933b18150e,16,62),(0x1527f3d027f296ef746212c0,17,29),(0x1640fd56814a19943f75246c,17,44),(0x922dd748c16aa612d0bc030,18,29),(0x445a12e8efbbda3ca4443288,18,35),(0xe0bb3fee7d0468b40ea484a,18,53),(0x2495e437d0b6f55613b9ba38,19,53),(0x25d5e45fdaea4e35d9cb31f0,20,62),(0x821afc23872c5778b6449db8,20,64),(0x1d448097bdbbd68bfd1334b0,21,63),(0x76a8a79c7a27a99cba4063b0,22,62),(0x439df23c2426066d473f1b4,22,63),(0x34959fc4001ddc40ebe4439c,24,35),(0x5d56ded140b4ab06f836b5c4,25,60),(0x141f3509e3507f3e8ba3aef0,26,29),(0x87ef6de378ca155233cec9c,26,34),(0x7a14daa7a2eab60b44253a9c,26,53),(0x5d143f6724eb0ee8ae3d13be,26,58),(0x661406d6553b33ae1c833048,27,53),(0xed60b9200aaaf993934f2a6,27,63),(0x25de325c639c81de9f13356,29,39),(0x169a1979ca81ee6ed7cccb20,29,44),(0x6961b9cf6edce841820ce940,29,55),(0x55b75f9b1b772a05f49537e2,29,56),(0x789e8d25096d6d6446aadffe,29,61),(0x72dc5fbc3d7f3941d0a39dfa,29,63),(0x1f51eeec5301eadaf0063f90,29,64),(0x2ef3d25d39afa65c105d7e30,31,60),(0xa2eb197ca21725c51fa1d0,32,34),(0x5e46f9b495b0fc58b0aa0e8e,32,44),(0x2b3aa07ae98107b2e98ea2e4,32,46),(0xc4ba54bbbf597797e7128dc,32,56),(0x5863109d80f3a6e167dab812,32,63),(0x44623cace9f634f1564e52cc,33,34),(0x60946a594e31d5c82efbf2d4,33,35),(0x225e738580a93404a73152e,33,39),(0x4c1a9e6439d1753cfa65ee80,33,60),(0x8287f2d7d8634b6054692150,33,63),(0xb67b3a74e4846da6786cdf0,35,40),(0x19074c2482b16c1fc5f1de5,38,63),(0x13ab1f23c56dcadb1c739e3d,38,64),(0x400ff07147771d3735b24c2,39,43),(0xa2b16509d118cb439d3846,39,44),(0x24837f043f7205c89b70f7b,39,45),(0x22edd698240a7be11a696f7,39,53),(0x2fdd575189b2954d4e47d6,39,59),(0x58fcb25bd73b626891ad8a4,39,60),(0x540e45a8d95b3146306c05c,39,61),(0x907d2e5c82bc46ae87803aa,39,62),(0x465542b8b948a9eaffe68e8,40,46),(0x55e4148a60a20112e23cc95,40,56),(0x4e8ef5b6e0accbc6fbe73f6,40,62),(0x519f544c80b672b95e260d1,40,63),(0x59b03eb4242c31ec7770552,42,62),(0x1b2dc9aaa12d995cebbed26,42,63),(0x1d310bc90c50972989993a3a,43,43),(0x14324d7b2e18f9634dc80f5f,46,46),(0x9af047d9bbd83d77f0d6722,46,56),(0x8fd664f4a70c95ff7acdd38a,46,58),(0x187e89d617a25127c8633200f,46,64),(0x761acb91756675f424f34a32,48,56),(0x36ed51a8898bdd2c3d93bcf3,51,62),(0x141ffdf5fa5879247f85b8bb,52,58),(0xddaeb9080a941b8c74b382c,53,58),(0xe7f57d86f26bff3be13693b,55,56),(0xe5d359265ca78d1adf57e30,58,58),(0x3552656269c53775abc7cd9d,58,60),(0x965371ddc68ca5d9507d788f,60,60),(0x54452fa86c9fd894dba96ddb,60,64)]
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
theorem conclusion : AffineWireTree.Solves t13311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13311

namespace W113Vega13.C00.N13312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14d05cbf62258ab0ea,0x110101020011,[.raw 2 0x35ddff5 23 0x53f0a3e0535052e14240a220421061d0a011913013602]⟩,⟨2,0xb5c3724803c6dd8f4,0x110201010011,[.raw 2 0x35fddf5 25 0x53f0a3e0535052e14240a220421061d0a0119130139020304]⟩,⟨2,0x126c45edd65f2117dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x23c286ec1a4b832ca,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x3c92b9a23e7392e58,0x1001010110002,[.raw 2 0x1f775ff 12 0x13f013e012f060133020104]⟩,⟨2,0x39a5add41cbf7b650,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x29bfdda18c8f0b38e,0x1001010121100,[.raw 2 0x1f7775f 23 0x13602053f0a3e0535052e14240a220421061d0a011913]⟩,⟨2,0x4e205370710949088,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0xe0bc4dfbadcccd262,0x101201010011,[.raw 2 0x377ddf5 12 0x13d0201390130012e022308]⟩,⟨2,0x88ad0846c20d4fec,0x1101201011001,[.raw 2 0x177dd7d 19 0x13d013a013901350133012e0203020f013b02]⟩,⟨2,0x4303cbb82a1526a08,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13312.length) := [(0x2534c14072d837610c,1,29),(0x5a5c13bc2c65f29be,1,39),(0x5303e4d181f423dbc8,1,51),(0x93cc8f9a3f406df934,1,53),(0x105563c3ef4308a64f6,1,60),(0xf67a98ad04cce78438,1,61),(0x10aeaef1933f3b45d4,3,14),(0x18f4a870e4e13abb68,3,17),(0x1b4ccaa21fd9de54e0,3,29),(0x2bf2d1ffbecbba322,3,56),(0x7df78043ce035b206a,3,60),(0x1dae0208b9dab8e42c,13,62),(0x10af19fd56d533d72e,14,49),(0x2233efb657cd611946,14,53),(0xc7129963c3e44c55c,14,58),(0x125d57a0ec648bf250,14,61),(0x51e68b2b90ff3966e,17,58),(0x29ab2336a3f8a21334,18,35),(0xc5fc1cf91f41e58,22,39),(0x1f1704bead1249f832,22,47),(0xb1f50411fdf40565e4,22,62),(0x623fa2ca0c1f042ec,24,46),(0x1dc4cab32a59c5d634,24,56),(0x1a6cd58183d47757fa,26,53),(0x182d83c9667c5539ce,29,47),(0x15da1ab58b70d02f8,29,49),(0x2629d5a3befe156ce8,29,51),(0xdbb1fe6d33231408c,29,53),(0x2ae5de8b8ee80c68e4,29,61),(0x53e3d41405c116b698,29,62),(0x2d067c26be429ce9c,32,34),(0x25d400104df563ba94,32,35),(0xc6fd91235afb58dea,32,62),(0xc7d0e5149daa7eda8,33,34),(0x37d52cfb13d4139b34,33,35),(0x2e4c5fcb65bab9c2ae,33,51),(0x14b59c78dbc119ca54,33,53),(0xb8d6ade723d9c3a6a,34,46),(0x5f3ce2beb36e452356,35,44),(0x8c10e87a6de821539e,35,47),(0xa2a444bea8ef22e59c,35,61),(0x9724e27d04346ca440,35,62),(0xced28ce0f39ac8b9b2,36,46),(0xd526b3fde07b21dbf8,36,56),(0x825c0d927a87721,39,39),(0x2957d2490f847c8c3,39,43),(0x2399d33b93f9b53c,39,48),(0x172fdfb9361ba88,39,49),(0x12a8b7e48418bbdbb,39,51),(0x18bb55bcb72e83f2b,39,62),(0xfad04ba5c5327ec75,43,47),(0x2745d91daaee6bc2f2,43,53),(0x67fec5f6f833665cc,43,62),(0x539edd211787a44cf7,44,56),(0xa7542ee58a4ccc20e,46,46),(0x4621a221207eb3e9b6,46,47),(0x1aae311652f28fab6f,46,48),(0x2325449f7c0f7198f2,46,51),(0x4b2cd632726afd51ad,46,57),(0x8e0a86e45995078e3b,46,62),(0x653c64d60fdffdc651,47,63),(0x9e8243af1b4c6c91e,49,60),(0x3c105d36f5fa6a3a12,51,54),(0x448a683c55fd80fc52,51,63),(0x2dc712adcd771743ab,53,58),(0x4908c8292ccca3ca0,53,62),(0x2503a4ce9b7b03e6ae,54,57),(0xa70ad52d41d60b550,54,58),(0x3cc0313536f8a4776f,55,56),(0x3e179a1fa2fc2c7e01,55,58),(0x1623c2f73e110dc166,56,57),(0x2f1a44acda45e589c7,56,62),(0x6e277562cdfe62bd1e,57,63),(0x1357f41f65e35bc6ca,58,58),(0x111ce5b22b163f7913,58,60),(0x1388aad937bdd42ec9,58,63),(0x34448da86064a1a7c5,59,62),(0x2023f9de348b3cbedd,60,60),(0x51379a1b0744d7c367,60,62),(0x1ce54751a3c4044fc7,61,61),(0x93e880349faff49cc,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t13312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13312

namespace W113Vega13.C00.N13315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,94517,0x1020010001111,[.raw 2 0x1ff7f55 34 0x13e0201c83f323b7d38019635192e322c03280c2702ac223c2001be1d1e1802f719]⟩,⟨2,95808,0x1010010001211,[.raw 2 0x1df7f75 8 0x13e02012c020904]⟩,⟨2,0x20135,0x1010010001112,[.raw 2 0x1df7f57 10 0x13e020132012f012c06]⟩,⟨2,0x38875,0x1001010110012,[.raw 2 0x1f775f7 19 0x53f053e053a05391422041d0619140f013302]⟩,⟨2,29083,0x110101001102,[.raw 2 0x35ddf5f 19 0x13302053f053e053a05391422041d0619140f]⟩,⟨2,29041,0x1020010101110,[.raw 2 0x1ff7757 19 0x13d020104053805350533061d0218020f0f0d]⟩,⟨2,0x1eace,0x121101010001,[.raw 2 0x375ddfd 19 0x53805350533061d0218020f0f0d013d020104]⟩,⟨2,60012,0x111021000011,[.raw 2 0x357dff5 26 0x1320201823f012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x195d0,0x1000120111100,[.raw 2 0x1fdf55f 26 0x1823f012a01d22414210a193e180a170a100a0f029d13013202]⟩,⟨2,23137,0x1101001211001,[.raw 2 0x177dd7d 23 0xf3a0f350a330532052e2823061204110a032813013b02]⟩,⟨2,19856,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,56090,0x110110201110,[.raw 2 0x35d7f57 10 0x13b020b020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13315.length) := [(1720,0,0),(2750,0,1),(2455,0,2),(1664,0,3),(2727,0,4),(1853,0,5),(1727,0,6),(2064,0,7),(2268,0,8),(1363,0,9),(1923,0,10),(1671,0,11),(2647,0,12),(1475,1,1),(2493,1,2),(1852,1,3),(1767,1,4),(1613,1,5),(2523,1,6),(2814,1,7),(1222,1,8),(1799,1,9),(1765,1,10),(3507,1,11),(3209,1,12),(0x47dd0,1,56),(0xa30ec,1,60),(1931,2,2),(2466,2,3),(1852,2,4),(481,2,5),(3448,2,6),(2477,2,7),(1622,2,8),(2366,2,9),(1708,2,10),(2886,2,11),(2740,2,12),(1386,3,3),(2143,3,4),(2165,3,5),(2715,3,6),(2217,3,7),(2645,3,8),(2851,3,9),(2409,3,10),(2005,3,11),(1834,3,12),(0x29d5d7,3,29),(66204,3,39),(0x43a526,3,46),(0xb63be,3,51),(0x209375,3,56),(0x434d3b,3,57),(0x4b6eab,3,61),(0x34e763,3,63),(1327,4,4),(2370,4,5),(1972,4,6),(2025,4,7),(2315,4,8),(2396,4,9),(2630,4,10),(1698,4,11),(1768,4,12),(1927,5,5),(1533,5,6),(2344,5,7),(2178,5,8),(2753,5,9),(3046,5,10),(2442,5,11),(1637,5,12),(1478,6,6),(2220,6,7),(2563,6,8),(2353,6,9),(1889,6,10),(2279,6,11),(2483,6,12),(1179,7,7),(2454,7,8),(1863,7,9),(1907,7,10),(2457,7,11),(2739,7,12),(1169,8,8),(3159,8,9),(2782,8,10),(1724,8,11),(1477,8,12),(1393,9,9),(2562,9,10),(1550,9,11),(1590,9,12),(1308,10,10),(1638,10,11),(1646,10,12),(1915,11,11),(3390,11,12),(1684,12,12),(0x5b46d,18,63),(0x78cf7,25,34),(0x29bc1,25,35),(0x6b08f,25,53),(0x289f8,25,57),(49324,29,29),(0x45a97,29,34),(0x140e18,29,44),(0x75716,29,47),(0x30549,29,48),(36141,29,49),(0x27abb,29,51),(0x8d145,29,56),(26252,29,57),(0x63ab1,34,36),(0x8d51e,34,59),(0x1c9037,34,63),(0x2b779,35,43),(0x9a38e,35,50),(0x22fb41,35,56),(0x60641,35,57),(0x4c466,35,58),(0x17802c,35,63),(0x4cdd7,36,53),(0xe9def,36,56),(32060,39,44),(16301,39,45),(26436,39,48),(42245,39,49),(20903,39,50),(20660,39,56),(7476,39,63),(0x2e3ee,43,56),(0xd5adb,44,46),(0x2dfad,44,55),(0x403f9,44,57),(8102,44,58),(0x4a7c3,44,59),(0x1f50e3,44,61),(0x67943,44,63),(0x3589a,46,48),(0x64b4d,46,49),(72323,46,51),(0x1b5da,47,56),(0x2e5d4,47,57),(0xbc54a,47,63),(0x957df,48,56),(0x4b918,48,60),(0xe0b05,48,61),(0x1b7c6,50,61),(0x53da7,50,62),(0xc386a,51,58),(0xf4a23,51,63),(0xa1194,53,56),(0x49a51,53,57),(0x9398b,53,58),(0x1de3d,53,59),(15022,56,56),(0x1a774,56,59),(0x6bc4c,57,59),(0xa6881,57,63),(0xa1f0c,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(244,![28,14,-32,-12,-25,19,-2,11,5,-40,-26,34,35]),(559,![2,-13,-40,1,2,25,-15,7,18,6,11,-24,-11]),(846,![26,-27,-26,-4,-7,-22,15,22,-40,24,14,20,-9]),(976,![1,1,-35,-16,9,40,-29,-5,-12,-8,11,16,-3]),(55940,![2,4,1,-2,-2,-1,0,2,-2,-3,-2,3,4]),(248,![17,36,8,-18,-15,-14,-1,17,-22,-29,-22,33,40]),(722,![40,-6,-1,-15,21,-15,-12,-8,-3,-13,-2,-27,-3])]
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
theorem conclusion : AffineWireTree.Solves t13315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13315

namespace W113Vega13.C00.N13316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x34af8,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013f013e012c06]⟩,⟨2,30693,0x110101000211,[.raw 2 0x35ddff5 10 0x13f013e012c06013602]⟩,⟨2,60236,0x1001010111200,[.raw 2 0x1f7757f 10 0x13602013f013e012c06]⟩,⟨2,95979,0x1010010001211,[.raw 2 0x1df7f75 10 0x13e02013f0136012c06]⟩,⟨2,87453,0x1010010001112,[.raw 2 0x1df7f57 10 0x13e020132012f012c06]⟩,⟨2,28721,0x1001010210011,[.raw 2 0x1f77df5 16 0x13b013a013506013f013d012c020308]⟩,⟨2,0x1e352,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x28960,0x111021000011,[.raw 2 0x357dff5 19 0x132020a3d053a052c1424022102190618140f]⟩,⟨2,63804,0x1020010101110,[.raw 2 0x1ff7757 19 0x13d020104053805350533061d0218020f0f0d]⟩,⟨2,16602,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3d053a052c1424022102190618140f013202]⟩,⟨2,36271,0x121101010001,[.raw 2 0x375ddfd 19 0x53805350533061d0218020f0f0d013d020104]⟩,⟨2,64133,0x10110201110,[.raw 2 0x3dd7f57 10 0x13b0203040135020b04]⟩,⟨2,10340,0x110110201110,[.raw 2 0x35d7f57 10 0x13b020b020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13316.length) := [(5062,0,0),(10251,0,1),(10167,0,2),(10108,0,3),(10522,0,4),(10743,0,5),(10310,0,6),(10310,0,7),(10067,0,8),(10551,0,9),(9934,0,10),(10251,0,11),(10468,0,12),(0x3d1d8a,1,1),(10005,1,2),(10358,1,3),(10457,1,4),(10475,1,5),(10115,1,6),(10364,1,7),(10328,1,8),(10394,1,9),(10361,1,10),(10010,1,11),(10182,1,12),(0x1ae8c1,1,29),(0x45651,1,44),(0xa19f2,1,46),(0x1e7f83,1,57),(0x51596,1,60),(4416,2,2),(10850,2,3),(10945,2,4),(10991,2,5),(9610,2,6),(10623,2,7),(10587,2,8),(10649,2,9),(10933,2,10),(8962,2,11),(9547,2,12),(5053,3,3),(10041,3,4),(10287,3,5),(10583,3,6),(10177,3,7),(10169,3,8),(10251,3,9),(9936,3,10),(10847,3,11),(10699,3,12),(0x7fa63,3,24),(0x849c2,3,29),(0x25890a,3,46),(0x1b4dd,3,57),(0x216f73,3,58),(0xb9e46e,3,61),(4950,4,4),(9750,4,5),(10655,4,6),(10170,4,7),(10233,4,8),(10031,4,9),(10204,4,10),(10859,4,11),(10534,4,12),(4650,5,5),(10508,5,6),(10240,5,7),(10445,5,8),(9773,5,9),(10619,5,10),(10750,5,11),(10318,5,12),(4960,6,6),(10449,6,7),(10434,6,8),(10436,6,9),(10632,6,10),(9633,6,11),(9889,6,12),(5093,7,7),(10188,7,8),(10252,7,9),(10086,7,10),(10615,7,11),(10502,7,12),(5094,8,8),(10351,8,9),(9967,8,10),(10604,8,11),(10576,8,12),(5032,9,9),(10407,9,10),(10552,9,11),(10318,9,12),(4744,10,10),(11003,10,11),(10898,10,12),(4526,11,11),(9515,11,12),(4867,12,12),(0x1fc5c,17,46),(0x37a78,17,59),(37140,24,24),(93177,24,34),(0x89150,25,35),(982,25,39),(0x4ed96,25,53),(71820,25,58),(0x869a4,25,61),(0x56360,25,63),(882,26,46),(0x38053,29,36),(0x8d010,29,44),(0x54efd,29,62),(0x635c2,34,46),(0x32da0,34,55),(34046,34,57),(0x55b59,34,59),(0x1f7461,35,36),(0xbe9b9,35,46),(0x1cda81,35,56),(0x2fb114,35,58),(0xcc749,35,59),(55534,35,61),(20829,36,39),(0x32cff,36,56),(0x18591a,36,58),(0x622d5,36,60),(45313,39,45),(1119,39,49),(14909,39,50),(5252,39,56),(12949,39,57),(10257,39,58),(3812,39,60),(666,39,62),(0x47691,44,46),(19429,44,58),(0x2029fe,44,61),(0x6b1a6,44,62),(0x1b9afb,44,63),(57266,46,49),(0x800d7,46,51),(0xae946,46,63),(94975,47,58),(0x8431e,47,61),(0x995d3,50,62),(99688,53,56),(0x9b9be,53,58),(0x44350,53,59),(0x4bee0,53,61),(0x12ad33,55,63),(0x4b25c,56,58),(74152,56,62),(0x19d90a,56,63),(0x204cb,57,58),(0x4c64b,57,61),(0x7c786,58,63),(0x1fad51,59,61),(0x39de1,59,62),(0x19716c,59,63),(0x175f2e,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48289,![2,0,-4,0,-3,1,2,3,1,-3,-2,1,2]),(811,![1,8,40,-15,-18,-16,19,-9,-8,-9,-19,37,22]),(72282,![0,0,0,1,-1,-2,0,0,4,3,-2,-3,3]),(2542,![22,5,5,9,-16,-40,-2,4,14,-19,32,-4,-16])]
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
theorem conclusion : AffineWireTree.Solves t13316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13316

namespace W113Vega13.C00.N13318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9dad60d2133166f53d3ea2d2,0x1002010101110,[.raw 2 0x1ff7757 17 0x13f02053805350533061d0218020f0f0d]⟩,⟨2,0x40052d15ff715b505620dbb4,0x1001010201110,[.raw 2 0x1f77f57 30 0x13f02053c0f383c352d2d0228018c240a23782202211a20181d02197d19]⟩,⟨2,0x78aad0ad56abda4b78a08802,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0x19e0fe79dc4da8c2776c8d78,0x110121010001,[.raw 2 0x35dddfd 10 0x1380224020406013f02]⟩,⟨2,0x22fa94a4a8e3115e50bb65f2,0x110101010201,[.raw 2 0x35dddfd 27 0xa3d0f3c0a380f3505330a30052e142c0621081d06181e17013f02]⟩,⟨2,0x34a2f9f4252c9bf5aa0ac7a,0x112101010001,[.raw 2 0x35dddfd 17 0x53805350533061d0218020f0f0d013f02]⟩,⟨2,0x6cae2ba3574e8eb3f6bc1afa,0x1010010201100,[.raw 2 0x1df7f5f 19 0x13d020a3e05300a23021f021d021a04130f0f]⟩,⟨2,0x3ae5d0640c1a232ee680551e,0x1020010101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1a9ef993aba215689d0a71dc,0x1010010201111,[.raw 2 0x1df7f55 31 0x53f2d3d0a3c053a05352330052e28230621021f041906160c133c1b013e02]⟩,⟨2,0x23b71fb118ad1144db9229a8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c02013e020304]⟩,⟨2,0x4911754101e1999741b56e82,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3d053a052c1424022102190618140f013202]⟩,⟨2,0xf73f0522ea14671cd6b9ca4,0x20110101100,[.raw 2 0x3fd775f 36 0x13e013d013006413f3c3c053a0a364135462e46230a21341d06160411060e0c0d01911b]⟩,⟨2,0x171601039a70eb549104d1f4,0x10120101100,[.raw 2 0x3ddf75f 14 0x13e013d013006013a012c012b06]⟩,⟨2,0x4ed509c93fc9ed3cb6144740,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x219ef7c3bc8581ddb16d4bb4,0x110110000112,[.raw 2 0x35d7fd7 12 0x13e013c0130060135020304]⟩,⟨2,0x1dbe572f1e4a1c571257dfbc,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013f013e01350130012e0a]⟩,⟨2,0x5479c30535198877c3395c94,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x25b85e8003e9dbb4ef45ea06,0x1121001010011,[.raw 2 0x177ddf5 36 0x413f3c3c053a0a364135462e46230a21341d06160411060e0c0d01911b013e013d013006]⟩,⟨2,0x6add9506ccec8ff8458c70a,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x13502013f01320130012e012c0a]⟩,⟨2,0x9cd289d27eccb098c600fc4,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x135020a3f053e0a3b0a3a0538053014220620041f021e021d06102319]⟩,⟨2,0x302726ff8965c076453bbb6,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13f013e01350130012e0a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13318.length) := [(0x9a88bbc74b5cc3c45d875e22,13,60),(0x815af53d39d74c01328ae068,14,45),(0xb70ad3581f2bee6ecd818f04,14,60),(0x19cebf6016402bf545dd0e5c2,14,63),(0x43efaf5743e8c86d633af7a0,15,51),(0x17193a34850123dcdf299a30,16,24),(0x2fad71abe804f7e3ee0ddfde,16,44),(0x9169ec8692444d1fee8c0dac,18,46),(0xd00466715624f8da7fc54930,18,58),(0x18ca7cede580b567fcd9ab2f0,19,44),(0x7919ba535bb51ba31071b526,19,55),(0x83cdda7f37cdb9d063d85e52,19,58),(0x7df1bfe88b5fdfd10a80d68,22,44),(0x40a2293c678879f54be2bcf4,22,56),(0x9fc212a22235a00ec2a2d0ca,22,58),(0x6ba8d8e4d3a0c97004f343ee,22,61),(0x55e203b43c2b808033b98e24,24,32),(0x4099e4362a9ff6a6c32d9c28,24,33),(0x1a44425b8110dba38b02d5d3c,24,34),(0x1dbb23212900c81186ee08a8,24,35),(0x38a6a322cfebd8a309f9c6e,25,49),(0x9ba5b0b8bface60cbc775044,25,53),(0x8ca56025e2dce1e80c9379e0,25,56),(0x97c043a16cf4c01eefdc3bc,25,57),(0x20a1f0ac465822ea71b51680,26,44),(0x8c5af3c189b9fca8055e4fd6,26,60),(0x17a536e817d961216231f3218,26,61),(0x8da7e8f1f2db5d1253b295b6,27,46),(0x10602bb2616e811a1695c8edc,28,44),(0x13cdab815af6022ef197b4942,28,56),(0x2900f2edeb97d30693a768f4,28,58),(0x9de79cd0f50931dc6836eb7a,28,61),(0x8d633469ae3fbf68b9819914,29,29),(0x981bdf68d80aa28491712c2,29,39),(0x9c0d858c65eda366ff0368a8,29,46),(0x89f73659e3ec32d6f151d006,29,55),(0xfd66635421fc74660d4dc188,29,56),(0x13c61548bc3fec5abc7acdd82,29,57),(0x4f49d4700ba42bd8ebc5a3a,29,62),(0x19acadeb522de580180bf484,30,44),(0xc6f93d7be2b59751fc3a55aa,30,51),(0x10445886a6971abb22fc926a6,30,56),(0x5940f443329eac3f788e26d0,30,57),(0x8e4144de9edef86baabca2e4,30,60),(0x40c0f307da2afb5c10530db8,31,33),(0x33636755ab12d122e818d0ce,31,46),(0x906a85f94a78c8522d6337a8,31,48),(0x270682c2ef123378b450cec,32,44),(0x15f4ebb7aac137d1f8fe43ad8,33,46),(0x385c450c90c189ae5b75bed2,33,51),(0x24299e23541834721d5f159c,33,56),(0x2a34c7ce3a12ac1f5eb36292,33,57),(0xab9b852145718f9353bd98ac,33,60),(0x5442c6626c634ed23e16ae5e,36,38),(0x122b2b7300d9c4825809414,36,40),(0x382d11c60a72b3eb383681e2,36,42),(0x1e6ed1334c791d456523d5db,38,61),(0x387a2f12ec103b8700262be,38,63),(0x7c8d3be22a532eefe8ea4e6,39,44),(0x881c8d86017290b6168719d,39,46),(0x11871a7e733b78e26477804f,39,48),(0xeb500e008f44a617d1d4118,39,57),(0x244b7995cc756c04203eff67,39,63),(0x8319294b082ca5326d9d54b,40,51),(0x18269d9647a2b586edf9591e,40,53),(0x29178f6617cc7b0d0bf5a0f4,40,61),(0x1409fed5b9364f4e3fae3af1,41,53),(0x1b14ee1fc885ce43f9b6719f,41,56),(0x7057ad7fab1040eac8e8d29,41,58),(0x47c2e75b7a587c16c8d02eb2,45,45),(0x10a99be216c2055287c798398,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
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
theorem conclusion : AffineWireTree.Solves t13318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13318

namespace W113Vega13.C00.N13319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c5d4a9a76bc536bebaea60,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013f02]⟩,⟨2,0x226a720b1ac17557eefe94c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020104]⟩,⟨2,0x1d949262a94003a3aa2b3e0,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104013f02]⟩,⟨2,0x30dc587057a5802272f2aa2,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b013a013506013302]⟩,⟨2,0x242d209ce0a21c77e24ea22,0x1010010201111,[.raw 2 0x1df7f55 29 0x233d053c053a0535143014230421021f0219041608130a012819013e02]⟩,⟨2,0x3ce2a88fd80194395328c4c,0x120101010001,[.raw 2 0x37dddfd 10 0x13f02013d0209020106]⟩,⟨2,0x408f8d0250171a8b3916544,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c02013e020304]⟩,⟨2,0x2f4aa218a9b9b306f4cebe4,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013b013a013506]⟩,⟨2,0x5bd71cfbd023a8ae152174,0x1001210101100,[.raw 2 0x1f7775f 10 0x139020304013f020104]⟩,⟨2,0x18e8eadc2f6198f3b17f70,0x1101021010011,[.raw 2 0x177ddf5 14 0x13a012c012b06013e013d013006]⟩,⟨2,0x17c90ce8c154c6a57ac2a92,0x101101210001,[.raw 2 0x375ddfd 31 0xf3e0f38053505310f2f142c1422061f061d021a021904122d19013d020104]⟩,⟨2,0x1988b5a8e3c4211abf2f730,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0xc65cbf4eb449079849381e,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3d053a052c1424022102190618140f013202]⟩,⟨2,0x1deb2cba17ee695718ccaa0,0x10120101100,[.raw 2 0x3ddf75f 14 0x13e013d013006013a012c012b06]⟩,⟨2,0x1058687541c385b4fb2f874,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013b020b020306]⟩,⟨2,0xaecfb376214e6f877686b2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13319.length) := [(0xec2fd9b270af75190507efc,1,14),(0x1fc76c8f3d330cbc6c95438,1,39),(0x6a5a45c69baa92a3b6a006,1,42),(0x8aba4b615e76eda62e5c10,2,39),(0xd46e6150ef0b77d261c94,14,31),(0x6afbc97cd1f21a5e20bf5cc,14,36),(0x1266c3b501a4a433edcec,14,39),(0x18b7fa6e79beb2f7c80ee2c,16,61),(0x91b949ba32760e42ab63e18,17,44),(0x13c7cda0f98ac7dcc709fda,17,58),(0x9ac4ec5f5c78ad1adb0fa4,18,46),(0x4872774448377fdefc18136,18,58),(0x63911414774909ab02dfac2,18,61),(0x228385ea96087cc22ecd8e4,19,46),(0x3b924d9e2d0dae89149e8b4,19,58),(0x443f04bf865b507f16b3182,21,58),(0x8bd1fde5b54a73725109ba,24,48),(0xaa0ab950e4312f9efcc56a8,24,61),(0x10793caa6d965d2953c4c554,25,53),(0xcf3ac3422e39713d29674e,25,56),(0x54d1c5bb88ecd9e25c34356,25,57),(0x3279992a1ed222617569236,25,58),(0x67f5ff6f5a2b2101b79ff84,25,60),(0x2b766910ee65b543f674324,26,58),(0x4735290ea263e213426275e,26,60),(0x11408b45249662eb4285bd9a,26,61),(0x157b431cf4869c318c55080,27,61),(0x2c7e5bc9afdcd4743011c26,28,56),(0x340b25b0d1b19f70ba17a8,28,61),(0x74e0dcb08ab7f07b27432c,29,29),(0xa3b7fd45fb558ec64df147c,29,36),(0x1de88d5674a7721049a32,29,39),(0x2f10eebe619f8aa67c818e4,29,43),(0xe45ee935e74f31b8eb6026,29,46),(0x5e0e5d0012f530e604d2afe,29,56),(0x4570ccbfd67d4513f3f4be,31,54),(0x3f98dc2767fe09cfe8d6250,31,55),(0xb3bed045c49f676dd1af8,31,61),(0x2f4759719f058950b189d2,33,46),(0x8e1258ca39e1d1b8c060a2,33,58),(0x24f0a280c41a343d7997aa84,35,56),(0x790d44eacf17dcdfb74b1c,35,58),(0x8aa898f98bafa19c992a656,36,46),(0x60ce31e3d265faf7e6725,39,39),(0x12d2aa86912b512b9de5857,39,45),(0xcd1d3d23555fa4708c013f,39,48),(0x18fe7a18ee1ce372a0b585,39,49),(0xb70089244e51530d11997c,39,54),(0x1559fb9dac7f8275ea81d0a,39,57),(0x16a2721aa3bb55f7178b11,39,59),(0x45f75a453bf2b86048934b,39,60),(0x9d81220ea2298040661c7e,40,61),(0x9125466f0ce4838d5c706,41,61),(0xc3ded22910f2419c4cc52d,42,61),(0x37789f0e44675b1ac1f3850,43,43),(0x88d83676cd94d7e381b727a,45,57),(0x28daae046a7ef471e7c6f6a,45,58),(0x8f29094f2a555ef73dd4615,45,60),(0x1aa85c75c9c953128991516,46,47),(0x1a32aeecc1958eba679417a,46,48),(0x1ad43b5ba01f357f24179dfa,46,51),(0x49f832a927a2646c054d068,47,50),(0x178a4b4372200fddf75f9716,47,62),(0xe14057ff760b6c7176472b2,48,61),(0xd49cc84f0ae6244462d402c,50,53),(0xafa7b9b5ccccb1669ee77a4,50,56),(0x5b35745ae12a05897d93522,51,55),(0x3b79a6783930c3b46995230,53,58),(0x217c4b702bfa8cb53f006da,53,62),(0xdb17d579179292f33a0ee0,54,57),(0x688a0a218ee3e40d18de36,55,57),(0xf2a096742bb93bb82cbae7f,55,60),(0x1d6833d94854a2fec856434,56,62),(0x83bc4e3e64875a62947887f,58,60),(0xd8f97816d0e63486164dc4e,60,60),(0xa3fbd0ec9a0b64f7addcbc4,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13319

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13319 : AffineWireTree.Solves t13319 goal := N13319.conclusion
theorem solve13318 : AffineWireTree.Solves t13318 goal := N13318.conclusion
theorem solve13317 : AffineWireTree.Solves t13317 goal := AffineWireTree.combine t13317 l13317 goal solve13318 solve13319
theorem solve13316 : AffineWireTree.Solves t13316 goal := N13316.conclusion
theorem solve13315 : AffineWireTree.Solves t13315 goal := N13315.conclusion
theorem solve13314 : AffineWireTree.Solves t13314 goal := AffineWireTree.combine t13314 l13314 goal solve13315 solve13316
theorem solve13313 : AffineWireTree.Solves t13313 goal := AffineWireTree.combine t13313 l13313 goal solve13314 solve13317
theorem solve13312 : AffineWireTree.Solves t13312 goal := N13312.conclusion
theorem solve13311 : AffineWireTree.Solves t13311 goal := N13311.conclusion
theorem solve13310 : AffineWireTree.Solves t13310 goal := N13310.conclusion
theorem solve13309 : AffineWireTree.Solves t13309 goal := AffineWireTree.combine t13309 l13309 goal solve13310 solve13311
theorem solve13308 : AffineWireTree.Solves t13308 goal := AffineWireTree.combine t13308 l13308 goal solve13309 solve13312
theorem solve13307 : AffineWireTree.Solves t13307 goal := N13307.conclusion
theorem solve13306 : AffineWireTree.Solves t13306 goal := N13306.conclusion
theorem solve13305 : AffineWireTree.Solves t13305 goal := N13305.conclusion
theorem solve13304 : AffineWireTree.Solves t13304 goal := N13304.conclusion
theorem solve13303 : AffineWireTree.Solves t13303 goal := N13303.conclusion
theorem solve13302 : AffineWireTree.Solves t13302 goal := N13302.conclusion
theorem solve13301 : AffineWireTree.Solves t13301 goal := AffineWireTree.combine t13301 l13301 goal solve13302 solve13303
theorem solve13300 : AffineWireTree.Solves t13300 goal := AffineWireTree.combine t13300 l13300 goal solve13301 solve13304
theorem solve13299 : AffineWireTree.Solves t13299 goal := AffineWireTree.combine t13299 l13299 goal solve13300 solve13305
theorem solve13298 : AffineWireTree.Solves t13298 goal := AffineWireTree.combine t13298 l13298 goal solve13299 solve13306
theorem solve13297 : AffineWireTree.Solves t13297 goal := N13297.conclusion
theorem solve13296 : AffineWireTree.Solves t13296 goal := N13296.conclusion
theorem solve13295 : AffineWireTree.Solves t13295 goal := N13295.conclusion
theorem solve13294 : AffineWireTree.Solves t13294 goal := AffineWireTree.combine t13294 l13294 goal solve13295 solve13296
theorem solve13293 : AffineWireTree.Solves t13293 goal := AffineWireTree.combine t13293 l13293 goal solve13294 solve13297
theorem solve13292 : AffineWireTree.Solves t13292 goal := AffineWireTree.combine t13292 l13292 goal solve13293 solve13298
theorem solve13291 : AffineWireTree.Solves t13291 goal := N13291.conclusion
theorem solve13290 : AffineWireTree.Solves t13290 goal := N13290.conclusion
theorem solve13289 : AffineWireTree.Solves t13289 goal := N13289.conclusion
theorem solve13288 : AffineWireTree.Solves t13288 goal := N13288.conclusion
theorem solve13287 : AffineWireTree.Solves t13287 goal := N13287.conclusion
theorem solve13286 : AffineWireTree.Solves t13286 goal := AffineWireTree.combine t13286 l13286 goal solve13287 solve13288
theorem solve13285 : AffineWireTree.Solves t13285 goal := AffineWireTree.combine t13285 l13285 goal solve13286 solve13289
theorem solve13284 : AffineWireTree.Solves t13284 goal := AffineWireTree.combine t13284 l13284 goal solve13285 solve13290
theorem solve13283 : AffineWireTree.Solves t13283 goal := AffineWireTree.combine t13283 l13283 goal solve13284 solve13291
theorem solve13282 : AffineWireTree.Solves t13282 goal := AffineWireTree.combine t13282 l13282 goal solve13283 solve13292
theorem solve13281 : AffineWireTree.Solves t13281 goal := AffineWireTree.combine t13281 l13281 goal solve13282 solve13307
theorem solve13280 : AffineWireTree.Solves t13280 goal := AffineWireTree.combine t13280 l13280 goal solve13281 solve13308
theorem solve13279 : AffineWireTree.Solves t13279 goal := AffineWireTree.combine t13279 l13279 goal solve13280 solve13313
theorem solve13278 : AffineWireTree.Solves t13278 goal := N13278.conclusion
theorem solve13277 : AffineWireTree.Solves t13277 goal := N13277.conclusion
theorem solve13276 : AffineWireTree.Solves t13276 goal := N13276.conclusion
theorem solve13275 : AffineWireTree.Solves t13275 goal := N13275.conclusion
theorem solve13274 : AffineWireTree.Solves t13274 goal := AffineWireTree.combine t13274 l13274 goal solve13275 solve13276
theorem solve13273 : AffineWireTree.Solves t13273 goal := AffineWireTree.combine t13273 l13273 goal solve13274 solve13277
theorem solve13272 : AffineWireTree.Solves t13272 goal := N13272.conclusion
theorem solve13271 : AffineWireTree.Solves t13271 goal := AffineWireTree.combine t13271 l13271 goal solve13272 solve13273
theorem solve13270 : AffineWireTree.Solves t13270 goal := N13270.conclusion
theorem solve13269 : AffineWireTree.Solves t13269 goal := N13269.conclusion
theorem solve13268 : AffineWireTree.Solves t13268 goal := AffineWireTree.combine t13268 l13268 goal solve13269 solve13270
theorem solve13267 : AffineWireTree.Solves t13267 goal := N13267.conclusion
theorem solve13266 : AffineWireTree.Solves t13266 goal := N13266.conclusion
theorem solve13265 : AffineWireTree.Solves t13265 goal := AffineWireTree.combine t13265 l13265 goal solve13266 solve13267
theorem solve13264 : AffineWireTree.Solves t13264 goal := AffineWireTree.combine t13264 l13264 goal solve13265 solve13268
theorem solve13263 : AffineWireTree.Solves t13263 goal := N13263.conclusion
theorem solve13262 : AffineWireTree.Solves t13262 goal := N13262.conclusion
theorem solve13261 : AffineWireTree.Solves t13261 goal := N13261.conclusion
theorem solve13260 : AffineWireTree.Solves t13260 goal := AffineWireTree.combine t13260 l13260 goal solve13261 solve13262
theorem solve13259 : AffineWireTree.Solves t13259 goal := AffineWireTree.combine t13259 l13259 goal solve13260 solve13263
theorem solve13258 : AffineWireTree.Solves t13258 goal := AffineWireTree.combine t13258 l13258 goal solve13259 solve13264
theorem solve13257 : AffineWireTree.Solves t13257 goal := AffineWireTree.combine t13257 l13257 goal solve13258 solve13271
theorem solve13256 : AffineWireTree.Solves t13256 goal := AffineWireTree.combine t13256 l13256 goal solve13257 solve13278
theorem solve13255 : AffineWireTree.Solves t13255 goal := N13255.conclusion
theorem solve13254 : AffineWireTree.Solves t13254 goal := N13254.conclusion
theorem solve13253 : AffineWireTree.Solves t13253 goal := N13253.conclusion
theorem solve13252 : AffineWireTree.Solves t13252 goal := AffineWireTree.combine t13252 l13252 goal solve13253 solve13254
theorem solve13251 : AffineWireTree.Solves t13251 goal := N13251.conclusion
theorem solve13250 : AffineWireTree.Solves t13250 goal := AffineWireTree.combine t13250 l13250 goal solve13251 solve13252
theorem solve13249 : AffineWireTree.Solves t13249 goal := AffineWireTree.combine t13249 l13249 goal solve13250 solve13255
theorem solve13248 : AffineWireTree.Solves t13248 goal := AffineWireTree.combine t13248 l13248 goal solve13249 solve13256
theorem solve13247 : AffineWireTree.Solves t13247 goal := AffineWireTree.combine t13247 l13247 goal solve13248 solve13279
theorem solve13246 : AffineWireTree.Solves t13246 goal := N13246.conclusion
theorem solve13245 : AffineWireTree.Solves t13245 goal := N13245.conclusion
theorem solve13244 : AffineWireTree.Solves t13244 goal := N13244.conclusion
theorem solve13243 : AffineWireTree.Solves t13243 goal := AffineWireTree.combine t13243 l13243 goal solve13244 solve13245
theorem solve13242 : AffineWireTree.Solves t13242 goal := AffineWireTree.combine t13242 l13242 goal solve13243 solve13246
theorem solve13241 : AffineWireTree.Solves t13241 goal := N13241.conclusion
theorem solve13240 : AffineWireTree.Solves t13240 goal := N13240.conclusion
theorem solve13239 : AffineWireTree.Solves t13239 goal := N13239.conclusion
theorem solve13238 : AffineWireTree.Solves t13238 goal := AffineWireTree.combine t13238 l13238 goal solve13239 solve13240
theorem solve13237 : AffineWireTree.Solves t13237 goal := AffineWireTree.combine t13237 l13237 goal solve13238 solve13241
theorem solve13236 : AffineWireTree.Solves t13236 goal := AffineWireTree.combine t13236 l13236 goal solve13237 solve13242
theorem solve13235 : AffineWireTree.Solves t13235 goal := AffineWireTree.combine t13235 l13235 goal solve13236 solve13247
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
    have v13234 : Valid t13234 x := by
      refine push_valid 38 t13182 ⟨negLinear l13182, true⟩ x v13182 ?_
      change 0 < evalLinear (negLinear l13182) x
      rw [evalLinear_neg, e13182]
      exact neg_pos.mpr (hneg 3163 (by decide))
    have e13234 : evalLinear l13234 x = signedMass w 6811 := eval_mask w 6811 l13234 (by decide +kernel)
    have v13235 : Valid t13235 x := by
      refine push_valid 38 t13234 ⟨l13234, false⟩ x v13234 ?_
      change 0 ≤ evalLinear l13234 x
      rw [e13234]
      exact hpos 6811 (by decide)
    exact solve13235 x (fun j => hw.nonneg _) (weights_mass w hw) v13235
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
