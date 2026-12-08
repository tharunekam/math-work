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
def t13320 := AffineClosure.negative t13234 l13234
def l13320 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13321 := AffineClosure.positive t13320 l13320
def l13321 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13322 := AffineClosure.positive t13321 l13321
def l13322 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13323 := AffineClosure.positive t13322 l13322
def l13323 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13324 := AffineClosure.positive t13323 l13323
def t13325 := AffineClosure.negative t13323 l13323
def l13325 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13326 := AffineClosure.positive t13325 l13325
def l13326 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13327 := AffineClosure.positive t13326 l13326
def l13327 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t13328 := AffineClosure.positive t13327 l13327
def t13329 := AffineClosure.negative t13327 l13327
def t13330 := AffineClosure.negative t13326 l13326
def l13330 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,1,1,1,-1]
def t13331 := AffineClosure.positive t13330 l13330
def t13332 := AffineClosure.negative t13330 l13330
def t13333 := AffineClosure.negative t13325 l13325
def l13333 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13334 := AffineClosure.positive t13333 l13333
def l13334 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13335 := AffineClosure.positive t13334 l13334
def l13335 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13336 := AffineClosure.positive t13335 l13335
def t13337 := AffineClosure.negative t13335 l13335
def t13338 := AffineClosure.negative t13334 l13334
def t13339 := AffineClosure.negative t13333 l13333
def t13340 := AffineClosure.negative t13322 l13322
def l13340 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t13341 := AffineClosure.positive t13340 l13340
def l13341 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13342 := AffineClosure.positive t13341 l13341
def t13343 := AffineClosure.negative t13341 l13341
def l13343 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13344 := AffineClosure.positive t13343 l13343
def l13344 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13345 := AffineClosure.positive t13344 l13344
def l13345 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13346 := AffineClosure.positive t13345 l13345
def t13347 := AffineClosure.negative t13345 l13345
def t13348 := AffineClosure.negative t13344 l13344
def l13348 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t13349 := AffineClosure.positive t13348 l13348
def t13350 := AffineClosure.negative t13348 l13348
def t13351 := AffineClosure.negative t13343 l13343
def l13351 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t13352 := AffineClosure.positive t13351 l13351
def t13353 := AffineClosure.negative t13351 l13351
def t13354 := AffineClosure.negative t13340 l13340
def l13354 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13355 := AffineClosure.positive t13354 l13354
def t13356 := AffineClosure.negative t13354 l13354
def l13356 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13357 := AffineClosure.positive t13356 l13356
def t13358 := AffineClosure.negative t13356 l13356
def l13358 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t13359 := AffineClosure.positive t13358 l13358
def l13359 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13360 := AffineClosure.positive t13359 l13359
def t13361 := AffineClosure.negative t13359 l13359
def l13361 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13362 := AffineClosure.positive t13361 l13361
def t13363 := AffineClosure.negative t13361 l13361
def t13364 := AffineClosure.negative t13358 l13358
def t13365 := AffineClosure.negative t13321 l13321
def l13365 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13366 := AffineClosure.positive t13365 l13365
def t13367 := AffineClosure.negative t13365 l13365
def t13368 := AffineClosure.negative t13320 l13320
def l13368 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t13369 := AffineClosure.positive t13368 l13368
def l13369 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13370 := AffineClosure.positive t13369 l13369
def t13371 := AffineClosure.negative t13369 l13369
def l13371 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13372 := AffineClosure.positive t13371 l13371
def l13372 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13373 := AffineClosure.positive t13372 l13372
def l13373 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13374 := AffineClosure.positive t13373 l13373
def l13374 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t13375 := AffineClosure.positive t13374 l13374
def l13375 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13376 := AffineClosure.positive t13375 l13375
def t13377 := AffineClosure.negative t13375 l13375
def t13378 := AffineClosure.negative t13374 l13374
def l13378 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13379 := AffineClosure.positive t13378 l13378
def t13380 := AffineClosure.negative t13378 l13378
def t13381 := AffineClosure.negative t13373 l13373
def l13381 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13382 := AffineClosure.positive t13381 l13381
def t13383 := AffineClosure.negative t13381 l13381
def t13384 := AffineClosure.negative t13372 l13372
def l13384 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13385 := AffineClosure.positive t13384 l13384
def t13386 := AffineClosure.negative t13384 l13384
def l13386 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13387 := AffineClosure.positive t13386 l13386
def t13388 := AffineClosure.negative t13386 l13386
def t13389 := AffineClosure.negative t13371 l13371
def t13390 := AffineClosure.negative t13368 l13368
def l13390 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13391 := AffineClosure.positive t13390 l13390
def l13391 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13392 := AffineClosure.positive t13391 l13391
def l13392 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t13393 := AffineClosure.positive t13392 l13392
def l13393 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13394 := AffineClosure.positive t13393 l13393
def l13394 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t13395 := AffineClosure.positive t13394 l13394
def l13395 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13396 := AffineClosure.positive t13395 l13395
def t13397 := AffineClosure.negative t13395 l13395
def t13398 := AffineClosure.negative t13394 l13394
def t13399 := AffineClosure.negative t13393 l13393
def t13400 := AffineClosure.negative t13392 l13392
def t13401 := AffineClosure.negative t13391 l13391
def l13401 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t13402 := AffineClosure.positive t13401 l13401
def t13403 := AffineClosure.negative t13401 l13401
def t13404 := AffineClosure.negative t13390 l13390
end W113Vega13.C00

namespace W113Vega13.C00.N13324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6eb7df91a8d0507dc25b86,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x2ea57fdc7f63b2d5346f8c,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x53b12a24428a70e1b8bf94,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x30e4e7000d77b27b84ca56,0x110101011002,[.raw 2 0x35ddd7f 17 0x13e013c01340130012e012c020d013102]⟩,⟨2,0xd4a716a9592bd4f2aecea6,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0x72946aaf050e21cd04086a,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0xc90ba669ad135fa043c862,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xa3b5fe27b8eb3c9f021d8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0xd6040729e010201d74aba,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x465e7eba6b67bfa51d1f50,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x1f849fefd6ddfd0d4641c8,0x110101001012,[.raw 2 0x35ddf77 12 0x13e02013c01360131022408]⟩,⟨2,0x5cf17cbfa8aa712518838e,0x112001010011,[.raw 2 0x35fddf5 8 0x13b020139020304]⟩,⟨2,0xd87866ab7b8ffed922e350,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x688ea75bc5b440e3298a38,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0xb77a939cef3712f82d986e,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13402013d013a0132020108]⟩,⟨2,0x3bb36c341d5b47eb56cd08,0x110110001112,[.raw 2 0x35d7f57 10 0x13d0132013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13324.length) := [(0x5ef9ce049983e16395e204,1,39),(0xd7ed043ad420f4aa8d819e,13,53),(0x8397281be562e4fd6b6df2,13,61),(0x4221f00b9aa0da15d1e6df0,13,62),(0x9790007c0caa693285ead0,14,14),(0x3d68c4b9539e851d1360150,14,35),(0xe7ae9e15157dbec4a83d8c,14,45),(0x39183c37d93bc29416afae,14,62),(0x69f3b424a16948115dfb84,15,35),(0x2a9c4aa1051b6b83a42aec,15,36),(0x50d9386ada3cd1454d10d4,15,46),(0x2da470ead39406bf57d9be,15,56),(0x1148430e1fdf05a0d168224,15,61),(0x1d1b25fa236f45f9cacf90,15,62),(0x189583eeb7be5fd490d4a48,16,35),(0x634fb782959195b4cdec,16,58),(0x1c1e2238fee1e086a145636,16,62),(0x8b44c38208a4bb3dd55dca,17,44),(0x713ad80ebc56ec2958828c,19,60),(0x43ab8eddf8efbd4607eaf2,20,56),(0xc66f427a8480cb111594f4,20,58),(0x18778e6cb3b6de511e3b6c,22,25),(0x3732c8de935011624d33fe4,22,35),(0x1dbe14861266006d962cbe4,22,45),(0x5ba788ad03ee95c63a9dbe,22,46),(0x101527da7095e1aefbfd57a,22,55),(0xe27c560a2acdbd58adc78,22,62),(0x84391e1dc951b2971605e,23,46),(0x2b3e05d18afd7987f0195e,24,44),(0x19e9ab6d69bb05353f5660,25,26),(0x41831360bd4c429b5a056fc,25,35),(0x12e5e0d497f4245fa64bea6,25,46),(0x5d159c91e8a74ee7a9d6c2,25,53),(0x9f6bd0f320cad2f3006366,25,58),(0xe37a7056ddbf676e2fa51a,25,60),(0x2c51eba002a1f0e7e67586,25,61),(0x1e4c9efed330f1710c95d00,26,35),(0xfa0563b75eb0fa21cc074,26,46),(0xc164f2dfcec6a5750c83e4,26,53),(0x7d266086ad198269060c92,26,61),(0x2d02223d7f22fbcdf8cc86,28,56),(0x47f23ddbfa88fbb2e1bc,29,29),(0xfc076007e899a49f55cfe,29,39),(0x36bdd73c77ab77f64e85b28,29,44),(0x108d2c765a4af6810eec41c,29,56),(0x47420ea1c4de677f89a5bc,29,57),(0x15ee0a0a58c67a8053c49fc,29,62),(0x25d817233e73b4147747958,31,35),(0x34e6e49278fc5f45fb4c628,32,36),(0x1d99294dbd7ad880d541750,32,57),(0x188a4a1d5134523db626590,32,61),(0x40f9e1416d3fa34295e3d7a,32,62),(0x2b75383ed42eafe2d2470de,33,62),(0x2ad211d37875533910c1ea,38,62),(0x11db01912382b2b94bef1,39,39),(0xfeb497034cd99471cf371,39,44),(0x1ce19c11ee259a1fbe4587,39,45),(0xc611a7e25fad0900c3979,39,48),(0x2110721e24e0ed3e7cf12c,39,58),(0x33787b77383ae5785ff0d,40,46),(0x1eacc78a48493dcde9972d,40,58),(0x10220b5c2d8c6f93b8dcf1,42,46),(0x3d3d4a744f639233dbe6e5,43,58),(0xd75784171f6417749e85b6,44,44),(0x1db6a1f8ff6810f9b81a88,45,49),(0x152182370bc196cf1087edc,45,53),(0x14b1bb9ade1be0b382142ee,45,61),(0x13ea942084ae9365692af79,46,47),(0x12b0e3145833adb3b8464af,46,58),(0x28c7b2b73f5ee0a619b43b9,48,56),(0x14dc4254de7cd551997edb2,48,57),(0x14ac748b02a2daf68d755c,48,58),(0x8282f00d4286ad58e65434,55,61),(0x1d176484be49e6a076809da,56,56),(0x1a9df5315ec73aac4804bee,58,58),(0x2e879c0823f0582e9cae3d5,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13324

namespace W113Vega13.C00.N13328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33d11,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,98320,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x3865e,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0222040133020104]⟩,⟨2,50067,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,4914,0x110101021001,[.raw 2 0x35ddf7d 12 0x13c0224020306013e020104]⟩,⟨2,17798,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013e02]⟩,⟨2,0x1dd4e,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,89099,0x1102111000,[.raw 2 0x3f5f57f 8 0x14102012d020c04]⟩,⟨2,0x18e50,0x1101211000,[.raw 2 0x3f5dd7f 10 0x14102012d0222020c06]⟩,⟨2,59438,0x101201010011,[.raw 2 0x377ddf5 12 0x1400201390130012e022308]⟩,⟨2,12958,0x1001102111000,[.raw 2 0x1f5f57f 8 0x141020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13328.length) := [(6145,0,0),(12414,0,1),(12045,0,2),(12804,0,3),(12563,0,4),(12707,0,5),(12634,0,6),(12651,0,7),(12721,0,8),(12801,0,9),(12464,0,10),(12611,0,11),(12665,0,12),(6414,1,1),(12037,1,2),(13202,1,3),(12823,1,4),(12173,1,5),(13536,1,6),(12225,1,7),(12587,1,8),(12843,1,9),(12272,1,10),(12975,1,11),(12645,1,12),(0xb4dca,1,53),(0x7f8cd,1,56),(0x2cc6a5,1,61),(0x7522b,1,64),(45926,1,65),(5285,2,2),(13509,2,3),(13254,2,4),(12149,2,5),(13895,2,6),(11838,2,7),(13157,2,8),(12790,2,9),(13027,2,10),(13180,2,11),(12356,2,12),(6252,3,3),(12383,3,4),(12436,3,5),(12530,3,6),(12789,3,7),(12154,3,8),(12581,3,9),(11870,3,10),(12443,3,11),(12759,3,12),(0x1a8678,3,35),(0x168a06,3,63),(6060,4,4),(13047,4,5),(11795,4,6),(13378,4,7),(12267,4,8),(12716,4,9),(11911,4,10),(12060,4,11),(12902,4,12),(5929,5,5),(13085,5,6),(11603,5,7),(12802,5,8),(12343,5,9),(13323,5,10),(13188,5,11),(12023,5,12),(6015,6,6),(13649,6,7),(11985,6,8),(12753,6,9),(11350,6,10),(11903,6,11),(13151,6,12),(5621,7,7),(12839,7,8),(12418,7,9),(13239,7,10),(13360,7,11),(12156,7,12),(6202,8,8),(12335,8,9),(12559,8,10),(12248,8,11),(12579,8,12),(6263,9,9),(12317,9,10),(12480,9,11),(12634,9,12),(6456,10,10),(12019,10,11),(12475,10,12),(5894,11,11),(12992,11,12),(6189,12,12),(0x31a40,16,46),(0x5f957,16,61),(82828,22,36),(0xa103f,24,35),(0x21501,24,61),(3734,30,39),(10919,33,64),(0x3ea150,34,35),(0xd27de,34,46),(0x88a14,34,61),(0x1bb0a,34,62),(0x104d24,34,63),(0x118666,34,65),(0xe8abc,35,47),(0x153729,35,52),(0x3c161,35,56),(0x22ff53,35,57),(69464,36,39),(0x8960b,36,46),(0x570fe,36,57),(0x29f9a,36,58),(0x63101,36,61),(0x1714e5,36,62),(0x177862,36,65),(21706,39,45),(6950,39,46),(15628,39,48),(13084,39,50),(202,39,56),(0x1a396,39,62),(24119,39,65),(0x2d6b0,44,47),(4682,44,51),(0x1d1df,45,47),(0x20b64,45,51),(0x43bec,45,53),(0x247fd,45,56),(0x67620,45,60),(34062,45,64),(0xdb736,46,51),(0x11ea0f,46,53),(0x54de1,46,56),(0x76172,46,58),(0x5a2da,46,61),(59785,47,65),(0x6cdcd,48,56),(0x674a7,48,61),(50131,49,63),(0x1c0bb,49,65),(6242,50,58),(0x82699,51,62),(0xc011d,52,61),(0x7d83f,53,54),(0x1bd9cc,53,62),(0x1eed7,53,65),(0x817c5,54,61),(0x5d410,54,64),(57961,56,58),(0x68403,56,59),(0x7dbb6,56,62),(0x547eb,58,64),(0x23838,58,65),(0x107c8a,59,64),(0x4dfe4,61,62),(21021,61,65),(0xa33ba,62,64),(0x24368,64,65),(0x66d39,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36929,![0,3,1,3,1,-1,3,0,-1,1,-4,0,2]),(888,![1,31,9,27,6,-13,32,2,-12,14,-40,5,17]),(728,![23,7,40,-21,11,-25,0,-27,-11,-12,6,10,-8]),(389,![18,2,-14,4,23,5,-1,-11,-8,-20,1,-40,19]),(1358,![4,16,40,-15,-25,23,-36,35,-14,-1,-21,-25,12])]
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
theorem conclusion : AffineWireTree.Solves t13328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13328

namespace W113Vega13.C00.N13329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4a3ca,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,25505,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,7115,0x110101001112,[.raw 2 0x35ddf57 10 0x133020104013f022204]⟩,⟨2,29921,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0x4f434,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0222040133020104]⟩,⟨2,43056,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,78442,0x101201010011,[.raw 2 0x377ddf5 12 0x1400201390130012e022308]⟩,⟨2,0x253ae,0x1110010000211,[.raw 2 0x15f7ff5 12 0x141020140013a0136020308]⟩,⟨2,25755,0x1110010000112,[.raw 2 0x15f7fd7 12 0x141020140013a0134020308]⟩,⟨2,8976,0x1101111002,[.raw 2 0x3f5d57f 12 0x140013a0134020308014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13329.length) := [(4732,0,0),(9320,0,1),(9865,0,2),(9783,0,3),(9276,0,4),(8712,0,5),(9170,0,6),(8497,0,7),(8693,0,8),(8595,0,9),(9707,0,10),(9804,0,11),(8642,0,12),(4226,1,1),(10081,1,2),(9211,1,3),(9400,1,4),(9052,1,5),(8472,1,6),(8887,1,7),(9089,1,8),(8353,1,9),(9059,1,10),(9050,1,11),(9376,1,12),(0x322e6,1,39),(0x3e1d14,1,51),(0x5740d6,1,53),(0x126964,1,61),(0x217d1,1,63),(0xfc322,1,64),(4618,2,2),(10060,2,3),(9243,2,4),(8277,2,5),(9821,2,6),(8422,2,7),(8260,2,8),(8940,2,9),(10026,2,10),(10049,2,11),(8371,2,12),(3896,3,3),(9065,3,4),(8999,3,5),(8271,3,6),(9182,3,7),(8980,3,8),(8532,3,9),(9122,3,10),(8863,3,11),(9109,3,12),(20438,3,39),(97168,3,55),(0x292ed6,3,56),(0x2508ba,3,60),(0x51f6d,3,62),(0x49f7af,3,63),(0x87935,3,65),(4535,4,4),(9016,4,5),(9236,4,6),(9089,4,7),(8957,4,8),(9077,4,9),(9257,4,10),(9252,4,11),(8950,4,12),(4732,5,5),(9408,5,6),(9609,5,7),(9463,5,8),(9749,5,9),(8709,5,10),(8714,5,11),(9438,5,12),(4099,6,6),(9219,6,7),(9419,6,8),(8667,6,9),(8777,6,10),(8694,6,11),(9410,6,12),(4634,7,7),(9640,7,8),(9700,7,9),(8902,7,10),(9009,7,11),(9185,7,12),(27358,7,39),(4717,8,8),(9774,8,9),(8726,8,10),(8693,8,11),(9473,8,12),(4643,9,9),(8408,9,10),(8365,9,11),(9799,9,12),(4628,10,10),(9213,10,11),(9221,10,12),(4535,11,11),(9258,11,12),(4444,12,12),(26616,16,35),(64348,29,56),(233,30,39),(27188,30,53),(0x406d60,34,35),(0xb8d03,34,44),(0x11c436,34,46),(63794,34,58),(0x460dc,35,43),(0xd5859,35,46),(81536,35,47),(0x1c382,35,48),(0x4e7a6,35,50),(0x2ee482,35,52),(0x125991,35,57),(0xe62f9,35,63),(0x2cc3f,35,64),(26222,35,65),(0xec118,36,43),(92224,36,46),(0x1a9b38,36,60),(0x661b1,36,62),(74146,39,44),(29464,39,46),(62288,39,48),(43704,39,50),(80129,39,54),(31327,39,55),(0x61542,43,56),(0x31e96,44,53),(0x2cdd6,45,53),(26081,46,46),(0xcd822,46,47),(0x12c414,46,51),(0x40e7a,46,53),(0x19337e,46,58),(0x40ba4,46,61),(0xe095e,46,64),(0xe8482,47,56),(0x1e4f3,47,63),(0x247dc,48,64),(0x853a3,50,53),(0x76499,50,65),(0x3d922,51,59),(0xbfae8,51,62),(0x1fbacf,53,62),(0x57efe,53,63),(0x6b179,54,61),(0x1fba68,54,64),(0xa6aca,55,65),(0x217b9e,56,58),(0x43135,56,59),(0x14568d,56,60),(0x14c147,56,65),(0x1d4c5,58,60),(0xd65f3,58,62),(0x1e7893,59,64),(0x365c0,61,62),(18821,62,64),(0x59153,64,65),(0x1c2f5,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89678,![1,0,1,1,0,-1,0,2,-1,2,-4,0,3]),(36149,![2,1,-2,0,2,-2,1,0,-2,-4,2,-1,4]),(394,![4,-28,36,-35,4,10,-40,4,10,-24,-14,-18,14]),(445,![24,-10,12,3,1,-18,8,28,-18,-20,-26,-31,40]),(1538,![34,15,40,14,7,-29,-4,-25,-29,-32,25,24,-17]),(1469,![14,27,-3,-40,-12,-4,-2,11,-4,6,3,-5,-8])]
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
theorem conclusion : AffineWireTree.Solves t13329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13329

namespace W113Vega13.C00.N13331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x298e4,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,73919,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013e02]⟩,⟨2,31635,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,4592,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,30150,0x1020110101100,[.raw 2 0x1fd775f 40 0xbdc4004d83a01af3907843002ac2f04d82e172a0629062802a218781702ac103c0f17b81b013b02]⟩,⟨2,0x21701,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x37c6a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0222040133020104]⟩,⟨2,21494,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,79241,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,91407,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020104]⟩,⟨2,26054,0x1020010101110,[.raw 2 0x1ff7757 37 0x1400201043c3f01ff3c0f3a14390196331e301e2f2d2c042a062801ba1d40181e0f05851b]⟩,⟨2,0x19d93,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13331.length) := [(4208,0,0),(7673,0,1),(7989,0,2),(7724,0,3),(7892,0,4),(7089,0,5),(7410,0,6),(7992,0,7),(7676,0,8),(7077,0,9),(8059,0,10),(8247,0,11),(7661,0,12),(3241,1,1),(8146,1,2),(8667,1,3),(8153,1,4),(8092,1,5),(6859,1,6),(8281,1,7),(8961,1,8),(7512,1,9),(6342,1,10),(6950,1,11),(8032,1,12),(47301,1,39),(0x199d0b,1,51),(0xa4b24,1,53),(0xa0b74,1,56),(2946,2,2),(6919,2,3),(8019,2,4),(8138,2,5),(7373,2,6),(7933,2,7),(7271,2,8),(7514,2,9),(9076,2,10),(8394,2,11),(7204,2,12),(3412,3,3),(7378,3,4),(7527,3,5),(8310,3,6),(7528,3,7),(7126,3,8),(7767,3,9),(9255,3,10),(8335,3,11),(0x182137,3,12),(43918,3,14),(0xdbbf4,3,16),(0x4c2d6,3,49),(0x1d45c,3,51),(0xeff3b,3,56),(0xaa2e6,3,61),(0xe1b63,3,64),(0x71904,3,65),(3041,4,4),(7053,4,5),(8486,4,6),(8458,4,7),(7912,4,8),(8869,4,9),(8189,4,10),(8095,4,11),(6363,4,12),(3794,5,5),(8724,5,6),(7343,5,7),(8136,5,8),(8236,5,9),(8020,5,10),(7288,5,11),(7330,5,12),(3472,6,6),(7934,6,7),(8581,6,8),(7599,6,9),(6727,6,10),(6995,6,11),(8049,6,12),(3494,7,7),(7014,7,8),(6849,7,9),(8481,7,10),(8209,7,11),(8421,7,12),(3010,8,8),(8325,8,9),(8445,8,10),(8457,8,11),(8611,8,12),(3200,9,9),(8120,9,10),(7046,9,11),(8340,9,12),(2561,10,10),(7144,10,11),(8854,10,12),(3773,11,11),(7760,11,12),(60439,11,39),(2651,12,12),(7621,16,39),(82645,16,58),(102,24,39),(79061,24,61),(0x1a9bf,24,64),(0x27e88,25,61),(13841,25,64),(8264,29,64),(0x163dd1,34,35),(0x10524b,34,61),(0x104bd1,34,64),(0xc7f18,35,49),(0x138057,35,53),(0x11ae72,35,57),(53592,35,60),(0x192780,35,61),(0x1a9a0a,35,62),(0x29a179,35,63),(0x30a63,36,46),(0x357c00,36,60),(77192,36,62),(0x1bd015,36,64),(6198,39,45),(24519,39,46),(76408,39,48),(3120,39,54),(1261,39,61),(40370,39,62),(21042,39,63),(0xa4e59,44,61),(0x22977,44,64),(0x163d90,44,65),(0x89dca,45,65),(0x1cb5e,46,49),(0x66268,46,51),(0x10554c,46,53),(0x5b820,46,57),(0x22e5a,46,58),(0x10e354,46,61),(0x8dd60,46,65),(22678,48,58),(0x9e0ea,50,53),(0x79fa1,50,60),(39903,50,64),(0x7eaea,53,62),(0xb1cf7,54,65),(0x689be,55,65),(0xe3cb9,56,58),(0x78cfe,56,59),(0x1eeba,56,64),(0x1c87d,56,65),(0xa3127,58,61),(0x211c7,58,63),(0x5931a,58,64),(0x98698,59,65),(0xc6474,60,65),(0x66486,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(198,![16,13,40,5,0,-28,15,-12,-28,-3,-4,16,27]),(49,![5,-8,37,24,-18,-17,-3,10,26,5,-15,-9,-40]),(908,![7,-4,-4,13,-5,20,-9,17,-17,40,-37,7,11]),(0x1d763,![4,-4,-3,3,0,-3,0,1,-3,1,3,1,-2]),(1718,![34,4,33,7,1,-40,-6,6,-20,-18,4,26,9]),(1223,![0,15,-20,-4,40,19,-7,-28,-27,-25,17,9,20]),(17301,![1,1,0,-3,0,2,0,3,-4,3,-4,-1,2]),(383,![1,31,-18,-25,-26,-8,23,-1,-21,18,40,19,-29])]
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
theorem conclusion : AffineWireTree.Solves t13331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13331

namespace W113Vega13.C00.N13332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b79d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,9775,0x1001210100100,[.raw 2 0x1f777df 10 0x13902013b0224020306]⟩,⟨2,28144,0x110101021001,[.raw 2 0x35ddf7d 12 0x13c0224020306013e020104]⟩,⟨2,0x1b9e9,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,3289,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,19842,0x1001010120100,[.raw 2 0x1f777df 10 0x13e02013b0224020306]⟩,⟨2,10819,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x1b0b2,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020104]⟩,⟨2,8083,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013c0224020306]⟩,⟨2,49718,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,0x2ad98,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0222040133020104]⟩,⟨2,0x1ea79,0x1020010101110,[.raw 2 0x1ff7757 29 0x14002010401af4103903c02de33092a1028142102f21d01a01808fe11]⟩,⟨2,66660,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013e02]⟩,⟨2,25654,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,39882,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x1890c,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13332.length) := [(2781,0,0),(5549,0,1),(5644,0,2),(5643,0,3),(5616,0,4),(5629,0,5),(5602,0,6),(5616,0,7),(5700,0,8),(5608,0,9),(5606,0,10),(5592,0,11),(5673,0,12),(2840,1,1),(5671,1,2),(5664,1,3),(5519,1,4),(5668,1,5),(5679,1,6),(5643,1,7),(5609,1,8),(5639,1,9),(5655,1,10),(5671,1,11),(5624,1,12),(0x190c02,1,14),(0x29ee7,1,46),(0x153ac4,1,53),(0x217d2f,1,61),(0xf19ac,1,64),(2810,2,2),(5625,2,3),(5632,2,4),(5619,2,5),(5640,2,6),(5620,2,7),(5584,2,8),(5632,2,9),(5620,2,10),(5652,2,11),(5621,2,12),(2806,3,3),(5609,3,4),(5598,3,5),(5643,3,6),(5641,3,7),(5598,3,8),(5624,3,9),(5621,3,10),(5637,3,11),(5596,3,12),(0x3d496,3,14),(0x7e782,3,15),(0x2a25c,3,27),(0x1763b9,3,47),(0x10bd30,3,49),(0x124b52,3,52),(0x18e9b0,3,56),(0x139536,3,57),(0x1db0d2,3,61),(2855,4,4),(5607,4,5),(5566,4,6),(5604,4,7),(5681,4,8),(5627,4,9),(5568,4,10),(5596,4,11),(5613,4,12),(2811,5,5),(5633,5,6),(5643,5,7),(5610,5,8),(5672,5,9),(5635,5,10),(5649,5,11),(5568,5,12),(2819,6,6),(5648,6,7),(5604,6,8),(5588,6,9),(5658,6,10),(5620,6,11),(5637,6,12),(2802,7,7),(5622,7,8),(5608,7,9),(5640,7,10),(5650,7,11),(5639,7,12),(2795,8,8),(5623,8,9),(5608,8,10),(5596,8,11),(5627,8,12),(2803,9,9),(5630,9,10),(5632,9,11),(5641,9,12),(2827,10,10),(5628,10,11),(5649,10,12),(2822,11,11),(5617,11,12),(0x173ac8,11,51),(0xf54e6,11,53),(2806,12,12),(51975,14,36),(84086,14,51),(1058,15,39),(0x3754e,17,56),(26689,18,60),(0x306c5,18,65),(7568,23,39),(5117,24,39),(17116,25,60),(18246,26,39),(6627,30,39),(6559,31,39),(48516,34,39),(0x18e033,34,65),(0x1ca7f5,35,47),(0x564d6,35,49),(12280,35,57),(0xbf970,35,60),(41716,35,61),(0x112edf,35,63),(0x11c7ae,35,65),(42591,36,39),(0x2829ca,36,60),(0x293ed,36,61),(0x1d03c1,36,65),(14582,39,44),(30319,39,57),(13559,39,58),(7504,39,64),(26607,39,65),(50882,44,47),(1559,44,49),(0x41360,46,46),(0x321b4,46,51),(0x6296d,46,58),(6374,46,64),(0x930a5,47,65),(0xab64f,48,51),(0xc6622,49,56),(0x185bc9,49,65),(0x19b0e,50,55),(0x83404,50,60),(0x26823,51,55),(0x72536,51,56),(0x1e38b,51,61),(22048,51,65),(0x63633,53,53),(87806,53,59),(0x4d6ac,53,61),(67220,53,63),(96116,55,56),(0x1cc89,56,58),(0xcdc23,56,60),(0xc87a0,61,61),(0xa862d,64,64),(88600,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(752,![13,13,40,0,-1,-26,18,-8,-23,-3,-15,24,24]),(39197,![0,0,3,0,0,-3,0,1,3,-2,0,-1,-4]),(196,![10,-16,-6,0,-15,-27,-1,10,13,-15,17,-32,40])]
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
theorem conclusion : AffineWireTree.Solves t13332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13332

namespace W113Vega13.C00.N13336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3bba465b30475eb2b6abb99ec,0x110101001201,[.raw 2 0x35ddf7d 8 0x13302013e020104]⟩,⟨2,0x141b003c287d7c4d72efb2d1c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x175b3db7cb1bb314a8ad00390,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x281a6594b38acbdafe5a668da,0x110101020011,[.raw 2 0x35ddff5 21 0xa4205410535052e1e240a23081d02191911013602]⟩,⟨2,0xb6e2ec684e8c3a1e691a2526,0x1020110101100,[.raw 2 0x1fd775f 29 0xa420540233a0a39053719340a30142e052b061802160c103719013b02]⟩,⟨2,0xa20f62e1dc00f11ab8f9c026,0x120101010001,[.raw 2 0x37dddfd 12 0x13c022404013f0136012b06]⟩,⟨2,0x3271eac09a3fd96a75b338bc6,0x110010001112,[.raw 2 0x35f7f57 32 0x14202373a01a5390298353730372f372e02290a242a21181d2c172c1303bd19]⟩,⟨2,0x33889dd833eeba16a81d27a84,0x120010001111,[.raw 2 0x37f7f55 36 0x1420203a93e03c23a04bf35058a2e05290928012764223c2002841d641902b61409c919]⟩,⟨2,0xd93a750df6098c9da4d0a934,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa42053d053a052e0a24041906180f0f013202]⟩,⟨2,0x827b00f3258641bcfe7df1b4,0x1000110121100,[.raw 2 0x1fd775f 19 0xa42053d053a052e0a24041906180f0f013b02]⟩,⟨2,0x1c1645a0203fc9fe2be1ac268,0x1002110101100,[.raw 2 0x1fd775f 10 0x13f0139013706013b02]⟩,⟨2,0x2e641c319d2785ee963ce743c,0x1001010211001,[.raw 2 0x1f77d7d 41 0x1340202de4101c8400bc33f01af3b08cc3a642e05d52d03db2c03292527321d01e61901fa1315be1b]⟩,⟨2,0x2529f257c802f441123686e2a,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x957beec1e9d9b7ca15360142,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x52d9f2a614d038aea98f2eac,0x110101010002,[.raw 2 0x35dddff 12 0x13c022404013f0137013106]⟩,⟨2,0x3b2a50eddc1c6b9fa4d7d1b18,0x121001010011,[.raw 2 0x377ddf5 29 0x13b020a420540233a0a39053719340a30142e052b061802160c103719]⟩,⟨2,0x2dfc9bcc803a49f8a47d02b0,0x11011000211,[.raw 2 0x3d75ff5 16 0x142013b013a0139013702010c013d02]⟩,⟨2,0x5fb33a82bc08df0aab235ddc,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1350205420a22041e021d021802100f0d]⟩,⟨2,0x3d9c1659e2cf1f283e8c8e504,0x110110201100,[.raw 2 0x35d7f5f 27 0xa42053f053d053a0f38052e0a241422041e061819150135020104]⟩,⟨2,0x2e3f8b1aa8b94a1f5362bc7c,0x110110201110,[.raw 2 0x35d7f57 17 0x5420a22041e021d021802100f0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13336.length) := [(0x4261d19494862aa554b85e22,1,42),(0x1981ded64b03773d2c2ab67c,3,41),(0x173e40b5517cce897a0fcf756,13,66),(0xb7c00c3a4bf56360c9be16,14,39),(0x7c9b5e80f7d47dc67a919635c,14,66),(0x9c1e7a94788821c8cfc6ad8a4,15,63),(0x1b761816e0c9d92858cdcb222,15,66),(0x42c29fd316cf080afd5f2de92,16,46),(0x34d810fbcb5c6ccb4cd785776,16,63),(0x3c1771c9378e5c24e50ffed4,17,39),(0x3a78eef6f53b5337eebad5266,17,44),(0x63bb01f41056077472d73fe26,17,61),(0xc916dc2a591462596881c22a,18,46),(0x472e54dd2632a30d2e1c5681a,19,53),(0x43cbc1224a7fb75f6a297429a,19,59),(0x12930b58d04b0887e6d57bd0,20,39),(0x6df5dc64b029b4aac9437d9e8,22,36),(0xca9cbeec5d5e62118cfa1035a,22,56),(0x1864b0352ea4a54f9209a911c,24,63),(0x856f2ce4c591f013730958074,25,43),(0x55239dd4df215437f6e85f9ea,25,48),(0x8b320de19bd3f4f1d79ddb628,25,53),(0x495714f7285b6b0b7889a64de,25,58),(0x1100267354c0a5f88b3d4380,26,39),(0x625d996d367b30af43ca0e11c,29,29),(0x42cb35774c48d7079fcaff5a,29,39),(0xbcb0c02f7157cf579d6903350,29,44),(0x4e7f73dbe50cedcaf0aa63764,29,56),(0x35f3a07d4406f6809f3844346,30,55),(0x127894b1dd7cbbdd0f5541c980,31,35),(0x5abc6b0b0769589b609fdfcc2,31,46),(0xebea0059814a8e4c9bcbf1f0c,31,58),(0x6cb5feb893018f7192670ef4c,33,46),(0x569fef39bada025f1fc2cb172,33,56),(0x2bb0ce6feaca8aae1592900b4,33,64),(0x7a14fbe3d2d9b2adc52d09664,33,66),(0x4f7d076f559e6ff2c4c0819e2,35,48),(0xa6da51dad5bcfcfa7b1b2b3f8,35,51),(0x8c7daaff0fe875b0573103614,35,57),(0x1f7878a5553aaec376799c34,38,55),(0x6db9ed7a046ab3032d34e54,39,39),(0xc027241404d2686fc922b5c6,39,48),(0x10e199e6218320d7cd746c47a,39,49),(0x681ab555ffcdf6f57ae8860,39,55),(0x7ce8c97dcfc230fa4c224eb0,39,58),(0x15898a798a529dddcf828c517,39,65),(0x147555ad0edfe4a2a194035ec,40,46),(0x9664fc330e995e39c627428d,40,55),(0x1057848d6d94ec9006d7bb388,40,58),(0xbc4868d65691861c74ca8288,40,66),(0x16b509ed429dba54cdf5c0c22,41,53),(0x7bb3effb4628aaa9fbafcd62,41,58),(0x82d41160e9f6fbb87706d3e1,41,63),(0xcc17d66b20c7b92cb2d8bbf1,42,46),(0x1d67482ac00ba398e2275f97,42,58),(0x24c104d87aadec996106e014,42,63),(0x11a1f64ce2e415b6911ed2e4f,42,66),(0x89c5dcd7e5f448de95d071fe,43,64),(0x6e6776e0da0de0914ad18cc5a,44,47),(0x140f4cb9bd53855fcc4bc609d,44,53),(0xbe2291a0ef24612538e886d93,46,51),(0x1db32d70f660769e7905b002d,46,66),(0x555fdfdd9ea6ede93f8dadd3e,47,56),(0x767530410afcf168d353d6106,47,62),(0x423ef2f2161575ffdc7d105cf,51,56),(0xf69a9e3520fce5c9c3f6ee592,53,64),(0xb8d488e4423c454212af581bb,55,56),(0xd60b7ff83e504d6f7d5505262,55,62),(0xdc448965e9c1d103928b3ad69,57,58),(0x450a7afdb6398a7e6fbc617af,58,58),(0x367458e2d1b9e7ba7bfd2e1bb,61,63),(0x393a386df578993534f341e82,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13336

namespace W113Vega13.C00.N13337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x103237e60c242d473baf3820,0x110101001201,[.raw 2 0x35ddf7d 8 0x13302013e020104]⟩,⟨2,0x341eabfea66744ac76021846,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013e02]⟩,⟨2,0x4aac69ed115fbd1d8d93c6b6,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x4d87b7306e7ac2574885202,0x1001010110200,[.raw 2 0x1f775ff 8 0x13e020133020104]⟩,⟨2,0xa52fea6975e559d24717d66,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x6b4cd28ffd300b8431908fc,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x19b917539c9e7a7c1793758e,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0x48d7f797c7d3abbffba9ffbe,0x1001010211001,[.raw 2 0x1f77d7d 41 0x1340202de4101c8400bc33f01af3b08cc3a642e05d52d03db2c03292527321d01e61901fa1315be1b]⟩,⟨2,0x16efae8119dd4f2633721f5e,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x3152e6a2d5f0563f96f5a370,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x392af025cbcf0edd600d2baa,0x2110010000111,[.raw 2 0x35f7fd5 10 0x140020142013f013706]⟩,⟨2,0xf66906ef9a05f22c9dbc406,0x2110010001111,[.raw 2 0x35f7f55 10 0x140013f013706014202]⟩,⟨2,0x1768d4f75f58428e198bb0b2,0x110101010002,[.raw 2 0x35dddff 12 0x13c022404013f0137013106]⟩,⟨2,0x82b0ff71e6ee498a6fa9da4,0x110101011002,[.raw 2 0x35ddd7f 12 0x13f013c0137022408013102]⟩,⟨2,0xd21e679385c8a33e1054de8,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13502013f020704]⟩,⟨2,0xf5f7b90cfd6a9f8427b35ce,0x110110201100,[.raw 2 0x35d7f5f 14 0x13f013801360224080135020104]⟩,⟨2,0x10dc81657ec46e3c171db228,0x110110201110,[.raw 2 0x35d7f57 8 0x13f020704013502]⟩,⟨2,0x10ff2413c5340f1685da0fdc,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x14202013f0137012d06]⟩,⟨2,0x1e885484070d838bbdb9186,0x1001102111000,[.raw 2 0x1f5f57f 10 0x142013f013706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13337.length) := [(0x1e697f53cd95d6dad57271658,1,45),(0x83c6660d8bd90075677260f0,13,63),(0x6adc4fbac4da45ae52c7ae0c,15,63),(0x20a1a3c40705f10bb6b5dd8c,16,63),(0x79815606782ac0e043f612ea,18,46),(0x1e4b49f9373fb1d47ca6295a,18,58),(0x294fdbc71bceb7fd4d7d89a4,19,60),(0xf7c6eb6933251393a8f0e658,22,36),(0x51f69d9fe5e42363b4630192,22,56),(0x4aaf875f4d2618c63b7dd76e,22,64),(0x438d56b15176d62287d6f13e,25,53),(0xf43b7841c1837d69d21b51b4,25,55),(0x5d7871806c3e28eb5a7034ac,25,58),(0x908c1ad8472cd373a61566e,26,64),(0x424d7b60ab99e845560ce236,27,63),(0x291b90211d66e447b360a588,29,29),(0x50a2f4ad546e747cad837ba,29,44),(0x173cdace2be231483818e6f8,29,65),(0x3359bf5d46db031d6b871e1c,30,63),(0xab4350ec34e2214dcfb11ee,31,46),(0x2ef23c291ca6a95060fa6d94,35,43),(0x34e052de0adf5bfaa57ee7464,35,47),(0x108ece3cc2a11fa0f0f0d68bc,35,48),(0x2319e2027ddbb2270c98fc0,35,49),(0x14caf025b2aefbf93366bf01e,35,51),(0x437739cfa851001f06f7e68e,35,55),(0x2aa8e7e7ee262dc38c704cbbc,35,64),(0x76b82827ec2515008b61190e,36,46),(0xa8fb841ca5c4e3f89774d884,36,54),(0x34b8ef4c3c20f3bff6c9aff42,36,58),(0xc92d7ba0c4f8a43754b94ec4,36,60),(0x67e4ba900350fcff60d92c,39,39),(0x7a745bed64bf45b932d8738,39,44),(0x114e6f853b1d3ddb520a1762,39,45),(0x11b00d1fd2ac47ef9e4d1a5,39,51),(0xdcbf21d3adc8e7095787564,39,54),(0x7c75ceac5cb6fb03209476,39,56),(0x86ab6a337684954e2ebc732,39,58),(0x38fba46d767fa4b995ee3f1,39,60),(0x14dd02d2d747b2861e4dd1b7,39,62),(0x2acaa5a0e37edf13fa84d97,39,63),(0xaa5e1ad4977e28ffe026ee6,39,65),(0x7d842fd7ee07c7f6a44c150,40,46),(0x16a544febb090478af3ef5e,44,53),(0x2b8705cf1d61d6956593e4f5,44,55),(0x167bebe8a502e2e4cce7c1de2,44,59),(0x1256c2b9d630454722ec507d,46,46),(0x1c6b77636e9bdd4a431317035,46,48),(0x15546cbc6d4c8936e56f08758,46,51),(0x3a827f28b4049059726a32d0,46,64),(0x2bc686ae66e30ae7a61b74fc,47,58),(0x112cbb2b40fb88dbc0349b2d0,47,62),(0x2f02da05faa42e11acc5e3e83,48,56),(0x224a3f4d331bd3e25516392b,48,58),(0x61fb55446d5fe2b493b66da1,48,63),(0x7e56fbcb4a266083c145b2a,50,59),(0x293516573c020db509292707,50,65),(0xd9bcfc6d55ee26e2948bbe28,51,56),(0x42586aff028a78081ae7090b,54,57),(0x577288634e93d1fde26c18a4,54,64),(0x36846c6ed1b2b883d4572aa3,55,58),(0x10dc2d65b2b9bb3902f1c4250,55,64),(0x439830ba6535e44237dbc3eb,56,58),(0x27d347da34aa7943adb7fea83,56,60),(0x4bc2a12e8ed44e1a1588a748,57,62),(0x4417b64bbc65234f10cb7b4d,58,58),(0x117617452970a1476372a31fb,59,64),(0x108bcbfc3835d17483d5be796,60,64),(0x1040e48a3ddeca2bf54d03b00,61,61),(0x6de362967af48784c89e55e1,62,63),(0x19dc8fcc29480574a185898,63,64),(0x30f8250bd45a0fce01522c29,63,65),(0x11c8107a5bf9b9f20bc0cde47,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13337

namespace W113Vega13.C00.N13338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x56ff3766c4e9137875cf3a70,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x31ee2715454250d33b000418,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x13827810e7c7146844e4aaf0,0x1001010120100,[.raw 2 0x1f777df 12 0x13e02013f013b0137022408]⟩,⟨2,0x7ec9299308737527000d8ed8,0x1001010110002,[.raw 2 0x1f775ff 14 0x141013e013b0224080133020104]⟩,⟨2,0xe0b37d12517bfe4bcd48ff90,0x110101001112,[.raw 2 0x35ddf57 14 0x1330201040141013e013b022408]⟩,⟨2,0x650d9138161518671a7c0460,0x1001010101112,[.raw 2 0x1f77757 12 0x13f0137013106013c022404]⟩,⟨2,0x9cc40785403c96bc6b8addc8,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x9d058057c10f9f6179fc74a0,0x110121000001,[.raw 2 0x35ddffd 10 0x1380224040136020104]⟩,⟨2,0x2190ebf3f70f126f752020d0,0x110121001001,[.raw 2 0x35ddf7d 14 0x13f01380137022408013e020104]⟩,⟨2,0x135349e027af7a602b2b76f0,0x120101010001,[.raw 2 0x37dddfd 12 0x13c022404013f0136012b06]⟩,⟨2,0x7a5db23c5ad5522379a89838,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x47ca938ec95d901dc1aed510,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x817bed067a0ea6d22dd89be8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x39e0e5f2143b7109e85a16f8,0x110201010001,[.raw 2 0x35fddfd 14 0x13c022404013f01390137020108]⟩,⟨2,0xc85479cbec8f3a063a3cfa60,0x110201010011,[.raw 2 0x35fddf5 12 0x13b022404013f0139013706]⟩,⟨2,0x22d0e51dde6b59df7aa9fb48,0x111021000001,[.raw 2 0x357dffd 10 0x1380201360224020106]⟩,⟨2,0x34a4c2eb749a661eddbf6050,0x1001010201001,[.raw 2 0x1f77f7d 30 0x14102413f4b3e283a322c012728211820221d281904152210100d01af19]⟩,⟨2,0x2a2dd838168c81af86473840,0x1001010101002,[.raw 2 0x1f7777f 33 0x1410202de4003903e01af3a01af3901af2c092a102905b221018c1d46190bdc15]⟩,⟨2,0x6a9f3582534b2f0042213dc0,0x1020110101100,[.raw 2 0x1fd775f 29 0x1e410a40373a0a371930192e0a2b02190e18061610100c0f6919013b02]⟩,⟨2,0x8137e8617a551ab2ebdabc0,0x121001010011,[.raw 2 0x377ddf5 29 0x13b021e410a40373a0a371930192e0a2b02190e18061610100c0f6919]⟩,⟨2,0xc06a4f96a944a9e17a2d4d8,0x112001010001,[.raw 2 0x35fddfd 12 0x13c02013f01390137020108]⟩,⟨2,0x3bc39a4157da9df6882f5498,0x111001020011,[.raw 2 0x357dff5 8 0x13b020136022404]⟩,⟨2,0x1068ded2a11a45e2a4504f198,0x1001010210001,[.raw 2 0x1f77dfd 35 0x141013e013b0224080f41283f053b0a3a0f35052e0a2c02270a231421081e06195019]⟩,⟨2,0xbe7bbde975243f3c4123680,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02013f013c01360130012e012c0222020f]⟩,⟨2,0x6e6ba1c52f55997f91395fd8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0137012c06]⟩,⟨2,0x5cb6843fe91a1a26276899c0,0x1110010000112,[.raw 2 0x15f7fd7 23 0x140020a410a3f053a0a37052c0221041d021902180a13]⟩,⟨2,0x4014438bc62739dbf097f0b0,0x1001020101001,[.raw 2 0x1f7f77d 16 0x14102013e01320130012e012c02010c]⟩,⟨2,0x71788f9cfda6629d20128b0,0x11011200011,[.raw 2 0x3d75ff5 25 0x541053c053a053205300a23021e021d041902140f15013d02]⟩,⟨2,0x2cdd1ab9b7c516c0b093bee8,0x110110201100,[.raw 2 0x35d7f5f 14 0x13f013801360224080135020104]⟩,⟨2,0x83319861fbee152e73381a80,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13502013f020704]⟩,⟨2,0xfc81154e30ed9c9f93e8420,0x1001011021011,[.raw 2 0x1f75f75 14 0x137020104013f013e013c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13338.length) := [(0x920048aea2b62f21824ad3d6,1,39),(0x88be33cd11691f15acff980,13,19),(0x1350a3fb7a4d59de711e21010,13,65),(0xbe996c071c81250e691a7ab0,14,14),(0x4e1bfe12817a8d9e4799f400,14,31),(0x120e7a1f67e5c1f87e9db5530,15,61),(0xf986f8760433cb30431aaf20,15,63),(0x514392cf9dca8306b0f83268,17,44),(0x222c2bcab20382daf91df2800,17,61),(0x64a8e4754211146b535be388,18,46),(0x2503f1dc4602099c19460d40,19,25),(0xb68e40bb13c63d938c8a63d0,19,59),(0x1ce2dbf0e099a58ae61e802c0,19,62),(0x11e2c9ba33d3573be0b692a00,20,44),(0x3490dad37d4a926dab01c458,20,58),(0x950e804b305524a37076f020,22,25),(0x17b808034697f046bbbd68f38,22,64),(0x559343c2e02515f790607420,22,65),(0x22098d39e67605761e632e80,24,24),(0x180a7fa6f3c6db0f825fd016,24,39),(0xe7e1e3ac2e74546c3e0f1e68,24,58),(0x3b0ff47f7477f92e56ffa1d0,25,25),(0x14e5850e88ca599543836860,25,29),(0x24c9d908a5adbd1658ef61af0,25,53),(0x690ea50f68df94dbafe26af0,26,26),(0x24e2755b53428418443b20538,26,64),(0x132e793be0e8db065a17191a0,29,29),(0x258c44d3c04e69fe7bc15356,29,39),(0x321a1214ff0dfcaae19398e58,29,44),(0xa4be91f8d63d6cee1c1e59c8,29,56),(0x2c2af957032d22b5d9276574,30,39),(0x8f5c2aa6afd03911bc579448,30,57),(0x872146211a04769ca3b7bd00,30,63),(0xd04499a15df8d14c6eb62d48,31,51),(0x38d6fb977c1edde39b671f520,31,60),(0x14c5d37702f2c8b1d5355b78,32,57),(0xa7f7f90bd142ac96b2f229e,33,39),(0x4161d1a9fafdcec5faed146b0,33,46),(0x513bcce4e1c6c89b2da4ce78,33,61),(0x25b5f68f917713eb944fa0d0,33,64),(0x5fa3fe9ae5fce408308cce8,38,44),(0x392cd0f0b4043e28763ac804,38,58),(0x1d8c59e55843145403f2d8bc,38,61),(0x13239f484cd02408c3f59198,38,63),(0xa71dba5dd6915660d0fa2db0,38,65),(0x1f090ed8072adaad7b93413,39,39),(0x10c8c18ac72659b7d82867cd,39,44),(0x22b72e979e4d91cda0b7788f,39,46),(0x58c372d5eb120760b2353929,39,48),(0x6669099212c3630dbd579a12,39,62),(0xe493030df77d0b3c4f11140,40,46),(0x137a3282532b687246d89208,40,55),(0x5bdf24a4f29c0dadc749550,40,58),(0xc32698a99f75bbb945587cc,40,60),(0x2ca7c66d6df68fe347b4a088,41,46),(0x1769a56f6bb22aa17b2b8a90,41,58),(0x40d11d445144f0cb72e4d38c,41,60),(0x44889091cf3fa19d19deab10,41,65),(0x3103c0dd40855a36780c983c,42,45),(0x3d1666f9e5a771a16448fd4c,42,46),(0x38961511ad71256c6c82cf0,42,58)]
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
theorem conclusion : AffineWireTree.Solves t13338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13338

namespace W113Vega13.C00.N13339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11ab9fbd5252db6b5645c,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0xd800f06fb70b625f2476,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x35e81154d1fe76e2fe5f2,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x1f301cfd20999eadf5da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xa0027e9425eba51f8588,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0xfa44b79aac1aece2df66,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x11bb50a9c27554449dc94,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13402143f143a0a32052e0f2c021902130210040e1e012815]⟩,⟨2,0x36f7df25bdf2b17d547e,0x110101001201,[.raw 2 0x35ddf7d 8 0x13302013e020104]⟩,⟨2,0x15518b5caa005b95b4854,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013e02]⟩,⟨2,0x5aa5e77a26f47ad16c32,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0x172665087f990e3e1f49e,0x1102111000,[.raw 2 0x3f5f57f 10 0x14002013d012d012b06]⟩,⟨2,0x31dc03cbbc1b883cfc32,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x6c245193a193cf72d590,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013d012b06012d02]⟩,⟨2,0xc6bbc54d36f62ed1eb7a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020140013d012b06]⟩,⟨2,0xd9c3a9287e3247b1813a,0x110110201100,[.raw 2 0x35d7f5f 14 0x13f013801360224080135020104]⟩,⟨2,0xd418daf403d1b95975a2,0x110110201110,[.raw 2 0x35d7f57 8 0x13f020704013502]⟩,⟨2,0x674170b0d4870df85524,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13502013f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13339.length) := [(0x2ff97aa1c12f0b57460a8,1,25),(0x113c28915eaed1d9b9d9fc,1,44),(0x3baea733bc4a7f89ee5c8,3,16),(0x4dbbf39d56c0172f18220,14,45),(0x2bc763956012cfbb8c5c0,15,63),(0x5f299817e589cc9ea15a,16,46),(0x72a57a4456fafdea715c8,16,63),(0x24caab46f99677280a0b2,16,64),(0x1d6294b89056b958798e,17,61),(0xab40233c77dec8d501a,18,58),(0xa0bbd1c9eaa2dad963e4,18,62),(0x4d9a16ca6a6b13c4bcd10,19,60),(0xf3d869df63ce6168a188,22,36),(0x1a12eca5043c1563846a8,24,63),(0x1c3cce63ee82987ee3f7c,25,64),(0xcc6611ab2b5c9fcd84b4,26,61),(0x478380f82679b0b97867e,29,46),(0x5a432513803b8169386d6,29,63),(0x499d95b07d347deece2c,30,63),(0x23f03a86b6e14a3593ff2,32,63),(0x92f9f90ddc729b2daefa,33,56),(0xf922d622a62fe1d801d6,33,61),(0x3bcc792012b14b817a166,34,64),(0x4627b42fca1beb80610c8,35,36),(0x1f942d59af1e49f41b5558,35,47),(0x12c840cf8b1e4d75c9d1bc,35,48),(0x2c345fce73bcbf8864e54,35,51),(0x1ecc03567a86fb78cc10dc,35,55),(0x15c4b5afafc22b4046826,35,57),(0x13ff44913f982718b1fd78,36,46),(0xc55bca5224b834ff6af1e,36,48),(0x1da3d9a64a2e402992ab1c,36,54),(0x4ff51ba77816ce0341d9e,36,55),(0x19668c6be6a33ab49bc684,36,58),(0xf0479f7c415d48730fa24,36,60),(0x9b02f919402ee56920dc8,36,64),(0x20f8eeacdaf7b313ddf,39,39),(0x468f6997e493059f7da7,39,44),(0x229b0bfbaef31b9e8a40,39,45),(0x29935646fd96989f7c0b,39,46),(0x183f3724a7c52a21ebd,39,59),(0xc8c8f8acf612b5b9c67,39,60),(0xa626ac032d587273fb80,39,62),(0x4dc716edd8aa51a2ff4d,40,46),(0x37168aa0106ca6fea070,42,46),(0x3061142bc5548f02a614,43,46),(0x54332131607338752a1d8,43,58),(0x4700fd8ff42240aca8641,44,59),(0x79d7db7bb65df7384b01d,44,63),(0x295c7066161ba1c0dc812,44,64),(0x1d21e4f603d56118d266,45,51),(0x3c6e171ebe01bdc9bc959,46,46),(0x67972de2a8e1cd395543d,46,47),(0x63686ba1715c3c1262927,46,48),(0x8e97310dccab0093204f7,46,51),(0x67f34a04ea7c28f2132c8,46,56),(0x220d68d73ad3610a97bc9,47,58),(0x147546620b21ba5a810790,48,56),(0x1ccc1d760a62c735364da,51,58),(0x151b6f4d22373f0a62f13,53,53),(0x5cc4f48249be6baa51d72,53,58),(0xc6076148bc21804ad5cbc,54,56),(0x9b119b655da9d7c8162ce,54,61),(0xcbdd292f3d99705fafcf,55,61),(0x9ceed8fc6343fa5c6ecfd,56,58),(0x16bc4780436bb30e795008,56,60),(0x5ff0c953d41fe4d68933d,56,62),(0xe8ecb512a05f73223b451,56,63),(0xda02652bd4b739811e82,56,64),(0x1cef1f28a5ed3193e839f,57,60),(0x6a6b34b24b357897db031,57,62),(0x82f32b177da8092cc3285,58,63),(0x85c2e4a865369e48cdd04,61,61),(0x1aa41b08b91d40ef43b87,61,64),(0x83181d30450f8a7040dde,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13339

namespace W113Vega13.C00.N13342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x639e2be9025526a,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xa4202e0a84ed574,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x2ad4c02ff677e0c,0x110101010002,[.raw 2 0x35dddff 12 0x13c022404013f0136013106]⟩,⟨2,0x72139f8679645d8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02013e0134012c06]⟩,⟨2,0x23a22dd3c129612,0x110101011002,[.raw 2 0x35ddd7f 17 0x13f013c01340130012e012c020d013102]⟩,⟨2,0x69b732916997d36,0x21011000011,[.raw 2 0x3f75ff5 10 0x13d02012e0222020206]⟩,⟨2,0x5681362f9f7702,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0x13f268ceb3fce46,0x110101001012,[.raw 2 0x35ddf77 12 0x13f02013c01360131022408]⟩,⟨2,0x6a0de5ab1bfe09a,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x6d4162b0d96aa36,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5292139a3a0aeda,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0x4256c1c3b1d162,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xf3194d93f16a24,0x1012110001,[.raw 2 0x3f775fd 10 0x13d0134012c06013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13342.length) := [(0x63f44ea7327df2a,1,44),(0x23a1f34ac593ae4,3,44),(0xd77d10c97b9a3e4,11,26),(0x1573aa69e5df822,11,39),(0x5fb299493bc089f8,11,54),(0x876f54afce838a0,11,61),(0x41b1b4081872f782,12,45),(0x53703f4b95b8c3e,12,46),(0x9ae65452c30a334,13,63),(0x1a0f0a295503305c,14,62),(0xba96b80702eea76,14,63),(0x3125978364031bac,15,35),(0x1323ebb9df2ddf3c,16,34),(0x4166f1ca7af54fe0,16,36),(0xf018b7e47c6d84,16,51),(0x6ccce17bc16fa88,16,56),(0xfddad51b1d10e0,16,58),(0xa37cc422eaca980,16,63),(0x86d902e69ed660e,17,44),(0xed791cbcd732768,19,35),(0x7bca5e15bf3365c,20,44),(0x7f4421f3ffdce32,20,63),(0x17eea0e8b3ea3862,24,44),(0x608cf16a9e620ec,25,59),(0x19333d1fc6f914a,25,60),(0xcc4efb260895d40,25,62),(0x66f6a58edb471fe,26,44),(0xe63cc2e164b8ba6,26,55),(0x169b978be861e708,26,63),(0x1ab5252efa533d60,29,44),(0xe7cf6179d38fd20,29,63),(0xdf00ba32a23c66c,32,36),(0xfa1f583014c6d02,32,57),(0x2e797f09255fd610,32,63),(0x28610600707ef1d0,33,35),(0x3283e99f44d6b36,33,46),(0x186b502240213fa,33,62),(0xbde6d2c13573154,34,44),(0x82464b2346271848,34,45),(0x663ed086c9faafa8,34,46),(0x276ff3a5e07e6b3c,34,55),(0x3a32d2b2b1279586,34,56),(0x11108b74972a86a,35,42),(0x14e3df37e7d4947c,35,45),(0x79f6fefb4d7f8aba,35,49),(0x2adacbdd912bf17a,35,51),(0x870d9a08c4519bd0,35,53),(0x6f89bfd6dd6575f8,36,46),(0x652757a02b9d3ec4,36,58),(0x5f6abe7d5933a248,36,60),(0x9dcb6218efc527,38,63),(0x1ef7670a818310e,39,57),(0x36cb2fc18516ff1,39,63),(0x2896d169d7a2a93c,44,59),(0x1cb5fbfa1dc4d985,44,62),(0x1ef1bddc0792cc7b,45,45),(0x21ec60cbefe07dae,45,49),(0x40fd0cda74ab9f2f,45,60),(0x12aaa960d6f620e1,45,63),(0x14b7619d67f82767,46,46),(0xaa4d999f938d0e4,46,48),(0x2288f22c6a34d517,46,51),(0xa8e84ded3d6ae14,46,53),(0x54f2bdf14b6f0d0,46,58),(0x29f5218e72cd7a4e,46,60),(0x21a197fb154b6e4e,49,54),(0x16ea0443a672fb1b,51,51),(0xfa36111c29cdbdb,53,62),(0x19288fb54cd00601,55,60),(0xe58023d074919f5,55,62),(0x1dce500028e21332,56,59),(0x3ec42cc782d2a7b1,56,61),(0x55a86fab79d795a,57,58),(0x41c748cebecdb5bb,57,60),(0x11a45dde6579bc4a,57,61),(0x6ba800a2ecbf4ac,58,58),(0xe83c0a535b9b81,59,62),(0x6b0f0541c42ee3d1,59,63),(0x141105ce81378d2,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t13342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13342

namespace W113Vega13.C00.N13346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7367486,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x6dcc1fe,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x7cdc157,0x1001010211001,[.raw 2 0x1f77d7d 17 0x13402013e013a0132012c02220201020d]⟩,⟨2,0x97f29d5,0x11012000011,[.raw 2 0x3d77ff5 21 0x13d020a42052e0f2c02190212041102100a031411]⟩,⟨2,0x370094f,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0x1074cc6,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,0x2f8efe0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x5faa63d,0x1020110101100,[.raw 2 0x1fd775f 25 0x23422d3a053905380f3405300a2e01280e1812105515013b02]⟩,⟨2,0x146f402,0x1010010001211,[.raw 2 0x1df7f75 8 0x14202012c020904]⟩,⟨2,0x4cbdc29,0x1010010001112,[.raw 2 0x1df7f57 10 0x142020132012f012c06]⟩,⟨2,0x1ed9331,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x4758a12,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x259ceb0,0x101101110002,[.raw 2 0x375d5ff 10 0x132012f012c06014202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13346.length) := [(0x45b8c,0,0),(0x8b5dd,0,1),(0x8af55,0,2),(0x8ae35,0,3),(0x8b932,0,4),(0x8b4bd,0,5),(0x8b3db,0,6),(0x8ae56,0,7),(0x8b4e1,0,8),(0x8b4a2,0,9),(0x8b62f,0,10),(0x8b76c,0,11),(0x8b179,0,12),(0x45a0e,1,1),(0x8b55b,1,2),(0x8b377,1,3),(0x8b53d,1,4),(0x8b2e7,1,5),(0x8b3ce,1,6),(0x8b44b,1,7),(0x8b2bc,1,8),(0x8b3ef,1,9),(0x8b2cf,1,10),(0x8b508,1,11),(0x8b596,1,12),(0xbe7af3b,1,25),(0x6f569b5b,1,35),(0x12b7ca21,1,44),(0x2868ea08,1,46),(0x12659e5,1,53),(0x16542a4c,1,59),(0x3f77b443,1,60),(0x69948d2e,1,62),(0x3e64a11e,1,63),(0x439f1392,1,65),(0x45b87,2,2),(0x8b498,2,3),(0x8b085,2,4),(0x8b5c6,2,5),(0x8b2b4,2,6),(0x8b9ed,2,7),(0x8b819,2,8),(0x8bbe4,2,9),(0x8ac22,2,10),(0x8b543,2,11),(0x8b768,2,12),(0x45d73,3,3),(0x8af83,3,4),(0x8b692,3,5),(0x8b458,3,6),(0x8b71b,3,7),(0x8b7bf,3,8),(0x8b574,3,9),(0x8b676,3,10),(0x8b0b7,3,11),(0x8b0a4,3,12),(0x3447cb76,3,16),(0xa67e290,3,36),(0x9cc89b9,3,46),(0xa4667003,3,65),(0x10b7f7da,3,66),(0x45c9d,4,4),(0x8b2f5,4,5),(0x8b3b7,4,6),(0x8af10,4,7),(0x8b26d,4,8),(0x8b1f6,4,9),(0x8b66d,4,10),(0x8b6e0,4,11),(0x8b53d,4,12),(0x459ba,5,5),(0x8b4e4,5,6),(0x8b5a9,5,7),(0x8b28b,5,8),(0x8b1a8,5,9),(0x8b4d0,5,10),(0x8b23b,5,11),(0x8b5ce,5,12),(0x45a98,6,6),(0x8b397,6,7),(0x8b472,6,8),(0x8b3ef,6,9),(0x8b58c,6,10),(0x8b383,6,11),(0x8b35a,6,12),(0x45d99,7,7),(0x8b6fe,7,8),(0x8b895,7,9),(0x8ad95,7,10),(0x8b2b2,7,11),(0x8b5d5,7,12),(0x458c2,8,8),(0x8b113,8,9),(0x8b3d4,8,10),(0x8b237,8,11),(0x8b6cb,8,12),(0x459ea,9,9),(0x8b071,9,10),(0x8b524,9,11),(0x8b646,9,12),(0x45f43,10,10),(0x8b2a5,10,11),(0x8aedc,10,12),(0x45c1a,11,11),(0x8b43b,11,12),(0x59d024d,11,53),(0xe5d996d,11,57),(0xcc1c28be,11,60),(0x8975d24,11,62),(0x24353329,11,63),(0x459d5,12,12),(0x9d0ad88,16,34),(0xad12e1,16,39),(0x7e7e50,16,49),(0x11c7dbb,16,51),(0x2fd98d1,16,66),(0xd56d1e,18,46),(0x8193ae1,19,61),(0x1ca6039,29,36),(0xc97780,29,61),(0x2aa0d0c6,34,35),(0x1811667ee,34,36),(0x12af1e6,34,39),(0xb8a9bef2,34,44),(0x10557380,34,46),(0x38000521,34,55),(0x376efa2c,34,56),(0x6f419368,34,63),(0x41799ed5,34,65),(0xe35099d,35,46),(0x62767e91,35,47),(0x194c1dd2,35,53),(0x120a2328,35,57),(0x489d4191,35,61),(0x86e4518,35,63),(0xbdd3423,35,66),(0x52d7df,36,39),(0x2b6368c,36,58),(0xa726ead6,36,60),(0x26d55b98,36,61),(0x642e4294,36,62),(0x13a4290,39,44),(0x2ae82d,39,48),(0xa2ae97,39,54),(0x8edab1,39,63),(0x177e7ec,39,66),(0x3a473822,44,61),(0x6579b9a2,44,62),(0x4d699c4b,46,51),(0x9f38a6b,48,65),(0x1f330629,49,65),(0xaefd607,50,61),(0x11f018d5,50,62),(0x201acd29,51,61),(0x8bb3389,51,63),(0x3d5387c,56,58),(0x2eb1078e,56,61),(0x1cd9199d,56,66),(0x2d96fe7c,61,61),(0x27d6f85f,61,65),(0x17fba1e5,62,63),(0xaff3360,64,66),(0x1251c2a3,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfd8a2,![7,-1,-23,-5,0,1,-1,3,2,12,-15,-2,40]),(0x783ae,![14,-1,-40,-1,29,2,-4,-37,2,-26,38,-11,-2]),(0x822dd,![29,11,16,-28,27,-21,-13,-15,-19,8,-11,40,-1]),(0xad52b,![21,4,-16,-40,22,0,2,-10,-4,2,-25,6,31]),(0x5bb1c,![21,-4,-27,-8,14,-2,11,-32,-12,-17,40,7,-30]),(0x1161c0,![29,-10,31,15,-2,-27,2,10,-40,-32,5,0,21])]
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
theorem conclusion : AffineWireTree.Solves t13346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13346

namespace W113Vega13.C00.N13347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22947,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x299ed,0x1001010211001,[.raw 2 0x1f77d7d 17 0x134020142013e013a012d02220201020d]⟩,⟨2,0x30341,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,11779,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,43111,0x21011000011,[.raw 2 0x3f75ff5 25 0x13d02054105400a3f053e0a2f052e0a220620021d02101415]⟩,⟨2,50480,0x11012000011,[.raw 2 0x3d77ff5 25 0x13d020540143e14370f2f052e282c1423021a021106102d15]⟩,⟨2,28415,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,16430,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,88910,0x1020110101100,[.raw 2 0x1fd775f 23 0xa40053d143a05390f3405300a2e041806101e13013b02]⟩,⟨2,46961,0x1010010201111,[.raw 2 0x1df7f55 25 0xa40053a0a350f30052e1423021a0219021604101915014202]⟩,⟨2,64526,0x1210010001111,[.raw 2 0x1df7f55 6 0x14002014202]⟩,⟨2,23344,0x110110001112,[.raw 2 0x35d7f57 10 0x1420140013006013502]⟩,⟨2,19063,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x1350201420140013006]⟩,⟨2,97424,0x201101111000,[.raw 2 0x3f5d57f 8 0x142020304014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13347.length) := [(5907,0,0),(12396,0,1),(12976,0,2),(11966,0,3),(11839,0,4),(12307,0,5),(12321,0,6),(12833,0,7),(12323,0,8),(12713,0,9),(11309,0,10),(12209,0,11),(11950,0,12),(6791,1,1),(12848,1,2),(11460,1,3),(13199,1,4),(11851,1,5),(12793,1,6),(11363,1,7),(11961,1,8),(12451,1,9),(11059,1,10),(12265,1,11),(12504,1,12),(69107,1,39),(0x23cb0c,1,46),(0x36935,1,56),(33282,1,58),(5855,2,2),(12036,2,3),(13587,2,4),(11772,2,5),(12453,2,6),(10441,2,7),(11764,2,8),(11609,2,9),(12931,2,10),(12295,2,11),(12420,2,12),(6324,3,3),(11469,3,4),(12476,3,5),(11881,3,6),(12843,3,7),(12452,3,8),(12137,3,9),(12747,3,10),(12219,3,11),(11926,3,12),(0x1c735e,3,35),(0x1475ba,3,46),(0xa39bc,3,58),(0x10b821,3,65),(6101,4,4),(12092,4,5),(12680,4,6),(12542,4,7),(12226,4,8),(12964,4,9),(10514,4,10),(12260,4,11),(11941,4,12),(6130,5,5),(12056,5,6),(12217,5,7),(12249,5,8),(11984,5,9),(12750,5,10),(12198,5,11),(12280,5,12),(6210,6,6),(11862,6,7),(12072,6,8),(12298,6,9),(11714,6,10),(12202,6,11),(12415,6,12),(5794,7,7),(12037,7,8),(11426,7,9),(13882,7,10),(12098,7,11),(12855,7,12),(6104,8,8),(11960,8,9),(12768,8,10),(12206,8,11),(12344,8,12),(5946,9,9),(12498,9,10),(12168,9,11),(12667,9,12),(6181,10,10),(12270,10,11),(11159,10,12),(6116,11,11),(12129,11,12),(6369,12,12),(0x32f4b,13,61),(79960,14,61),(15105,16,39),(70670,16,58),(23099,16,62),(0x22a1a,18,35),(0x3923c,19,61),(0x3791a,26,65),(0x3d028,26,66),(0x1f029,29,35),(0x5a242,29,61),(59519,33,61),(0x63ec8,33,65),(0x32dcec,34,36),(0x30bca7,34,44),(0xfdc52,34,46),(0x8db84,34,56),(0xf297a,34,63),(0xf0276,35,47),(0xef844,35,48),(0x10392a,35,49),(0xc3793,35,50),(0x35306,35,51),(0x77b48,35,55),(0x5b3c1,36,46),(0x3f6ba,36,53),(0x7cacf,36,58),(0x1f865e,36,60),(0x18e644,36,62),(0x56090,36,63),(6258,39,44),(13570,39,48),(7747,39,63),(44003,44,61),(0x1a7b0d,44,62),(65678,45,61),(3031,46,47),(0x3a14d,46,49),(0x223e87,46,51),(0x6ad76,46,62),(75736,46,64),(0x82a32,47,65),(70177,48,65),(0x1ec99,49,63),(0x62599,49,66),(0x44756,50,58),(0x13e214,51,61),(4214,51,63),(0x1d946,53,55),(0xc6475,53,65),(0x4915f,55,65),(55983,56,59),(0x32789,56,63),(0xa9a5f,58,61),(0x293fe,58,66),(0x42733,59,66),(83784,60,61),(0x30274,60,65),(0x1fc78c,60,66),(0x6ccb8,61,62),(0x178abb,61,65),(0x13887c,62,63),(0x6bb5e,62,65),(0x126e00,62,66),(0x6c253,63,66),(0x1d3afe,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1619,![1,-1,-26,-1,-4,3,2,18,3,7,-18,-6,40]),(820,![24,-1,-38,6,31,-8,-1,-40,-11,-22,36,-1,17]),(1147,![6,40,19,-23,28,-11,17,-23,-8,8,-34,1,9])]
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
theorem conclusion : AffineWireTree.Solves t13347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13347

namespace W113Vega13.C00.N13349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x39c31a10ae9e760d4ca,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x1bbeb72b0dd90fcb30,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xd6108d032042dec458,0x120101010001,[.raw 2 0x37dddfd 14 0x13c022404013e013d0136022208]⟩,⟨2,0x10cf396d3d94e15a7ca,0x1100120111100,[.raw 2 0x17df55f 19 0x142013f01340130012e012c020b020f013d02]⟩,⟨2,0x2d580977a73136b53e0,0x110101010002,[.raw 2 0x35dddff 12 0x13c02240401410140013106]⟩,⟨2,0x1fe327e74552a95878c,0x1001010211001,[.raw 2 0x1f77d7d 10 0x134020142013b013a06]⟩,⟨2,0x10bb9e7a1f036144f20,0x1100102111100,[.raw 2 0x17df55f 27 0x1e420f3e0a3719350a33142e1e2c0620081a0411020f4617013d02]⟩,⟨2,0x1ef64b242766c46c00e,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x566bf32eba0f1f708,0x1021010101110,[.raw 2 0x1f77757 14 0x13e013d0136022208013c022404]⟩,⟨2,0xb6b130f69dc85920d2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x110ea9e98a44779c460,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x14608836f2e45bf337e,0x1001010101112,[.raw 2 0x1f77757 12 0x1410140013106013c022404]⟩,⟨2,0x93252f29283830d4e0,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x978921c1e917107c2c,0x21011000011,[.raw 2 0x3f75ff5 29 0x13d020a40193f233e0f3c053a142f0f2e052c5022062104200a0f4619]⟩,⟨2,0x2748289592969c5bda4,0x11012000011,[.raw 2 0x3d77ff5 27 0x13d021e420f3e0a3719350a33142e1e2c0620081a0411020f4617]⟩,⟨2,0x1ffd1ec9dd4a684321c,0x1020110101100,[.raw 2 0x1fd775f 23 0xa40053d143a05390f3405300a2e041806101e13013b02]⟩,⟨2,0x226ccb0e477d09f0bca,0x1110010002111,[.raw 2 0x15f7fd5 6 0x14002014102]⟩,⟨2,0xdd7c6dd93800250970,0x1110012000111,[.raw 2 0x15f7fd5 21 0xf40053a052e052d052c0a240419060e1911014102]⟩,⟨2,0x683f0ceaba0d69185a,0x1110010001112,[.raw 2 0x15f7f57 10 0x14002013d012f012c06]⟩,⟨2,0x158f330779d930df8a,0x1102111000,[.raw 2 0x3f5f57f 21 0x141020f40053a052e052d052c0a240419060e1911]⟩,⟨2,0xacc029a85200d595cc,0x1101112000,[.raw 2 0x3f5d5ff 6 0x14102014002]⟩,⟨2,0x20038dff960f151cfb4,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13349.length) := [(0x7aa5b4e293815cec044,1,19),(0x4112c1375437894ef8c,16,56),(0xa0c52f2a2cfa7d66eea,16,58),(0x419af5dc74ab2a09012,18,35),(0x92921b5aab9ae53a734,20,66),(0x75c79d0a11ac186612e,22,35),(0x2ae11a4e8ca67938650,23,35),(0x289464c7a3b525c208a,24,35),(0xa7d7b058b1dd1d64a2,24,58),(0x47e0f89086c0c12c7e4,25,53),(0x689b83c549bacefe662,25,64),(0x34599d04b075b202a0,26,35),(0x15d4ba266dc4487d5ec,26,66),(0x2491e83516ce5b937d8,29,29),(0x3aa5d042e273fad2520,29,44),(0x34c74711f1c8a7e5f54,29,46),(0x3d0d15d63110e8a5aa4,29,56),(0x2fb6f7b55bc4a769fe,32,56),(0x83078a91fc75eecfd66,33,66),(0x4833093f1fb84d49e704,34,36),(0x1edd76281aa8449ba9a,34,44),(0x1959d8d65fea1d71d6a6,34,56),(0xe3828ea3aef24aa85,35,40),(0x89e4400424a82e395,35,42),(0x20a468f29da6417f1f75,35,47),(0x1be72d8b015cdbaeda63,35,51),(0x51ae4e5d57463861f9a,35,53),(0x16c64a1b4d0562273642,36,46),(0x20e7ebd1c2e02fc67,39,39),(0xa97f33b594ff45ffd7,39,44),(0x3afecbc3787f149856,39,56),(0x27a0974347195211a8,39,66),(0x27b449969bb879daf5,42,61),(0x5d83351789ccfac1047,43,61),(0x4e2dc3edd89a3772880,44,47),(0x12ff6ec9e31c1f1d4d86,44,59),(0xd2305261ff5ff09be40,44,62),(0x9b424098993ba9ce66e,44,65),(0x8b55552e13e07de7c09,45,62),(0xfa713d062b691fc0c48,45,64),(0x156234d657b19a8374ff,46,47),(0xcccf50ab9599f747d82,46,48),(0xf386ca16c4f212bde87,46,51),(0x2fa5e3fa33f6665d0f4,46,58),(0x11b1aeb4b8dea92f60f9,46,65),(0x11a117085c742d1852d4,48,56),(0x1c2f492638e807a596e,48,58),(0xdb6639ed864422b5468,49,63),(0x45718b0128b05b94a9e,51,63),(0xc45cbef6aed6baedea1,53,63),(0x11a1755f9e4d302d4bc5,53,64),(0x284597ed3fb761d0891e,54,66),(0x553d6dcb8fa81e4920b,55,58),(0x3895a4df0a2da6fc21c,55,61),(0x36231f7b559ce4254de,55,62),(0xdd156de7223bd9d63d3,56,60),(0x3850b2978ab7f55c16a,56,61),(0x109cb8976e6e2e25be23,56,65),(0x2db75e31d112f5bd3e1,57,61),(0x6d622c80f1e13352561,58,58),(0x2ac61cccb0be04877d8,58,61),(0x3daf6d86ee68c6501af,58,65),(0xf7f6c8ffa1bc5a37670,59,66),(0x12eb0caacc97403bcc71,61,61),(0x3d1da2ee3ef6e4b436f,62,62),(0x1548f419271bff96ca,62,63),(0x1fab283dd4509615545,62,66),(0x15022c59cd25a99dfbf0,63,65),(0xaef31fd111d29efbc78,63,66),(0x1670c4d04c06d44bdf55,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13349

namespace W113Vega13.C00.N13350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1fe056c,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x6af3c41,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x242137c,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0x6a72b82,0x1020110101100,[.raw 2 0x1fd775f 25 0x54205400f3a053905370a340530052e021808101915013b02]⟩,⟨2,0xabde494,0x11012000011,[.raw 2 0x3d77ff5 25 0x13d020540143e14370f2f052e282c1423021a021106102d15]⟩,⟨2,0x5cce826,0x1001010211001,[.raw 2 0x1f77d7d 17 0x13402013e013a0132012c02220201020d]⟩,⟨2,0x3bfef1f,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0xbd87d4,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,0x3443fb3,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x2062662,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x3343878,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xebdac2,0x1110010002111,[.raw 2 0x15f7fd5 6 0x14002014102]⟩,⟨2,0xa482c9,0x1110010001211,[.raw 2 0x15f7f75 23 0x1400201420241013f013e013b013901310130022c0313]⟩,⟨2,0x719a779,0x1101112000,[.raw 2 0x3f5d5ff 6 0x14102014002]⟩,⟨2,0x3d36217,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13350.length) := [(0xd460d,0,0),(0x1a8b48,0,1),(0x1a8be0,0,2),(0x1a8b21,0,3),(0x1a8b34,0,4),(0x1a8b4a,0,5),(0x1a8a78,0,6),(0x1a8c96,0,7),(0x1a892b,0,8),(0x1a8cd1,0,9),(0x1a8802,0,10),(0x1a8bba,0,11),(0x1a8be7,0,12),(0xd470c,1,1),(0x1a8bf2,1,2),(0x1a8b0b,1,3),(0x1a8b48,1,4),(0x1a8a22,1,5),(0x1a8c02,1,6),(0x1a8b92,1,7),(0x1a8a79,1,8),(0x1a8b89,1,9),(0x1a892c,1,10),(0xeac9d0e,1,11),(0x1a8af9,1,12),(0x7e7d945c,1,35),(0x951bfdc,1,44),(0x11a9412e,1,46),(0x24c5154c,1,56),(0x27029f9f,1,62),(0xd46e5,2,2),(0x1a8bd3,2,3),(0x1a8af6,2,4),(0x1a8a7d,2,5),(0x1a8976,2,6),(0x1a8c0e,2,7),(0x1a8a92,2,8),(0x1a885f,2,9),(0x1a8a44,2,10),(0x1a8a3e,2,11),(0x1a8c45,2,12),(0xd4566,3,3),(0x1a8b19,3,4),(0x1a8b2e,3,5),(0x1a8a21,3,6),(0x1a8b37,3,7),(0x1a8a7b,3,8),(0x1a8b0e,3,9),(0x1a8a27,3,10),(0x1a8b33,3,11),(0x1a8c10,3,12),(0xd4617,4,4),(0x1a8ac4,4,5),(0x1a8b1c,4,6),(0x1a8b76,4,7),(0x1a8be3,4,8),(0x1a8c67,4,9),(0x1a8724,4,10),(0x1a8b54,4,11),(0x1a8cb1,4,12),(0xd45a1,5,5),(0x1a8a44,5,6),(0x1a8a7c,5,7),(0x1a8a09,5,8),(0x1a8a50,5,9),(0x1a8ce3,5,10),(0x1a8a9e,5,11),(0x1a8a9f,5,12),(0xd4684,6,6),(0x1a8980,6,7),(0x1a8c14,6,8),(0x1a8b30,6,9),(0x1a8c4e,6,10),(0x1a8b27,6,11),(0x1a8911,6,12),(0xd4518,7,7),(0x1a88a9,7,8),(0x1a8891,7,9),(0x1a8dac,7,10),(0x1a8a6a,7,11),(0x1a8a9f,7,12),(0xd472c,8,8),(0x1a8994,8,9),(0x1a8c2a,8,10),(0x1a8abc,8,11),(0x1a89d0,8,12),(0xd44ba,9,9),(0x1a8e3d,9,10),(0x1a89b3,9,11),(0x1a8ac6,9,12),(0xd44fc,10,10),(0x1a8c4c,10,11),(0x1a8a4b,10,12),(0xd45b1,11,11),(0x1a8af5,11,12),(0xce58d831,11,34),(0x3898533,11,46),(0x5b3a47a,11,53),(0xece5e2c,11,57),(0x3263419,11,62),(0x708669f,11,63),(0xaacf605e,11,66),(0xd45a1,12,12),(0x23905bc4,16,34),(0x9e09a2c,16,36),(0x582a62,16,39),(0x1259aa6,16,49),(0x192a473,16,57),(0x101dac42,16,64),(0x53569dc,16,65),(0xb24cbd7,25,35),(0xc47790,29,44),(0x29c5d98e,34,35),(0x15ab240c5,34,36),(0xa911188c,34,44),(0x2a6a9e1a,34,46),(0x27beab95,34,55),(0x5067af0,34,56),(0x51f9a40,34,57),(0x11a84245,34,63),(0x27262e8a,34,65),(0xc5187e9,35,46),(0x58b4a05e,35,47),(0x5ae4a8e7,35,57),(0x23df4c94,35,61),(0x1383528a,35,63),(0x83c7fd77,35,64),(0x5b2c3f15,35,66),(0x24c37de,36,39),(0x50df64,36,54),(0xdc38b81,36,57),(0xfa688b,36,58),(0x610a35f3,36,62),(0x9cd6e1b,36,63),(0x9efa253d,36,64),(0x1064d7b47,36,66),(0x1722a15,44,47),(0x64235277,44,62),(0x1380627c,44,64),(0x4b2c451a,44,65),(0x71a98cc,44,66),(0x91e9abf,46,49),(0x2c53838c,46,51),(0x18b65d64,46,62),(0x2983645d,46,65),(0x6996f1f,48,64),(0x2ba942d3,49,63),(0x2414b5bd,56,66),(0xab8d05e,57,65),(0xed16701,58,61),(0x181fe4cd,61,61),(0x17da53b2,62,63),(0x3342173,62,65),(0x1bea8805,63,65),(0x347ca64a,64,64),(0x13d2f4ba,64,65),(0x5662b9d,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68166,![5,3,-19,-7,4,5,1,-4,4,1,-12,-7,40]),(0xceaa3,![20,-1,-20,-1,23,-10,-3,-35,-11,-26,40,-9,-3]),(0xc5868a,![0,2,2,-3,3,-1,0,-3,-1,2,-2,4,0]),(0x52bad,![2,18,16,-33,28,-7,0,-32,-7,24,-17,40,-2]),(0x92787,![23,-27,27,12,9,6,-40,11,-21,-19,-9,19,19]),(0xc3b24,![21,9,-33,-6,40,-6,0,-33,-7,10,-12,2,34]),(0x33a0b,![9,31,35,7,6,-7,-9,20,-8,0,-40,-4,17]),(0xc27ed,![12,34,4,-15,4,-16,29,-9,-14,7,5,40,-38]),(32298,![17,2,-10,3,-12,10,-7,15,-40,12,12,-6,3])]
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
theorem conclusion : AffineWireTree.Solves t13350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13350

namespace W113Vega13.C00.N13352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1ef4bc2bfa5f3c76b1b2,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201390130012e022308]⟩,⟨2,0x7046be079a2dcd45bf94,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0x5e88097c7a914cdf3ece,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x353b2162527ad336d42a,0x120101010001,[.raw 2 0x37dddfd 14 0x13c022404013e013d0136022208]⟩,⟨2,0x46fe56bfc495af228ca,0x21011000011,[.raw 2 0x3f75ff5 27 0x13d021e3f233e0a3c05350a330a2f142e6422082102200a0f4617]⟩,⟨2,0xd2a42c23b1a13794db2,0x11021000011,[.raw 2 0x3d7dff5 10 0x13d0201360224020b06]⟩,⟨2,0x7d88d2e32998cb59cc20,0x11012000011,[.raw 2 0x3d77ff5 31 0x13d0205410f3e05370f3605350533052e192c14240a23021a04120410281b]⟩,⟨2,0x7007fbe383f0928653a,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0x23ff57bf54d7b524edd4,0x1001010110012,[.raw 2 0x1f775f7 14 0x141013f013d022402220a013302]⟩,⟨2,0x1f374d1206a40af9e192,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xca253a3b21a4e82dfd6,0x1001010210011,[.raw 2 0x1f77df5 25 0x141013f013d022402220a013e013a0138012c02220403020d]⟩,⟨2,0x142c41e38375f1785b8a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xb801f7a4247017f3766,0x1101002011011,[.raw 2 0x177fd75 25 0x14102053f053d0f3a05380a24021f021e02190218020f1415]⟩,⟨2,0x1f24a23fef808f2bd456,0x1001010211001,[.raw 2 0x1f77d7d 17 0x13402013e013a0132012c02220201020d]⟩,⟨2,0xe0d7a89b58c77ccc654,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x449a71e18b214b773ee,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,0x23471a0d8bd2155c8cae,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x1f3d683b0e5aa1fe5f76,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,0x98ae358600ca467720,0x1201110000,[.raw 2 0x3f7d5ff 10 0x140020130020c020b06]⟩,⟨2,0x9929ec90bb11c5f0a00e,0x1102110000,[.raw 2 0x3f5f5ff 25 0x140020541053e0a3705350533052e142d021a021606101915]⟩,⟨2,0x1c6e9f74b2a78beee48c,0x1101210000,[.raw 2 0x3f5ddff 25 0x140020541053505340533052e0f2d1422021a021606101415]⟩,⟨2,0xd35eb5b890981143186,0x1110010201111,[.raw 2 0x15f7f55 25 0x541053505340533052e0f2d1422021a021606101415014002]⟩,⟨2,0x673bc521f07d64a5f1c,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06014002]⟩,⟨2,0x573c72b296069fcc12e0,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0x16bb41e8bd518c06602,0x1101010210001,[.raw 2 0x1777dfd 20 0x141013f0138022402220a0140013e0130022308]⟩,⟨2,0x2758251c0ed1ee08869c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13352.length) := [(0xa14e3d3af61286023b8,13,56),(0xec9e5a53fc8973d8a80,14,45),(0xb633ebc8a41d7d794bc6,14,65),(0xf59e2fe30b5a359639fc,15,34),(0xd85ae132ac5215f46004,15,36),(0x4b2fb29e8c07f0c7312,16,39),(0x4fdb443ba3a9e9d1d210,16,56),(0x942b65b2d74ed52fa6ce,16,64),(0x149bb3c9327b84812cd7c,18,35),(0xab6bc364101d2dc4db98,18,63),(0x4a90161981b16c8cd986,20,44),(0x285015c3e7bfec46e7f64,22,36),(0x8b94175dfde2669f44c2,24,35),(0x990aaeebc89c49f219ac,24,44),(0xbc75f4765c7bcc0f3920,26,65),(0xd7249c06ed68ff72ac28,29,35),(0x4881a54edc697c50a1df8,29,36),(0x191f2946029e59a5e14b4,29,44),(0x139d0e3cb2f6d7f550de4,29,65),(0x502363e84e65fb2f910c,30,57),(0x19d5837ac7834069a73a,31,63),(0xc5d4eed259a1db7c53fc,32,34),(0xb66202cf7b90b3eae4b2,32,44),(0x46b4f396d422e548fe1a,32,57),(0x3d239317558da507dc4c,33,44),(0x4500a7bae9673637c006,33,58),(0x16aab1b7f843dfc6c062c,33,65),(0x7f07294042bb2ceed9e,34,40),(0x23476c87b07f64e93363,35,42),(0x3e6634a4a240541a17d94,35,47),(0x17d7cf3ebdbede0e88421,35,57),(0x817a13e61c2d558cec3d0,36,46),(0x105827a15f0d7ce42d1f0,36,60),(0x1067443487756b95e144,38,65),(0x191416112a1dbb2b3e,39,39),(0x9ab3fbeaa7188be94fa,39,45),(0x7878ca097d659e39dcd,39,61),(0x43609d50ceea75c2c43,39,62),(0x2f2c785de3d628cd663,39,65),(0x1fe6b34334fd80f620a2,44,63),(0x1fd10069721a37b018370,45,48),(0x150640007c2dc7b2a6d81,45,49),(0x186f7c9920ab6dbf1a739,45,51),(0xbfda68d3ba6296ec7d1a,45,57),(0x40b28ed4ebef2501c1cac,46,51),(0x6f7b1792a02232768598,46,53),(0x83ad07486a510e601072,46,56),(0x163b16375151f9a13f32c,46,57),(0x198dd5df65830411de4e,48,51),(0x2085cfe0f09c9f99f72ca,48,56),(0xaa2c92d83546178f0aaf,48,58),(0x2b15af7a336067cd31fc8,49,63),(0xea10c764bee6c5fbdeb,51,60),(0x111362a11d26b2eaf7626,51,63),(0x17ef570de095984bfdaaa,54,56),(0x75f77f39afce6ea6d7c8,54,57),(0x26365e5b3753135561897,54,65),(0x4895d67a215d872829ce5,56,59),(0x29a5e3ad146ce5317583f,56,61),(0x4dff8468543bc5090fee,58,58),(0x5bf96ed829702479a829,59,65),(0x187adbb1157fd0c37cc1,61,61),(0x8a0a26cb061de292b4ef,61,62),(0x83dc045254c91cb6abbb,62,62),(0x2ef4df438423f7a1f9759,64,64),(0x1309cc95b83589e274df,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13352

namespace W113Vega13.C00.N13353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3ef7e,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,26432,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,17200,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,31148,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,6407,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,20120,0x110101011002,[.raw 2 0x35ddd7f 10 0x13c0224020306013102]⟩,⟨2,54158,0x1001010211001,[.raw 2 0x1f77d7d 17 0x13402013e013a0132012c02220201020d]⟩,⟨2,20045,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,56899,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,4491,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,0x1bc79,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1410203040135020b020106]⟩,⟨2,38873,0x10110201110,[.raw 2 0x3dd7f57 12 0x14102030201060135020b04]⟩,⟨2,14299,0x21011000011,[.raw 2 0x3f75ff5 27 0x13d021e3f233e0a3c05350a330a2f142e6422082102200a0f4617]⟩,⟨2,0x29ce1,0x1102110000,[.raw 2 0x3f5f5ff 10 0x14002013e0134012d06]⟩,⟨2,0x1ccfa,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02013e0134012c06]⟩,⟨2,19244,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013e013406012d02]⟩,⟨2,7274,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06014002]⟩,⟨2,1976,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x135020141020b0203020108]⟩,⟨2,20488,0x1101001210001,[.raw 2 0x177ddfd 12 0x135020b0401410203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13353.length) := [(11047,0,0),(24199,0,1),(22197,0,2),(22508,0,3),(22944,0,4),(23537,0,5),(23351,0,6),(23340,0,7),(23713,0,8),(23344,0,9),(22983,0,10),(23025,0,11),(23184,0,12),(11813,1,1),(22440,1,2),(22409,1,3),(23593,1,4),(22834,1,5),(22958,1,6),(22301,1,7),(23196,1,8),(22687,1,9),(23888,1,10),(0x11f370,1,11),(22851,1,12),(0x206e9,1,44),(11436,2,2),(23613,2,3),(23003,2,4),(23577,2,5),(23006,2,6),(23573,2,7),(23277,2,8),(23445,2,9),(22936,2,10),(24100,2,11),(22849,2,12),(11908,3,3),(22884,3,4),(23326,3,5),(23135,3,6),(23640,3,7),(23052,3,8),(23418,3,9),(22699,3,10),(23505,3,11),(23172,3,12),(87400,3,36),(0xa71aa,3,44),(0x852fd,3,63),(11313,4,4),(23105,4,5),(23203,4,6),(23282,4,7),(23393,4,8),(23020,4,9),(23409,4,10),(22245,4,11),(23232,4,12),(11454,5,5),(23110,5,6),(23080,5,7),(22926,5,8),(23022,5,9),(23156,5,10),(22917,5,11),(23182,5,12),(11474,6,6),(22949,6,7),(23105,6,8),(23014,6,9),(23424,6,10),(23245,6,11),(22943,6,12),(11578,7,7),(22834,7,8),(23164,7,9),(23019,7,10),(23631,7,11),(23020,7,12),(11463,8,8),(22971,8,9),(23194,8,10),(23130,8,11),(23144,8,12),(11538,9,9),(23229,9,10),(23075,9,11),(23058,9,12),(11344,10,10),(23107,10,11),(23387,10,12),(10811,11,11),(23531,11,12),(83353,11,26),(0x5c8b9,11,35),(0x115233,11,54),(0xe787e,11,55),(0x3f676,11,59),(0x79290,11,62),(0x996a5,11,63),(11434,12,12),(26426,20,44),(0xc0781,29,35),(41247,29,44),(70121,29,46),(0x3a23b,29,62),(0x268177,34,36),(0x362b03,34,44),(0x25d3e,34,55),(0xe07db,35,47),(0x2c0d8,35,48),(70108,35,49),(0x12c9ba,35,51),(0x1038bf,35,55),(0x3da96,35,56),(0x1088a2,35,57),(0x11ef1b,36,46),(32258,36,48),(0xf0f2d,36,54),(0x3e021a,36,60),(0x136e18,36,61),(0x11d97b,36,62),(0xad532,36,65),(0x23221,44,46),(0x211ff,44,59),(0x23f6d,44,61),(0x102f52,44,62),(0xdf002,44,64),(0x8c00d,45,48),(0x4d448,45,56),(0x77f56,45,62),(0xaea5e,46,47),(0x8a975,46,48),(0xc00d0,46,51),(0x10e9e5,46,62),(0x3353e,46,64),(0x3df61,48,56),(0x55924,48,62),(0x4009e,48,65),(15446,49,56),(0x41051,51,60),(0x5965e,53,60),(0x8f77f,56,59),(0xfd1bb,56,60),(0x40408,56,61),(0x88c1a,56,62),(0x97d50,56,63),(0x32791,57,62),(42209,57,64),(62518,60,62),(6710,62,63),(0x82cd0,62,65),(0x274ad,63,64),(0x3463e,64,64),(40069,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25958,![1,2,2,0,2,-1,2,-1,-1,1,-4,1,2]),(1458,![7,19,21,-4,24,-6,17,-6,-14,9,-40,10,21]),(652,![40,-17,24,7,3,-17,-6,-12,-14,-12,13,-16,0]),(286,![20,40,-28,-35,12,-7,3,-22,8,-10,15,-14,-1]),(5230,![2,3,-1,1,-3,-3,1,4,-4,1,2,3,0]),(1031,![10,-13,-14,1,22,3,-8,-13,-5,-1,4,40,-13])]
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
theorem conclusion : AffineWireTree.Solves t13353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13353

namespace W113Vega13.C00.N13355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x72c8fae4d45dadace2e8,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x11b4fedcb4b5f4eadf660,0x11012000011,[.raw 2 0x3d77ff5 21 0x13d020a3f052e0f2c02190212041102100a031411]⟩,⟨2,0x3b0c53f5195cd288c510,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x60064099040c7eb35cf8,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x1d533936ed5f5840fe2c,0x11021000011,[.raw 2 0x3d7dff5 25 0x13d02053f053e0537052e0a2c0a24021a041804101e0b1415]⟩,⟨2,0x8b0e391569c0d3266c0,0x1010020001111,[.raw 2 0x1dfff55 29 0x13f02193e0f370532052e142c01270a24061d021804100a0b0a011919]⟩,⟨2,0x1b8e416f855846108b2c,0x1010010001112,[.raw 2 0x1df7f57 24 0x13f02463e19332d2c01270a1d081c081b12131212018713]⟩,⟨2,0x13c2f5a73c79e4164ae9c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13f02012c020904]⟩,⟨2,0x155cbf59746ff07795da4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e020c040133020104]⟩,⟨2,0x29a1fefd5b47b4c2cc38,0x1110010001112,[.raw 2 0x15f7f57 12 0x13f020b04013d012f012c06]⟩,⟨2,0x78e3bd6e28a0e5bd7158,0x1020110101100,[.raw 2 0x1fd775f 34 0x3a93f643e03a93a193919371933192f4b2e0d28022701961801b41006d219013b02]⟩,⟨2,0x1492b8c705d1beade208,0x110101001112,[.raw 2 0x35ddf57 10 0x133020104013e020c04]⟩,⟨2,0x4cb5b7e4c3a1eac6bf6c,0x1100120111100,[.raw 2 0x17df55f 25 0x53f053e0537052e0a2c0a24021a041804101e0b1415013d02]⟩,⟨2,0xb0227d4169c6b11f0568,0x101101110002,[.raw 2 0x375d5ff 24 0x463e19332d2c01270a1d081c081b12131212018713013f02]⟩,⟨2,0x1b0652e74ce923c066c4,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x22367feaa51f4c686c48,0x121001010001,[.raw 2 0x377ddfd 19 0x13c02053a0530052e021a0219021404100f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13355.length) := [(0x143558d8f52550bccb9b0,1,17),(0x48b9b6ef458bef2c75c20,1,18),(0x4b3ee96d66ed9889f71c8,1,29),(0x11524c1c2f44daac8c19c,1,38),(0x5b633bf2718d07e30d44,1,41),(0x28e2e682b76479c2eee4,1,42),(0x860d41702f4359a6cac8,3,13),(0x26888f8a60f36bf1c7b58,3,24),(0x5369708b80c751efc014c,3,54),(0x109667826c5b733834fab8,3,57),(0x10596a05da12c365077724,3,60),(0x13fd07a399da3fb1a2b18,13,35),(0x4a9d8fee8fcbaab90818,16,16),(0x1fcf47523608fb13c0d70,16,34),(0xf54a6f9d783e36708c0,16,36),(0x1c1ee67112b208413ddd8,16,58),(0x6fd07225dc3a021707c8,16,61),(0x2a33a01cd44dcd0ed3b68,16,62),(0x1e2ea5d01e2bcaf0ae48,16,63),(0x23aaf07464b45c726ac00,17,44),(0x271ff20263236ad8532,18,39),(0x42c573f55092695323350,18,46),(0x1f0b3979c066ab98f83ac,18,57),(0x1c85f0e2c66d0b7769308,18,62),(0x2fa5bb1ddc77e4c9522f0,18,63),(0x12b39ac47ace12c33babc,20,44),(0x334acea4cada28466cb60,24,35),(0x12db5835a35162d408c2,24,39),(0x2846ad78749a5a16db790,25,34),(0xd4cadc94b39f55ede518,25,49),(0x1a79c59a1c87be0df88f0,25,53),(0x196a5cf0eead0b2ab6204,25,63),(0x492bcbed23aae35f5ea58,29,36),(0x95ddd83f43a91a27b8c,29,39),(0x2a2f66953f4f819796fd0,29,44),(0x1f765d8bfdc935e73e2c,29,50),(0x1845e50324eb3bdba0920,29,61),(0x2b42ce2c3ec64436f0838,30,34),(0x85a8660c1a01645628c,30,60),(0x1f3e4e497909b06b3e58,31,39),(0x21c7826aac25b789d17d4,31,60),(0xcd1fd7a80b50618e38a0,31,62),(0x52ac8d331aed0a249d634,31,63),(0x2e06cdb1955957087c04,32,58),(0x5212a0c0606266768c234,34,46),(0x8e8d91de429cbcf5c44,35,38),(0x18b78cb944608178064c8,35,43),(0x3ffcab08b4b8156439770,35,46),(0x12bc7c22f38d0744bcd88,35,57),(0x85cab8cc50cbba900c16,36,39),(0x2d23a432711761b8f46,39,39),(0x2d80110a732a10d4b30b,39,44),(0x112c26d3da9536a558d8,39,51),(0x6f534d57126058326b1c,39,55),(0x124644360de22c9af3d2,39,57),(0x1eba79d2585c8bf86c12,39,58),(0xc975b5d5e37c40b4099,39,62),(0x52af8579985dc26e0e24,40,62),(0x36a3e5130df24186770b6,44,47),(0x8fce68df82a5b6c1a7d4,44,57),(0x1e8bdc052f3b37c6d25c0,44,63),(0x2f6e13f2382be6b334a8e,46,47),(0x9c989c62cdee9e115276a,46,51),(0x4aa6801039fbb87d5ef0a,46,58),(0x6b65d8ada0e6b89326de2,47,62),(0x2d4e1f42cf09d5c58e098,49,49),(0x239d969504c0c75331520,49,57),(0xd2a182938cb0c2057136,50,56),(0x1dc15c397ec2aa00fee6,51,62),(0x7ec0a955ac935432d872,56,61),(0x4448b5811b4af1f08ce7c,56,62),(0x23555ea9be3b5a3c03de8,58,58),(0xaf4155ba30878723d803c,58,62),(0x3286b519d3ea940968dce,61,61),(0xdbce7c81db18616d66ce,61,62),(0x5151bd7f3457ccae02efe,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13355

namespace W113Vega13.C00.N13357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xbff5ffca7bb9bcd272564,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0xdc60751711e6f065dc104,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0xa12ad8bbc65edf9dc5dec,0x11012000011,[.raw 2 0x3d77ff5 12 0x13d020131012e012c020308]⟩,⟨2,0x3dff86b2d36b0fb1e828c,0x11021000011,[.raw 2 0x3d7dff5 10 0x13d0201360224020b06]⟩,⟨2,0x100e6eb1de83f24cc8240,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0x2f3979a4d4fcfabc40e04,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x3838dc13dbf224fbe32d8,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0xc8f9c75509d564812cd50,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x12e99b000d973db40467cc,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e0131012e060133020104]⟩,⟨2,0x2441c52ae475c8a68fbe4,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013d02]⟩,⟨2,0x5ef8b207ce92edd8d3a4,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13e0131012e06013a020b0203020108]⟩,⟨2,0x6587324537174b3f8e9c,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201390130012e022308]⟩,⟨2,0x4331be1ce788e0d6c9c0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x1c1b3a45b30b9c35293bc,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013c022404]⟩,⟨2,0x49e5b2d9a1288045652a8,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013c022404]⟩,⟨2,0x87ba6673a64748ac7b38c,0x101101210000,[.raw 2 0x375ddff 12 0x13f0201310130012e022308]⟩,⟨2,0xec4e100612519c3eb764,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310130012e06013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13357.length) := [(0x21a385453b611710bcae0,1,39),(0x223248f6491603a77ff628,1,59),(0x39bd13054d5cb221679aa8,3,13),(0x7feda842b04848af40cfb0,3,14),(0x3c905756cf19760145c100,3,46),(0xe24d69d7d05dc26b7c9fc,11,59),(0x2f783c16617b6989f2b4c,13,35),(0x439cf2f4125744a3de2b5a,13,64),(0x851e1f1e2d5e36f708530,16,16),(0x3c2a2e4ac9a9b7597e848,16,51),(0x1bed06637bf4c9673dc930,16,56),(0xea006c364fa5008c8b5d8,16,58),(0x1973806e1055bf50016d78,16,64),(0x7617e892276d8593f957c,17,44),(0x66a8beef0411c27215920,18,54),(0x2efb155c08f19f817881a4,20,35),(0x18518cc38f1a399b0fa93c,22,35),(0x194eeb901a31ca3af64bc0,24,35),(0x11ef9fb5adf8b50b63d75c,25,35),(0x55462f205eb9c38b675c8,25,60),(0x4a05275672c46c6568ffbc,26,35),(0x18fe7cffb1cd677601f374,29,35),(0x6fa76fee89222bd02d30,29,39),(0xa26ed3171b8949f52d68,31,39),(0x4d00b888fa3a8a92877b8,31,60),(0x6bcde6ae344301fe449c6,32,64),(0x7d56a0fbfa8e432415a598,34,45),(0x10664e98bc9c8005f578564,34,46),(0xcf08d7c33aa693893b9b44,34,62),(0x46431006ee6ebc3f38734c,35,47),(0x35e8388e998cf7731e985a,35,53),(0x2015af0fe0282b3cf60e00,35,57),(0x581f7bec17710119ddd38,36,39),(0x46198fa82155eb7eb6d0a,39,44),(0x17ae9361b217bd49582ce,39,55),(0x16d370e61efd27af7516e,39,57),(0x22eb83e501b9758b2ff02,39,61),(0x32ef85737b2a65617a9d6,39,62),(0x1c6193a9ca9ddb13466a6,39,63),(0x66bcd944f880a3135f2,44,47),(0x1b7582a7e27b4063a57a14,44,49),(0x4f04028e84b0ddfa152344,44,59),(0x38661aae620b80227de462,44,60),(0x12f1fa1223f6b461bb92fc,44,64),(0x92ffede4b16dfd16e83b2,45,51),(0x532869ef748b38181fe2e2,45,60),(0x2cfa2ff68aea682ae4cf37,45,64),(0x508fda654c476d60eb45c0,46,47),(0x3b8ed8595bab12e047287c,46,48),(0x2d2cb339a56dd4974dd8e6,46,51),(0x4cbcc2387bfb1cd1548652,46,58),(0x17372124f2eafd2ef602aa,46,62),(0x6e963ba11674eb2bd37150,46,63),(0x4136e76e7b5711e6c0d8af,46,64),(0x1ad28348d4b61374b21a4e,48,58),(0x28b3ad1e441a1903a38744,49,49),(0x958f9837786d99d22c92e,51,54),(0x4072bcc56c268a9f1b84,51,58),(0x3e9568eb970f26e535ff4,53,53),(0x38888391ad890a7229255a,53,54),(0x47be91636376a7ed8e4431,54,64),(0x2a12dd726d8719e6e3a6b2,55,60),(0x45d0f444f830da536ef8f6,56,61),(0x2348331609d37ac8eae9c4,57,57),(0x1662d76c88680324d4ae84,58,58),(0x4992f71eb7ddcc4e5f5ada,58,62),(0x731b3468241b9915c97a84,58,64),(0x18198cce04fb69250e2a8e,59,63),(0x9855aa8b35c385512082cd,59,64),(0x1fdb342d233b647729432a,60,62),(0x32a02bf0a9e0d63215531a,61,61),(0x1e9f0c5082c9c755d2908c,61,64),(0x4247abc52744f8afab31b4,62,62),(0x17ccd33bb8a5b7e5d78e96,62,64),(0x1facc8fd0094d400ceae40,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13357

namespace W113Vega13.C00.N13360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3570526d3c9674adbc,0x110101020001,[.raw 2 0x35ddffd 12 0x13c02240401420136013106]⟩,⟨2,0x138af079d881e45088,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x1a088e4a570e72c20c,0x1001010120001,[.raw 2 0x1f777fd 12 0x13e0131012e060142020204]⟩,⟨2,0x1a5508dea356354136,0x110101001112,[.raw 2 0x35ddf57 14 0x1420133013106013e0131012e06]⟩,⟨2,0x297f709a49f9f9899e,0x110101010002,[.raw 2 0x35dddff 10 0x13c0224040131020304]⟩,⟨2,0x590edcc667ac97caa,0x110101011002,[.raw 2 0x35ddd7f 17 0x142013e0133012f012e012d020d013102]⟩,⟨2,0x24666fc1bf76825ee,0x1001120111000,[.raw 2 0x1f5f57f 29 0x32421441193e0f3d053a28391937232f052e04190c180e105a19012d02]⟩,⟨2,0x39b6590ab4eb2a48d0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x14201390135020308012d02]⟩,⟨2,0x11c30d6acda653a62e,0x11021000011,[.raw 2 0x3d7dff5 14 0x13d02014101310130012e012c0a]⟩,⟨2,0x1722daf5021bdda3fc,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0xd7f181c835e4f5ebc,0x10110201100,[.raw 2 0x3dd7f5f 16 0x141013a013006014201350131020b08]⟩,⟨2,0x1ab68a83f3ecb98fbc,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x13e0131012e0601420139012d020308]⟩,⟨2,0x170a643ce576f87ef2,0x20110101100,[.raw 2 0x3fd775f 14 0x141013a013006013b0131012e06]⟩,⟨2,0x79f866b38ad3f0d4e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1420139013506012d020304]⟩,⟨2,0x4438edf3a91b22c52,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401420139013506]⟩,⟨2,0x9c471e575fc3558ae,0x110210001111,[.raw 2 0x35f7f55 12 0x130020b0401420139013506]⟩,⟨2,0xc5edaba6a1c2256d4,0x10110201110,[.raw 2 0x3dd7f57 31 0x284214400f3e0a3d1e3a053919311930052f021912101e0341190135020b04]⟩,⟨2,0xa44274c1af54e3a68,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013f02]⟩,⟨2,0x3e107ac29424bb904,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013d02]⟩,⟨2,0x75a98ea71f0072558,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02014201390135020308]⟩,⟨2,0xb69277365b9d21ef2,0x101101210000,[.raw 2 0x375ddff 12 0x13f0201310130012e022308]⟩,⟨2,0x124bd9434d3559f406,0x1101001210001,[.raw 2 0x177ddfd 31 0x135020b04284214400f3e0a3d1e3a053919311930052f021912101e034119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13360.length) := [(0x13d4ac9cfb44af12446,1,53),(0x218e5f8f074d37a9d0,14,14),(0x37557982c6e49d83a0,14,45),(0x38db387cde3f7e5c7a,14,66),(0x4a0f577963a0ef5e0,16,16),(0x8b4494a6ece5e677c8,16,34),(0x6a603ff29f9d75acc6,16,48),(0x6b5da5f1a94397c46a,16,51),(0x11689e7a0ccf67314e,16,56),(0x31cc3d9d95c79c1d4c,16,58),(0x4a82f07a638e9f1242,16,66),(0x6343a9d60218a94c4,17,17),(0x65a269012e22101874,17,44),(0xe262958b008f570760,17,49),(0x7e03f80a4b2a47230,17,65),(0x28fe3622e5cc4b579e,17,66),(0x10e946fbe73f2bbc64,18,64),(0x7f7f8b9fa788a89b84,19,60),(0x4812d3419c2751f36e,19,66),(0x60d6e66aac2e5ddde8,24,35),(0x6403a52a429b439166,24,65),(0xeb8161023aaf76e2,25,49),(0xaa5e3d513f98b70524,25,65),(0x45ecb0e536103d6fc6,26,49),(0x8b9d413f21d22d670,26,65),(0xf8a8486c813920600,29,35),(0x2db28f6705446dfb62,32,66),(0x1974b6af885482a0c0,33,66),(0xadeea7543f56cb330,34,39),(0x28a8e998b9cbc4204de,35,47),(0x168ae0e2ec040a0d214,35,57),(0xb063d6f2e4968e195e,36,58),(0x22638ec4eaa04bf16f8,36,60),(0x5f7aaf01045517e7cc,36,64),(0x1054a2174d7aa4cf55,39,46),(0xb29138f7c2aee06a1,39,58),(0x66fcf651ed0b83aaf,39,65),(0x863e5068a24229367,39,66),(0x11b8df0f48fa8656e,44,44),(0xa345a1a3fc4a0ab4ee,44,57),(0x150e5829662559bf7dc,44,66),(0x191041bae3e2f20edb,45,56),(0xaa0b6737b4cb741470,45,60),(0x1b78528cd81bc6e68c,46,46),(0x348983d3d4886a43d0a,46,47),(0x1b0b68eafd31bd44c08,46,51),(0x240c124ecd42342277,46,66),(0xcfb294eab81a8482ab,47,58),(0x26b5cb2c0ad270ef03,49,55),(0x14db5cc0600a1bf6cb,49,64),(0xe2da70aafcf9204214,51,60),(0x1e6db091fe55e794d7c,51,64),(0x1193d8490952db20f0,51,66),(0x3c1474fb83582f99fe,53,53),(0x151648267a3ddd5387,53,54),(0x632a2cbacd242a4de,53,57),(0x461f317fc6bd166dd7,53,66),(0x7cf9a750cc34126163,54,65),(0x360ca6c639909f1a81,56,56),(0x3d917837ca25ceabfd,56,58),(0xafaba233c9a6bea4dc,56,60),(0x1367ca3453a171a00cf,57,58),(0xdd1d28713697805c2,57,62),(0x126b7e2fffa8ce9e4b,57,63),(0x2878e1bfa196a201b4,57,65),(0xf8e0249d24914f5d75,58,61),(0x31b42f3d7a01170183,58,62),(0xd1f224c84ef2ed4ea8,58,66),(0x80bda00eb4b21ddcb6,61,61),(0x83ba6968b06a0b08bc,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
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
theorem conclusion : AffineWireTree.Solves t13360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13360

namespace W113Vega13.C00.N13362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,23495,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,9678,0x1001010121110,[.raw 2 0x1f77757 17 0x1360201040143013e013b012e0224020b]⟩,⟨2,0x4bf66,0x110101020001,[.raw 2 0x35ddffd 17 0x143013e013b012e0224020b0136020104]⟩,⟨2,0x1994c,0x1001010120001,[.raw 2 0x1f777fd 16 0x13e0131012e0601430140012e040108]⟩,⟨2,21518,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020143020104]⟩,⟨2,4569,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020143020104]⟩,⟨2,27038,0x20110101100,[.raw 2 0x3fd775f 14 0x141013a013006013b0131012e06]⟩,⟨2,59717,0x110101000211,[.raw 2 0x35ddff5 8 0x143020104013602]⟩,⟨2,1088,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,70958,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013d02]⟩,⟨2,23839,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013f02]⟩,⟨2,33362,0x11012000011,[.raw 2 0x3d77ff5 12 0x13d020131012e012c020308]⟩,⟨2,9113,0x1121001010011,[.raw 2 0x177ddf5 14 0x13b0131012e060141013a013006]⟩,⟨2,92535,0x10110201110,[.raw 2 0x3dd7f57 14 0x141013a01300201080135020b04]⟩,⟨2,8115,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310130012e06013f02]⟩,⟨2,61667,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,29640,0x1101001210001,[.raw 2 0x177ddfd 14 0x135020b040141013a0130020108]⟩,⟨2,0x1a4e3,0x101101210000,[.raw 2 0x375ddff 12 0x13f0201310130012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13362.length) := [(872,0,0),(1539,0,1),(802,0,2),(485,0,3),(1744,0,4),(1418,0,5),(3698,0,6),(2010,0,7),(1507,0,8),(3565,0,9),(1237,0,10),(2358,0,11),(1611,0,12),(0x5deed,1,1),(1709,1,2),(1482,1,3),(1847,1,4),(1865,1,5),(2609,1,6),(1759,1,7),(2094,1,8),(2384,1,9),(1532,1,10),(1763,1,11),(1716,1,12),(0x1e622c,1,35),(0x1b991,1,39),(0x658b5,1,67),(1488,2,2),(3193,2,3),(2126,2,4),(2930,2,5),(1212,2,6),(1542,2,7),(2751,2,8),(1337,2,9),(1155,2,10),(1530,2,11),(1331,2,12),(1835,3,3),(2082,3,4),(3292,3,5),(693,3,6),(1613,3,7),(2941,3,8),(1022,3,9),(1290,3,10),(1361,3,11),(980,3,12),(0x28453,3,14),(0x1afbad,3,46),(0x165e72,3,57),(0x78599,3,60),(0x10ed29,3,66),(1074,4,4),(2122,4,5),(1944,4,6),(1768,4,7),(1879,4,8),(2103,4,9),(1253,4,10),(1960,4,11),(2043,4,12),(1391,5,5),(408,5,6),(1730,5,7),(2551,5,8),(701,5,9),(1791,5,10),(1244,5,11),(1941,5,12),(1476,6,6),(1842,6,7),(635,6,8),(2379,6,9),(2235,6,10),(2600,6,11),(3191,6,12),(1077,7,7),(1645,7,8),(2043,7,9),(2085,7,10),(2188,7,11),(2009,7,12),(1383,8,8),(574,8,9),(2258,8,10),(779,8,11),(1852,8,12),(1117,9,9),(2078,9,10),(2693,9,11),(3362,9,12),(1467,10,10),(1697,10,11),(156,10,12),(1852,11,11),(1759,11,12),(0x65f16,11,35),(2018,12,12),(0x2275c,12,44),(70955,12,67),(0x225d0,14,51),(43901,14,53),(0x2c8a2,16,58),(0x3ff57,18,64),(4174,19,44),(0x4ef86,19,46),(0x35c0b,19,64),(96214,28,46),(0x68806,29,35),(0x3d07c,29,46),(0x45bd5,33,46),(0x1e1b7,34,45),(0x1339e2,34,46),(0x194914,35,47),(0x104187,35,48),(0xd258c,35,55),(56411,35,57),(0x5e431,35,67),(24451,36,39),(0x14cf13,36,46),(0x38b4e,36,58),(0xcf222,36,59),(0x142ca4,36,60),(0x95485,36,64),(31305,39,44),(47529,39,46),(13090,39,57),(14778,39,58),(26175,39,62),(26870,39,64),(0x6d8f3,44,53),(0x879f0,44,65),(0x50129,44,66),(1835,45,47),(0x5a9b0,46,47),(30856,46,48),(0x11da60,46,51),(0x29cd5,46,58),(0x406a7,46,63),(0x43771,47,58),(91861,51,58),(56576,51,65),(0x435dd,55,60),(0xafc07,55,65),(32929,56,65),(0x2be3b,57,67),(0x112238,58,65),(0x14da7d,58,67),(0x12b9cf,59,67),(0x9dba4,60,61),(58618,61,61),(59676,63,65),(0x34076,64,67),(0x53eea,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![4,22,26,3,14,-10,32,-16,-5,13,-40,18,18]),(83,![40,13,13,16,7,-14,-28,2,-24,-26,16,13,28]),(1458,![13,1,-29,-38,-10,-27,20,17,-26,24,18,40,-4]),(1349,![15,-9,-6,8,-35,-17,-21,31,-6,-20,40,-18,25]),(1064,![30,5,-22,-30,3,-23,32,1,-24,26,-11,7,40]),(1529,![6,-6,23,30,13,13,-27,9,-17,-6,-28,29,40]),(789,![29,-2,4,11,5,-19,0,-3,-33,-6,20,40,-40])]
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
theorem conclusion : AffineWireTree.Solves t13362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13362

namespace W113Vega13.C00.N13363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,2435,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,68334,0x1001010101112,[.raw 2 0x1f77757 12 0x1430133013106013c022404]⟩,⟨2,0x4cc35,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040143020204]⟩,⟨2,58009,0x1001120111000,[.raw 2 0x1f5f57f 38 0x4a64301964102933f01af3e03a93903a93001962f03c22e0428012732183c1708e519012d02]⟩,⟨2,82764,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e0131012e060133020104]⟩,⟨2,29903,0x20110101100,[.raw 2 0x3fd775f 14 0x141013a013006013b0131012e06]⟩,⟨2,0x19794,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,32817,0x110101001112,[.raw 2 0x35ddf57 12 0x133020104013e0131012e06]⟩,⟨2,0x18a65,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013f02]⟩,⟨2,70914,0x101101210000,[.raw 2 0x375ddff 12 0x13f0201310130012e022308]⟩,⟨2,48563,0x11012000011,[.raw 2 0x3d77ff5 14 0x13d02014301330131012e012c0a]⟩,⟨2,2561,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1350205400a22021f021e021d04100f0d]⟩,⟨2,59860,0x1101001210011,[.raw 2 0x177ddf5 14 0x135020b0201060141013a013006]⟩,⟨2,24114,0x10110201100,[.raw 2 0x3dd7f5f 14 0x141013a0130060135020b020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13363.length) := [(4732,0,0),(9724,0,1),(8599,0,2),(8060,0,3),(8549,0,4),(8176,0,5),(9822,0,6),(10045,0,7),(8395,0,8),(9936,0,9),(9510,0,10),(10310,0,11),(10432,0,12),(4311,1,1),(9735,1,2),(10048,1,3),(9915,1,4),(9274,1,5),(9178,1,6),(8863,1,7),(8503,1,8),(9078,1,9),(8424,1,10),(9908,1,11),(8586,1,12),(0x1396b1,1,45),(0xc1eaf,1,46),(0x1a4c7,1,61),(0x6cd38,1,66),(5125,2,2),(9409,2,3),(9510,2,4),(9199,2,5),(9961,2,6),(8532,2,7),(10116,2,8),(9067,2,9),(7879,2,10),(8585,2,11),(9159,2,12),(4288,3,3),(8659,3,4),(9122,3,5),(9828,3,6),(9037,3,7),(10735,3,8),(9224,3,9),(8772,3,10),(8068,3,11),(9554,3,12),(0x262435,3,46),(0x35f06d,3,66),(0x1ee104,3,67),(4459,4,4),(9039,4,5),(9715,4,6),(9096,4,7),(9856,4,8),(9295,4,9),(8817,4,10),(8805,4,11),(9785,4,12),(4891,5,5),(9076,5,6),(8803,5,7),(10584,5,8),(8901,5,9),(9094,5,10),(7814,5,11),(8594,5,12),(4591,6,6),(8919,6,7),(8458,6,8),(8979,6,9),(8642,6,10),(9718,6,11),(9452,6,12),(4795,7,7),(8012,7,8),(9353,7,9),(9901,7,10),(9961,7,11),(9511,7,12),(5378,8,8),(8151,8,9),(8407,8,10),(7531,8,11),(7235,8,12),(4627,9,9),(9536,9,10),(9896,9,11),(9670,9,12),(5130,10,10),(9934,10,11),(8828,10,12),(5170,11,11),(11134,11,12),(0x113156,11,58),(4584,12,12),(0xb8384,12,36),(71997,12,67),(0x4caef,14,53),(0x30899,14,61),(1066,16,39),(88476,16,46),(0x3bc0c,16,61),(27348,16,67),(92086,17,44),(0x64afc,17,67),(39255,18,66),(0xa234f,18,67),(0x568ec,29,35),(30541,29,45),(0x58344,29,46),(0x1bfc8,30,46),(0x6850d,34,36),(0xc7025,34,46),(51678,34,55),(0x25a94,34,66),(0x5eee1,35,47),(0xb754a,35,48),(0x3b174,35,55),(0x94e50,35,57),(0x11537e,35,66),(4440,36,39),(0x1cb840,36,46),(0x9d4d4,36,57),(0x14413f,36,58),(0x3225fd,36,60),(0x1226d6,36,66),(0x3de9ce,36,67),(30990,39,44),(14541,39,45),(18162,39,46),(3115,39,62),(21916,39,64),(12001,39,66),(0x4180b,44,47),(0x89bfc,44,51),(0x51cda,44,53),(0x9264c,44,65),(0x215eb,45,59),(0x2ea20,46,47),(0x48404,46,48),(0x175059,46,51),(0x61220,46,58),(0xcae40,46,63),(0xae094,47,58),(0x5ff64,51,58),(0x12de50,53,60),(24159,53,64),(0xd2b84,53,67),(0xb5fd8,56,60),(0x1b70a,58,65),(0xa6abf,58,66),(0x1bf61,59,61),(0x6540a,63,66),(0x22bba,64,65),(0x266b6,65,65),(0x83ce7,66,67),(0x26cff,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(819,![6,19,35,3,18,-16,32,-12,-12,7,-40,18,21]),(657,![40,0,12,27,5,-4,-22,-7,-22,-22,17,-6,19]),(487,![13,-3,-28,-27,-4,-18,8,20,-40,23,20,35,15]),(1384,![0,19,13,-19,22,2,12,-13,5,9,-40,35,14]),(252,![16,-34,8,35,24,16,-15,-7,-23,-6,-14,25,-40]),(2316,![40,5,-1,7,-6,-21,-7,12,-32,-3,15,22,33]),(648,![2,6,28,23,-9,20,-40,1,32,-35,-10,-1,27])]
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
theorem conclusion : AffineWireTree.Solves t13363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13363

namespace W113Vega13.C00.N13364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2cbc10d,0x110101000211,[.raw 2 0x35ddff5 8 0x141020b04013602]⟩,⟨2,0x1e830a5,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013d02]⟩,⟨2,0x51b9f5c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02012c020c020306]⟩,⟨2,0xe0e0429,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040136020104]⟩,⟨2,0x7bfb2e,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390130012e022308013b02]⟩,⟨2,0x4d79908,0x1001010120001,[.raw 2 0x1f777fd 16 0x13e020c0401410140012e020b02010a]⟩,⟨2,0x351b827,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020141020b04]⟩,⟨2,0x1fa343c,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020141020b04]⟩,⟨2,0x297cc9f,0x110101011002,[.raw 2 0x35ddd7f 17 0x13e013b0133012e02240203020d013102]⟩,⟨2,0x203d4bb,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013d02]⟩,⟨2,0x28c08f,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013d02]⟩,⟨2,0xb1c4977,0x101101210000,[.raw 2 0x375ddff 10 0x13f0201300223020c06]⟩,⟨2,0x10f8e95,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x764f666,0x110110201110,[.raw 2 0x35d7f57 17 0x5400a22021f021e021d04100f0d013502]⟩,⟨2,0xff41e,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013f02]⟩,⟨2,0xb88fb6,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201390130012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13364.length) := [(0x98b3a,0,0),(0x131cc0,0,1),(0x1318a8,0,2),(0x1318c6,0,3),(0x131b06,0,4),(0x131a73,0,5),(0x1319fc,0,6),(0x1317c5,0,7),(0x131bde,0,8),(0x131936,0,9),(0x1316de,0,10),(0x13186f,0,11),(0x13173b,0,12),(0x98ebd,1,1),(0x131b76,1,2),(0x1318f3,1,3),(0x131ad0,1,4),(0x131773,1,5),(0x131bbc,1,6),(0x13162f,1,7),(0x131440,1,8),(0x131a50,1,9),(0x131760,1,10),(0x131fc9,1,11),(0x131c1d,1,12),(0x16255c4,1,39),(0xd248b9b,1,46),(0x11c3a62b,1,51),(0x98ef6,2,2),(0x131bdf,2,3),(0x1318da,2,4),(0x131a49,2,5),(0x1316ca,2,6),(0x1317eb,2,7),(0x13182c,2,8),(0x1316de,2,9),(0x13194e,2,10),(0x131ebb,2,11),(0x1318c5,2,12),(0x98dd6,3,3),(0x131685,3,4),(0x13189b,3,5),(0x131554,3,6),(0x131ad6,3,7),(0x131a76,3,8),(0x13170c,3,9),(0x131b17,3,10),(0x131a74,3,11),(0x2a63bc1e,3,12),(0x9ea3db,3,14),(0x2168231,3,16),(0x7f4b1593,3,57),(0x98df9,4,4),(0x13198d,4,5),(0x131d96,4,6),(0x1315a7,4,7),(0x131630,4,8),(0x131b52,4,9),(0x131590,4,10),(0x131a6f,4,11),(0x131c0d,4,12),(0x98d29,5,5),(0x131921,5,6),(0x1317ac,5,7),(0x131778,5,8),(0x1318a4,5,9),(0x131893,5,10),(0x1319de,5,11),(0x131ac2,5,12),(0x98fae,6,6),(0x131529,6,7),(0x13172f,6,8),(0x131c7f,6,9),(0x131498,6,10),(0x131941,6,11),(0x131959,6,12),(0x98eba,7,7),(0x131c4b,7,8),(0x1317a3,7,9),(0x131cff,7,10),(0x1315b2,7,11),(0x13172a,7,12),(0x98b58,8,8),(0x1318de,8,9),(0x131c56,8,10),(0x131685,8,11),(0x131c15,8,12),(0x98d87,9,9),(0x131704,9,10),(0x1317bb,9,11),(0x13186d,9,12),(0x98e6e,10,10),(0x13184d,10,11),(0x13162b,10,12),(0x99264,11,11),(0x1315e0,11,12),(0x98c3c,12,12),(0x21f2b0e,16,16),(0xed22e8,16,39),(0x23665953,16,46),(0x2c58600,16,57),(0x13bd117f,16,65),(0x193787f9,18,46),(0x245c380c,18,64),(0x89cb64b,19,46),(0x13706fa,19,64),(0xc7353b,24,65),(0x173da7a4,29,35),(0x93671d3,29,45),(0xa7ff7ab,29,46),(0x7e2a851,29,65),(0xd8a4194,33,46),(0x4f6665a7,34,36),(0xbfe6588,34,44),(0x238f9b45,34,45),(0x9b73244,34,46),(0x5e76c624,35,47),(0x4736e88b,35,48),(0x95b80eb,35,51),(0x1befa9ac,35,55),(0x112d8220,35,56),(0x41426396,35,57),(0xbc82e77,35,60),(0x6c89fd5,36,57),(0xfb897a,36,58),(0x935f5370,36,60),(0x22ccac5,36,64),(0x510ecac,36,65),(0x205e515,39,44),(0x310b6c,39,45),(0x1a18386,39,46),(0x2f9097e,39,62),(0x89042e,39,64),(0xfc1f35,39,65),(0x11a8adf9,44,47),(0xfe67e0,45,47),(0x578547f,45,60),(0xf8c6654,46,47),(0xe82636f,46,48),(0x4b674d2d,46,51),(0x43cf722a,46,63),(0xc9fdd9a,46,65),(0x1b25c99,47,65),(0x6be799,48,65),(0x126a413,51,58),(0x273e6455,51,59),(0x249f7e12,51,65),(0xdcbdab,53,64),(0x4cc9ac6,56,60),(0x25fca735,56,65),(0x1e83c424,57,65),(0x7753b1c,58,65),(0x89efcc9,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x431e1,![7,-21,-26,0,-12,12,-31,15,-2,-23,40,-16,-14]),(0xd9b44,![1,16,-4,0,2,-8,1,1,-14,2,14,40,-35]),(0xcf814,![1,33,19,-12,31,18,21,-40,-8,2,-35,32,5]),(0x3f0ad79,![2,1,1,4,2,1,-2,-1,0,-3,-1,-4,2]),(0xb71e8,![19,5,-40,-18,14,-20,35,0,-14,27,-11,-35,21]),(0x10e684,![9,6,1,34,-1,1,-40,11,-4,-33,32,-11,-16]),(0x429b9,![22,-32,26,-4,-1,11,-20,-14,10,-14,-15,-10,40]),(0x487eed4,![3,-2,-2,0,-2,-3,1,2,-4,2,3,0,2]),(0x1da9a,![30,-23,-20,-1,-18,-27,11,21,-40,16,25,-1,22]),(0x266f7d5,![0,1,-4,0,-2,0,-1,3,0,-1,3,-3,1]),(0xf07d3,![5,23,28,36,-9,-2,-40,6,11,-28,10,8,16]),(0xf2e51,![2,27,-5,4,-9,-22,12,10,-23,10,19,40,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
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
theorem conclusion : AffineWireTree.Solves t13364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13364

namespace W113Vega13.C00.N13366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23ef0857bcfbefa23e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xed3b8e8b24f6895c8,0x1020110101100,[.raw 2 0x1fd775f 21 0x13c013a0138013601310130022e02220211013b02]⟩,⟨2,0x2b86260c8ed6cba496,0x110101010021,[.raw 2 0x35dddfd 8 0x13b022404013d02]⟩,⟨2,0x18b9f2b62aa745694c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013b022404]⟩,⟨2,0x1ae1f7ef0790469e66,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d02013b022404]⟩,⟨2,0x253bcb3b1bd4cc7238,0x110101210001,[.raw 2 0x35dddfd 21 0x53b1e381e35012946243c220a210c203c11013d02]⟩,⟨2,0x13d8554ac8ed1c97e8,0x1002010101110,[.raw 2 0x1ff7757 17 0x13d02053805350533061d0218020f0f0d]⟩,⟨2,0xfea7e797b7f27a514,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13402013c013b013a020b08]⟩,⟨2,0x178635b2a643145926,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0xe232646f2cf4c9c3c,0x111012000011,[.raw 2 0x3577ff5 14 0x13202013d01350130012e012c0a]⟩,⟨2,0x22afa6e7d78f011cea,0x110110201100,[.raw 2 0x35d7f5f 20 0x13d01380130012e012c02220c013c013b013506]⟩,⟨2,0x27a6d6373c2c60d64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13366.length) := [(0x7923957137ecdfddd4,11,14),(0x278f2e9b1de62e93be,13,51),(0x7003ad1d4652c5a20c,14,35),(0x1288ac83bc02dd5520,14,36),(0x3124f80f86b2dc31a6,14,45),(0x9261cd2b47a17a546,14,46),(0x8d10fbdc318696fb44,15,34),(0x734f0415cb013d89f4,15,35),(0x39164dbf19c07f5108,15,36),(0x2489b781f33ed4993c,15,46),(0x78312ba2165ff25be2,15,51),(0x22e29f1642523180f4,17,35),(0x101abcab1eeb2a977e,17,44),(0x2ac5a985c00705136,17,46),(0x54e70ee636f1492ec,18,35),(0x16f05f06e6b773cef8,18,46),(0x1cca698210ae1163c2,18,58),(0x466621603f673677a,21,53),(0x7b1ad9b75070fbf83c,22,36),(0x220452fdb2e5ffb6c6,22,51),(0x7828e9933121ba9ddc,22,56),(0x6b5c6b74487604a6da,22,60),(0x1c177f0ccb94780478,23,53),(0x30d4477d87df8159da,25,53),(0xdaab860029252e80,26,35),(0xf6647704b1eb0c4b5c,26,36),(0xe758e09c428bc903c,26,44),(0x1290107074ed1a6a28,26,51),(0x8f0d3f58eeb5057228,26,53),(0x32de39f0eddaa351c,27,53),(0x4b9d1ceb4baa885ae,28,53),(0x2045b5ed87d94402b8,28,56),(0x15f813ecedf3d83520,29,29),(0xfbb934e60e01b0ec28,29,36),(0x793094745528586b98,29,44),(0x1e781fff51013a00ea,29,53),(0x6d837f7b2a3856e84,29,57),(0xc4aa3666f444cc070,30,61),(0x3efcaffdf083b7f8ec,31,35),(0x1eb5bac0dfbc580cfa,31,46),(0x2e902fd63fba42a270,32,44),(0x284347bc37a25a156,32,56),(0x54ac20ad35044cc2fc,32,60),(0xd06bddd7bfcc70ce10,33,36),(0x5f82986b2ee6788e8a,33,46),(0x417cc36781e76c2e0e,33,51),(0x57bc31aa96bac7ca7c,33,53),(0x8240be4121cf866,34,40),(0x17e86ddd6885ecd8c,34,42),(0x25dc23140e54af2bd40,35,51),(0xf6e46783306c3d4268,35,52),(0x19ec681444853f2a72,36,38),(0x2cd6e8bc5c2ab40f5,38,53),(0x4cefef79eb80261e,39,56),(0x577bf8d8886967b24,39,58),(0x62ed0120a5ff7b668,40,46),(0x41fd4ee6d2607abbd,40,56),(0x3d347df391905511,41,53),(0x18423bcb9c1c46cde,41,56),(0x9997a55f1e03b81f2,42,46),(0x170fdffba49cea398,42,53),(0x60aa06a5120f55e8f8,44,47),(0x2744da499037706a0,44,53),(0x86fa326279d01ce7dc,45,45),(0x5ac7634ab1c1a4ec8,45,49),(0x97b8ab1a0c7f7da667,45,51),(0xbb28666bad53abe2e2,45,52),(0xea5ec4ebafba2ca443,45,61),(0x1117d1add8db1bf6b13,52,54),(0x1639d5d491a2004230,53,53),(0x150c7bad5d4bc14f03d,54,60),(0x283492217d626bcba6,56,56),(0xdc70152ca239fee867,56,58),(0xda4c485e9d89c57944,56,59),(0x6f832b1db4f0c70c0f,57,58),(0x99ec6a191b17b9672,57,59),(0x1fb730195c6740feaa,58,58),(0xb8a413d45a8a1220d5,58,60),(0x8b33c05237aa5cc4a8,59,60),(0x138e3aafee94e07c796,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13366

namespace W113Vega13.C00.N13367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7cf6e01,0x110101020001,[.raw 2 0x35ddffd 10 0x13d02013c013b013606]⟩,⟨2,0x2bd894a,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013602]⟩,⟨2,0x86788df,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d020304013102]⟩,⟨2,0xb4a0870,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2d9f1c4,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0xe1ed5ea,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0x82ef7d4,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x256131a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1de6ecb,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13367.length) := [(0x530e9,0,0),(0xa6553,0,1),(0xa64dc,0,2),(0xa66c9,0,3),(0xa68c3,0,4),(0xa6e36,0,5),(0xa69c4,0,6),(0xa6857,0,7),(0xa6fc8,0,8),(0xa709c,0,9),(0xa65b7,0,10),(0xa68c3,0,11),(0xa6479,0,12),(0x53258,1,1),(0xa6705,1,2),(0xa6688,1,3),(0xa6438,1,4),(0xa6e29,1,5),(0xa6c39,1,6),(0xa64b0,1,7),(0xa6e05,1,8),(0xa6aab,1,9),(0xa6c94,1,10),(0x19627dcc,1,11),(0xa6820,1,12),(0xfc57ad0,1,51),(0x1365b24e,1,56),(0x532e9,2,2),(0xa6821,2,3),(0xa6921,2,4),(0xa6c36,2,5),(0xa6a76,2,6),(0xa6901,2,7),(0xa6d22,2,8),(0xa6dd8,2,9),(0xa666f,2,10),(0xa686d,2,11),(0xa679f,2,12),(0x53297,3,3),(0xa6886,3,4),(0xa6c4f,3,5),(0xa69d3,3,6),(0xa66fa,3,7),(0xa6d1b,3,8),(0xa6a3b,3,9),(0xa69d2,3,10),(0xa667c,3,11),(0xa6860,3,12),(0x99d5df3c,3,35),(0xd7d2d85f,3,46),(0x63e48e,3,54),(0x6a5eff0e,3,56),(0x5c92e057,3,57),(0xe59ef4c,3,58),(0x53429,4,4),(0xa6c0a,4,5),(0xa6781,4,6),(0xa6812,4,7),(0xa6bf8,4,8),(0xa6875,4,9),(0xa6bc6,4,10),(0xa663c,4,11),(0xa6758,4,12),(0x5326d,5,5),(0xa6877,5,6),(0xa6c81,5,7),(0xa6443,5,8),(0xa665c,5,9),(0xa68d1,5,10),(0xa6c82,5,11),(0xa6c99,5,12),(0x53601,6,6),(0xa6819,6,7),(0xa6815,6,8),(0xa68f2,6,9),(0xa6a89,6,10),(0xa69e7,6,11),(0xa6b37,6,12),(0x533b9,7,7),(0xa6c25,7,8),(0xa6875,7,9),(0xa6bde,7,10),(0xa6646,7,11),(0xa675a,7,12),(0x5319d,8,8),(0xa6488,8,9),(0xa6a7b,8,10),(0xa6c48,8,11),(0xa6cb9,8,12),(0x530bd,9,9),(0xa6f59,9,10),(0xa6771,9,11),(0xa6d8d,9,12),(0x53179,10,10),(0xa6d92,10,11),(0xa685a,10,12),(0x232f523,10,60),(0x5321a,11,11),(0xa6952,11,12),(0x1ad148e,11,13),(0x11c0610,11,14),(0x100496d8,11,16),(0xdf476420,11,35),(0x5ab5a24c,11,43),(0xd0cf32a,11,45),(0x67984fcc,11,54),(0x40e6d15c,11,59),(0x53360,12,12),(0xb72d547,13,53),(0xbdac0ac,14,35),(0x17676cae,14,56),(0x21b05dcc,14,60),(0x70c307c,16,51),(0x3034bad,16,53),(0x6bf23,17,59),(0x5aaff27,18,54),(0x22544977,22,35),(0x1d196f37,22,56),(0x409d9375,22,60),(0xc86c1c,24,46),(0x4084ea51,24,60),(0x23e2c35,28,46),(0x1279eb29,29,46),(0xd5efc07,29,57),(0xb8ca12,30,46),(0x26c2a71f,32,60),(0xdbe8b09,33,60),(0x291a2793,34,44),(0x62246a7c,34,46),(0x2fe8720b,34,55),(0x23193be,35,39),(0x154d2d79,35,47),(0x9d2f54e4,35,49),(0x4fc1cbf8,35,51),(0x24df4edc,35,56),(0x3201a6c3,35,57),(0x277b4e5,36,39),(0x1f26638,39,44),(0x1b25f,39,45),(0xd5bb2f,39,51),(0x11f956f,39,56),(0x4d5fa4,39,61),(0x52c2cf8,43,51),(0x2ac519,43,53),(0xe5c8a33,43,56),(0x10061498,44,47),(0x107257ad,46,46),(0x19c49bb7,46,48),(0x19cb7f29,46,52),(0x1b33bbd4,46,56),(0x9f63769,46,58),(0xc520697,46,60),(0x25075bc1,46,61),(0xf1dc9bd,50,53),(0xbd31780,51,54),(0x7f6d38de,53,54),(0x6353268,53,56),(0x15653304,53,58),(0x4643710d,53,59),(0x669949dc,54,60),(0x1fa700cd,56,58),(0x2d757df0,56,59),(0x4c31ea,57,61),(0x5505fc9a,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8ad267,![4,-2,3,1,0,0,-3,-1,-3,-3,3,1,3]),(0x1530cb,![2,40,13,4,-10,-15,27,-10,-17,3,-2,14,19]),(0x74cf2,![40,23,17,28,13,-31,-4,16,-38,-27,5,11,24]),(0x12f009,![5,-38,-3,40,30,6,-27,11,-3,10,-19,-8,-23]),(0x31247db,![2,4,3,-2,-1,-2,1,-1,-2,-3,2,1,2]),(71267,![23,40,32,-20,-12,-19,12,-12,-22,-31,25,8,25]),(0x710e6,![11,-40,1,-9,-16,16,-9,-16,10,-27,36,-36,-2]),(0x13ccf4,![3,-3,25,40,-6,4,-12,-6,-16,0,14,17,-27])]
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
theorem conclusion : AffineWireTree.Solves t13367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13367

namespace W113Vega13.C00.N13370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3d639,0x110101011002,[.raw 2 0x35ddd7f 12 0x13d0130012e022308013102]⟩,⟨2,0x3315c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x38979,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013d0130012e022308]⟩,⟨2,0x1bc8d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,10240,0x1010210101100,[.raw 2 0x1df775f 29 0x1e3b143a053805340a300f2e0a2b0a22061604140a0f4117013d020104]⟩,⟨2,53977,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,70267,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,7811,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,51407,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13370.length) := [(6309,0,0),(12692,0,1),(12778,0,2),(12660,0,3),(12672,0,4),(12842,0,5),(12762,0,6),(12639,0,7),(12833,0,8),(12671,0,9),(12705,0,10),(12755,0,11),(12601,0,12),(6356,1,1),(0x6459f,1,2),(12735,1,3),(12706,1,4),(12729,1,5),(12728,1,6),(12724,1,7),(12725,1,8),(12703,1,9),(12733,1,10),(0x3175e3,1,11),(12722,1,12),(0x78b6c,1,14),(0x1d5efd,1,29),(0x165506,1,33),(32802,1,39),(0x1537f1,1,44),(0x4e775,1,46),(0xad04c,1,51),(0x7f30f5,1,54),(0x20bd10,1,57),(0x45a02,1,61),(6182,2,2),(12834,2,3),(12402,2,4),(12653,2,5),(12760,2,6),(12965,2,7),(12646,2,8),(13007,2,9),(12829,2,10),(12513,2,11),(12887,2,12),(0x105ce2,2,35),(0x3506bc,2,59),(6029,3,3),(0xe6aca,3,4),(12863,3,5),(12913,3,6),(12693,3,7),(12875,3,8),(12643,3,9),(12823,3,10),(12803,3,11),(12775,3,12),(0x957411,3,34),(0x52656c,3,46),(5973,4,4),(12861,4,5),(13016,4,6),(12797,4,7),(12868,4,8),(12903,4,9),(12887,4,10),(12627,4,11),(12727,4,12),(0x204f13,4,59),(6278,5,5),(12620,5,6),(12857,5,7),(12553,5,8),(12815,5,9),(12667,5,10),(12659,5,11),(12993,5,12),(6326,6,6),(12693,6,7),(12641,6,8),(12713,6,9),(12691,6,10),(12757,6,11),(12749,6,12),(6310,7,7),(12798,7,8),(12546,7,9),(12698,7,10),(12804,7,11),(12542,7,12),(6287,8,8),(12806,8,9),(12706,8,10),(12672,8,11),(12940,8,12),(6234,9,9),(12660,9,10),(12888,9,11),(12520,9,12),(6348,10,10),(12794,10,11),(12716,10,12),(6307,11,11),(12780,11,12),(0x41a4b,11,50),(6093,12,12),(0x3539e,12,25),(0x151553,13,35),(92410,14,14),(0x16a2f9,14,35),(55804,14,43),(9077,14,45),(30475,14,50),(54974,17,50),(0x221d9,17,56),(0x4009f,24,46),(0x27f32,25,49),(0xeecaa,29,35),(0x63c96,29,46),(0xfa36d,29,59),(0x109397,29,61),(21789,30,46),(0x2520d,32,46),(0x34699e,34,35),(0xc504f,34,44),(50953,34,46),(0x25990,34,55),(0x7a8fd,34,58),(0x372bcb,34,59),(0x8448e,34,61),(0x8498d,35,49),(0x25b52f,35,54),(0x242957,35,57),(33821,35,58),(0x10ab78,36,46),(0x1cc69,36,60),(1215,39,44),(23604,39,45),(23522,39,58),(37110,43,49),(0x2f831,44,47),(0xfeddd,44,53),(0x2fdf7,44,60),(0x779c0,44,61),(0x19cdd,45,49),(3077,45,53),(0x197005,45,59),(99165,46,48),(0x192a3a,46,59),(0x105ccf,46,61),(0x61d4a,48,59),(0xd2b95,48,61),(10377,49,49),(0x62e7d,49,58),(0xc6c7d,50,51),(0x49922,50,61),(0x660df,53,54),(0x36f1a1,54,59),(0x2f633b,54,61),(12406,56,60),(0x12dc1e,57,59),(90727,58,58),(0x6fdd0,58,59),(0x334ad,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1425,![6,0,27,-35,8,-13,-3,0,-13,-12,-7,15,40]),(608,![3,0,12,27,40,-6,-13,-6,-6,-8,-9,5,-4]),(33324,![2,0,-2,2,-2,-1,2,2,-1,-4,0,4,0]),(0x25f2f,![1,0,-3,2,0,-2,-1,3,-2,3,0,-2,4]),(15,![12,0,-30,24,-1,-23,-8,26,-23,28,2,-19,40])]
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
theorem conclusion : AffineWireTree.Solves t13370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13370

namespace W113Vega13.C00.N13376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32ebf,0x110101021011,[.raw 2 0x35ddf75 8 0x13c022404014202]⟩,⟨2,78297,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,55064,0x110201011011,[.raw 2 0x35fdd75 8 0x13c022404013902]⟩,⟨2,0x2cfaf,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,8082,0x1001010211001,[.raw 2 0x1f77d7d 12 0x134020140013a0132020108]⟩,⟨2,0x22646,0x1001010120100,[.raw 2 0x1f777df 8 0x14202013c022404]⟩,⟨2,6351,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,69654,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,49040,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202014002]⟩,⟨2,92035,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014002]⟩,⟨2,0x1a512,0x1020010101110,[.raw 2 0x1ff7757 28 0x13d024142053a1438053741330f2f052e052c02283c1d040f019b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13376.length) := [(750,0,0),(896,0,1),(1965,0,2),(593,0,3),(1434,0,4),(1581,0,5),(1660,0,6),(2549,0,7),(1601,0,8),(2581,0,9),(407,0,10),(2311,0,11),(854,0,12),(1244,1,1),(1417,1,2),(2675,1,3),(1188,1,4),(1596,1,5),(2036,1,6),(1087,1,7),(1586,1,8),(1433,1,9),(2507,1,10),(1299,1,11),(2092,1,12),(0x317209,1,35),(0xd5ac8,1,46),(0x58c11,1,53),(0x1dd445,1,58),(0xb7b6c,1,63),(0x14ff93,1,64),(0x153ce6,1,66),(1099,2,2),(1204,2,3),(1503,2,4),(1433,2,5),(1829,2,6),(1538,2,7),(1429,2,8),(1676,2,9),(1084,2,10),(1760,2,11),(1881,2,12),(1449,3,3),(1083,3,4),(1665,3,5),(2145,3,6),(1170,3,7),(1649,3,8),(1574,3,9),(2706,3,10),(1336,3,11),(1967,3,12),(0x2ee53d,3,46),(0x30d99,3,56),(0xa97be,3,58),(809,4,4),(1678,4,5),(1488,4,6),(2197,4,7),(1722,4,8),(2139,4,9),(1081,4,10),(1991,4,11),(960,4,12),(844,5,5),(1439,5,6),(1618,5,7),(1655,5,8),(1487,5,9),(1727,5,10),(1505,5,11),(1571,5,12),(951,6,6),(948,6,7),(1444,6,8),(1190,6,9),(1997,6,10),(1319,6,11),(2243,6,12),(709,7,7),(1581,7,8),(920,7,9),(1496,7,10),(1284,7,11),(1715,7,12),(834,8,8),(1478,8,9),(1741,8,10),(1495,8,11),(1488,8,12),(315,9,9),(1826,9,10),(1072,9,11),(2153,9,12),(1275,10,10),(1498,10,11),(1581,10,12),(683,11,11),(1851,11,12),(865,12,12),(0xa891f,15,35),(60023,15,59),(0x96282,19,35),(83526,20,35),(0x2e948,22,59),(51886,24,35),(0x5d6d3,24,59),(68255,25,64),(28766,26,46),(0x2bf40,29,33),(0x4434f,29,58),(0x1daa82,29,61),(0x33758,29,66),(0xb2cb6,32,59),(0x85487,33,34),(0x2d9d5,33,56),(0xe29a9,34,35),(0x86edf,34,44),(0xfbb2e,34,55),(0x1fda2,34,59),(0x49ab2b,34,65),(0x65aaa,35,49),(0x1e2fbe,35,58),(0x5f8978,35,61),(0x2f1525,35,62),(0x1db63f,35,64),(0x7e5e8,35,66),(0x141b4a,36,58),(0x79fff,36,64),(37826,39,48),(11334,39,65),(13997,39,66),(0x68a0c,44,49),(0x1014b4,44,53),(1493,44,56),(0x3c2c2,44,63),(0x6fc24,44,64),(0x5575a,45,49),(0xc03f3,45,56),(0x5ff59,45,62),(0x85b8b,46,58),(0x2c8e6,46,60),(0x83fc7,46,64),(33746,46,65),(0x218fc,48,56),(0x124687,50,58),(3743,51,61),(0xb5248,53,55),(0x47b48,53,60),(0x123122,53,61),(0xaa9af,53,66),(0x153c04,54,56),(0x1a419,56,59),(0x82b9a,56,65),(0xa66c3,58,58),(0x940e7,58,59),(0xb8fd5,58,65),(0x3ef75d,59,61),(0x134fa8,59,62),(0x4f0a8,59,63),(0x1284a3,59,64),(0x36ba7c,59,66),(0x1dc703,61,63),(91315,63,66),(0x39ca9,64,64),(0xc3e0d,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1133,![9,7,40,-3,-16,-14,30,-16,-14,5,-19,7,29]),(15086,![4,0,0,0,2,0,-2,-3,0,-4,1,-2,2]),(769,![36,-4,-1,4,22,-3,-16,-29,-3,-40,14,-22,23]),(124,![28,-33,11,-40,15,-1,-16,16,-1,3,-34,9,-13])]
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
theorem conclusion : AffineWireTree.Solves t13376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13376

namespace W113Vega13.C00.N13377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x131266cad9d02957fc6c,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020142013e012c06]⟩,⟨2,0x98e0b4b4906714fcda8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,0x3f94a542c614c0554e0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x99d7549b9de1cdca418,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,0x69c04d811d527ea75a4,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d013b020104]⟩,⟨2,0x897dcb52e3bb8d390d8,0x1001010111002,[.raw 2 0x1f7757f 10 0x134020142013e012c06]⟩,⟨2,0xae55338a994c6b47684,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,0x6aef1817ade970e31cc,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x66b559f8911d4141fe4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014002]⟩,⟨2,0x8430413c3017e2cc73c,0x110201011011,[.raw 2 0x35fdd75 8 0x142020404013902]⟩,⟨2,0xc018b5e3939b8c04064,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0xc4255eb8e3ab2f81f8,0x110101000112,[.raw 2 0x35ddfd7 10 0x142013e012c06013402]⟩,⟨2,0xb9ed59e25d1311170f4,0x110101001012,[.raw 2 0x35ddf77 10 0x14202013e0134012c06]⟩,⟨2,0x224d266a023e987ddb4,0x110101000211,[.raw 2 0x35ddff5 10 0x142013e012c06013602]⟩,⟨2,0x11cc8803b3afef364108,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1dd55374b817714234c,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0xba9fc262c9cec1e810,0x1010010201110,[.raw 2 0x1df7f57 31 0x13d0201af410a3a4138372f01a52c042a01f022161d121c2c19041302d417]⟩,⟨2,0x5fe07ac82fba543f248,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13b02193c012a012978230a20181d0a1a550f]⟩,⟨2,0x6b64799325444a05354,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020141013d012c06]⟩,⟨2,0x7c502e7893874d1e298,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13e020141013d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13377.length) := [(0x7dc870ce5f4bae39ccc,1,39),(0x1028f23f9a9afcced668,13,35),(0x1082651b53de4a41b538,13,53),(0xa4d74b2171796d1b10c,13,65),(0xa0655c619cf45feecb4,13,66),(0x8aef316690ac25ab58,14,14),(0x8c3b5447d48abb84e44,14,44),(0x3bae1a70a4b4d0b21788,14,45),(0xdec8af129999f918c04,14,49),(0x1e5eee85f1f221fbba98,14,53),(0x83faa38130a8c6bead0,15,59),(0xac44234fd51e3545c18,15,64),(0x2dbb6faa32535a685508,15,66),(0x33735c4006492c95bf0,16,58),(0x8e4e96cd61676f4ac94,16,59),(0x52d2f8ccd8d10d1c5d8,21,66),(0x15d217dbd77326174110,24,34),(0x4208e102c5bad9c7c30,24,56),(0x11404b043b52b4af658,24,65),(0x1a51e8812fcbaebfe508,25,53),(0xacee8d5bebace38638e,25,58),(0x29c2bd99d7e5aa9d8db0,25,60),(0x2def2f38ab8c98f0a528,25,62),(0x20107e552a04a8c4527c,25,64),(0x717f1cb67d1ef39d0190,26,35),(0x987d004dbb6f8d74024,26,56),(0x2c1ca6f6f09235241fdc,29,44),(0x151173dfc6ca3ccae5bc,29,56),(0x455e575a86456de589c,29,60),(0x562cf29f77ae57bd576c,29,65),(0x15045c0e39f127ac96a,30,58),(0x4d86c21aa0f89aca698,30,66),(0x6c6f23ab928116a00bc,31,56),(0xc5492bc5cfb8c7e3990,31,58),(0x1e8753d2e56b24f498e0,31,66),(0x4d0a3436bf89500b0c60,33,34),(0x72c095ecb3d3684c2340,33,35),(0xaf9de457057b60d1604,33,46),(0x2921823d4824373805d8,33,53),(0x19f53307ef3d99ab13a4,33,64),(0x57d42afe666c1b56ebf0,33,66),(0x36fced7b610370e65160,34,55),(0x4422a3a1aa040362794,35,38),(0x85de7cb0ca70b148ba8,35,40),(0x13869d5b142019968524,35,41),(0x3bc1e431c56ebc12e82,38,59),(0x15db3955d3bdd849310,39,44),(0x2307943b3f638c92968,39,45),(0x1017d649c0bdd44c654,39,55),(0x6b380a5b60543bde5,39,58),(0x3d5d6367a03a122bae0,40,59),(0x9eaa1a7d16e1bc0698,41,58),(0x1156246d31074ad91fe,41,65),(0x4ac2873c4521ce95622,41,66),(0x2204b9f6a61d98caa87,42,58),(0x3d3930cec9b02abecc0a,44,64),(0x2c095085e61e16fa73b6,45,66),(0x1dde4e5041066074d79e,46,52),(0x1a4755383f46cf9e252a,46,55),(0x2d7c374a4dd22e56308c,47,54),(0x415066593bb96997f39c,48,56),(0x1fa6dc0e351e88e875c9,48,58),(0x4e429478ae2005e3e074,52,54),(0x12ed355a1033fed4cf2,55,64),(0xd9186eb44b390d8c748,56,56),(0x2ab7cb8205744d2d0e0,56,65),(0x254747373d68e0ce51f5,58,58),(0x24aab74e158840f7eff6,58,66),(0x25eac994f6db1593160,61,61),(0x1bcd7c3b9a33061f1f8e,61,66),(0x5345c7ece950e90bac68,63,63),(0x285f456cf8728dd60cb8,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13377

namespace W113Vega13.C00.N13379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x514d41aaf191fef2f5fd350,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x57e09573539daa179c2fd3a,0x110101001012,[.raw 2 0x35ddf77 10 0x14202013e0134012c06]⟩,⟨2,0x63f9674630b7cd4a9edc870,0x110101000112,[.raw 2 0x35ddfd7 10 0x142013e012c06013402]⟩,⟨2,0x34e914ee53b451013248da2,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,0x3e79ac796be3014bd75df7c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,0x7bdedba5463ec1582e04a12,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020142013e012c06]⟩,⟨2,0x533b47ddc5c99d1ceed90a0,0x110201011011,[.raw 2 0x35fdd75 8 0x142020404013902]⟩,⟨2,0x15d34b823497ee064e40e00,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d013b020104]⟩,⟨2,0x7ef140aa1e71a406aa5394e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x30a17e689aaa8a11e0713c2,0x1001010211001,[.raw 2 0x1f77d7d 41 0x1340203c242048d41324001fa3a01fa31322d05d52c012a2227039023039022018c2101e61d0adf1b]⟩,⟨2,0x32f3eb35befb635605ecec0,0x1001012110100,[.raw 2 0x1f775df 30 0x1e412d3a0539373764364b2c01270c1d12190618120e080d019119014202]⟩,⟨2,0x594246e3c6aeb60f6dd71d8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,0x19948f9730dacbe0e2626a8,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0x55adbf72958251d5496cd58,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014002]⟩,⟨2,0x358eca42c895aa650f41d88,0x111012000011,[.raw 2 0x3577ff5 12 0x132020140013a0137020108]⟩,⟨2,0x1cf2252f2fd1df9ea6eeae2,0x1020010101110,[.raw 2 0x1ff7757 17 0x13d02053805350533061d0218020f0f0d]⟩,⟨2,0x7223648640e9a62ecc76e06,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13379.length) := [(0x3cd316b60f23c3b34a1202c,1,39),(0x196fff620c025055bfca1b5c,13,35),(0xcb3611c526fceb67b307b7c,13,53),(0x4a35ee1b51b0d5ea93f3432,13,60),(0x1a5c57cd6c0f0faaeabe0e8,14,14),(0x4cc5ef6f21cec4659baea34,14,44),(0x808ee3da97fe5cf2c93c0b4,14,45),(0x14f6afed1073327c57f684ac,14,49),(0x1f451e1e3a7084d3a22673c,14,53),(0x293e9f6b00aec2382f0b50a4,15,35),(0xbb942712bfc15b30ff961f4,15,59),(0x733185580246b33bf58c488,15,64),(0x2a28acc72d69a6bb37b77b8,16,55),(0xae798dd687549565e043c62,16,59),(0x6f0c6794f7f1fbffa1f3d6e,17,44),(0x5909746e2db36bcdbbe0194,17,65),(0x77aea44cb5c3473238dcb6c,18,65),(0x7dabcb92e188fe197849dd6,20,56),(0xd9680b34771464a7eae1e0c,21,65),(0x5258ab73bd3e73a3f23ee66,21,66),(0x79f597f8c8158c447d13796,23,56),(0x2d7e9a68ed39b514b7f6f58,24,24),(0x61a1438b3e09c832f88fb08,24,29),(0x11c65f2c9c7018371cacccaa,25,53),(0x9fd8b80f168d4e7b338e716,25,58),(0x190152bddb85d4684688bf76,25,60),(0xc20038a6c539e4a09fafada,25,62),(0x15b5418426667d0939fb3e0c,25,64),(0x64e215c33c0ee232ebf8dc,26,34),(0x1b6df2e91902f6aeda2faebc,26,35),(0xf3cede0204e9c3ba2ca7f8,26,56),(0x10afd52dc40f22920d8fe29e,26,65),(0x3aaedfce0c7309b2cccf04,27,29),(0x1bb60f6452adc37da376e78,29,29),(0x288b0cceea4b3a72167ff84,29,30),(0x6f068e4a55848ce116ac2b0,29,31),(0x452f7eed7dcc9e7286c00,29,39),(0x1b8343ddb0004f6a91fa272c,29,44),(0x15a011dc34ca25f7a0a3f39e,29,56),(0x8d1288e587bf5c36883f67c,29,60),(0x3dd9f98a85f740718318472,30,65),(0xb21367f20f426d886ce5ad2,30,66),(0x1c483f6006bc557a12c6cf84,31,56),(0x2cd141a11582f912ca5ea02,31,58),(0x233e4df65547749a8bb2d9e6,31,65),(0x6235ff425977986b141b77a,31,66),(0xe2816852d09f40c718da70a,32,65),(0x15f6c393b8cae1bb62dd68a0,33,34),(0xfbfd142c8658fc128d88378,33,53),(0x4b0255d471c1eadd94bedae,33,56),(0x210f5504917d793f4b0bedc4,33,64),(0x3d40019e2e0cc3c7bf9c70a,33,65),(0x3eee200f4d51e7a4f663839a,33,66),(0xf3e15b318f2ceefa6a1736e,34,55),(0x449dca36a75447657b3d49e,35,41),(0x2b93116b8963d6e9481662f,38,59),(0x1faa3e14715ed31b92582c4,38,66),(0x1d4e9893a7bcdd675500847,39,44),(0xa57ebd75c9c425037e9d6e,39,55),(0x4c1f939a8b7242231a3a43,40,55),(0x103b912bc3a4dc5b0a8cb1,40,56),(0x46adbb9133f48dd7b38386,40,60),(0x87ecad7c496cb2696f77fd,41,58),(0x13d980ec786b516bdca5721,41,66),(0x842c77bda704afe32a0886,42,44),(0x18e63eb47c2d1ad582ea55d,42,59),(0x57ce3f3968140b0e60527d5,44,62),(0x1215e36aeb32801a14838447,44,64),(0x1b6365bf9cd1fb3c29b964f,46,46),(0x10104387e0facae3422f9ef2,48,56),(0x875c8bfb3803e243b1dd32d,48,58),(0x1ededba7e39d4f767cbee21a,52,52),(0x180f5a6420aa2373eada920b,58,58),(0x14d53864b698b5fd583d673d,63,63),(0x17183d12344eab12cdff4425,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13379

namespace W113Vega13.C00.N13380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x40a3c,0x110101021011,[.raw 2 0x35ddf75 8 0x13c022404014202]⟩,⟨2,0x2e26b,0x1001010120100,[.raw 2 0x1f777df 8 0x14202013c022404]⟩,⟨2,31734,0x1001010211001,[.raw 2 0x1f77d7d 12 0x134020140013a0132020108]⟩,⟨2,0x3e30f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x14002013202]⟩,⟨2,83818,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202014002]⟩,⟨2,0x27532,0x1020010101110,[.raw 2 0x1ff7757 28 0x13d024142053a1438053741330f2f052e052c02283c1d040f019b17]⟩,⟨2,14840,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13380.length) := [(12196,0,0),(24198,0,1),(24239,0,2),(24077,0,3),(23627,0,4),(23862,0,5),(24191,0,6),(24018,0,7),(23555,0,8),(23836,0,9),(24105,0,10),(23746,0,11),(24342,0,12),(12152,1,1),(23739,1,2),(24167,1,3),(24293,1,4),(23982,1,5),(23941,1,6),(24006,1,7),(23771,1,8),(24310,1,9),(23707,1,10),(23514,1,11),(24400,1,12),(6331,1,39),(0x389563,1,56),(0x44925,1,58),(0x27a373,1,64),(0x8eabe9,1,65),(12604,2,2),(23728,2,3),(23292,2,4),(23629,2,5),(24658,2,6),(23729,2,7),(23800,2,8),(23919,2,9),(23756,2,10),(24709,2,11),(24155,2,12),(12057,3,3),(24190,3,4),(24041,3,5),(23894,3,6),(24053,3,7),(23896,3,8),(24089,3,9),(23958,3,10),(23661,3,11),(24191,3,12),(0x7cc8ba,3,34),(0x25eb9,3,39),(0x2e1ced,3,46),(0x499cb,3,58),(0x10c890,3,65),(12623,4,4),(24197,4,5),(23668,4,6),(23449,4,7),(24564,4,8),(24387,4,9),(23466,4,10),(23427,4,11),(24523,4,12),(12067,5,5),(23795,5,6),(24106,5,7),(24151,5,8),(24006,5,9),(24117,5,10),(23912,5,11),(23806,5,12),(12234,6,6),(23699,6,7),(23834,6,8),(23753,6,9),(23932,6,10),(24185,6,11),(24323,6,12),(12429,7,7),(23723,7,8),(24286,7,9),(24307,7,10),(24126,7,11),(23406,7,12),(12287,8,8),(23959,8,9),(23934,8,10),(24223,8,11),(23747,8,12),(12646,9,9),(23073,9,10),(23884,9,11),(24334,9,12),(0x5ec15,9,59),(12523,10,10),(24175,10,11),(23235,10,12),(12512,11,11),(23312,11,12),(12594,12,12),(19886,15,35),(0x42531,20,59),(0x4feb8,22,35),(0x2a434,24,35),(2057,26,64),(0x4176c,29,44),(44991,29,54),(0x49ece,29,58),(0xe4c92,29,59),(0x17389b,29,60),(0x3b8f4,32,35),(0x84c25,32,59),(0x56ce2,33,35),(39618,33,53),(79288,33,64),(0x10021d,34,44),(0x12ba95,34,46),(0x6689e,34,58),(0x601bb,34,59),(0x1a342,35,47),(0x9072c,35,48),(0x1c7faf,35,53),(0xd4659,35,55),(0x5d4a0,35,58),(0x35684,35,61),(0x191f81,35,62),(0x4608e9,35,64),(22078,36,39),(0x6993c,36,58),(0x93d20,36,65),(29513,39,44),(20367,39,45),(3579,39,48),(10992,39,55),(0x11c97c,44,53),(59553,44,56),(0xa6f8b,44,57),(0x49fa3,46,46),(0x89b31,46,58),(0x51569,46,60),(0x24a40,46,61),(0x57ae1,48,53),(0x11ae9e,48,56),(0x6d291,48,64),(0x3887c,49,55),(0x5bfa3,50,56),(0xbb5f2,50,58),(0x28a3a9,50,66),(0x154f23,51,65),(0xaddf6,53,55),(0xcfa82,53,61),(0x8fadf,53,64),(0x116406,53,65),(0xd2a50,53,66),(0x15f299,54,56),(0x22e316,54,59),(0x3868c,55,56),(0x190c96,55,64),(82600,56,60),(0x1111c7,58,59),(0x64834,59,60),(0x128992,59,62),(0xfd31f,59,64),(0x20a18a,59,66),(90317,63,63),(0x29fed,63,65),(0x113e38,64,64),(0x177161,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(973,![15,2,40,-4,-15,-15,25,-16,-14,4,-20,7,27]),(556,![12,1,-8,5,6,0,9,-21,-3,-40,20,-21,14]),(0x248e5,![0,2,-2,1,4,0,-1,-1,0,3,-3,-3,3]),(1163,![25,20,-13,13,-31,0,-5,38,-40,13,11,-28,8])]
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
theorem conclusion : AffineWireTree.Solves t13380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13380

namespace W113Vega13.C00.N13382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xd026ce98c4520acc22adf302,0x1002010101110,[.raw 2 0x1ff7757 17 0x14102053805350533061d0218020f0f0d]⟩,⟨2,0xe93622c55bedf4cd0c900ba8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x184f309744c1181969b53a32,0x2000110101100,[.raw 2 0x3fd775f 23 0x13b020a410a3f053e0a350a2e052c0a23081d020d1413]⟩,⟨2,0x1613bc25f7dbe603d953ba8a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x43739953d2231919e8bce32c,0x110121010001,[.raw 2 0x35dddfd 10 0x1380224020406014102]⟩,⟨2,0x5047698aa3449e79f3b80dca,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13b02193c012a012978230a20181d0a1a550f]⟩,⟨2,0x9e43a51edc734188b61f65a,0x110110201100,[.raw 2 0x35d7f5f 18 0x14101380130012e012c02220c0135020104]⟩,⟨2,0x20524acc3edbfd62313da0dc,0x1001210100100,[.raw 2 0x1f777df 8 0x13902013c022404]⟩,⟨2,0x2afdef7cd52b40b5e65d1bba,0x21011000011,[.raw 2 0x3f75ff5 29 0x140020a3f193e053d052f232e0f2c50220421062002180611020f3719]⟩,⟨2,0x2709ff945caa8704f815b91c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1400201360224020b06]⟩,⟨2,0x2508c8428018245ad3ea3fe,0x11012000011,[.raw 2 0x3d77ff5 23 0x14002053f053d053b052e0a2c02210219021204111413]⟩,⟨2,0x29ff54ec9e2d59d98a12345e,0x110201011011,[.raw 2 0x35fdd75 8 0x13c022404013902]⟩,⟨2,0x3e2277661eaf506dfb30982a,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0xc8907be5d56589e8c9a166c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x61d66d9783cc141def609cb8,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013a020b020106]⟩,⟨2,0x183bc7673933cc267de8e1e8,0x1020010101110,[.raw 2 0x1ff7757 17 0x13d02053805350533061d0218020f0f0d]⟩,⟨2,0xabf252ccf79cb0ed90fc38c,0x1010010201110,[.raw 2 0x1df7f57 10 0x13d020132012f012c06]⟩,⟨2,0x207a228feb8b850c1312b3b2,0x1001010200111,[.raw 2 0x1f77fd5 16 0x131020140013c013b012e012c02220c]⟩,⟨2,0x251d6f0c35449aa2dfbb7f6,0x110112001100,[.raw 2 0x35d7f5f 16 0x14101380130012e012c0a0135020104]⟩,⟨2,0x1134f79d2ece7b2ef23919d4,0x1001001210011,[.raw 2 0x1f7ddf5 18 0x135020104014101380130012e012c02220c]⟩,⟨2,0x2cbf0dc38aecd4c18470fec,0x10102100100,[.raw 2 0x3ddf7df 10 0x13a020137020b020106]⟩,⟨2,0xbe0d03da97f767f3a0db56a,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1410140012f012e012c0a012d02]⟩,⟨2,0x15d010c2268eb491648065a6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013c013b012c06]⟩,⟨2,0x3faa96077243a1e4bfa4bf36,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c013b012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13382.length) := [(0x373a923a2a73ce4b831e52f2,13,53),(0x56c90527903cd61d2d1d1a8e,14,45),(0x7e5975bfcd181aa034041d2,14,61),(0x2ab3088ff169af9cc55620d8,14,63),(0x1edeb924a3968675bc8e7caf4,14,65),(0x8bc156fdf41534f06bc139a,15,51),(0xde2d913f92247d3ab85fd4b8,15,63),(0x2ca1260503bb22f450a3ef58,16,33),(0x48e8e878df432fa3ae16450e,18,46),(0x142ec6b5c5f4e4fd88ce5b50,18,63),(0x9adb32095d76913f5aa91928,19,44),(0x4103e2692a0046c0eb83ac5e,19,54),(0x273f471ffa1dd7e313e3908c,21,35),(0x85d7d808ce14ccb9edaa1a00,21,63),(0xcbdb72f6d4b01070b11038e4,22,59),(0x65e0e8fbdafaa9967e3b86c4,24,34),(0x63fbffbecd3a1b0ee44f4e8,25,26),(0x14696655ffea9b758c3a29896,25,51),(0x163520f50a52ceaa74f46a87e,25,53),(0x60a9c5b764a6b64345597aa0,25,54),(0x124f957f5f60cb1118af8f298,25,62),(0x11e086549fbc9a47cc26c25f8,25,63),(0x3279b6ca8a7e2ca1d05b2c1c,26,26),(0xe661e47971ec7a1139564324,26,35),(0x20e89b716947c602abd86b94,26,49),(0x2c91ad08dc5c35dc7f29d6da,26,53),(0x3ced1f99949059d5a7011f2e,26,59),(0x11cc2b693b20f93fe582178bc,27,35),(0x7e3af03da2d62e0bad4a515e,28,44),(0x13099e9cb175e583bf915f5b8,29,29),(0x902b3f1fe7fb47bef790018,29,39),(0x1a51396d7604144f97cfcb0fa,29,44),(0x157ba13dd3def6605b5096544,29,56),(0x24d530cbfd5ea2c1a1125dce,29,57),(0xbc419a4b79de4ec527ed4d8e,29,58),(0x995478be698d7fe87f0dcee8,30,58),(0x9cc7c62ebf5e8d33b8f98ecc,30,62),(0x310894d69595978feab67600,31,63),(0x79f299098113200bc7c58e98,32,33),(0x988df3ca47e9e7c8201514a4,33,35),(0x4afeb1f0284ba79bbd24e96e,33,44),(0x76f0deab2a084e1e64727d02,33,45),(0x666f708fe6018ffdb7b987c0,33,46),(0x1118d211653accf3f4dfe5e9c,33,53),(0xb5a4bfe3e740db411ce15d3e,33,63),(0x28460328edaf51cd9b1ab06e,34,40),(0x9042abf6f6244dd501007388,35,38),(0x27d6aa46b0afc15f56d41384,35,40),(0x271242110e1349d1f60c430c,36,38),(0x638b4db6e05336d982d74d05,38,59),(0x1c580ede9c57e20a96d359da,39,44),(0x1267dee48e8a72535ea9280b,39,46),(0x2ef2b833a22544a27c82598,39,62),(0x1a3f83add32d790b7257a4af,39,64),(0x5388c7c24dbd27064b3d146,39,65),(0xb89d418d61d07bbf094ec19,40,51),(0x52431554ec00520c8a52588,40,53),(0x20643777dfea1049464a4d3b,40,56),(0x8b8fc0de06ffa8fa2c8428f,40,63),(0x5443b44864b9bc535ab6f76,41,44),(0x199be7e976c143a5c9f8a9,41,51),(0x181b403e97d3184d349a7d06,41,53),(0xcc7d339f9552249c152dc56,41,56),(0x3d1da92cd676df627753e59,42,44),(0x106174d89f7e0d94ec54dcf7,42,63),(0x4479bf67c7ff71eb7e9e867,46,46),(0x19ccf4dbe40416ddac555f6f5,63,63),(0x13da251399c1d0349ee3440d,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13382

namespace W113Vega13.C00.N13383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x12ab86ae5f7d3b64e4374,0x110101020001,[.raw 2 0x35ddffd 8 0x141020136020104]⟩,⟨2,0x15f07b20b4c976f02656a,0x110101020011,[.raw 2 0x35ddff5 8 0x141020104013602]⟩,⟨2,0x11c9b0f706aaea30a7dc0,0x110101011002,[.raw 2 0x35ddd7f 10 0x141013c013b06013102]⟩,⟨2,0x1e9b9465d66f91f19c856,0x120101010001,[.raw 2 0x37dddfd 27 0x1410205400f3e143d0f3c053a1436052f0127142202140a013217]⟩,⟨2,0x1e0e671b9b3fa628f476e,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020141020104]⟩,⟨2,0xffc07b9d008636756666,0x110201010011,[.raw 2 0x35fddf5 12 0x141020104013c013b013906]⟩,⟨2,0x16d4478a6cd89422b1290,0x1001010211011,[.raw 2 0x1f77d75 10 0x134020104013a020b04]⟩,⟨2,0x68cae185027d1bb45630a,0x1001010101112,[.raw 2 0x1f77757 10 0x13c013b013106014102]⟩,⟨2,0xbfa4d2f185abdfdec7e8,0x1021010101110,[.raw 2 0x1f77757 27 0x5400f3e143d0f3c053a1436052f0127142202140a013217014102]⟩,⟨2,0x80f0d276d9923e2593cc,0x11021000011,[.raw 2 0x3d7dff5 10 0x1400201360224020b06]⟩,⟨2,0x536f39e53decd812bad4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x57a5008e2b52a7f453418,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x1bd29843d9813e61b423a,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06014002]⟩,⟨2,0x110d21b47bfacad3cd1a2,0x1100102111100,[.raw 2 0x17df55f 23 0x53f053d053b052e0a2c02210219021204111413014002]⟩,⟨2,0x55b97b722bf65a9ef0b2,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13b02193c012a012978230a20181d0a1a550f]⟩,⟨2,0x4e591fd88d0dc87864660,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1550e62e15dd02b3c8a3c,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x36b284177d037b828f2,0x1020010101110,[.raw 2 0x1ff7757 19 0x13d020a41053e0538041d021c02180211140f]⟩,⟨2,0xd30b6e243cefe761da06,0x1120010001111,[.raw 2 0x17f7f55 19 0x13f020540053b053a052e1423061d04180a0f]⟩,⟨2,0x94eccd0a22705d442bf6,0x1110010001112,[.raw 2 0x15f7f57 10 0x13f020140012f012c06]⟩,⟨2,0xd59ccd4cfae9b5ac6228,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020141013c013b06]⟩,⟨2,0x7caaf627cdbdaf97f62c,0x110101200100,[.raw 2 0x35ddfdf 10 0x13a020b040134020104]⟩,⟨2,0x2a0f93ee51adeeca53aa,0x1100100111102,[.raw 2 0x17df55f 10 0x13f012f012c06014002]⟩,⟨2,0x13bc302da5059edefda6,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020135020b04]⟩,⟨2,0x19db5e049b7c6d026f91e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13e02013c013b012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13383.length) := [(0xdba52a8345fbf0740cf8c,1,14),(0x280b5456e3edc3aad57dac,1,17),(0x1e965def889d7dcee4a60,1,22),(0x4b69f892676fd270a1a8,1,39),(0x1697b08fe480d997478d8,1,42),(0x2662b9a69504a9814e9c2,3,38),(0x8d8d5219cf97bb237f810,11,17),(0xa49b1c6bfefcb5dfcb8d2,13,59),(0x66279e0935a49a5650672,13,60),(0xebe1cc02488f312bd9c0,14,14),(0x11bf36b0fd760d2f066a2c,14,35),(0x34b393f1f4e2a76e21c8,14,39),(0x4348459ebc5ec9f4de67c,14,49),(0xb19b9ac12665756be144,14,53),(0x4c5136ac262aeb23c7a08,14,63),(0x595e28a61bb7350f3636,16,60),(0x4e95104dff2e3a8cb08a2,17,44),(0x24c9dfcbedc0cd760942a,17,49),(0x2db9c40fe7eec07cf773c,17,63),(0x2f8283932f956f093f204,18,35),(0x231ccb06b2d382568bec8,18,46),(0x6083669785586d852014,18,54),(0xa2848647ad7ead4953706,19,54),(0xd71cfac14117cbca75d9c,20,59),(0x13191e16e2eea25726c4d4,22,35),(0xa3ec007a773e035eb988,22,44),(0x10c13069e91ca9f4810140,22,59),(0x3119f9b46e00d282b8724,25,51),(0x4cee97eb85d04b8145e2a,25,53),(0xad37c0a7ad780d7c2eac0,25,60),(0xe368bd30061a027271b0a,25,62),(0x313aa1d0708afb0449db8,26,26),(0x110426015d362206b59508,26,35),(0x72d1e6e6ef3681c95310,26,49),(0x1936494ae56a8d3082c77e,26,59),(0x8381bbc0c8c952df512dc,29,29),(0x33574567b0b7eee2c9470,29,58),(0x1e232fe62668bf8fa9878,31,61),(0x1189886aae284830396110,33,35),(0x33964eaf1fbf91569fe28,33,59),(0x734a5960331f1a4ae3cc8,33,61),(0xdb3589487b3e64dc97cc4,33,63),(0x266ecc126d816a69b096e,35,38),(0x7ce5e0f9e41cf0982722,35,39),(0x1a271c11e58849d7a5206,35,40),(0x174b9183b2becacdeb982,35,42),(0x3dc3b970f8d6473a928e1,38,59),(0xddd08ad99e27dd00f094,39,44),(0xbc9cdfbb6c3f913cc9cc,39,49),(0xa33363c60432f6dfe7f0,39,51),(0x23eb115a3597067181d3,39,53),(0x514d21931eb230654d8f,39,58),(0x7697210cf1ed25e67f11,39,60),(0x126d4b9cc824036a67a3a,39,64),(0x70056e78eaa5d58a03a6,42,64),(0x17ed8989f9b43ae2b21cc,45,53),(0x420ff34989f19121d0c93,46,46),(0x10d70feef3d09cdc492b26,46,51),(0x1d98b7e50d7c56f21ad94,47,56),(0x18f52c240ce839c49cbd9,49,55),(0x555e13b8db21674eeac77,53,55),(0x3b7a207d86b0239a86c39,55,56),(0x4dc3e0b48a2e5d8baa913,56,56),(0x8ae863aecf930f1bee3fa,56,60),(0x230e973041bec4a67792f,56,64),(0x3f79e6b2fefa392af34a3,61,63),(0xaad204374f1fa8408db6b,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13383

namespace W113Vega13.C00.N13385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x64e20c24cf13245a487948,0x110102001110,[.raw 2 0x35dff57 28 0x14002053b0f3805375f3505304b2d052c032828192018040f01be17]⟩,⟨2,0x4a68fa845c1fbd70cf1598,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x59caf3e2c4e00fcfb37566,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x42b787120fc61e85a0b9d2,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x39e0eb12da9bae7fde0696,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13b02193c012a012978230a20181d0a1a550f]⟩,⟨2,0x3ccc8b4f53e4b06194a994,0x1001010110201,[.raw 2 0x1f775fd 10 0x13e0134012c06014002]⟩,⟨2,0x3f4da52f09d670f0674f36,0x1001012110001,[.raw 2 0x1f775fd 28 0x53b0f3805375f3505304b2d052c032828192018040f01be17014002]⟩,⟨2,0x7ae62914b73276c73c256,0x110110201100,[.raw 2 0x35d7f5f 25 0x240013b023801360130012e012c0622020703130135020104]⟩,⟨2,0x250969ecd0698c7beb678,0x1001210100100,[.raw 2 0x1f777df 8 0x13902013c022404]⟩,⟨2,0x8481a41504a7972a8724,0x110101200100,[.raw 2 0x35ddfdf 10 0x13a020b040134020104]⟩,⟨2,0x171fbe9830a5cbef82223c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1ebb1c0a07de8dec08b84c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x13eec8bd4009bd4754743a,0x111012000011,[.raw 2 0x3577ff5 25 0x132020a400a3b053a0a350a2e052c0221041a021902181415]⟩,⟨2,0x117e2e2cf52276a3dc5770,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x1754126289d5c30b9f7b98,0x1020010101110,[.raw 2 0x1ff7757 17 0x13d02053805350533061d0218020f0f0d]⟩,⟨2,0x160f3231eb805f55843ae6,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102013f013d013c0138012e012c0224022202030213]⟩,⟨2,0x2c686a65114c99cb0625e,0x1021010110001,[.raw 2 0x1f775fd 25 0x13f023e013d023801350134012e0224042204040315014002]⟩,⟨2,0x43dd78c87ac497a71eb3a0,0x110101211000,[.raw 2 0x35ddd7f 23 0x13f013d013c0138012e012c0224022202030213013102]⟩,⟨2,0x1dfdc754a5090eba3a6ea,0x121101010001,[.raw 2 0x375ddfd 17 0x53805350533061d0218020f0f0d013d02]⟩,⟨2,0x11ff3d6441b3dc9c4fd070,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13e02013f020b020306]⟩,⟨2,0x5299d2bcfebe526ae78ea,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13e020b04013f020304]⟩,⟨2,0xac23fb62e46e56345b932,0x1021010000111,[.raw 2 0x1f77fd5 23 0x13e02013f013d013c0138012e012c0224022202030213]⟩,⟨2,0xe3d49198e6bd038e10a8c,0x11001210011,[.raw 2 0x3d7ddf5 23 0x53d053c0a3a05340a23061d021a02190f11013b020b04]⟩,⟨2,0x3da7f94c55050e3834a86,0x111001010211,[.raw 2 0x357ddf5 10 0x13e013c012c06013b02]⟩,⟨2,0x1bb707cc3b744c7f61306a,0x110101200011,[.raw 2 0x35ddff5 14 0x14001350132022402220a013602]⟩,⟨2,0x8f69b799c05032a6cef10,0x112101000110,[.raw 2 0x35ddfd7 12 0x140013f013e020b08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13385.length) := [(0x5539c3ac2674268e9f7b00,13,35),(0x11a887b62f7eaddb570cd42,13,53),(0x1a339f23d780ae5e54b896,14,46),(0x3b88c3b0f5ff2a65b902d6,14,55),(0x61e71a450d2c9151713a80,14,61),(0xd54054a6d09c08b3cdbef2,14,64),(0x73a390024f592297b20d52,15,53),(0x2b1827b9d6d403ce1f6cf0,15,61),(0x239e33afa9fa82eaede188,17,33),(0x92aaacb82feea0841feb8,18,29),(0x1ce1583502c7290d096cea,18,55),(0x3ff8b0f554c7dd4e4fd4b4,19,44),(0x17403c32273b81471c9a8,20,34),(0x11fcb32f9cb5aca4cfb557c,23,34),(0xa1b0d1e3c20f013a8710a8,24,34),(0xe90df9e4ff51df283f29e0,24,47),(0x57b69a5e9bae4cc9b6fb4a,24,53),(0x92ef1191e6561d3cd377d0,24,59),(0x4bc09f4d9e192ed6e1807e,25,46),(0xab4abd1cdaa04796a4f46a,25,53),(0x4706e15a815c91398d8592,25,56),(0x75e26d503f34a84287b5ee,25,62),(0x1bc9bdd71bd70b77f56c90,26,26),(0x107a257cc64e5788ca911b8,26,34),(0x3ff5fe86b5c9ac6220f2a8,26,46),(0x504ab6a88ea2ba912f8358,26,62),(0x224ec936bc846373003e0c,28,34),(0x35c8ec2014a777015c3d04,29,29),(0xa8f3d1db22ae953c460c2,29,44),(0x15c98095a88f002c9fab0e2,29,51),(0x86f81fe2deee5858fe4dae,29,63),(0x230e81a4121ce6acda4b3e,30,62),(0x17eb76e72950f5b7105972,31,53),(0x98df5a71f00a81f4ef03de,31,56),(0x1f31cf26fc3fd3b586c43a,31,62),(0xe9719851dd519a3c431ad4,32,46),(0x1d2e0cd779f43d5f5b25e6e,32,64),(0x254c920376ebc745b25d54c,33,34),(0x83769be64c2255fe4c004c,33,46),(0x4b4513241e51851eeb0746,33,47),(0x2de45998792b0413fdef20,33,51),(0x28e40a0aff3802a09ba3ce,33,53),(0x46a6d195446481239f1c30,34,38),(0x52979bfd62cbb937b81c,34,41),(0x7eded6757205c3c377d9e,35,39),(0x6af1753af603f8aa1ce2b8,35,41),(0x3e1d5eaceb91c2ec912d8,38,46),(0x14fcac578bb16a937fe45f,38,59),(0xac691a437271f492950bd,39,45),(0x93900cbf44319a8dde49a,39,56),(0x82032f16c93857dcffa47,39,64),(0xc30f99da0a4b4e08eed84,40,46),(0x4d66b0051eb6a8f1df722,40,52),(0x17c552e2f908fdb1d2f04a,40,56),(0xf243ff8861182aaf70e5b,40,59),(0x455701068e956360820e7,41,53),(0x1e0eed14f7588139a26d0,42,64),(0x103729ff1d67c2f796b856,43,56),(0x31dec43f410a9b76452e9d,44,47),(0x4938eb9d5056209f0cfd39,45,46),(0x5fe501d9af4f233f11f02c,46,55),(0xc17f3aded7dcffcf67c2ab,48,51),(0xf306d6bf559847251b1d8c,48,58),(0xd0ece0e9b68f2975adbdd1,58,59),(0x9126b89ea757dbcfa4ece6,60,60),(0x22f261d712c67685903d195,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13385

namespace W113Vega13.C00.N13387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,80942,0x1001010110002,[.raw 2 0x1f775ff 8 0x140020133020104]⟩,⟨2,0x37d14,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2c545,0x110101021011,[.raw 2 0x35ddf75 8 0x13c022404014102]⟩,⟨2,78368,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x191c2,0x1001010120100,[.raw 2 0x1f777df 8 0x14102013c022404]⟩,⟨2,22974,0x1020010101110,[.raw 2 0x1ff7757 28 0x13d020a415a4005390f385f33052f0a2e03260420501d021801cd17]⟩,⟨2,17705,0x1010010201111,[.raw 2 0x1df7f55 10 0x13d020004013f020b04]⟩,⟨2,63327,0x1110010201111,[.raw 2 0x15f7f55 10 0x13d020b020006013f02]⟩,⟨2,3490,0x110101211000,[.raw 2 0x35ddd7f 23 0x13f013d023c013b0138012e012c022402220213013102]⟩,⟨2,0x22ed2,0x1012010001111,[.raw 2 0x1df7f55 12 0x13e013c013b06013f020b04]⟩,⟨2,3595,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13e02013f013c013b020b08]⟩,⟨2,20017,0x1010010201110,[.raw 2 0x1df7f57 25 0x13d0205400a3f0a3805310f2c1422041f061d021a08122315]⟩,⟨2,18842,0x111001010211,[.raw 2 0x357ddf5 10 0x13e013c012c06013b02]⟩,⟨2,34631,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13387.length) := [(1932,0,0),(3661,0,1),(3784,0,2),(3946,0,3),(3982,0,4),(3975,0,5),(4034,0,6),(3807,0,7),(3962,0,8),(3872,0,9),(3818,0,10),(3985,0,11),(3887,0,12),(1458,1,1),(3485,1,2),(4096,1,3),(4362,1,4),(4163,1,5),(4557,1,6),(3450,1,7),(4142,1,8),(3859,1,9),(3445,1,10),(4270,1,11),(3884,1,12),(89053,1,14),(0x392d12,1,35),(18603,1,39),(0xba46e,1,44),(0x103e3e,1,46),(0x9d6a6,1,53),(0xc9b46,1,58),(0x19c299,1,61),(0x224710,1,62),(0x9ebc9,1,65),(1866,2,2),(4028,2,3),(4098,2,4),(3980,2,5),(4188,2,6),(3721,2,7),(3991,2,8),(3930,2,9),(3746,2,10),(4047,2,11),(3895,2,12),(1911,3,3),(3896,3,4),(3859,3,5),(3787,3,6),(3989,3,7),(3847,3,8),(3854,3,9),(3958,3,10),(3895,3,11),(3985,3,12),(0x37ffc5,3,34),(0x20d4a6,3,46),(0x14e81e,3,56),(0x73c07,3,58),(0x233033,3,61),(0x1e2557,3,62),(0x2f6dce,3,65),(1792,4,4),(3787,4,5),(3578,4,6),(4181,4,7),(3802,4,8),(3948,4,9),(4186,4,10),(3715,4,11),(3851,4,12),(1906,5,5),(3766,5,6),(4003,5,7),(3858,5,8),(3941,5,9),(4017,5,10),(3821,5,11),(3879,5,12),(1697,6,6),(4248,6,7),(3761,6,8),(3936,6,9),(4276,6,10),(3603,6,11),(3868,6,12),(1839,7,7),(4037,7,8),(3869,7,9),(3655,7,10),(4092,7,11),(3936,7,12),(1914,8,8),(3940,8,9),(4040,8,10),(3824,8,11),(3907,8,12),(1913,9,9),(3788,9,10),(3973,9,11),(4013,9,12),(1827,10,10),(4154,10,11),(3945,10,12),(0x9d117,11,11),(3844,11,12),(96103,11,26),(0xb872f,11,34),(0xd74f2,11,62),(1913,12,12),(0xf7b69,13,35),(0x32842,13,59),(0x60c53,15,59),(0xfc3e6,16,35),(0x6458e,20,59),(0x345e8,25,35),(0x45064,26,46),(0x38ad0,29,35),(5878,29,59),(0x195c0,32,59),(0xb35f5,33,34),(0x62d38,33,46),(0x14ea8d,34,36),(0x64b7c,34,45),(0x38279,34,46),(0x77abc,34,48),(0x9ad19,34,52),(0xddb3d,34,60),(0xfe240,35,45),(0x115d83,35,50),(41465,35,61),(0xe4300,35,62),(0x1d5b2c,35,64),(0x62f95,35,65),(30077,39,45),(5527,39,65),(0x7edb8,44,63),(0xb3945,45,51),(0x4510b,45,53),(0x1761f7,45,62),(0x2dea9,46,46),(0xad65a,46,48),(0xb32b3,46,60),(0x2b266,46,61),(29174,46,63),(0x4567d,48,58),(16447,48,59),(0x2b955,50,61),(0x1c0e3,50,62),(0x5d533,51,56),(0x204747,51,61),(0x19960,53,61),(0x52ad7,53,64),(0xe101e,53,65),(0x9d5f3,54,59),(78406,55,58),(0x91aac,55,62),(0x1cd76,56,59),(0x2e5df,59,63),(0x25a188,59,65),(92262,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63535,![1,3,2,-4,2,0,1,0,0,-4,-3,2,4]),(156,![11,27,22,-38,19,0,8,-5,0,-36,-28,19,40]),(54551,![1,1,-4,-2,-2,2,1,0,2,-3,1,-2,-1]),(65304,![1,-1,0,-1,4,1,-3,-3,1,-1,2,-3,-1]),(3565,![9,40,17,-6,-19,-10,-28,19,-10,3,22,-16,-2])]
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
theorem conclusion : AffineWireTree.Solves t13387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13387

namespace W113Vega13.C00.N13388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x15cf6a22e01805f79e,0x110101000211,[.raw 2 0x35ddff5 10 0x141013e012c06013602]⟩,⟨2,0x298e1cf73c010ee6bc,0x112101000011,[.raw 2 0x35ddff5 12 0x141013f013e020b08013602]⟩,⟨2,0x7412a5facbf46bb66,0x110101001112,[.raw 2 0x35ddf57 8 0x141020204014002]⟩,⟨2,0x4e43227d61b29d7c8a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x16651b3ac1e1750cda,0x110101001012,[.raw 2 0x35ddf77 21 0x1410214400a3e05330a2c0220041a0218020e1911]⟩,⟨2,0x10648a380ce08151e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x1b1d9ceda642f6906a,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,0x24bd2cd1e78b4f1716,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x123915e7a0e77e0fd0,0x111201010001,[.raw 2 0x357ddfd 30 0x4b40053e05390f3846330a2e022606203e1d0418021101a017013b020104]⟩,⟨2,0x43f45b208bd2218e30,0x1001010110002,[.raw 2 0x1f775ff 8 0x140020141020204]⟩,⟨2,0x332c0b77cb349568f8,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020141013e012c06]⟩,⟨2,0x19f66bcf3508c8eec,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c013b012c06]⟩,⟨2,0x1bd097cefd4dafdf1e,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x307f8645bdbe5b41c,0x1020010101110,[.raw 2 0x1ff7757 28 0x13d024b40053e05390f3846330a2e022606203e1d0418021101a017]⟩,⟨2,0x3d194bd7935708f22e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1004d12a72a0f9689a,0x1012010001111,[.raw 2 0x1df7f55 12 0x13e013c013b06013f020b04]⟩,⟨2,0x1bfbad56d1b231bce,0x1110010201111,[.raw 2 0x15f7f55 25 0x54105400533052e052d0a230a22041a0410020e0f15013f02]⟩,⟨2,0x195396f875b6108948,0x1112010001111,[.raw 2 0x15f7f55 12 0x13e013c013b020b08013f02]⟩,⟨2,0x36386e8fa0db93568a,0x110101211000,[.raw 2 0x35ddd7f 29 0x241033f033d033c013b023801340130042e042c062202070619013102]⟩,⟨2,0x20efb8b16da270e3ce,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13e02013c013b012c06]⟩,⟨2,0x140932acfabac2e528,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13e02013f013c013b020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13388.length) := [(0x21eef335c370c003d30,1,17),(0x18d742913ebbd94e74,13,17),(0x1faa43b4ebaeea2b4c0,13,35),(0x81e00650a142aef032,13,53),(0x41ccd998f47c58f862,13,65),(0x865996e20d18652b8c,14,45),(0x6bd8fe399fdc849b3c,15,35),(0x3ba7efaa1e79b10b10,15,59),(0x9117ffdb5f8e0483ba,15,65),(0x1451c51d5605ae03dc,17,45),(0x41b202c850efb27498,17,46),(0x35731544696a98ce36,17,55),(0xd3b8e884e2545d922a,20,59),(0x259a1c0d4a209ccef0,22,61),(0x4d8920ba1b624e78a,23,46),(0x11ae85b933e89459c4,24,46),(0xe60699639ae67f146,24,61),(0x3e4df2120ebbf3a534,25,34),(0x10f7ee645dfe385830,25,53),(0x2b189d4dad0dd83d4,26,26),(0xa98233b1a90e903cc4,26,35),(0x395291a1c9ab7882b2,26,62),(0x559da794bde52e884e,27,65),(0x4bd0401e9742ace686,29,63),(0xd8db0a9ba535b24460,29,65),(0x6420ec9f02a2c7f62c,30,35),(0x5087ee2ad09dfa1888,31,34),(0x21e99b7caab9b8c090,31,35),(0x8cfa9ec783ed6b5a80,31,46),(0x565d61479627c7ee8e,31,61),(0x77a60bb32a511557ae,31,62),(0x54433cf89855fdb44c,31,65),(0x149fa6306feb13f30e0,32,34),(0x9f1a1e2104621cb952,32,46),(0xb4639f1e321a3a7be6,32,65),(0xc06fd7e796836bf38c,33,34),(0x8a50f0b70afcbff678,33,46),(0x65723e277ae794a062,34,48),(0x1d330ac732f3c1a460,34,55),(0x3a8795acf7bdb1c08,35,40),(0x2fd4d4cccd1a74da9e,35,41),(0x5e72ace64ab47bc4c,38,59),(0x12c4597a4456a0b56e,39,45),(0x24a1273a9ecb872c6,39,55),(0x47afb60395464fc95,39,56),(0x156cf4a219d52e2d6,39,61),(0xc9ca6d2bc85dbd067,40,59),(0x3a0e5fbbece865ddc,40,65),(0x17c2ddf2d37532aed,41,59),(0xa6ef30df48b649e48,41,65),(0x8afbf0c7e4797b64,42,65),(0xbea25e1c1925029fda,44,44),(0x68c93163f04eab6a02,44,46),(0x744fa72b84ead268ff,45,51),(0xe8edbe700de7b93d3b,45,58),(0x710a9bb3707ed7884a,45,62),(0x1403e054a45e0cf99bf,45,65),(0x35f4b03df0e8a6c380,46,46),(0x1d697eb4469c572b0e,47,55),(0x9516ec0598103dcead,47,64),(0x8807bf5081bb47ff86,48,58),(0x1e26097758cf2a3527,48,59),(0x5db41ffe1275efd28,48,61),(0x65eb606d66dc5509bc,54,54),(0xb90d4289659fda84ea,56,56),(0x13753cc8a6a9d1f21de,56,65),(0x154a3cdccd396f69b5b,57,63),(0x18288a7721a1802a19,58,58),(0x10783ade851daef125,58,59),(0x6431746583fb7dde28,60,60),(0x16c581415b27ec9e9b3,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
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
theorem conclusion : AffineWireTree.Solves t13388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13388

namespace W113Vega13.C00.N13389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf5e7de1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xb1a1acd,0x110101211000,[.raw 2 0x35ddd7f 32 0x2ca3e02b13d143a1e3819340530232e0a28282272207c1d021804ec19013102]⟩,⟨2,0x335dd74,0x1001210100100,[.raw 2 0x1f777df 8 0x13902013c022404]⟩,⟨2,0x34e2349,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x33ead8e,0x1020010101110,[.raw 2 0x1ff7757 17 0x13d02053805350533061d0218020f0f0d]⟩,⟨2,0x3f7308e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013e020204]⟩,⟨2,0x3649e55,0x110201011011,[.raw 2 0x35fdd75 8 0x13c022404013902]⟩,⟨2,0x209d10a,0x111021010011,[.raw 2 0x357ddf5 29 0xa3e053d05380f360a3205300a2d0a1d021a0219020f040d1e19013b02]⟩,⟨2,0x35ef001,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x7535fc1,0x1001010200111,[.raw 2 0x1f77fd5 32 0x1310202ca3e02b13d143a1e3819340530232e0a28282272207c1d021804ec19]⟩,⟨2,0x4d87b1,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0xee1713,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x20bf496,0x1011012000111,[.raw 2 0x1d77fd5 17 0x53a0a2b0221021a0218040e0f0d013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13389.length) := [(0xf4379,0,0),(0x1e8529,0,1),(0x1e84df,0,2),(0x1e87a0,0,3),(0x1e85ff,0,4),(0x1e8565,0,5),(0x1e8384,0,6),(0x1e8515,0,7),(0x1e87a4,0,8),(0x1e8733,0,9),(0x1e8850,0,10),(0x1e8451,0,11),(0x1e8404,0,12),(0xf4393,1,1),(0x1e892a,1,2),(0x1e8733,1,3),(0x1e84a6,1,4),(0x1e802c,1,5),(0x1e852b,1,6),(0x1e833c,1,7),(0x1e8cf3,1,8),(0x1e8576,1,9),(0x1e8945,1,10),(0x1e8770,1,11),(0x1e8533,1,12),(0x3433e0b2,1,35),(0x2a25f43,1,48),(0x360b1857,1,54),(0xf44f0,2,2),(0x1e83d7,2,3),(0x1e8640,2,4),(0x1e844c,2,5),(0x1e865b,2,6),(0x1e8336,2,7),(0x1e89ef,2,8),(0x1e83b0,2,9),(0x1e8659,2,10),(0x1e85bc,2,11),(0x1e8587,2,12),(0x7dd80a89,2,59),(0x52effd94,2,62),(0xf44a7,3,3),(0x1e8515,3,4),(0x1e870a,3,5),(0x1e8285,3,6),(0x1e85f9,3,7),(0x1e873e,3,8),(0x1e87a1,3,9),(0x1e8714,3,10),(0x1e8477,3,11),(0x1e824c,3,12),(0xcfb38013,3,34),(0x14183476,3,44),(0xf43c2,4,4),(0x1e86f2,4,5),(0x1e85c5,4,6),(0x1e8592,4,7),(0x1e8493,4,8),(0x1e857a,4,9),(0x1e85f3,4,10),(0x1e857a,4,11),(0x1e86e9,4,12),(0x4f475554,4,59),(0xf407a,5,5),(0x1e863a,5,6),(0x1e85fd,5,7),(0x1e8833,5,8),(0x1e88d1,5,9),(0x1e876d,5,10),(0x1e8686,5,11),(0x1e8914,5,12),(0xf4684,6,6),(0x1e88c8,6,7),(0x1e807a,6,8),(0x1e8468,6,9),(0x1e8222,6,10),(0x1e8865,6,11),(0x1e8bb9,6,12),(0xf4445,7,7),(0x1e8299,7,8),(0x1e87e8,7,9),(0x1e8491,7,10),(0x1e855e,7,11),(0x1e8841,7,12),(0xf4558,8,8),(0x1e82b5,8,9),(0x1e8872,8,10),(0x1e86bf,8,11),(0x1e7ef4,8,12),(0xf438d,9,9),(0x1e8553,9,10),(0x1e866e,9,11),(0x1e8469,9,12),(0xf430f,10,10),(0x1e856f,10,11),(0x1e82b6,10,12),(0xf414b,11,11),(0x1e8539,11,12),(0x1cdb5bd4,11,55),(0x182a0737,11,60),(0x6889c545,11,61),(0xf44fd,12,12),(0x2a0abd17,12,61),(0x621f879,13,53),(0x38c619a,14,61),(0x4ba8971,16,61),(0x32f73d6,17,48),(0x9cfc57,24,53),(0x30ca32fb,29,51),(0x159ff6cd,29,54),(0x4dca33a,29,58),(0x453cf897,29,62),(0x60ece25,32,46),(0xf8a1377,33,34),(0x6c50871,33,46),(0x21db9f7,33,59),(0x2f75c54c,34,55),(0x8c51c5a3,34,59),(0x9ce1506d,34,62),(0xfa850d5,35,46),(0x2178fca,36,53),(0xa78660,39,45),(0x5865231,44,46),(0xe5a7e42,44,59),(0x390342e5,44,62),(0x1485e4ab,45,46),(0x314e03cb,45,51),(0xf5a471e,45,53),(0x8b10e70,45,61),(0x7248397,46,46),(0x173eea09,46,51),(0x2907ac54,46,54),(0x74d8f7d,46,58),(0x26dea8e4,46,59),(0x2c659828,46,61),(0x8ae2e034,46,62),(0x7503bc1,47,54),(0x88cb065,48,53),(0x43071dc3,48,59),(0x25475619,48,62),(0x3841d52,50,61),(0x1f2c7201,51,56),(0x41f54807,51,61),(0x34a39caf,51,62),(0x1cbefa3f,53,54),(0x4f2a81b,53,56),(0x7ae90e0,53,59),(0xc142ede,53,62),(0x82a33f31,54,59),(0x6ee34136,54,62),(0x3462aadc,56,61),(0x2c65e859,56,62),(0x1d70d7e0,57,62),(0x12a8d2b,58,58),(0x35c7243a,58,59),(0x180653d4,58,62),(0x5ae90d2,59,61),(0x2d1dc0f,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2609c9e,![4,1,1,0,4,0,-2,0,-1,-3,-3,1,3]),(0x52205,![21,-24,-22,14,16,7,-40,-14,11,10,25,-27,-15]),(0xccba8,![5,-32,-40,22,-7,4,10,35,-40,27,-14,9,17]),(0x70b919,![3,2,-1,2,-3,0,1,2,-2,-3,-2,4,2]),(0xcc41c,![34,26,0,26,40,-10,-21,-16,16,7,-35,-17,19]),(0x66fb1,![6,26,5,23,-22,1,-25,-7,25,-4,22,5,-40]),(0x40f06de,![1,-3,0,2,0,-4,0,1,1,1,1,2,0]),(0x50dc5,![13,-1,1,12,-2,-1,-8,16,-17,-3,-14,40,12]),(0xcfd01,![15,12,-8,-9,26,8,1,-2,-2,9,-40,-19,19]),(0x2217f,![15,-8,-5,13,9,5,-40,-2,13,25,0,-1,-24]),(0xafae3,![4,39,9,-4,-11,40,-7,1,-18,-20,-4,-2,-31])]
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
theorem conclusion : AffineWireTree.Solves t13389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13389

namespace W113Vega13.C00.N13396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xda41307ffc5f21011b52624,0x1001010120100,[.raw 2 0x1f777df 14 0x13d0201420130012e022302010a]⟩,⟨2,0xb466d87216d7b7801b2af6a,0x110101011002,[.raw 2 0x35ddd7f 12 0x1420130012e022308013102]⟩,⟨2,0x1d0b720ff5b51d8379b69850,0x1001010100112,[.raw 2 0x1f777d7 12 0x1310201420130012e022308]⟩,⟨2,0x937828e80355098289b3314,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e0222040133020104]⟩,⟨2,0xb06869b51c85d8503d2ef1e,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0x11dee0fc9f0cfc69515b000,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,0xa2f7e9785209f958bd4a98a,0x1001010100211,[.raw 2 0x1f777f5 8 0x131020140020304]⟩,⟨2,0xed70c9c7f83870d189ed93a,0x1001010120011,[.raw 2 0x1f777f5 12 0x13e02220201060140020304]⟩,⟨2,0x1a43aebc8140b38058ffa084,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x2b9a7b28faf40fc2346688c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x14b6d8e59628c32023767b5a,0x110101011200,[.raw 2 0x35ddd7f 8 0x140020304013102]⟩,⟨2,0x99df5c9ab5906f97c836c14,0x120100111100,[.raw 2 0x37df55f 10 0x1400222020306012b02]⟩,⟨2,0xa782d1ab04236215461ffe0,0x110101020100,[.raw 2 0x35ddfdf 8 0x140020134020104]⟩,⟨2,0x7f6a1c978894976f6d0cb5a,0x10101010201,[.raw 2 0x3ddddfd 10 0x1400135013006013f02]⟩,⟨2,0x6779ae12e5d164f4f56362,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x17ecb76a2a54c48578bd5576,0x101201010001,[.raw 2 0x377ddfd 19 0x14202053a0530052e021a0219021404100f0f]⟩,⟨2,0x1ae6f6c1515246afd5907da,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x5b9667a546840cb2ae7f30,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040140020304]⟩,⟨2,0x19451309e3f62a53419ad12,0x1010010201111,[.raw 2 0x1df7f55 29 0x1310130012e022308024202410140013f013b0138012e022302220313]⟩,⟨2,0x2f29051b9d7254bca75d93a,0x1010210101100,[.raw 2 0x1df775f 31 0x53c143b143a05380a340a300f2e052b061604140210080f3c190142020104]⟩,⟨2,0x2d96861bb3456de59d0d1c0,0x1010010101112,[.raw 2 0x1df7757 12 0x1310130012e022308014202]⟩,⟨2,0x180363d5ca3cc6c627d40c,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x14101390135012e0209012d020304]⟩,⟨2,0x3ef2d48f4d44584cb28dc74,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2ca38708263c27b80d3c95c,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b020404]⟩,⟨2,0x273c71f9d64b4cc2bfe3750,0x10121010001,[.raw 2 0x3ddddfd 23 0x1410140023e01380230012e0224022302220213013f02]⟩,⟨2,0xd6e68366d9ecf4231dacf0,0x110012001111,[.raw 2 0x35f7f55 15 0x12d020304014101390135012e0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13396.length) := [(0xb151f7d0f5c7518229a245a,3,40),(0xa312f8d6aa5d8de8e4ebc6a,13,46),(0x1aa6d05e418d52ba72c50bfa,13,53),(0x12a404682cb0067105aed7fc,13,55),(0xf070c93b873e0938f56df02,13,63),(0x893dc688cf22531688b297c,14,14),(0x3f5839c9c38c97ccbdf57a00,14,45),(0x2896bcb976986446e763ee86,15,59),(0x12983a3a4869f47a37f94f62,15,63),(0x1259ee39ca57468981833b76,16,63),(0x9aece3df989f91d8d993c98,18,29),(0x2f31da295a85dbab2c7054de,18,61),(0xa947ccd3951e281472403a,19,63),(0x2e281627fb52ba9c1944c8a,19,64),(0x194efc49210c0962a4edc66,20,39),(0x7f5375b80691ca88ba30682,20,56),(0x3643320fa07e3d5737a523a0,21,60),(0x6860e8baff68cfcf9a9670,22,39),(0x3240ed9094836927cfcd7b3e,22,56),(0x2ca58ffd2f95a15ce36334d0,24,59),(0xb2ea2db2e059a9f7a727c80,24,65),(0x7ec93fc5753f82cee691638,25,61),(0x1cadf8cd6f1405dedc6e630e,26,53),(0x40a7939f7160f540ec56d028,26,63),(0x1e067b9425bb270f15fa536,27,58),(0xd598140657daf77832f6cfe,28,56),(0x1dfd709038f186daa2ac46a4,28,66),(0x15606f2eb45f2187487b8da,29,39),(0xdad7d8e323c37f64aa4a2ba,29,51),(0x43add7e249ad210a474f9f7e,29,55),(0x129844ebdebeb4742682da6c,29,56),(0x215bbdc225a6493927a76436,29,65),(0x7f301954cd335f304d7545e,29,66),(0x81e8639e3b04c641a1f4e5c,30,60),(0x87b4e6ca2299a28eb83c72e,31,60),(0x3b5c5683c0308eadbde89e8,32,60),(0x2682488be1198b2186c52d44,32,64),(0x94b9d80d06756067269f71c4,33,46),(0x31f9911240ae431a7a5eaab6,33,60),(0x2803f06ead84772daa2469c,34,39),(0x1ee35a6e3c4fc5644b661d60,35,38),(0x91513c5abf27d35540b3fdc,35,42),(0x1161b12fe229126df836029,38,46),(0xccb2bd1b813c05a7c3a98d6,38,60),(0x222f4aea1af8e9096e73389,38,63),(0x64da4c4da5e4b80f29336b8,38,65),(0x24bfa499319fa025440b831,39,43),(0x9678a6def134a506a518126,39,46),(0x415f0ae12c5b15db2d7481f,39,48),(0x1e04b3e3320b457b978a1d9,39,56),(0x1150853d4fd375fd77badb,39,61),(0x6e91b39859dc452b29300b8,40,46),(0x485ead85aceffc2d584f07b,40,55),(0x30e8f88e5488bb86aede7d3,40,56),(0x18232a5a9a5bb37b23f40e9,40,65),(0x15907314b5b349f6a8f9e55,40,66),(0xc6932ab9abb61f0b8cf922,41,55),(0x287bb33475ed98191304f7f,41,63),(0x1e0df9830e1dc10af758fb0,41,66),(0x473e22b766a8e371b742dc6,42,60),(0x12a44f3541d4e1a2025e33a,42,63),(0xaebc9b5eff3081ed320e876,46,46),(0x65836cf36da097e8e8cbd98,47,55),(0xbea2148611018190c3e3d8,56,56),(0x1216c35fa92385acd82352d0,58,58),(0x13bdf6dfba1851110b40f361,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13396

namespace W113Vega13.C00.N13397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x82d6ee0cc16f734a92,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e0222040133020104]⟩,⟨2,0x14a0f509d4b4e1c267e,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0x66a0760292bf8a06b8,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x3e04e1e0f2074db9ee,0x110101001112,[.raw 2 0x35ddf57 10 0x133020104013e022204]⟩,⟨2,0x753538b9c56468a440,0x110101020100,[.raw 2 0x35ddfdf 8 0x140020134020104]⟩,⟨2,0x110955672af7f8c387a,0x1001010120001,[.raw 2 0x1f777fd 12 0x13e02220401400203020106]⟩,⟨2,0xeb69f9da13196986b6,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020140020104]⟩,⟨2,0x2227b96c8b116ff0252,0x1001010100211,[.raw 2 0x1f777f5 8 0x131020140020304]⟩,⟨2,0x21a81611d6b19da0b9c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404013202]⟩,⟨2,0x19fb9d2ed47a8dd705a,0x110101011200,[.raw 2 0x35ddd7f 8 0x140020304013102]⟩,⟨2,0xafbe0037f2fe272ba8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2abe566ce287fffdd0,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x10319f8223817c1a08,0x1000102111100,[.raw 2 0x1fdf55f 25 0xa420a410a40053f193b05371435052e082102111e15013202]⟩,⟨2,0x76b798df1852a7b912,0x10101010201,[.raw 2 0x3ddddfd 10 0x1400135013006013f02]⟩,⟨2,0xa2a1f5458a5709b99c,0x101101210001,[.raw 2 0x375ddfd 25 0x5410a3805340531052f0f2c0a22021f041d04121915014202]⟩,⟨2,0xa62b1b2794844d5d42,0x121101010001,[.raw 2 0x375ddfd 19 0x540193d05381933052f0128161d3c0f014202]⟩,⟨2,0x1d909c8fda82110b162,0x1020010101110,[.raw 2 0x1ff7757 19 0x142020540193d05381933052f0128161d3c0f]⟩,⟨2,0x45aa8273d812328c3e,0x111012000011,[.raw 2 0x3577ff5 25 0x132020a420a410a40053f193b05371435052e082102111e15]⟩,⟨2,0xcb4fd45e3cf7376e2c,0x110012000111,[.raw 2 0x35f7fd5 17 0x12d020141013f013a0137012f012e020d]⟩,⟨2,0x10fca5381a15094794,0x110012001111,[.raw 2 0x35f7f55 15 0x12d020304014101390135012e0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13397.length) := [(0x47223625a353afc7fe,3,38),(0x5c6ad64eb55f7dbc38,3,41),(0x2f3c28a7d770e43324e,13,53),(0x3907b9a09a1c4e97cf8,14,63),(0x133c518f3d5136fb1ae,15,46),(0x5455675526ed2758790,15,59),(0x2709328d5942f50f632,15,63),(0x490fbef4d8764d62c2,16,53),(0x8428b0a1d27718db4a,17,46),(0x27bda4d05234af791e,17,63),(0xdbc915216b97e4ed8a,18,63),(0x1478b423a5bd50a7a9a,21,60),(0x2e73c9c7aaf32c67b44,21,63),(0x3353dae8f440f18de5c,22,56),(0x3a5228d1a0233f9dc36,22,60),(0x2bae5039fe215eb9924,22,66),(0x11608013a1205f8ad88,23,60),(0x15446b7bf6299020b84,24,35),(0x74a912492945ef0be,24,46),(0x1b4733057f4d1d4540,24,59),(0x3c3e1ac10e3d63ae2c2,24,65),(0x6555e7225dfab921936,25,46),(0x39a02940edd1ffc5be,25,56),(0x165d395318356b6c4ea,25,60),(0x41552c3733a80205d8e,26,46),(0x4e573bea8a4e226ff6,26,56),(0x17e1d100f1ab51228d0,26,60),(0x11cd1580275a17fc24e,28,56),(0xfe506bf2f423097e6c,29,55),(0x47d754b9446164b0e,29,58),(0xf16c84546236d70c42,29,65),(0x3db1106990aee4a1eaa,30,56),(0x23d4a17899c093661fc,30,60),(0x4713b41491d3df3db18,32,35),(0xd745779ed768a9166b2,32,46),(0x3a5108ffa61a60ef1a0,32,60),(0xcbc14a693851030582,32,63),(0x69fd71444cfc0514fbc,32,65),(0x38e08e0f8571b4f7d34,33,46),(0x42f943e66c0b8b8674,33,60),(0x22fe9cfa5b006335f008,34,54),(0xae8f17dbe130b38f74,34,55),(0x13ded47ba0fd2e0cd28,35,56),(0x3f30c3115e2af959d64,35,61),(0x186fabd1d96f8b6af7,39,60),(0x87afd350ebb6ead1c7,39,66),(0x4869844543d6c1b809,40,59),(0x2526a81e159a912b5a,40,63),(0x655e035f5effaa552,42,63),(0x4fe6bf6c24badc90a8d,43,43),(0x15930c0bc9da5251c0,44,46),(0x475dc04146dffffb7b7,45,51),(0x3f0040330758ce9ec56,46,46),(0x5bb54e767a9e4a079cf,47,54),(0x16c0dd92da03b2b56f3,47,55),(0x63b10a4b19952b3cc4b,47,65),(0x15e87066cc8aaa7fc7f,47,66),(0x4aadcf09157a0193da3,48,51),(0x7baa569a90ac1de0c01,50,53),(0x6331dd535a717de32bf,51,64),(0x2d5614fbd68c1d92cac,51,66),(0x22b0e935006f8bed8f9,52,52),(0x77a7fe6dd1ffa5afc96,52,55),(0x88f29ebe4633ef7f5c5,52,56),(0x35436e64240d048ddd5,55,60),(0x7cf8cb4bf7486acad14,56,56),(0x399328a0938fe0712e3,56,58),(0x557bd53c746161c214a,56,65),(0xd886b0699bdae0ba3d,58,58),(0x2ba59ec8497082fc219,58,64),(0x5d32a10b2a12f231397,61,65),(0x22b9ada2799c947cfe3,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13397

namespace W113Vega13.C00.N13398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb3f6a0f,0x1001010120001,[.raw 2 0x1f777fd 12 0x13e02220401400203020106]⟩,⟨2,0x1342048,0x1001010121001,[.raw 2 0x1f7777d 8 0x134020140020104]⟩,⟨2,0x47803c8,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x4ce8aa0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x6c86d27,0x1001010100211,[.raw 2 0x1f777f5 8 0x131020140020304]⟩,⟨2,0x5323776,0x1001010101211,[.raw 2 0x1f77775 10 0x13f0135013006014002]⟩,⟨2,0xe04254,0x110101011200,[.raw 2 0x35ddd7f 8 0x140020304013102]⟩,⟨2,0xc54655b,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x267a922,0x1000210100100,[.raw 2 0x1ff77df 17 0x13c02012801270a21181d0a1a46033c0d]⟩,⟨2,0x152cf73,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x964927,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,0x860a338,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13398.length) := [(33660,0,0),(66353,0,1),(66642,0,2),(66443,0,3),(66761,0,4),(65522,0,5),(65853,0,6),(66717,0,7),(65898,0,8),(65645,0,9),(66746,0,10),(66731,0,11),(67818,0,12),(33757,1,1),(66429,1,2),(66464,1,3),(65608,1,4),(66409,1,5),(67212,1,6),(66686,1,7),(66527,1,8),(66886,1,9),(66915,1,10),(64972,1,11),(66633,1,12),(0x2c37dca9,1,53),(0xae57770a,1,58),(0xa6775962,1,65),(33802,2,2),(66465,2,3),(66031,2,4),(66182,2,5),(67345,2,6),(65865,2,7),(66362,2,8),(66381,2,9),(66192,2,10),(66535,2,11),(66506,2,12),(33232,3,3),(66472,3,4),(66467,3,5),(66456,3,6),(66474,3,7),(66439,3,8),(66456,3,9),(66457,3,10),(66470,3,11),(66475,3,12),(0x397ea26c,3,46),(0x1c2f3124,3,65),(33732,4,4),(66311,4,5),(65210,4,6),(66636,4,7),(66245,4,8),(65862,4,9),(66347,4,10),(67714,4,11),(66833,4,12),(0x408fec25,4,53),(33623,5,5),(66959,5,6),(66251,5,7),(67030,5,8),(67129,5,9),(66194,5,10),(66503,5,11),(65358,5,12),(34117,6,6),(65888,6,7),(66937,6,8),(67272,6,9),(66309,6,10),(65296,6,11),(65391,6,12),(33485,7,7),(66247,7,8),(66298,7,9),(66831,7,10),(66188,7,11),(67059,7,12),(33496,8,8),(67193,8,9),(66158,8,10),(66327,8,11),(65436,8,12),(33705,9,9),(66283,9,10),(65760,9,11),(65313,9,12),(33481,10,10),(65857,10,11),(67090,10,12),(34229,11,11),(66409,11,12),(34137,12,12),(0x135ca109,13,53),(0x177b3c0,13,63),(0x49e921,17,63),(0x8b05b9d,19,63),(0x142e898c,21,63),(0x22e70da,22,56),(0x50199a6,22,63),(0xc287885,24,53),(0xe1dc28,24,59),(0xdbf662,24,60),(0x130dd66a,25,56),(0x1b500866,25,63),(0x11677f44,26,63),(0xce2efad,28,63),(0x1a00bcfc,29,53),(0x46a75ba7,29,55),(0x609d3bd0,29,58),(0x9f99cb,29,62),(0x32fb5f67,29,63),(0x68da2b4,32,46),(0x96d8e4e,32,63),(0x5ae4f23,33,46),(0x1360769a8,35,46),(0x85335396,35,55),(0x5987e302,35,56),(0x17d02e7b1,35,58),(0x81471ce4,35,61),(0x85770746,35,62),(0xba21974a,35,63),(0x22a7fa95,43,56),(0x14d061f2,44,46),(0x991a58,44,58),(0xbb2f2d8,46,46),(0x9bcc3b,46,51),(0xd333edb,46,53),(0x60bdd9,46,55),(0x6cfab128,46,59),(0x31c92589,46,64),(0x3c61a28,46,65),(0x5c5aedce,48,53),(0x17dcd5a3,48,56),(0x448f02a,50,62),(0x565d1129,50,65),(0x27387c0,51,55),(0x20e1fddc,51,58),(0x164e70a,51,62),(0x10d072d7,52,53),(0x69261b8,52,56),(0x4afda91,53,55),(0x376a60ee,53,62),(0x9017da,53,65),(0x7bbc5df,54,56),(0xabdc5db9,54,59),(0x31669f81,55,59),(0xb9d03f4,55,65),(0x15c0f1b,56,56),(0x6385de3d,56,59),(0x14c1ea3c,56,60),(0x8bc621cf,58,59),(0x7d19027,58,60),(0x8085f5ae,59,59),(0x111d79f5,59,61),(0x31fb4175,59,64),(0x83981f4,59,65),(0xed51bf,60,62),(0xe210f62,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c025,![23,-10,40,0,-4,-22,14,-14,-17,-23,-6,16,22]),(0xa76ba,![16,21,22,0,-21,-28,23,0,-15,-12,15,-24,40]),(0x4058b,![29,-29,35,0,16,7,-24,-14,-40,-40,7,29,0]),(0x1b51a,![10,17,-40,0,9,1,-34,32,-20,-14,30,-23,23]),(0x5e70b,![27,30,-16,0,-8,-25,-21,23,4,14,9,-40,24]),(0x26cdc,![24,-25,-4,0,31,-20,-40,6,-16,-29,-1,38,32]),(0x74050,![6,-1,-21,0,14,31,-37,13,-4,4,-1,-7,-40])]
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
theorem conclusion : AffineWireTree.Solves t13398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13398

namespace W113Vega13.C00.N13399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x601b19b11970e584a0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e0222040133020104]⟩,⟨2,0x3461c2626133f94e74,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0x1144fdd90a73a521848,0x1001010101012,[.raw 2 0x1f77777 27 0x140020f3d0f3c0a380a350a33052e052d0a220c21061d020f1e17]⟩,⟨2,0x285ba4fc7cf65abcb0c,0x1001010201011,[.raw 2 0x1f77f75 35 0x1400202933d02de3a02de2c042a0b2902de236e2101dc20018c1d018c0f460e09e217]⟩,⟨2,0x153a970a64828172ba8,0x110101210100,[.raw 2 0x35ddddf 35 0x2933d02de3a02de2c042a0b2902de236e2101dc20018c1d018c0f460e09e217014002]⟩,⟨2,0x1cb65d53b5222407c18,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1419e98daa107300f5c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x87d9cd5f15aea3b680,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x9de385e621c22de0cc,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x29c4cab8f42fc7bd3c,0x111201010001,[.raw 2 0x357ddfd 30 0x53e5a3d053c14385a330f2f052e03280420501d020f01cd17013b020104]⟩,⟨2,0x6d716429f64049754c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x491e68c88b39218164,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013b02]⟩,⟨2,0xc03fbfe1ffd281b360,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3be76521e5f22b11f0,0x10101210001,[.raw 2 0x3ddddfd 25 0xa3e143a0f340530052e1e241e230a220221081d1915013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13399.length) := [(0x3876f506eb295379ec4,13,64),(0x21dc1404b280ad2a458,14,14),(0x935f32dc7b45f6d7f0,14,45),(0x58cd8ab635723a3aa4,14,60),(0x1b5437dad914a43e1ac,15,46),(0x6ce0db1cdad82b4410,15,60),(0x85ab8fc29ef5c1f83c,15,63),(0xb3192e9d0e7c343be0,15,64),(0x52ae5c5ec447ee84b0,16,63),(0x15615169c302e4b618c,17,29),(0x1fe2013084404d0c540,17,35),(0x15ac62e60257db4750,17,44),(0x1bdfcb3c55434d27a4,17,46),(0x348d49ff89d7c8660,17,60),(0xb104f1a36edda4c06c,18,61),(0xd7b139eb968200df94,21,64),(0xd4c831b6847b9315b8,22,56),(0x4fb346e7f79c07ff1fa,22,60),(0x15ac62e60257db4750,22,62),(0xf934e16f18e10e529e,24,44),(0x1a9472ee06d8e0ef52c,24,58),(0x13d59e0db3968f530c0,24,61),(0x2637dd41efc141100e4,25,46),(0x1c5c866df285054911c,25,56),(0xd10472e328f46bb8ec,25,58),(0x7d10ed36638770a048,25,61),(0xcbaecfab8835aeb8f8,25,63),(0x2cec4b8a7b7a273111c,25,64),(0xbe4b7e0782593a00aa,26,60),(0x32f368ddd1429b96cf0,26,64),(0x230b1019af7af86f4b0,29,29),(0x2122be54eeaea5c408,29,33),(0x4d98a2febb7b69452ae,29,44),(0x2b911c5e8a1e55238cc,29,51),(0x4a860639b672573d050,29,58),(0x17021c4c58342ad2f40,29,61),(0x2c3e465ec6ae72b937e,29,62),(0x2f78126545df4a5fb3e,29,63),(0x9f74d60f5917862774,30,56),(0x17ee5b94ba0498593b0,30,58),(0x34e532657420bba0f8,30,63),(0xd939a48d95d4af8f02,31,46),(0xbb8f1c5bd2e28d672e,31,60),(0x10d7b2a60ee8681b918,31,64),(0xa2d1e8c6b569799e52c,32,46),(0x3b6b274fa656d4cb374,32,54),(0x72022e4800145c1a300,32,56),(0x3b9cdc46506f1a47dcc,32,58),(0x358ea0079e4a38efc7c,32,63),(0x135f6fb41762c1996c,33,46),(0x780ca96289f18b7bc4,33,51),(0x1aefd4636ce8057584,33,56),(0x28e66e11b7a6df7a55e,33,60),(0x2729dc6e7c5d0a4374,33,63),(0x727079d584b5b1e2608,34,51),(0x31b7f84e9edacd9618,35,38),(0x7a67c37df2317c264,35,39),(0x2975b5b770cbfb60e20,36,63),(0xb911075e8d6679b548,38,60),(0x39597fd63a3b9a2ad2,38,64),(0xc9d74f74848292a60,39,58),(0x483a68f73cd0f3049a,44,47),(0x11807554c9530c5f436,44,58),(0x60c336cd18aa45edefb,44,61),(0x30c0f446c194c337a1e,44,63),(0x93a076789be19af9381,45,46),(0x1c468361320c2042f9a,45,51),(0x6e68743d8c89cbb6bc4,45,56),(0x29e3cabd5b82d9ac786,46,46),(0x41357269a7c305eec7e,46,55),(0x3434e1a9e2b66bcd7fa,46,59),(0x5329b886b785d812224,47,62),(0x11f403317ad80f585b0,48,51),(0x15aa8e3ecfe4d792964,48,64),(0x34adc3b2545ec838936,52,61),(0x3520e34b42c5794931c,56,58),(0xc29589c9305c08a808,58,58),(0x4e96645037731840fae,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13399

namespace W113Vega13.C00.N13400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,97784,0x110101020001,[.raw 2 0x35ddffd 10 0x13f020b040136020104]⟩,⟨2,0x1b85f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,4266,0x1001210101100,[.raw 2 0x1f7775f 12 0x139020304013f020b020106]⟩,⟨2,0x25738,0x110101010002,[.raw 2 0x35dddff 10 0x13f020b040131020304]⟩,⟨2,68449,0x110101011002,[.raw 2 0x35ddd7f 10 0x13f020b020306013102]⟩,⟨2,64123,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2bfba,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013f020b020306]⟩,⟨2,0x188d7,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013f020b04]⟩,⟨2,0x25781,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,6258,0x111021001011,[.raw 2 0x357df75 10 0x132020304013d022404]⟩,⟨2,58789,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13400.length) := [(9899,0,0),(19086,0,1),(19540,0,2),(19145,0,3),(18480,0,4),(18798,0,5),(18799,0,6),(18584,0,7),(18715,0,8),(18023,0,9),(20010,0,10),(19117,0,11),(20032,0,12),(0x337c71,1,1),(0x19ab2d,1,2),(19111,1,3),(18973,1,4),(19056,1,5),(19083,1,6),(19066,1,7),(19072,1,8),(19018,1,9),(19206,1,10),(19071,1,11),(19139,1,12),(0x158243,1,14),(0x123f71,1,17),(0x74fdb,1,22),(0x88d8e,1,33),(0x9e352,1,46),(0x3ba01e,1,54),(0xbbc76,1,58),(0x19f383,1,61),(9627,2,2),(19055,2,3),(18664,2,4),(18831,2,5),(19027,2,6),(18728,2,7),(18878,2,8),(18467,2,9),(19778,2,10),(19033,2,11),(19524,2,12),(9529,3,3),(19089,3,4),(19018,3,5),(19096,3,6),(19055,3,7),(19073,3,8),(19088,3,9),(19123,3,10),(19080,3,11),(19035,3,12),(0x88b1a,3,15),(0x1a5da,3,22),(0x1178d7,3,45),(0x29fdad,3,54),(0x6dd23,3,55),(9829,4,4),(19518,4,5),(19249,4,6),(19416,4,7),(19413,4,8),(19975,4,9),(18186,4,10),(18967,4,11),(18360,4,12),(9580,5,5),(19187,5,6),(19322,5,7),(19222,5,8),(19582,5,9),(18542,5,10),(19133,5,11),(18571,5,12),(9561,6,6),(19273,6,7),(19226,6,8),(19362,6,9),(18771,6,10),(19108,6,11),(18873,6,12),(9668,7,7),(19379,7,8),(19773,7,9),(18542,7,10),(18983,7,11),(18476,7,12),(9621,8,8),(19619,8,9),(18545,8,10),(19162,8,11),(18638,8,12),(10282,9,9),(17721,9,10),(19022,9,11),(17863,9,12),(10187,10,10),(19241,10,11),(20296,10,12),(9431,11,11),(19091,11,12),(33048,11,22),(0x13183e,11,35),(0xf1088,11,43),(61839,11,46),(0x1131ef,11,54),(0x8a96c,11,58),(10013,12,12),(64439,14,14),(0x1ece7a,14,35),(0x49158,14,45),(0x18b84,14,46),(84236,14,51),(69592,16,46),(0x18fff,17,35),(9342,18,39),(19489,19,46),(0x4167f,22,35),(5562,22,44),(0x343af,22,50),(0xdfce8,22,59),(1309,25,39),(1683,26,39),(1579,27,39),(1949,29,29),(227,29,39),(0x71f0e,29,46),(0x186fc,29,53),(0x21b18,29,60),(0x194f0,32,59),(0x26657,32,60),(0x528d8,33,59),(0x6edc7,33,60),(10500,34,39),(0xe626e,34,44),(0x87ee7,34,60),(0x2a725e,35,35),(0x1cc0dd,35,47),(0x31e9b,35,51),(0x51d3c,35,56),(0x145953,35,59),(0x6ee8a,36,46),(11961,39,44),(13858,39,51),(32751,39,56),(23913,39,58),(48131,39,60),(3200,39,63),(0x3fbce,43,56),(42813,44,47),(0x50f4a,46,46),(0x9878e,46,47),(0xa12d1,46,50),(0x811e0,46,51),(0x1b6b30,46,59),(0x62269,47,56),(0xb5aa9,48,60),(0x54c04,50,58),(38883,51,56),(0x34257,53,56),(0x1ac1ef,53,61),(0x3ec29,53,62),(0x23e10,56,59),(0x28c43d,59,61),(0x173ede,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(402,![29,2,17,0,-24,-15,-8,-18,-15,-40,38,2,33]),(755,![1,-3,-22,0,-16,15,12,-19,15,3,21,-40,-12])]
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
theorem conclusion : AffineWireTree.Solves t13400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13400

namespace W113Vega13.C00.N13402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3be5c,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x1f8af,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020133020104]⟩,⟨2,0x253ff,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1d8dc,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b020132020404]⟩,⟨2,0x2fb1a,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13402503e0a3c233a0f2e142d1e2c012702210a1d121902130a0e6919]⟩,⟨2,0x26341,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13402.length) := [(11155,0,0),(23177,0,1),(23008,0,2),(22942,0,3),(23799,0,4),(23163,0,5),(22714,0,6),(23145,0,7),(23250,0,8),(23738,0,9),(23351,0,10),(22793,0,11),(22847,0,12),(11362,1,1),(22984,1,2),(23362,1,3),(23330,1,4),(23107,1,5),(22799,1,6),(23109,1,7),(23417,1,8),(23399,1,9),(23110,1,10),(22850,1,11),(22767,1,12),(0x16d29b,1,29),(0x23cf9d,1,56),(0x294f39,1,58),(0x1c81c7,1,59),(0x9b697,1,63),(11538,2,2),(23172,2,3),(23267,2,4),(23131,2,5),(22936,2,6),(23137,2,7),(23234,2,8),(23296,2,9),(23151,2,10),(22997,2,11),(22965,2,12),(11436,3,3),(23177,3,4),(23135,3,5),(23200,3,6),(23129,3,7),(22924,3,8),(23036,3,9),(23183,3,10),(23237,3,11),(23289,3,12),(0x203ed3,3,44),(0x4a958,3,45),(0x327a06,3,46),(0x35eeab,3,60),(11254,4,4),(23106,4,5),(23691,4,6),(23034,4,7),(22843,4,8),(22451,4,9),(22870,4,10),(23494,4,11),(23538,4,12),(0x1c09e2,4,53),(0x21123,4,58),(0xb1331,4,63),(11555,5,5),(23125,5,6),(23134,5,7),(23117,5,8),(23111,5,9),(23106,5,10),(23134,5,11),(23126,5,12),(11242,6,6),(23139,6,7),(23462,6,8),(23726,6,9),(23321,6,10),(22747,6,11),(22707,6,12),(0x4a344,6,62),(11569,7,7),(23125,7,8),(23115,7,9),(23120,7,10),(23140,7,11),(23142,7,12),(0x1b5750,7,63),(11410,8,8),(22754,8,9),(23085,8,10),(23405,8,11),(23473,8,12),(11201,9,9),(22921,9,10),(23571,9,11),(23651,9,12),(47953,9,46),(11512,10,10),(23218,10,11),(23192,10,12),(11407,11,11),(22754,11,12),(0x39841,11,63),(11329,12,12),(26018,14,59),(22700,15,62),(0x201c5,16,63),(0x1a4d6,17,46),(0x208c6,17,62),(68826,19,46),(0x1da63,20,46),(0x19969,20,60),(0x25e98,21,62),(69961,22,46),(0x2781b,23,46),(0x1d77a,24,46),(0x6c273,24,63),(0x483e1,26,62),(852,28,60),(43507,28,62),(44098,29,44),(0x8e733,29,53),(0xd572e,29,58),(0x86100,29,63),(0x1e42d,30,62),(0x1a343,30,63),(4353,32,53),(0x24dd3,32,62),(68349,33,46),(94583,33,55),(0x828fd,33,62),(92165,33,63),(0xac496,34,58),(0x26f5ca,35,43),(0xf3eb0,35,47),(0x370f28,35,55),(0x3f4547,35,62),(0x62021,36,58),(19725,39,56),(29467,39,60),(44229,43,43),(0x2cbc5,43,56),(0xf54fc,44,53),(0xba249,44,58),(0x119e98,44,62),(57421,46,47),(0x44954,46,51),(0xab9e3,46,58),(0xba364,48,53),(0x969ec,48,60),(17707,50,56),(0xe69c1,50,58),(0x118524,51,56),(0x2de60,52,53),(0x5edb6,53,54),(0x43b03,53,56),(0x1a4a6d,53,61),(84694,54,59),(0x6fbec,54,60),(0x249f5c,54,62),(0x73de0,55,60),(59876,56,60),(0x1e7aa9,58,59),(0x9713c,58,60),(0x4e217,59,61),(0xa4128,60,63),(0xcfad2,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(689,![40,-1,1,0,-11,-4,-15,-4,-7,-24,3,17,22]),(36751,![0,1,1,0,-1,0,4,0,0,-2,-3,2,-1]),(10911,![0,3,-1,0,-2,-4,0,2,1,3,1,2,0]),(80419,![3,2,1,-1,-4,0,4,0,-2,-4,-1,2,3]),(434,![29,19,11,-5,-38,-1,38,-1,-21,-40,-11,25,28]),(1417,![40,-34,-4,35,-19,-2,-1,-2,22,-4,-15,-9,-20])]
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
theorem conclusion : AffineWireTree.Solves t13402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13402

namespace W113Vega13.C00.N13403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,30026,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x19b7f,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d0224040132020304]⟩,⟨2,0x2cc74,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x31bf9,0x110101020011,[.raw 2 0x35ddff5 8 0x13f020b04013602]⟩,⟨2,54425,0x110101021011,[.raw 2 0x35ddf75 10 0x13f020b020306013d02]⟩,⟨2,48028,0x1001210101100,[.raw 2 0x1f7775f 10 0x139020304013f020b04]⟩,⟨2,68109,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02013f020b020306]⟩,⟨2,0x23701,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f020b04]⟩,⟨2,25601,0x110201011011,[.raw 2 0x35fdd75 10 0x13f020b020306013902]⟩,⟨2,55419,0x1001010211001,[.raw 2 0x1f77d7d 33 0x134020f3f018c3e0a3c3c3a142e232d3c2c02270c1d1a190613120e020d01be1b]⟩,⟨2,311,0x10110200100,[.raw 2 0x3dd7fdf 20 0x13f013e013c013801360a0135020b0203020108]⟩,⟨2,80405,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13403.length) := [(5672,0,0),(11752,0,1),(11429,0,2),(11831,0,3),(12214,0,4),(12070,0,5),(11853,0,6),(12134,0,7),(12075,0,8),(12246,0,9),(11903,0,10),(11626,0,11),(11276,0,12),(5941,1,1),(11811,1,2),(11893,1,3),(11904,1,4),(11930,1,5),(11925,1,6),(11920,1,7),(11923,1,8),(11932,1,9),(11869,1,10),(11822,1,11),(11786,1,12),(0x1cf50,1,14),(0x10cdce,1,43),(0xb6f15,1,53),(5796,2,2),(11936,2,3),(12113,2,4),(12059,2,5),(11798,2,6),(12021,2,7),(12060,2,8),(12117,2,9),(11908,2,10),(11699,2,11),(11435,2,12),(31729,2,59),(0xbff9c,2,60),(5971,3,3),(11847,3,4),(11904,3,5),(11858,3,6),(11883,3,7),(11913,3,8),(11841,3,9),(11882,3,10),(11891,3,11),(11871,3,12),(5844,4,4),(11743,4,5),(11905,4,6),(11772,4,7),(11764,4,8),(11720,4,9),(11893,4,10),(12044,4,11),(12224,4,12),(5902,5,5),(11895,5,6),(11804,5,7),(11809,5,8),(11764,5,9),(11869,5,10),(11974,5,11),(12131,5,12),(5976,6,6),(11877,6,7),(11898,6,8),(11893,6,9),(11890,6,10),(11857,6,11),(11821,6,12),(5905,7,7),(11781,7,8),(11756,7,9),(11863,7,10),(11952,7,11),(12124,7,12),(0x16b361,7,53),(5905,8,8),(11753,8,9),(11860,8,10),(11967,8,11),(12108,8,12),(5837,9,9),(11847,9,10),(12008,9,11),(12234,9,12),(0x264066,9,60),(5931,10,10),(11893,10,11),(11881,10,12),(5885,11,11),(11586,11,12),(0x413a18,11,35),(13634,11,39),(0xcd61b,11,58),(5653,12,12),(0x6328f9,12,35),(0x510ee,12,46),(38266,13,60),(0x117eb3,14,35),(18603,14,39),(0x22e4d,14,55),(0x2610e,15,46),(0x3bad6,15,55),(24259,15,59),(0xb8a20,18,54),(37623,18,56),(0x3a130,19,46),(66801,19,56),(0x1eb59,19,62),(0x270d2,20,60),(68160,21,46),(1924,21,55),(0xbf738,22,35),(0x39933,22,55),(0x3af12,22,60),(0x24d9e,23,62),(0x54deb,24,53),(0x1f755,24,55),(0x9edef,24,60),(0x1b259,25,46),(0x24e1c,25,62),(0x9db18,26,35),(74443,26,60),(0x1f671,27,56),(30378,27,60),(15761,28,59),(0x2a5e8,28,62),(0x54128,29,46),(0x9783b,29,53),(0xb88a1,29,61),(0x81ceb,29,62),(69564,30,56),(88760,30,60),(0x6056e,30,62),(0x233d0,31,56),(46897,31,60),(0x2217a,32,46),(0xc7a9e,32,59),(0x3c9d6,32,62),(0x1e780,33,46),(0x4a345,33,60),(0x76983,33,62),(0x6aa29,35,51),(5963,38,59),(29601,39,56),(50627,41,62),(0x24388,43,45),(0x2124c,43,50),(0xb73d7,43,51),(0x1c0c04,44,53),(0x6439e,44,54),(0x9bd02,46,47),(0xad654,46,63),(0x220aad,50,53),(0x21b8c,50,56),(70583,51,58),(0x102c39,52,53),(0x21722b,53,63),(0x2e4988,59,61),(0x108773,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1099,![40,7,29,0,-22,-15,3,-15,-15,-23,-1,18,40]),(22310,![3,0,-2,0,0,0,-2,0,0,-3,3,-4,-1]),(19342,![1,-3,1,0,3,0,-4,0,0,1,0,2,-1]),(511,![12,-30,12,0,26,-4,-40,-4,-4,6,1,17,-7])]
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
theorem conclusion : AffineWireTree.Solves t13403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13403

namespace W113Vega13.C00.N13404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d867,0x110101002011,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x3fff2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,86035,0x110201011011,[.raw 2 0x35fdd75 8 0x13d020404013902]⟩,⟨2,84130,0x111201010001,[.raw 2 0x357ddfd 19 0x53805350533061d0218020f0f0d013b020104]⟩,⟨2,63745,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x21132,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,13768,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x27d64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,5075,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13404.length) := [(2391,0,0),(3943,0,1),(2413,0,2),(2693,0,3),(3491,0,4),(4429,0,5),(3542,0,6),(3252,0,7),(4351,0,8),(4504,0,9),(3366,0,10),(2681,0,11),(4115,0,12),(1793,1,1),(4222,1,2),(3802,1,3),(3840,1,4),(3869,1,5),(4189,1,6),(3567,1,7),(3891,1,8),(3805,1,9),(3137,1,10),(3954,1,11),(3448,1,12),(0xbf1ac,1,51),(0x134ee5,1,53),(0xe56a2,1,61),(2257,2,2),(4378,2,3),(3917,2,4),(3634,2,5),(3764,2,6),(3867,2,7),(3640,2,8),(3505,2,9),(4769,2,10),(3827,2,11),(3599,2,12),(1723,3,3),(3393,3,4),(3538,3,5),(4910,3,6),(4109,3,7),(3558,3,8),(3933,3,9),(3673,3,10),(4367,3,11),(3185,3,12),(1941,4,4),(3979,4,5),(4642,4,6),(3529,4,7),(3896,4,8),(3732,4,9),(2803,4,10),(4116,4,11),(3826,4,12),(0x345f1,4,34),(1899,5,5),(3982,5,6),(3563,5,7),(3828,5,8),(3735,5,9),(3126,5,10),(3826,5,11),(3964,5,12),(1395,6,6),(3275,6,7),(3989,6,8),(3088,6,9),(4483,6,10),(3470,6,11),(4668,6,12),(2178,7,7),(3584,7,8),(3910,7,9),(4904,7,10),(3809,7,11),(3347,7,12),(1924,8,8),(3762,8,9),(3143,8,10),(3849,8,11),(3987,8,12),(1892,9,9),(4104,9,10),(3474,9,11),(4068,9,12),(1976,10,10),(4569,10,11),(2833,10,12),(0x1f9560,10,61),(1993,11,11),(3886,11,12),(0xa8e9a,11,35),(51790,11,58),(1722,12,12),(0x5f32c,13,35),(0x8abfd,14,35),(0x56d15,14,45),(0x2a88f,14,56),(0x18b26,14,60),(0x501b7,14,61),(0xc9350,16,35),(54169,16,61),(73913,17,29),(40837,17,33),(66816,17,44),(39729,17,56),(0x30b24,19,35),(13629,20,60),(0x33ad4,21,61),(0x11e5e5,22,35),(23116,22,45),(0x7770f,22,60),(0x4334e,22,61),(0x3a07e,25,34),(0x444a3,26,34),(0x2a128,26,35),(0x267fd,26,46),(54543,26,61),(0x1b61f,28,35),(82650,29,47),(0x2327e,29,49),(0x8a85e,29,53),(0x5a848,29,54),(0x5d616,29,59),(0x11cc49,29,61),(0x4346a,30,61),(0x62d19,32,60),(0x4e24e,32,61),(0xb6d9b,33,34),(1464,33,39),(0x19b7e,33,46),(0x6b819,33,61),(0x35f943,34,44),(0x7ee8f,34,52),(0x1e5081,34,55),(0xd4e46,35,47),(0x104a21,35,48),(0x6be78,35,50),(0x11c79b,35,61),(5773,39,56),(39783,39,60),(0x8541c,44,46),(0x582f2,44,53),(0xdf815,44,58),(0x128439,45,53),(0x201f1d,45,61),(49292,46,48),(0x11deb1,46,52),(8965,46,54),(0x262da,46,55),(0x1643b1,46,59),(0x12d15b,48,60),(0xb8bbd,49,56),(0x5f1f3,51,55),(0x22af6,51,60),(0x317dc,53,53),(0xac445,53,55),(0x9be32,54,60),(0x19280,56,58),(52420,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x219a8,![1,3,0,-2,0,-1,0,0,-1,-1,0,1,4]),(69,![19,-17,28,-20,-27,-16,40,18,-16,11,-36,21,-21]),(76,![15,-7,40,-1,-21,-16,31,-2,-16,5,-5,-11,0]),(469,![33,2,18,36,7,-13,-40,14,-13,-20,11,1,23]),(867,![4,39,-32,-40,-34,-23,0,39,-24,11,24,-6,36]),(147,![40,10,-11,-14,2,10,-6,-18,10,8,-24,-21,3]),(61220,![1,4,3,-2,-2,-2,3,1,-2,1,-3,1,2]),(713,![16,-7,3,-6,-35,-19,-21,40,-19,16,32,-4,-13]),(320,![31,-6,-40,-24,-5,7,-2,-6,7,12,-10,-12,16])]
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
theorem conclusion : AffineWireTree.Solves t13404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13404

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13404 : AffineWireTree.Solves t13404 goal := N13404.conclusion
theorem solve13403 : AffineWireTree.Solves t13403 goal := N13403.conclusion
theorem solve13402 : AffineWireTree.Solves t13402 goal := N13402.conclusion
theorem solve13401 : AffineWireTree.Solves t13401 goal := AffineWireTree.combine t13401 l13401 goal solve13402 solve13403
theorem solve13400 : AffineWireTree.Solves t13400 goal := N13400.conclusion
theorem solve13399 : AffineWireTree.Solves t13399 goal := N13399.conclusion
theorem solve13398 : AffineWireTree.Solves t13398 goal := N13398.conclusion
theorem solve13397 : AffineWireTree.Solves t13397 goal := N13397.conclusion
theorem solve13396 : AffineWireTree.Solves t13396 goal := N13396.conclusion
theorem solve13395 : AffineWireTree.Solves t13395 goal := AffineWireTree.combine t13395 l13395 goal solve13396 solve13397
theorem solve13394 : AffineWireTree.Solves t13394 goal := AffineWireTree.combine t13394 l13394 goal solve13395 solve13398
theorem solve13393 : AffineWireTree.Solves t13393 goal := AffineWireTree.combine t13393 l13393 goal solve13394 solve13399
theorem solve13392 : AffineWireTree.Solves t13392 goal := AffineWireTree.combine t13392 l13392 goal solve13393 solve13400
theorem solve13391 : AffineWireTree.Solves t13391 goal := AffineWireTree.combine t13391 l13391 goal solve13392 solve13401
theorem solve13390 : AffineWireTree.Solves t13390 goal := AffineWireTree.combine t13390 l13390 goal solve13391 solve13404
theorem solve13389 : AffineWireTree.Solves t13389 goal := N13389.conclusion
theorem solve13388 : AffineWireTree.Solves t13388 goal := N13388.conclusion
theorem solve13387 : AffineWireTree.Solves t13387 goal := N13387.conclusion
theorem solve13386 : AffineWireTree.Solves t13386 goal := AffineWireTree.combine t13386 l13386 goal solve13387 solve13388
theorem solve13385 : AffineWireTree.Solves t13385 goal := N13385.conclusion
theorem solve13384 : AffineWireTree.Solves t13384 goal := AffineWireTree.combine t13384 l13384 goal solve13385 solve13386
theorem solve13383 : AffineWireTree.Solves t13383 goal := N13383.conclusion
theorem solve13382 : AffineWireTree.Solves t13382 goal := N13382.conclusion
theorem solve13381 : AffineWireTree.Solves t13381 goal := AffineWireTree.combine t13381 l13381 goal solve13382 solve13383
theorem solve13380 : AffineWireTree.Solves t13380 goal := N13380.conclusion
theorem solve13379 : AffineWireTree.Solves t13379 goal := N13379.conclusion
theorem solve13378 : AffineWireTree.Solves t13378 goal := AffineWireTree.combine t13378 l13378 goal solve13379 solve13380
theorem solve13377 : AffineWireTree.Solves t13377 goal := N13377.conclusion
theorem solve13376 : AffineWireTree.Solves t13376 goal := N13376.conclusion
theorem solve13375 : AffineWireTree.Solves t13375 goal := AffineWireTree.combine t13375 l13375 goal solve13376 solve13377
theorem solve13374 : AffineWireTree.Solves t13374 goal := AffineWireTree.combine t13374 l13374 goal solve13375 solve13378
theorem solve13373 : AffineWireTree.Solves t13373 goal := AffineWireTree.combine t13373 l13373 goal solve13374 solve13381
theorem solve13372 : AffineWireTree.Solves t13372 goal := AffineWireTree.combine t13372 l13372 goal solve13373 solve13384
theorem solve13371 : AffineWireTree.Solves t13371 goal := AffineWireTree.combine t13371 l13371 goal solve13372 solve13389
theorem solve13370 : AffineWireTree.Solves t13370 goal := N13370.conclusion
theorem solve13369 : AffineWireTree.Solves t13369 goal := AffineWireTree.combine t13369 l13369 goal solve13370 solve13371
theorem solve13368 : AffineWireTree.Solves t13368 goal := AffineWireTree.combine t13368 l13368 goal solve13369 solve13390
theorem solve13367 : AffineWireTree.Solves t13367 goal := N13367.conclusion
theorem solve13366 : AffineWireTree.Solves t13366 goal := N13366.conclusion
theorem solve13365 : AffineWireTree.Solves t13365 goal := AffineWireTree.combine t13365 l13365 goal solve13366 solve13367
theorem solve13364 : AffineWireTree.Solves t13364 goal := N13364.conclusion
theorem solve13363 : AffineWireTree.Solves t13363 goal := N13363.conclusion
theorem solve13362 : AffineWireTree.Solves t13362 goal := N13362.conclusion
theorem solve13361 : AffineWireTree.Solves t13361 goal := AffineWireTree.combine t13361 l13361 goal solve13362 solve13363
theorem solve13360 : AffineWireTree.Solves t13360 goal := N13360.conclusion
theorem solve13359 : AffineWireTree.Solves t13359 goal := AffineWireTree.combine t13359 l13359 goal solve13360 solve13361
theorem solve13358 : AffineWireTree.Solves t13358 goal := AffineWireTree.combine t13358 l13358 goal solve13359 solve13364
theorem solve13357 : AffineWireTree.Solves t13357 goal := N13357.conclusion
theorem solve13356 : AffineWireTree.Solves t13356 goal := AffineWireTree.combine t13356 l13356 goal solve13357 solve13358
theorem solve13355 : AffineWireTree.Solves t13355 goal := N13355.conclusion
theorem solve13354 : AffineWireTree.Solves t13354 goal := AffineWireTree.combine t13354 l13354 goal solve13355 solve13356
theorem solve13353 : AffineWireTree.Solves t13353 goal := N13353.conclusion
theorem solve13352 : AffineWireTree.Solves t13352 goal := N13352.conclusion
theorem solve13351 : AffineWireTree.Solves t13351 goal := AffineWireTree.combine t13351 l13351 goal solve13352 solve13353
theorem solve13350 : AffineWireTree.Solves t13350 goal := N13350.conclusion
theorem solve13349 : AffineWireTree.Solves t13349 goal := N13349.conclusion
theorem solve13348 : AffineWireTree.Solves t13348 goal := AffineWireTree.combine t13348 l13348 goal solve13349 solve13350
theorem solve13347 : AffineWireTree.Solves t13347 goal := N13347.conclusion
theorem solve13346 : AffineWireTree.Solves t13346 goal := N13346.conclusion
theorem solve13345 : AffineWireTree.Solves t13345 goal := AffineWireTree.combine t13345 l13345 goal solve13346 solve13347
theorem solve13344 : AffineWireTree.Solves t13344 goal := AffineWireTree.combine t13344 l13344 goal solve13345 solve13348
theorem solve13343 : AffineWireTree.Solves t13343 goal := AffineWireTree.combine t13343 l13343 goal solve13344 solve13351
theorem solve13342 : AffineWireTree.Solves t13342 goal := N13342.conclusion
theorem solve13341 : AffineWireTree.Solves t13341 goal := AffineWireTree.combine t13341 l13341 goal solve13342 solve13343
theorem solve13340 : AffineWireTree.Solves t13340 goal := AffineWireTree.combine t13340 l13340 goal solve13341 solve13354
theorem solve13339 : AffineWireTree.Solves t13339 goal := N13339.conclusion
theorem solve13338 : AffineWireTree.Solves t13338 goal := N13338.conclusion
theorem solve13337 : AffineWireTree.Solves t13337 goal := N13337.conclusion
theorem solve13336 : AffineWireTree.Solves t13336 goal := N13336.conclusion
theorem solve13335 : AffineWireTree.Solves t13335 goal := AffineWireTree.combine t13335 l13335 goal solve13336 solve13337
theorem solve13334 : AffineWireTree.Solves t13334 goal := AffineWireTree.combine t13334 l13334 goal solve13335 solve13338
theorem solve13333 : AffineWireTree.Solves t13333 goal := AffineWireTree.combine t13333 l13333 goal solve13334 solve13339
theorem solve13332 : AffineWireTree.Solves t13332 goal := N13332.conclusion
theorem solve13331 : AffineWireTree.Solves t13331 goal := N13331.conclusion
theorem solve13330 : AffineWireTree.Solves t13330 goal := AffineWireTree.combine t13330 l13330 goal solve13331 solve13332
theorem solve13329 : AffineWireTree.Solves t13329 goal := N13329.conclusion
theorem solve13328 : AffineWireTree.Solves t13328 goal := N13328.conclusion
theorem solve13327 : AffineWireTree.Solves t13327 goal := AffineWireTree.combine t13327 l13327 goal solve13328 solve13329
theorem solve13326 : AffineWireTree.Solves t13326 goal := AffineWireTree.combine t13326 l13326 goal solve13327 solve13330
theorem solve13325 : AffineWireTree.Solves t13325 goal := AffineWireTree.combine t13325 l13325 goal solve13326 solve13333
theorem solve13324 : AffineWireTree.Solves t13324 goal := N13324.conclusion
theorem solve13323 : AffineWireTree.Solves t13323 goal := AffineWireTree.combine t13323 l13323 goal solve13324 solve13325
theorem solve13322 : AffineWireTree.Solves t13322 goal := AffineWireTree.combine t13322 l13322 goal solve13323 solve13340
theorem solve13321 : AffineWireTree.Solves t13321 goal := AffineWireTree.combine t13321 l13321 goal solve13322 solve13365
theorem solve13320 : AffineWireTree.Solves t13320 goal := AffineWireTree.combine t13320 l13320 goal solve13321 solve13368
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
    have v13320 : Valid t13320 x := by
      refine push_valid 38 t13234 ⟨negLinear l13234, true⟩ x v13234 ?_
      change 0 < evalLinear (negLinear l13234) x
      rw [evalLinear_neg, e13234]
      exact neg_pos.mpr (hneg 6811 (by decide))
    exact solve13320 x (fun j => hw.nonneg _) (weights_mass w hw) v13320
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
