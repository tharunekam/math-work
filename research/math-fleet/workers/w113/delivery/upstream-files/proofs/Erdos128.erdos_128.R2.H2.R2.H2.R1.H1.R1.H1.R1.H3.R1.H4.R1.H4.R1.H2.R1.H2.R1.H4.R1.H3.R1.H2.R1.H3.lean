import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
def t5435 := AffineClosure.negative t5289 l5289
def l5435 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5436 := AffineClosure.positive t5435 l5435
def l5436 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5437 := AffineClosure.positive t5436 l5436
def t5438 := AffineClosure.negative t5436 l5436
def t5439 := AffineClosure.negative t5435 l5435
def l5439 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t5440 := AffineClosure.positive t5439 l5439
def l5440 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5441 := AffineClosure.positive t5440 l5440
def l5441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5442 := AffineClosure.positive t5441 l5441
def l5442 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t5443 := AffineClosure.positive t5442 l5442
def t5444 := AffineClosure.negative t5442 l5442
def t5445 := AffineClosure.negative t5441 l5441
def t5446 := AffineClosure.negative t5440 l5440
def l5446 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5447 := AffineClosure.positive t5446 l5446
def l5447 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5448 := AffineClosure.positive t5447 l5447
def t5449 := AffineClosure.negative t5447 l5447
def t5450 := AffineClosure.negative t5446 l5446
def t5451 := AffineClosure.negative t5439 l5439
def l5451 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t5452 := AffineClosure.positive t5451 l5451
def t5453 := AffineClosure.negative t5451 l5451
def l5453 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5454 := AffineClosure.positive t5453 l5453
def l5454 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5455 := AffineClosure.positive t5454 l5454
def l5455 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5456 := AffineClosure.positive t5455 l5455
def l5456 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5457 := AffineClosure.positive t5456 l5456
def t5458 := AffineClosure.negative t5456 l5456
def t5459 := AffineClosure.negative t5455 l5455
def t5460 := AffineClosure.negative t5454 l5454
def t5461 := AffineClosure.negative t5453 l5453
def l5461 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,1,-1,-1]
def t5462 := AffineClosure.positive t5461 l5461
def l5462 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5463 := AffineClosure.positive t5462 l5462
def l5463 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,-1]
def t5464 := AffineClosure.positive t5463 l5463
def l5464 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t5465 := AffineClosure.positive t5464 l5464
def t5466 := AffineClosure.negative t5464 l5464
def l5466 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t5467 := AffineClosure.positive t5466 l5466
def t5468 := AffineClosure.negative t5466 l5466
def l5468 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5469 := AffineClosure.positive t5468 l5468
def t5470 := AffineClosure.negative t5468 l5468
def t5471 := AffineClosure.negative t5463 l5463
def l5471 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5472 := AffineClosure.positive t5471 l5471
def t5473 := AffineClosure.negative t5471 l5471
def l5473 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t5474 := AffineClosure.positive t5473 l5473
def t5475 := AffineClosure.negative t5473 l5473
def t5476 := AffineClosure.negative t5462 l5462
def l5476 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5477 := AffineClosure.positive t5476 l5476
def t5478 := AffineClosure.negative t5476 l5476
def l5478 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5479 := AffineClosure.positive t5478 l5478
def l5479 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5480 := AffineClosure.positive t5479 l5479
def t5481 := AffineClosure.negative t5479 l5479
def l5481 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5482 := AffineClosure.positive t5481 l5481
def t5483 := AffineClosure.negative t5481 l5481
def l5483 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5484 := AffineClosure.positive t5483 l5483
def t5485 := AffineClosure.negative t5483 l5483
def t5486 := AffineClosure.negative t5478 l5478
def l5486 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5487 := AffineClosure.positive t5486 l5486
def l5487 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5488 := AffineClosure.positive t5487 l5487
def t5489 := AffineClosure.negative t5487 l5487
def t5490 := AffineClosure.negative t5486 l5486
def t5491 := AffineClosure.negative t5461 l5461
end W113Vega13.C08

namespace W113Vega13.C08.N5437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x48bc4,0x110201010001,[.raw 2 0x35fddfd 10 0x13a0224040131020104]⟩,⟨2,120,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x3344a,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,46390,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,17822,0x1101001210011,[.raw 2 0x177ddf5 12 0x1380130012e020c08013202]⟩,⟨2,64614,0x100100211100,[.raw 2 0x37dfd5f 25 0x13002053a05391438053605320220021d021504140a0c1415]⟩,⟨2,0x20d8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,68253,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,20229,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,43392,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,11875,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,47878,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,36970,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5437.length) := [(1063,0,0),(1453,0,1),(2267,0,2),(1788,0,3),(3696,0,4),(4415,0,5),(1973,0,6),(224,0,7),(1248,0,8),(1167,0,9),(809,0,10),(2163,0,11),(2210,0,12),(0xa521c,0,57),(2143,1,1),(2404,1,2),(3476,1,3),(176,1,4),(663,1,5),(2120,1,6),(4197,1,7),(2819,1,8),(2763,1,9),(3806,1,10),(1948,1,11),(2189,1,12),(0x1376cd,1,49),(0x389687,1,55),(2091,2,2),(2241,2,3),(608,2,4),(3423,2,5),(3060,2,6),(1717,2,7),(973,2,8),(983,2,9),(3136,2,10),(1428,2,11),(1748,2,12),(1771,3,3),(1569,3,4),(2658,3,5),(1385,3,6),(2974,3,7),(1714,3,8),(1760,3,9),(2654,3,10),(1475,3,11),(2438,3,12),(1752,4,4),(472,4,5),(1557,4,6),(2407,4,7),(3162,4,8),(3177,4,9),(1802,4,10),(2339,4,11),(2514,4,12),(896,5,5),(2164,5,6),(2508,5,7),(1409,5,8),(1453,5,9),(3989,5,10),(558,5,11),(2164,5,12),(0x2f4aa1,5,57),(1556,6,6),(2129,6,7),(2010,6,8),(2001,6,9),(2422,6,10),(2540,6,11),(1773,6,12),(0x1e3e11,6,45),(0x44adaf,6,52),(0xa4d67,6,53),(0x39d1be,6,56),(1399,7,7),(2534,7,8),(2480,7,9),(1833,7,10),(2637,7,11),(2329,7,12),(0x20a5c7,7,57),(1569,8,8),(3192,8,9),(1190,8,10),(3414,8,11),(2270,8,12),(1573,9,9),(1224,9,10),(3461,9,11),(2265,9,12),(999,10,10),(2070,10,11),(2003,10,12),(1509,11,11),(2131,11,12),(0x26c491,12,12),(0x79133,12,14),(33060,12,25),(0x45d6fc,12,48),(0x80a0e,12,54),(0x3cfc8,13,56),(0x722d4,13,57),(15173,14,20),(6515,14,29),(0x5e370,14,53),(0x21294,14,57),(0x2efb5,17,57),(0x2736e,18,57),(0x6a2e7,19,36),(80837,19,57),(0x7c72f,20,36),(0x38a98,20,56),(50985,21,36),(0x2bc72,22,36),(43049,24,53),(0x1ea8a,24,55),(0x13aca4,24,56),(0x3dc13,25,45),(65075,25,52),(0x47ceb,25,56),(0x3a4be,26,36),(0x2daa3,29,31),(29217,29,55),(0x51aff,29,56),(95578,31,47),(0x1295fa,32,36),(0xc5f8f,32,55),(82185,32,57),(0x2fcfd3,34,36),(0x2e1a7b,35,36),(46019,36,43),(3021,36,46),(0x1d39d,36,52),(0x1cefb5,36,54),(76766,38,55),(19547,38,56),(66734,43,44),(17777,43,50),(49285,43,53),(11257,43,54),(12219,43,57),(3732,43,58),(0x1d030,45,45),(0x8a297,45,48),(2347,45,54),(95411,47,53),(0xdb9d5,47,54),(0x40c33,47,55),(0x12d6ad,47,56),(0x385e6,48,49),(0x490a0,48,57),(0x63b79,49,54),(0xc21be,50,56),(0x20231,52,54),(0x156fa6,53,55),(0x4e900,54,57),(0xd6fed,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(444,![22,-15,10,3,-32,-40,18,18,16,16,37,-15,-2]),(825,![20,-34,40,-16,-18,22,28,-19,-27,-27,19,-20,-10]),(358,![21,-28,-26,20,40,27,-40,-5,-20,-20,-16,-25,16]),(522,![22,-31,-20,-8,-8,-37,-1,40,2,2,26,-12,0]),(940,![30,-17,20,-1,-2,36,-16,-40,-22,-22,-13,-8,0]),(956,![40,-20,6,-3,-19,-30,-19,20,-2,-2,16,-2,0]),(731,![13,-40,-26,-35,40,-16,3,-18,18,18,-29,24,0])]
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
theorem conclusion : AffineWireTree.Solves t5437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5437

namespace W113Vega13.C08.N5438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x623f1ea56172460e595,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x387f69f87cfa798ef39,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0xac8be7be68b5779ecae,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xc93fa2af142e64e27d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x1382c7f3fb9cdcbdb868,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x2387bddd5e8945b5a59,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x8ff92dbbaf19e44533d,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x66d9c9f037596370712,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0xc732e43a3f7a6b35b40,0x111020000011,[.raw 2 0x357fff5 13 0x13502193a012b012632061909]⟩,⟨2,0x907512cccf9cf7e7682,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xca8eae2d42ad6d7a3f4,0x110101011002,[.raw 2 0x35ddd7f 18 0x1390132012d020c0801380130012f020c08]⟩,⟨2,0x64bfe24602f2efbad6a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x661ded768aba7123624,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x3351317008e19b8a2ae,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0xae912efa8246dedf1e,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0xaba0835dbb70b05d340,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x503a45c242f5ecff908,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x250b5cd26cc8d2547d8,0x1011010000112,[.raw 2 0x1d77fd7 14 0x12f020c04012d02240223020308]⟩,⟨2,0x23d1b60037291519b1a,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907013302]⟩,⟨2,0x19f8e0cc3f5e632912e,0x1000121111100,[.raw 2 0x1fdd55f 13 0x193a012b012632061909013502]⟩,⟨2,0x22e6812be77adb7620c,0x1110021010011,[.raw 2 0x15fddf5 21 0x53a053905360a2402200219020e040d0f11013702]⟩,⟨2,0x332113fd18fdddf185c,0x11010001112,[.raw 2 0x3d77f57 14 0x12f020304012d02240223020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5438.length) := [(0x206594e159b097df686,3,40),(0x2222e0d6008f25c7474,6,41),(0x355f340d85c31d4719e,6,42),(0x6cb2070dbd329d7998,12,40),(0x16a8127e17709abe390a,12,43),(0xbc77929709d226a6922,13,55),(0x586e038c062ffaef37c,13,57),(0x602a59e16d961631d50,14,14),(0x3986d92600d2029ec20,14,47),(0x2d668732b708ac77600,14,56),(0x28ca25aa27dff3d016f6,16,58),(0x69080c76ea672c95f2a,17,56),(0xf398294cba248737f6,17,58),(0x54ccb0b487cceeedf6,18,43),(0x491b903e9d196c64bc10,19,58),(0x1d62a8240214eed1f8,20,43),(0x123a4f8a3a31d0d69acc,20,45),(0x1e0534bd67eb9c069df2,20,56),(0x39fb95a1b8a01f734c60,21,36),(0x3e00f1e06cbc4dd217c,21,47),(0x3d6e1962b7cbd00f098,21,50),(0x23f679c37b4ebfc35d3a,21,56),(0x13cb403407ce7d2679a0,22,58),(0xe8244b6e7104c2dbd2c,23,24),(0xf58c280cb1b8ca453ee,24,49),(0x1b63e2fac9ebf0e67cee,24,56),(0x2d1f69a423ced2a33a6c,24,57),(0x1900dc8e30dc7b71a4,25,43),(0x20f557e66f66b1eded52,25,45),(0x126997b5084652e6f6e,26,56),(0x2bfa2195426790846f40,26,57),(0x12f5ed8740d03f32d52a,26,58),(0x27b883b6780eb05e57a8,28,58),(0x1074d2dc1c7c8109dbc,29,43),(0x622bdde50231bf9856ae,29,45),(0x233a838c3f4ef65d7a72,29,55),(0x12ed050b5ab2e004993c,29,56),(0x4afdcbec5719c802774c,29,57),(0x3a6933061c02199cf068,31,47),(0x12ee0a06be17edc52d42,31,53),(0x55bcbf5f48e80bebf876,31,57),(0x6d800b2ee1cd16f2aac,32,32),(0xb73b951fed0bfe0ededc,32,36),(0xf4898b55b15c3acd292,32,50),(0x1122db78975ab966f886,32,58),(0x87b085b156720c1ec3c,34,43),(0x73327adab834fbf5ad0,35,43),(0x3d04f3426885b185941,38,55),(0x50873bbeff9bc5c26c7,38,56),(0x46e64011ab2e7c28508,38,57),(0x15e18f90dee90829af8,38,58),(0x3492d3d1e66270888c6,40,45),(0x6363561abe72c48c172,40,57),(0x500de3b1f0823ab28bd,40,58),(0x6869b417a9043cb58b,41,45),(0x39f0debdc0f2b7a0429,41,55),(0x586996f2d076fb6313a,41,57),(0xca8af7ed554de01b62,42,47),(0x21d933dc5aff51cf141,42,50),(0x64fd488626375d9a4c,42,56),(0x67c78c54766863d518b,43,44),(0x4f6778b8b553eeb93d1,43,50),(0x5bfb5de36df55fbec02,43,56),(0x2c6ce0177769db612982,44,45),(0x13b8e5198611212d79c6,44,55),(0x4563d0aa5d1912c82de9,44,57),(0x39ef8d294dd4b8209b98,47,47),(0x78aeecf74d48dcdc0a36,50,50),(0x163980a07913565c98ee,52,52),(0x484e97af211da156ee57,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5438

namespace W113Vega13.C08.N5443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5b6aebc9fc50e537b7fc,0x1011011020011,[.raw 2 0x1d75ff5 8 0x13b020a04013002]⟩,⟨2,0xdc15b19ec66258701aba,0x1101001210011,[.raw 2 0x177ddf5 33 0x1e3d0a3c233a1e3805350f340a30232e012b018c231c1310110e0e019b1b013202]⟩,⟨2,0xaf6d14fa62347fb346,0x1101021010011,[.raw 2 0x177ddf5 25 0xa3d053b053a05360a330530021f02190411020e1415013202]⟩,⟨2,0x1b9f7e589f8714b3aae74,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x77d6d11b3156fb205a22,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0x1349576592a6de373575a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x54dbe9d8c7f05cf912d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x15b0949d493f50058d30,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1c430a2ca9417348abaaa,0x1001010101112,[.raw 2 0x1f77757 21 0x13d013801370134022302030202020f013c022404]⟩,⟨2,0x1e1b392cb023c9e9446,0x1001020010011,[.raw 2 0x1f7fdf5 27 0x13d020a380a370a36053205250820041f041e0211020e0a031e17]⟩,⟨2,0x548cf8565aab3b597ae2,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0xecc37a425ecc36ddfa30,0x110201011001,[.raw 2 0x35fdd7d 12 0x13c02240203060139020104]⟩,⟨2,0x6e6718091270ca11bb08,0x1001010021011,[.raw 2 0x1f77f75 21 0x13d020304053d05390a240a230620021d020e0a0f]⟩,⟨2,0x6f32506f2d58002fb8b0,0x1001010100112,[.raw 2 0x1f777d7 25 0x13d0139023801340130012f022302020311013c0224020306]⟩,⟨2,0xb8872a98ce6e14549874,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1fa8b94a51dbb2bb8b5ce,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2eb7db902e6af7aa34a4,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xe4bac7dc03aea45e7aac,0x1010110002,[.raw 2 0x3f775ff 16 0x13d013c0138013201300a0134020604]⟩,⟨2,0x958755b34fbfcb9b762,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x544ef3141bd109e487c2,0x10210101100,[.raw 2 0x3df775f 25 0x13202053d0a3b0a3a05390a340a2d041d02130211020e1e15]⟩,⟨2,0x669908d0925dbc86e6fa,0x1001210100100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,0xe6944a6e7884d84175b6,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x19f973249436a542f4f20,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1fff0b80863f40347f18e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x37cc0baddcf6600d3676,0x12010001111,[.raw 2 0x3df7f55 12 0x12f020304013c013a013906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5443.length) := [(0x723ff82e0a6c3d45e3b6c,3,26),(0x6115ad1f2696ace7109ac,3,31),(0x11e5edf05ee7774310dfe,3,40),(0x17c8e44a63ffff49343fa,3,41),(0x2b9fe49f52d601ce84d2,3,43),(0x4fb3e650a54fa1839d36,12,43),(0x350611781b1d28d8a51c4,13,61),(0xa22ff2e66255f251f48,14,14),(0x201907b2f2ac3980c37a8,14,31),(0x156d8e16432bb3c3818a,14,47),(0x2eebd8e361761c82d1284,14,52),(0x6e5e657a281b50cf63be,14,59),(0x9cd5a65c05ec70f72afc4,14,61),(0x72b96c47d956a7f9b175e,17,56),(0x44cc47a21d2f2c61ad82a,17,58),(0xe50dc20daa737b8e7ad92,18,61),(0x4d5b70b07a4b51854b3f0,19,61),(0x16424ecff67d0088dcb4,20,52),(0xeeb91d8304889e80c2b6,20,55),(0x9159f8100b01aab852036,20,56),(0x71bbd0bdda51a97e2cc58,20,61),(0x2dc6686efc561d035347e,21,55),(0x9a0a21218444d697bb382,21,56),(0xeabbf834ef8e3318d7b2,23,61),(0x999120cefa78955dcc76,24,61),(0x4a2e4b5c4e3c43e8f700,29,29),(0xee23c78836204b2921098,29,36),(0x1fa66fd0885edf488a54c,29,45),(0x6cd1bf067722d30cc5120,29,56),(0x181b4dbef7dc05fd2500a,29,59),(0x7926c91f35949e5f6115c,29,60),(0xf60abdae78e297ee9ade,31,51),(0xde54434ed8b98019eb50,31,52),(0x72abb1515e79cd8deca,31,53),(0x40a55f20b1b381b64733a,31,58),(0x1a96bd45da46b5f85adba,32,48),(0x29bf8d1d33e4070acd52,32,55),(0x42ff7de594f6ec747da4,32,56),(0x70f4134045b61976f5de,33,52),(0x1283df5d43ffb21f837a6,35,43),(0x482b84b2f45068a6552a,36,38),(0x4e4d0f82866785a81db2,36,40),(0xba5934e4d4abc269c424,36,41),(0xad0030df82df337707c3,38,56),(0x1ae0de56e38bc3a4c035,40,50),(0xab7ee8d018292fdd62,43,43),(0xc19ef4b3722e88ca773e,43,50),(0x53092fd058fac6649297,43,54),(0xc6fb12f0ccebb7021fed,43,56),(0x543c6c093c2849286e74,43,58),(0xd567aa31717af51ec80,43,60),(0x80ebab65453c7df4b448,45,58),(0x215154664a1bfda3b281b,45,59),(0x8c6173ef03db01e797d1a,45,60),(0x865f516ad9b9cb74b019c,47,52),(0xafb4c50f9abe69b607c7b,47,56),(0x92ec01f76e4dd68b913f7,48,58),(0xc64cee33a493a2ed8273c,50,50),(0xe516811e76989998279bb,50,53),(0x11b4cf602fb86af85f357,50,54),(0x8a8c77875563179d0b986,51,51),(0x2fa010fb5d43c211abca7,52,52),(0x3ff5ee8ddaae0b0475888,52,59),(0x966634c66feefe3d858d,53,54),(0x13c4cf459910dc189f6f42,53,59),(0x1fc2ef291b58f64edab7a,54,54),(0x79df35b9cf125cfc21f15,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5443

namespace W113Vega13.C08.N5444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x197e0cd,0x1101001210011,[.raw 2 0x177ddf5 23 0x13c013b013a0139013801340130012e02230213013202]⟩,⟨2,0xc142bc7,0x1101201010011,[.raw 2 0x177ddf5 17 0x13b013a01390134012e012d020d013202]⟩,⟨2,0xa2993fd,0x100100111200,[.raw 2 0x37df57f 12 0x13002013d013b012f020c08]⟩,⟨2,0x4f6d430,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x3d70d63,0x1001010101112,[.raw 2 0x1f77757 14 0x13b01370134022308013c022404]⟩,⟨2,0x6acc92e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x5526e97,0x110201011001,[.raw 2 0x35fdd7d 12 0x13c02240203060139020104]⟩,⟨2,0x5f1a87,0x1011011020011,[.raw 2 0x1d75ff5 8 0x13b020a04013002]⟩,⟨2,0x662be,0x1101001210001,[.raw 2 0x177ddfd 12 0x13c01380130020c08012702]⟩,⟨2,0x20257a5,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x2f69e46,0x1001010100112,[.raw 2 0x1f777d7 23 0x13b0139013801340130012f0223020f013c0224020306]⟩,⟨2,0x50e9361,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x48b0987,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13d013b012f020c08013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5444.length) := [(8733,0,0),(20542,0,1),(17380,0,2),(17569,0,3),(18926,0,4),(18210,0,5),(17843,0,6),(16490,0,7),(18324,0,8),(16680,0,9),(16540,0,10),(19185,0,11),(19760,0,12),(8203,1,1),(18456,1,2),(17748,1,3),(17700,1,4),(16538,1,5),(15943,1,6),(18704,1,7),(16088,1,8),(17590,1,9),(19498,1,10),(16837,1,11),(16894,1,12),(0xa9d3af2c,1,45),(8069,2,2),(17914,2,3),(19486,2,4),(18920,2,5),(18475,2,6),(16062,2,7),(18115,2,8),(16845,2,9),(17330,2,10),(19871,2,11),(18720,2,12),(8967,3,3),(17769,3,4),(17914,3,5),(17921,3,6),(17932,3,7),(17937,3,8),(17952,3,9),(17908,3,10),(17947,3,11),(17937,3,12),(0x1c4179de,3,15),(0x11bf75bc,3,25),(0xb6077c,3,26),(0x16d5b701,3,30),(0x16e862d,3,38),(0x21eef981,3,39),(0x26ae119,3,43),(0x34ce9a44,3,44),(0xa16483b6,3,46),(0x44e910af,3,48),(0x80d896e,3,54),(0x1aade9c8,3,58),(7872,4,4),(16122,4,5),(17641,4,6),(19630,4,7),(17192,4,8),(18578,4,9),(18982,4,10),(16217,4,11),(16170,4,12),(8219,5,5),(18607,5,6),(19578,5,7),(17942,5,8),(19068,5,9),(18862,5,10),(16745,5,11),(15698,5,12),(7491,6,6),(19113,6,7),(17816,6,8),(18990,6,9),(17649,6,10),(15562,6,11),(18567,6,12),(0xa6a8d107,6,53),(7365,7,7),(18388,7,8),(17974,7,9),(16702,7,10),(20547,7,11),(19320,7,12),(8799,8,8),(18908,8,9),(18245,8,10),(16634,8,11),(16789,8,12),(8618,9,9),(16927,9,10),(17766,9,11),(17679,9,12),(8535,10,10),(19369,10,11),(20120,10,12),(7694,11,11),(17669,11,12),(7623,12,12),(0x964ec29,12,43),(0x6dd8843,12,53),(0xbe3ce0f2,12,55),(0x876f0f60,12,58),(0xa083bbbc,12,59),(0x65fd144,17,58),(0xf9cc9b1,17,59),(0x20da72b1,18,59),(0xcad3264,20,56),(0x1a5580c,20,59),(0x11638efb,24,56),(0x7b9a896,29,45),(0xcfa2f37,29,56),(0xf4644a7,29,59),(0x70db6bd,31,36),(0x42247b0,31,53),(0x6a8da9c9,32,36),(0x11ddd9c1,32,56),(0x2108c5ce,33,56),(0xba5d0e,36,47),(0x1a6fb221,36,48),(0xabbe6f0,36,50),(0x3cc87f8a,36,53),(0x11d481ce,36,54),(0x55e4ce59,36,60),(0xde595,38,43),(0x27410fe,43,44),(0x1236566,43,45),(0x23e797,43,50),(0x34b88b1,43,54),(0x42b6691,43,58),(0x7a2705,43,60),(0x13c811,43,61),(0x23bffd4,44,59),(0xf046a91,45,47),(0x18f11ee9,45,53),(0x37c54fe3,47,56),(0x259d296,47,58),(0x124c43f3,49,55),(0x5c544534,49,58),(0x1ddc0c41,52,52),(0x256f9d04,52,53),(0x121d6442,52,58),(0x7dcff7ec,52,59),(0x16bbd7fb,53,54),(0x2214881f,53,58),(0x407de077,53,59),(0x20b7c19e,54,55),(0x9b497ba0,56,59),(0x369831d,58,60),(0x1e4c2de5,59,60),(0x859e6d1,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68126,![16,-8,-12,0,7,-14,0,-32,-11,13,13,40,-16]),(0x1b08233,![1,2,4,0,-2,-2,3,-2,0,0,0,1,1]),(0xf28c828,![1,1,1,0,-2,0,-1,-1,0,0,1,0,4]),(0x2551c,![25,-2,2,0,-18,6,40,-31,-14,8,6,11,-10]),(0xb0ba8,![39,-35,33,0,-37,-36,-28,36,-24,24,36,-40,-32]),(0x16f084,![11,40,25,0,-15,-17,-9,-2,-20,-21,15,25,25]),(0x2794ea,![1,2,-17,0,8,-40,14,-5,14,8,18,29,-25]),(0xeeef9,![29,-7,2,0,-25,15,31,-40,-7,22,-2,8,5]),(0x86b8f,![14,-32,-29,0,30,34,-40,-35,-7,16,-12,-8,25]),(0x4a14f,![16,-29,-24,0,13,0,7,20,-1,-21,8,-16,-40]),(0xfa2eb,![10,-2,-19,0,-3,1,40,-35,0,15,4,27,-13]),(0x985fc,![30,0,4,0,0,-40,-28,-8,-19,3,35,17,0])]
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
theorem conclusion : AffineWireTree.Solves t5444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5444

namespace W113Vega13.C08.N5445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,12597,0x1011011200011,[.raw 2 0x1d75ff5 8 0x138020a04013002]⟩,⟨2,64649,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,30335,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,83555,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1d56d,0x10210101100,[.raw 2 0x3df775f 17 0x13202013b013a01390134012e012d020d]⟩,⟨2,0x1e5f0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,21572,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0x369fd,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,13091,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x1edef,0x1101021010011,[.raw 2 0x177ddf5 23 0xf3b053a05360a350530021f02190411020e1413013202]⟩,⟨2,37809,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,43194,0x1001210100100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,90775,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,7662,0x100100121100,[.raw 2 0x37df75f 8 0x13002013b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5445.length) := [(5475,0,0),(13027,0,1),(13580,0,2),(12468,0,3),(11272,0,4),(12951,0,5),(11230,0,6),(12443,0,7),(13429,0,8),(11891,0,9),(12272,0,10),(12992,0,11),(12967,0,12),(5334,1,1),(12245,1,2),(12365,1,3),(14185,1,4),(12362,1,5),(10735,1,6),(12464,1,7),(11730,1,8),(11542,1,9),(12253,1,10),(12789,1,11),(13526,1,12),(5865,2,2),(12360,2,3),(14024,2,4),(11131,2,5),(13925,2,6),(12363,2,7),(10853,2,8),(12623,2,9),(12718,2,10),(13228,2,11),(12383,2,12),(6240,3,3),(12452,3,4),(0x4dcff,3,5),(12520,3,6),(12498,3,7),(12484,3,8),(12480,3,9),(12501,3,10),(12517,3,11),(12465,3,12),(0x264c7,3,13),(0x1de3a,3,14),(0x9fda7,3,15),(0x63c4c,3,19),(0x402ef,3,20),(0x45bfd,3,21),(0x5aa86,3,25),(0x4309a,3,26),(0xc85cd,3,30),(11235,3,38),(29757,3,40),(0x21ef69,3,58),(5015,4,4),(12885,4,5),(12100,4,6),(12617,4,7),(14007,4,8),(11901,4,9),(12760,4,10),(12220,4,11),(11973,4,12),(5722,5,5),(12506,5,6),(12478,5,7),(11767,5,8),(15331,5,9),(12071,5,10),(12677,5,11),(12700,5,12),(5327,6,6),(13872,6,7),(12125,6,8),(10355,6,9),(13622,6,10),(13282,6,11),(13124,6,12),(0xa2b83,6,29),(0x104932,6,53),(10727,6,58),(6339,7,7),(11984,7,8),(12274,7,9),(12773,7,10),(12531,7,11),(11830,7,12),(5758,8,8),(14613,8,9),(11693,8,10),(12541,8,11),(13366,8,12),(5853,9,9),(11491,9,10),(10215,9,11),(12132,9,12),(6551,10,10),(13304,10,11),(12349,10,12),(6114,11,11),(12239,11,12),(6125,12,12),(0x228e9,12,43),(0x1722e6,12,45),(0x2ca1dc,12,59),(0x39ec04,12,60),(0x1c72e,17,60),(12468,20,43),(26562,20,55),(6005,20,56),(0x2a341,20,60),(0x4ec6b,24,56),(48291,31,53),(0x234a3,32,53),(0x7495c,32,56),(0x52ae2,32,60),(0x33628,33,36),(0x1d121,33,53),(0x77389,35,36),(25447,35,43),(0xe600a,35,45),(0x16db59,35,59),(0x26e855,35,60),(0x1583a2,36,46),(0x85a21,36,47),(0xecefb,36,48),(0x9c5de,37,60),(1128,40,43),(707,43,43),(50113,43,44),(55154,43,50),(36242,43,53),(12092,43,56),(40537,43,58),(0x27ed8,44,60),(0x116c45,45,58),(0x8f3ba,45,59),(0x673f1,47,50),(0xce1f1,47,52),(0x67ba8,47,54),(0x11ecdd,47,56),(0x7fc82,50,50),(80867,50,55),(0x8af64,50,60),(0x1995e,52,52),(0x5f303,52,59),(0x8035b,52,60),(0xa8f46,53,59),(0x6db9f,55,56),(0x91c7d,56,59),(0xfc368,56,60),(0x202ff,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30304,![2,-1,-1,0,-1,1,-1,-4,4,4,1,-4,2]),(52450,![4,0,4,0,-3,-2,2,0,-2,-2,3,-1,4]),(41755,![0,0,1,0,1,3,2,-4,1,-2,-3,1,2]),(367,![22,-40,-8,0,37,13,-16,7,-24,-15,0,-31,3]),(961,![21,9,-29,0,27,-27,40,-11,-31,39,-6,13,1]),(827,![3,-5,-21,0,1,24,-30,-12,23,40,-28,-30,1]),(575,![16,34,3,0,-16,23,40,-15,24,-21,-1,-32,-30]),(292,![15,40,-2,0,-6,-17,-13,-37,28,-10,-14,33,38]),(0x1fae2,![3,2,0,0,-3,-4,0,2,-1,4,2,-1,-1]),(436,![27,24,2,0,-30,-39,-3,17,-7,40,23,-13,-6]),(646,![40,-11,-18,0,37,-19,-6,-17,-6,-8,1,0,-24])]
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
theorem conclusion : AffineWireTree.Solves t5445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5445

namespace W113Vega13.C08.N5448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31dc01d,0x110201010001,[.raw 2 0x35fddfd 10 0x13c0224040131020104]⟩,⟨2,0xa555690,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xaeb5030,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x4933044,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x40fde3c,0x1001010121110,[.raw 2 0x1f77757 10 0x13d020104013c022404]⟩,⟨2,0x87af268,0x110101020001,[.raw 2 0x35ddffd 10 0x13c022404013d020104]⟩,⟨2,0x1d5800c,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x7b36a0f,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x29963cd,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d02012e022404]⟩,⟨2,0x25def55,0x1101001210011,[.raw 2 0x177ddf5 12 0x1380130012e020c08013202]⟩,⟨2,0x39e24fd,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5448.length) := [(0x67d9f,0,0),(0xcf9e6,0,1),(0xcf58e,0,2),(0xcf91a,0,3),(0xcff19,0,4),(0xcf96d,0,5),(0xcf94f,0,6),(0xcfa67,0,7),(0xcf9fc,0,8),(0xcf88c,0,9),(0xcf5ce,0,10),(0xcf8e6,0,11),(0xcfc30,0,12),(0x6805e,1,1),(0xcf9ec,1,2),(0xcf976,1,3),(0xcf741,1,4),(0xcf649,1,5),(0xcf999,1,6),(0xcfd7d,1,7),(0xcf928,1,8),(0xcf832,1,9),(0xcfa10,1,10),(0xcfbb0,1,11),(0xcfdc8,1,12),(0x5abaad2a,1,45),(0xa6f6f195,1,56),(0x67c9e,2,2),(0x1c85aff99,2,3),(0xcfb67,2,4),(0xd0015,2,5),(0xcf46f,2,6),(0xcfbdf,2,7),(0xcf713,2,8),(0xcf5bb,2,9),(0xcf8fc,2,10),(0xcf936,2,11),(0xcf974,2,12),(0x67ce3,3,3),(0xcf97d,3,4),(0xcf9a8,3,5),(0xcf9be,3,6),(0xcf9c2,3,7),(0xcf9c3,3,8),(0xcf9e3,3,9),(0xcf9cf,3,10),(0xcf9cd,3,11),(0xcf9b9,3,12),(0x280d06ac,3,13),(0x56a32c3,3,15),(0x153a8cf1,3,25),(0x2dc2d368,3,26),(0x1c34f1fe,3,30),(0x326b8eff,3,32),(0x15e5694d,3,35),(0xc75fde8,3,47),(0x9f7bb1f,3,48),(0x4f8f9f7a,3,54),(0x4355ce7,3,61),(0x67d90,4,4),(0xcf75c,4,5),(0xcf960,4,6),(0xcf7b0,4,7),(0xcf82a,4,8),(0xcfc42,4,9),(0xcf719,4,10),(0xcf65d,4,11),(0xcfafd,4,12),(0x6801d,5,5),(0xcf4be,5,6),(0xcf5aa,5,7),(0xcf504,5,8),(0xcf756,5,9),(0xcfc29,5,10),(0xcf831,5,11),(0xcf161,5,12),(0x68041,6,6),(0xcf92a,6,7),(0xcff8e,6,8),(0xcfa36,6,9),(0xcfd87,6,10),(0xcfcb9,6,11),(0xcf273,6,12),(0x37be3213,6,45),(0x2c9bac,6,52),(0xb1d65abe,6,53),(0x350990ab,6,56),(0x64e2413c,6,59),(0x67e69,7,7),(0xcf8df,7,8),(0xcfb1b,7,9),(0xcf85d,7,10),(0xcfa5b,7,11),(0xd014f,7,12),(0x67f44,8,8),(0xcfbf1,8,9),(0xcfbe3,8,10),(0xcfaf3,8,11),(0xcf68a,8,12),(0x67de3,9,9),(0xcf8ff,9,10),(0xcfa09,9,11),(0xcfe32,9,12),(0x67d84,10,10),(0xcfb6e,10,11),(0xcf8f4,10,12),(0x67d57,11,11),(0xcfae8,11,12),(0x67b67,12,12),(0x5fde8fc,12,43),(0x508567b4,12,56),(0xd50f702,17,58),(0x25ea3604,20,36),(0xd0a93f,20,56),(0x1e14599,20,58),(0x16008273,24,56),(0x15670401,25,45),(0x228af1e7,32,36),(0x1faa1c24,33,56),(0x1637f4c36,35,36),(0xf1371a3,36,39),(0x3c07744a,36,46),(0x1be21a3d,36,47),(0x380e56fe,36,50),(0x10bba279,36,54),(0x270dd64,36,61),(0x2c087,38,43),(0x2467dae,43,44),(0x33f39,43,53),(0x224afa6,43,54),(0x1381709,43,56),(0x3249d56,43,58),(0x424f6b1,43,59),(0x41f040,43,60),(0xc9edfc7,45,46),(0x5a758ae,45,47),(0x1e6b9dbf,47,54),(0x342bd794,47,56),(0xb9104e5,48,50),(0x10aa39d4,48,59),(0x23861448,49,58),(0x1ff14a74,50,55),(0x11991e2d,50,59),(0x88536d,52,58),(0xfd2725a,55,58),(0x1116a0ac,55,59),(0xa570daf,55,60),(0x95c479ed,56,61),(0x5401986,57,58),(0x2bd40851,58,58),(0xf8a58fd,58,59),(0xf02847,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94846,![6,-17,-40,0,12,3,16,4,10,10,4,-17,-28]),(0xb0aa6,![10,14,5,0,-22,-25,40,-4,0,0,24,15,-9]),(0x768920c,![0,3,-2,0,-1,-4,0,2,2,2,1,1,0]),(0x246ef,![3,-31,24,0,6,40,-4,-18,-22,-24,-7,-14,2]),(0x3818d,![29,-27,-22,0,40,-15,21,-4,10,19,-33,-27,33]),(0xe3c82,![9,21,4,0,-3,-40,-9,29,3,3,-4,10,25]),(0x4e22e12,![3,0,-4,0,2,-2,2,-1,0,0,1,1,-2]),(0x21a6de,![27,-3,-40,0,20,-22,16,-10,-2,-2,15,12,-19]),(0x1a2e4a8,![0,3,2,0,-4,-1,2,0,0,0,2,2,-4]),(0x763ac,![3,-29,-21,0,37,8,-17,3,-1,-1,-17,-22,40]),(0xc73b5,![23,5,8,0,-16,-13,16,-8,0,-20,19,-5,40]),(0x9d418,![2,-4,-40,0,9,-28,24,17,13,26,-2,5,10]),(0x148c2a,![2,-10,-4,0,-8,11,40,-23,23,-13,7,-4,-30]),(0x30c62cf,![2,2,2,0,-2,-4,-1,1,-1,1,2,1,-4]),(15695,![20,17,18,0,-25,-40,-8,8,-7,14,24,10,-38]),(0x2af39,![22,-14,26,0,-16,6,40,-27,1,13,-17,-24,26]),(0x71896,![11,40,21,0,-15,-7,-6,13,-16,-18,-3,5,19]),(61822,![4,16,-17,0,-20,-40,37,6,24,11,22,17,-9])]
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
theorem conclusion : AffineWireTree.Solves t5448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5448

namespace W113Vega13.C08.N5449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x8db560c99913249a94,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x1212d82407a98666cf8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x902803d5972576ab754,0x110201010001,[.raw 2 0x35fddfd 13 0x193d012b012619070131020104]⟩,⟨2,0xe260d7515ee91478e5c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x22ac08b12b0c74277e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x10dd51aea1f5c5bc1bc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x45b86c9ecc3925911d0,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0x213931e06288a7afe40,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x172ba3ff7774df188dc,0x1112001010011,[.raw 2 0x15fddf5 8 0x12e020c04013702]⟩,⟨2,0x2a929539e141b950a5e,0x110201000011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x167e8ce454ee03e542a,0x110101001012,[.raw 2 0x35ddf77 25 0x13d02030402ac39192b072a0d2602ac2301821a3c0e04f10f]⟩,⟨2,0xf529c8bc736fb8254c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x19a5278e1ba6f7b43d8,0x1001210110100,[.raw 2 0x1f775df 27 0x2d39012b0a20021d02190c180210020e080d28013215013d020304]⟩,⟨2,0x2c768bab8dac621b7a,0x110100000112,[.raw 2 0x35dffd7 19 0x13d0130012f020c081938012b012632031909]⟩,⟨2,0x33c293d38168f05a4ba,0x110100001112,[.raw 2 0x35dff57 20 0x13d01340130012f0203020b1938012b01261907]⟩,⟨2,0x5fbc09becc9dd6394,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013c01380130020c08]⟩,⟨2,0x4d644d37aba7d6bbe0,0x1101001210001,[.raw 2 0x177ddfd 12 0x13c01380130020c08012702]⟩,⟨2,0x1d9ff509d5c71657c20,0x1001011210001,[.raw 2 0x1f75dfd 13 0x1938012b01261907013b020104]⟩,⟨2,0xd1b75453a0a4c47944,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x11f6d78791bfdf13134,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f02013c013a013106]⟩,⟨2,0x241958971ce9964b4b8,0x1001011111002,[.raw 2 0x1f7557f 19 0x1938012b012632031909013d0130012f020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5449.length) := [(0x38f62d3fbc61e40553e0,3,13),(0x135e20f3a2bc5d58628,3,22),(0x1639cdc2a8360da13184,3,26),(0x17bef11dad0e4d5011b0,3,31),(0x1c05e4b5b53c1b7b7b90,3,33),(0x8c6c4255790e37bb026,3,38),(0x58f7df33b9b4cee5de8,3,43),(0x2ea6b1ccf3564ac5534,6,43),(0x366e503907ea2d803174,6,60),(0x1513f91237ae98a5b678,12,14),(0xa6ac86e2105ae7a94e8,12,31),(0xf3ea66170f5794eda74,13,45),(0xcc8ebbe3bb4549fb7f8,13,53),(0x7823fa5d992817a0894,13,54),(0x1554675d7c0510cf848c,13,61),(0x4fa48efa3a7a5b33248,14,14),(0xc59357431c0958fae1c,14,47),(0x322f30242bfc44662b6,14,61),(0x3ceebc471f3c14f340,16,54),(0x1751667ba7b88526180,16,58),(0x20422a9fefb2324a158,17,24),(0x5995f92eaab1e5c70c,17,43),(0x669f9dbb68077047f24,19,58),(0x5c46ab883e373a0c284,20,54),(0xa0b8774f2d85446cfa4,20,55),(0x392324e942be845cb1c,20,58),(0x35bc544fbe755f7b308,22,58),(0x6048f02fec3d4c63758,24,25),(0x6238f8c9ffed234e728,24,44),(0x8b25bbdfcab7ec97afc,24,45),(0x14acc5593adf332a3dfc,24,54),(0x86a298e3012831049c0,24,56),(0x2862833abaa6d2cd860,25,25),(0xef5e5d662493065b908,25,60),(0x7239181f808068b79ac,26,54),(0xd59f740d074469f3a74,26,58),(0x6e6480a19c7326b524,29,45),(0x4aba5fb6991eaa897b0,29,55),(0x8d73f7c5964958eadf2,30,61),(0x943692267a95c1cacd8,31,47),(0xa57703794e2076b134,31,53),(0x13df82e74104f870558,31,54),(0x7d7b97e2520c62391c8,31,60),(0x80b158326b24358b08e,31,61),(0x4df674b12a925329570,32,35),(0x1e9be920bc8373ee4aa4,32,48),(0x1c05ac8753faaf604d7c,32,56),(0xca3f9f9e9ed7cde9f5c,32,59),(0x4033da0af976602b90c,33,55),(0x8fd75316b541902071c,33,56),(0xe52ef7d57cd316352d0,33,59),(0x1d8f2d4f7ba3dac871e8,33,61),(0x218f73046dbc59679a5c,35,39),(0x3057379b79a8bf0cabc,35,43),(0x87a46da111a330cfd94,35,50),(0x4e3af08d44a1037d72c,36,59),(0x372dafa98185b34f05d,38,61),(0x9c401dfa264b2a97776,39,56),(0x15cee036d1b5c80118,41,58),(0x1049008a90da8484ca,43,43),(0x17f6b3b74515b9f9672,43,54),(0x2ce80267bb163871f1a,43,56),(0x2ce8970fda8007daf02,43,59),(0x2423c915b63943bbff4,43,60),(0x43aeac03da01686e4a9,43,61),(0x1ec32d29cf127a127804,47,49),(0xbc25c3d2fba3372d0d8,47,56),(0x1365035a5ebe65a0edb4,50,50),(0xac00b52da9b19d855c4,50,59),(0x867a34f1d06c53390d2,52,54),(0x89bf7a5049d8f4c4218,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5449

namespace W113Vega13.C08.N5450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,62122,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x1d000,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,34606,0x10210101100,[.raw 2 0x3df775f 12 0x13202013c012e012d020c08]⟩,⟨2,25919,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0x3c018,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,99137,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,37492,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x18b9b,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,44511,0x1001210100100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,37926,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,18836,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x1b8d5,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,32659,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013902]⟩,⟨2,8043,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1938012b01261907013c013b012e06]⟩,⟨2,16126,0x1101001210011,[.raw 2 0x177ddf5 12 0x1380130012e020c08013202]⟩,⟨2,3928,0x1011011200011,[.raw 2 0x1d75ff5 8 0x138020a04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5450.length) := [(1395,0,0),(1461,0,1),(2201,0,2),(2049,0,3),(1986,0,4),(1154,0,5),(1584,0,6),(1808,0,7),(1922,0,8),(2039,0,9),(2013,0,10),(2207,0,11),(2800,0,12),(1769,1,1),(1948,1,2),(2001,1,3),(1473,1,4),(1917,1,5),(3017,1,6),(1865,1,7),(2715,1,8),(1016,1,9),(2754,1,10),(1772,1,11),(805,1,12),(1596,2,2),(1984,2,3),(1041,2,4),(1051,2,5),(2149,2,6),(1943,2,7),(1489,2,8),(2116,2,9),(2008,2,10),(2364,2,11),(3513,2,12),(925,3,3),(0x2f3cd7,3,4),(1900,3,5),(1878,3,6),(1896,3,7),(1836,3,8),(1882,3,9),(1831,3,10),(1857,3,11),(1888,3,12),(0xe3582,3,13),(15845,3,15),(4307,3,17),(0x7a717,3,18),(0x410de,3,22),(40856,3,23),(0x1d797,3,25),(0x27438,3,26),(0xb3cfc,3,30),(0x78607,3,33),(63829,3,41),(0xceadc,3,58),(1282,4,4),(2400,4,5),(1376,4,6),(2022,4,7),(2144,4,8),(2081,4,9),(1879,4,10),(1763,4,11),(1384,4,12),(1746,5,5),(2010,5,6),(1770,5,7),(2067,5,8),(2148,5,9),(1701,5,10),(1165,5,11),(636,5,12),(1845,6,6),(1828,6,7),(2244,6,8),(1043,6,9),(2781,6,10),(1849,6,11),(1360,6,12),(0xee01c,6,36),(0xa63cc,6,50),(0x509e4,6,53),(0xe8106,6,54),(0x21f65e,6,56),(0xe5f94,6,58),(0x18707f,6,59),(1201,7,7),(1500,7,8),(1649,7,9),(1963,7,10),(2161,7,11),(2008,7,12),(1491,8,8),(1218,8,9),(2021,8,10),(1807,8,11),(346,8,12),(1888,9,9),(1082,9,10),(1406,9,11),(3297,9,12),(1234,10,10),(1900,10,11),(1349,10,12),(1306,11,11),(2289,11,12),(2613,12,12),(0x1a873,12,43),(0x6d5ba6,12,60),(0x2bea4,17,56),(7028,20,43),(0x1e9f2,20,60),(0xac04c,24,56),(29415,25,43),(0x6c833,25,60),(6994,29,43),(0x683c3,31,47),(0xb9618,32,36),(0x79d8b,32,56),(0xa335f,32,59),(0x23111,33,56),(0x1abe35,35,36),(0x22884,35,45),(0x26cad5,35,60),(61616,36,46),(0x2cff69,36,47),(2556,40,43),(12806,40,60),(23991,43,50),(3437,43,54),(18549,43,56),(39990,43,58),(0x18f33,43,59),(0x22548,44,59),(0x6ebdd,44,60),(0x36d3e,45,46),(0x4fc2b,45,53),(0x1e4095,45,58),(0x7a2a8,47,52),(0x194dc,47,54),(0x1513e2,47,56),(0xce96f,48,50),(0x7c693,50,55),(0x338f2,50,59),(38162,50,60),(0x32df9,54,60),(0xca866,56,60),(0x27841,58,59),(0x13efd8,58,60),(0x35f8ef,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(506,![14,-22,22,0,-12,-31,-10,14,-16,-4,-6,26,40]),(22603,![1,0,2,0,-1,0,0,-4,2,3,0,-2,2]),(3827,![1,3,2,0,-1,-1,4,-1,0,-3,2,0,0]),(383,![14,27,20,0,-12,-12,40,-7,-1,-32,23,-4,1]),(83151,![0,1,1,0,-4,-1,0,3,-2,4,3,-2,-2]),(592,![20,-4,30,0,-12,-26,-7,-19,-1,20,-6,6,40]),(53925,![3,4,0,0,-3,-2,3,-1,4,0,-1,-1,-3]),(550,![2,37,8,0,4,-40,1,35,-28,-37,31,20,9]),(6162,![3,1,2,0,-4,-3,-1,3,-4,-2,1,4,1]),(318,![18,36,2,0,-6,-40,6,-5,23,26,3,-18,14]),(943,![5,-20,7,0,4,7,-13,2,-32,34,-11,-15,40]),(624,![21,-3,-4,0,21,-7,-40,-5,4,-8,-14,-5,-12])]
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
theorem conclusion : AffineWireTree.Solves t5450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5450

namespace W113Vega13.C08.N5452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,37718,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13b020a020606013002]⟩,⟨2,0x38c25,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,27310,0x1011011200011,[.raw 2 0x1d75ff5 8 0x138020a04013002]⟩,⟨2,0x29533,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020b020606013202]⟩,⟨2,74163,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,5827,0x100100121100,[.raw 2 0x37df75f 10 0x13002013b020a020606]⟩,⟨2,23155,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x13b0206040a3a0a370a360535053205300420061e041206102315]⟩,⟨2,0x2342d,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,5787,0x1001011200011,[.raw 2 0x1f75ff5 17 0x1380205360a300420021d021602140f0d]⟩,⟨2,0x1ef6e,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,36100,0x1001210100100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,22792,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,42879,0x1001011100012,[.raw 2 0x1f757f7 28 0x138024b3a1936643419326430042b012803261e21141d640301e117]⟩,⟨2,31098,0x1001010100102,[.raw 2 0x1f777df 16 0x13a01380130020c08012e0224020306]⟩,⟨2,1192,0x1001011101012,[.raw 2 0x1f75777 16 0x138020304013a0130012e0224020c0a]⟩,⟨2,18968,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5452.length) := [(10710,0,0),(21020,0,1),(20923,0,2),(21112,0,3),(21291,0,4),(21023,0,5),(21836,0,6),(20907,0,7),(20765,0,8),(21236,0,9),(21145,0,10),(21152,0,11),(20889,0,12),(10496,1,1),(21459,1,2),(21119,1,3),(21005,1,4),(21271,1,5),(21514,1,6),(21095,1,7),(20806,1,8),(21347,1,9),(20725,1,10),(21038,1,11),(21251,1,12),(0x4e4ea,1,45),(0x22604,1,54),(10829,2,2),(21084,2,3),(20526,2,4),(20718,2,5),(20775,2,6),(21160,2,7),(21491,2,8),(21396,2,9),(20946,2,10),(21263,2,11),(21506,2,12),(10534,3,3),(21104,3,4),(21120,3,5),(21113,3,6),(21118,3,7),(21083,3,8),(21094,3,9),(21120,3,10),(21091,3,11),(21108,3,12),(0x8363d,3,15),(0x7e8ab,3,20),(0x676a1,3,22),(84235,3,23),(0x56389,3,26),(0x32929,3,28),(0x27623,3,32),(0x1cddeb,3,39),(76519,3,41),(11092,4,4),(20350,4,5),(21003,4,6),(20672,4,7),(21766,4,8),(20387,4,9),(21390,4,10),(21479,4,11),(20888,4,12),(10883,5,5),(20349,5,6),(21588,5,7),(20941,5,8),(21184,5,9),(21672,5,10),(20823,5,11),(20842,5,12),(11255,6,6),(20671,6,7),(20839,6,8),(21514,6,9),(21515,6,10),(21484,6,11),(20773,6,12),(24002,6,43),(0x1a81a8,6,45),(0x2b8681,6,52),(0x3723de,6,53),(0x2c426a,6,56),(10700,7,7),(20959,7,8),(21216,7,9),(21120,7,10),(20887,7,11),(21126,7,12),(10725,8,8),(20731,8,9),(20545,8,10),(21133,8,11),(21442,8,12),(10839,9,9),(21100,9,10),(21038,9,11),(21183,9,12),(10456,10,10),(20851,10,11),(20898,10,12),(0x5c54e,10,56),(0xa2ae4,10,59),(10609,11,11),(21209,11,12),(10719,12,12),(0x2fdf6,12,31),(0x3755eb,12,36),(0x2b4280,12,48),(0x1a78a6,12,52),(0x25c415,12,55),(0x44b62,12,56),(0x290505,12,58),(0x1ddbb1,12,59),(0x235b4,14,52),(9770,14,59),(0x2bf2e,16,59),(0x436d0,17,56),(0xc0900,18,59),(0xb37a9,20,36),(0xca096,20,56),(0x4e9f7,20,58),(0x51829,21,56),(0x28356,22,56),(0x5e796,22,59),(0x31c54,24,59),(54916,27,59),(0xb92fc,29,36),(37591,29,56),(12373,31,52),(0x29480,31,53),(0x7f9ba,34,36),(0x6b7706,35,36),(0x9ec03,35,54),(0x8b968,35,58),(0xec270,36,36),(0x2a0879,36,50),(0xabd65,36,52),(0x285ad,36,53),(0x41694,39,58),(40926,42,59),(1901,43,44),(23255,43,45),(5258,43,51),(12957,43,54),(7100,43,56),(0x3c68f,46,56),(0x1b1d29,50,58),(0x813d3,51,52),(0x2cf2a,51,53),(0x67afb,52,52),(0x474d9,52,58),(15184,52,59),(0xe34ab,53,58),(0x10138f,53,59),(0xa9da4,54,59),(0x7dafa,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48295,![2,-1,-1,0,0,1,-1,-4,4,3,-1,-3,0]),(215,![5,-14,-40,0,22,26,-13,6,-10,-22,21,-11,-25]),(30880,![2,0,-1,0,1,-2,4,-1,-1,0,1,1,-1]),(2906,![19,3,-12,0,13,-18,40,-14,-8,4,6,8,-9]),(658,![12,30,-20,0,-27,-29,-23,2,27,1,40,15,-9]),(882,![9,8,-1,0,-40,25,13,13,-30,26,11,-11,-9])]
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
theorem conclusion : AffineWireTree.Solves t5452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5452

namespace W113Vega13.C08.N5457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,86975,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x4759d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x1acfe,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x28667,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x1a0cb,0x1001010210001,[.raw 2 0x1f77dfd 45 0x6a03e058a3c01fa3a03a93908b33803a93707843601af35322c3a2b172806d223501215a51b013f013b013306]⟩,⟨2,55968,0x1011011020011,[.raw 2 0x1d75ff5 12 0x13c0136012f040608013002]⟩,⟨2,87597,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,10380,0x1101001210011,[.raw 2 0x177ddf5 12 0x1380130012e020c08013202]⟩,⟨2,76600,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,8227,0x10210101100,[.raw 2 0x3df775f 12 0x13202013f0133012d020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5457.length) := [(10024,0,0),(18470,0,1),(18315,0,2),(18481,0,3),(20217,0,4),(18555,0,5),(18091,0,6),(18589,0,7),(18447,0,8),(18425,0,9),(18437,0,10),(18505,0,11),(18309,0,12),(9642,1,1),(19137,1,2),(18926,1,3),(18399,1,4),(18649,1,5),(19431,1,6),(18687,1,7),(19067,1,8),(19089,1,9),(19015,1,10),(18733,1,11),(18843,1,12),(0x4939b3,1,60),(9219,2,2),(18930,2,3),(18484,2,4),(18848,2,5),(18470,2,6),(19280,2,7),(18956,2,8),(18950,2,9),(19052,2,10),(19264,2,11),(18766,2,12),(9445,3,3),(18441,3,4),(18897,3,5),(18930,3,6),(18951,3,7),(18912,3,8),(18939,3,9),(18946,3,10),(18938,3,11),(18935,3,12),(0x169d09,3,13),(0xd3d72,3,15),(0x7a42a,3,17),(0x1bfb4,3,20),(0xbf68a,3,21),(0xf2b47,3,26),(0x332cb,3,27),(0x9b525,3,30),(0x81db5,3,37),(0xea04c,3,46),(0x7e603,3,52),(10108,4,4),(18498,4,5),(18318,4,6),(18448,4,7),(18442,4,8),(18442,4,9),(18420,4,10),(18352,4,11),(18392,4,12),(9536,5,5),(18806,5,6),(18992,5,7),(18814,5,8),(18840,5,9),(18834,5,10),(19036,5,11),(19110,5,12),(9208,6,6),(19364,6,7),(19041,6,8),(19057,6,9),(19136,6,10),(19320,6,11),(18640,6,12),(0x90f4c,6,52),(0x650adf,6,53),(0x50eb7,6,56),(0x3dae4e,6,59),(9321,7,7),(18899,7,8),(18859,7,9),(18830,7,10),(18712,7,11),(19126,7,12),(9488,8,8),(18986,8,9),(18979,8,10),(18903,8,11),(18877,8,12),(9486,9,9),(18969,9,10),(18901,9,11),(18871,9,12),(9474,10,10),(18868,10,11),(18948,10,12),(9384,11,11),(19148,11,12),(9488,12,12),(0x19210c,12,63),(0x24981,13,53),(0x24e62,13,56),(15830,14,53),(47081,14,58),(0x9beeb,16,58),(0x24964,20,58),(67395,21,36),(56054,21,58),(0x85faf,22,36),(0xfcc95,24,56),(2890,24,59),(0x934ef,24,60),(0x6e560,25,56),(0x3e16f,25,58),(0x5c9d0,25,59),(34288,25,60),(0x218dd,26,36),(0x664bf,26,58),(0x70880,30,36),(0x31729,30,60),(0x5ec43,31,53),(0x6c926,31,56),(5576,31,60),(0x816ae,32,36),(0xbd0f1,33,36),(0x2b2305,34,36),(0x1315a4,35,54),(0x30bc3,35,55),(0xfdd9d,35,63),(35110,36,38),(0x21fd11,36,46),(0xf54e9,36,50),(0x5231f,36,54),(0x185339,36,62),(13127,42,58),(13,43,43),(31547,43,44),(29823,43,45),(48711,43,50),(37374,43,55),(14884,43,59),(69054,43,60),(0x7c85d,45,53),(0x3c095,45,56),(0xe230a,48,60),(0x6829d,48,63),(0x2c163,52,55),(0xc1441,52,63),(0x130afe,53,58),(71439,54,56),(0x590c1,54,58),(0x22e52b,54,63),(0x315246,55,59),(0x9f018,55,60),(0x6aae3,56,58),(0x34cf2d,56,63),(0x28543,58,58),(0x2eacc3,59,63),(0x40adb,60,61),(96960,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(793,![13,11,26,0,-19,-34,-16,8,13,13,-33,30,40]),(2205,![4,-40,-1,0,1,27,-18,7,-14,-14,-11,8,20]),(1532,![15,-16,32,0,1,1,40,-27,-2,-2,-8,-24,15]),(2553,![40,-10,-38,0,24,-23,10,-2,0,0,-2,4,6])]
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
theorem conclusion : AffineWireTree.Solves t5457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5457

namespace W113Vega13.C08.N5458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xdf6e525,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xd5f48c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x5a4eafa,0x1011011020011,[.raw 2 0x1d75ff5 12 0x13c0136012f040608013002]⟩,⟨2,0xbcc082d,0x1001010210001,[.raw 2 0x1f77dfd 43 0x323f06a03e058a3c01c83a03a93908813803a93706d23601af353a2b172806d223501214f31b013b020104]⟩,⟨2,0x2f66a1a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x32634a8,0x1001010120100,[.raw 2 0x1f777df 10 0x13e02012e0224020306]⟩,⟨2,0x5b383c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d02012e022404]⟩,⟨2,0x2525f29,0x112011000011,[.raw 2 0x35f5ff5 14 0x13302013c013a0130020c02060a]⟩,⟨2,0x60972ca,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5458.length) := [(0x3455a,0,0),(0x688cf,0,1),(0x68a5e,0,2),(0x68988,0,3),(0x68a90,0,4),(0x689ff,0,5),(0x6896e,0,6),(0x68995,0,7),(0x68966,0,8),(0x6896d,0,9),(0x68941,0,10),(0x6897e,0,11),(0x68a02,0,12),(0xc7d62de5,0,36),(0x3423b,1,1),(0x68d5b,1,2),(0x68a07,1,3),(0x68a31,1,4),(0x68cce,1,5),(0x68889,1,6),(0x689aa,1,7),(0x688ce,1,8),(0x688c9,1,9),(0x6870e,1,10),(0x68a15,1,11),(0x68ca1,1,12),(0x3e3f06b6,1,52),(0x5eb16c16,1,63),(0x3444f,2,2),(0x689d7,2,3),(0x68930,2,4),(0x68855,2,5),(0x68ae8,2,6),(0x68989,2,7),(0x68a80,2,8),(0x68a89,2,9),(0x68b57,2,10),(0x68998,2,11),(0x68892,2,12),(0x344fe,3,3),(0x689b7,3,4),(0x689f3,3,5),(0x689ed,3,6),(0x689eb,3,7),(0x689ef,3,8),(0x689d3,3,9),(0x689e7,3,10),(0x689fc,3,11),(0x689f6,3,12),(0x39f2dbb2,3,14),(0x1b34b8ef,3,15),(0x18415d0,3,17),(0x55576476,3,21),(0x396a548f,3,26),(0xab4d3b,3,33),(0x2722f03b,3,37),(0xb8ed362,3,46),(0x1c3a84e8,3,52),(0x34550,4,4),(0x6893f,4,5),(0x6899c,4,6),(0x689df,4,7),(0x689d1,4,8),(0x6898c,4,9),(0x68a1d,4,10),(0x689b8,4,11),(0x6892e,4,12),(0x2df8f762,4,36),(0x3443a,5,5),(0x68aad,5,6),(0x689e2,5,7),(0x68a77,5,8),(0x68a6c,5,9),(0x68b58,5,10),(0x689d1,5,11),(0x6888f,5,12),(0x344d6,6,6),(0x689ef,6,7),(0x68988,6,8),(0x689b9,6,9),(0x6891b,6,10),(0x689dc,6,11),(0x68ac4,6,12),(0x104a1f6,6,43),(0x63fb2861,6,52),(0xd0d6692f,6,56),(0x8a821e57,6,59),(0x103796cdf,6,60),(0x19df15ca5,6,63),(0x344f2,7,7),(0x68a02,7,8),(0x689eb,7,9),(0x689da,7,10),(0x68a21,7,11),(0x689bf,7,12),(0x237db8a0,7,58),(0x11aa3357c,7,60),(0x344d3,8,8),(0x689ad,8,9),(0x6896d,8,10),(0x689fb,8,11),(0x68a6b,8,12),(0x344ea,9,9),(0x68980,9,10),(0x68a04,9,11),(0x68a76,9,12),(0x34432,10,10),(0x689fb,10,11),(0x68b33,10,12),(0x344ea,11,11),(0x689ca,11,12),(0x34452,12,12),(0xa3c6638,12,36),(0xa5fb6d1,12,43),(0x20092e67,12,52),(0x97b70617,12,53),(0x5abe9f0,12,54),(0x3230c4ca,12,56),(0x648dca4,14,53),(0x2544bbd,14,56),(0x1c948196,14,58),(0x1b9ba5a,15,36),(0x553c536,16,58),(0x2b9839c2,17,36),(0xde57cff,17,60),(0x8fc5f9f,18,60),(0x2281933,19,58),(0x363c995f,21,36),(0x309950c2,24,35),(0x17a0dc98,24,56),(0x1efce1b8,24,58),(0x125f5061,24,63),(0x11e62caa,25,52),(0x1440f0a,25,63),(0x330a1924,26,36),(0x3a8214d,26,58),(0x1343d733,26,60),(0x5522502,27,60),(0xfd7fbb2,28,60),(0xcd9888e,30,58),(0xf4b161,30,60),(0x5c669e8,31,60),(0x43602062,31,63),(0xe79ea13,32,36),(0x143944d4,33,56),(0xf884e0f,35,60),(0xbe604a3e,36,39),(0x66184a53,36,52),(0x288bb3ab,36,62),(0xf74ca0,42,58),(0x3860e7,43,43),(0x2cf1dcc,43,50),(0x1b94ffb,43,56),(0x15bf95e,43,59),(0x660d320,43,60),(0xa43f2ba,43,63),(0x6f4740b,45,53),(0x4c1efe13,47,56),(0x41b9824f,47,63),(0x4639393,48,48),(0x177d1b0f,48,50),(0x17f3f37,48,59),(0x47d29ce6,52,61),(0x2a0eb0c2,53,58),(0xe0ff125,55,58),(0x2226a5ef,55,59),(0x25fb093c,55,60),(0x980d6498,56,62),(0x2b637c2e,59,62),(0x1174caaa,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x756b106,![2,0,0,0,-2,-4,-1,2,2,2,-3,3,3]),(0x4037bc,![6,40,-22,0,-5,-20,11,0,8,8,19,-2,-19]),(0x1c007d,![15,25,40,0,-11,2,13,-26,-3,-3,-8,-15,11])]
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
theorem conclusion : AffineWireTree.Solves t5458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5458

namespace W113Vega13.C08.N5459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x144430b437f8fc1cc6a52ea2,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x4701482082228a5c0cd7f08,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x348e855e5007fa936e58d36,0x1001010110002,[.raw 2 0x1f775ff 35 0x143d3c3c323a55390f382d376e360f35042b01280182232c19141202931b013e020204]⟩,⟨2,0x1430b47103d93541b1d4ac,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2fa93911dd7ff12eab2255a,0x100100121100,[.raw 2 0x37df75f 12 0x13002013c0136012f040608]⟩,⟨2,0x1133a4a717e243cfe1d68a6,0x112011000011,[.raw 2 0x35f5ff5 14 0x13302013c013a0130020c02060a]⟩,⟨2,0x21890c610f11e36d478315a,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x5694383efbdeb05cdc8045a,0x1112011000011,[.raw 2 0x15f5ff5 14 0x133020c04013c013a0130020608]⟩,⟨2,0xfbc257e4e84a0479a692c6e,0x1001010210001,[.raw 2 0x1f77dfd 35 0x143d3c3c323a55390f382d376e360f35042b01280182232c19141202931b013b020104]⟩,⟨2,0xc03a1505fc2356c8e57319c,0x110201011001,[.raw 2 0x35fdd7d 13 0x193e012b012619070139020104]⟩,⟨2,0x1d5687cfa73924214a71940,0x110200011001,[.raw 2 0x35ffd7d 23 0x323e193c193a19361930012b0126320f01390206020106]⟩,⟨2,0x28302eba4f98f01ec02938,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x475a178b48b9ec79c62edce,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x52cb47b1e8005e5033e443a,0x112010000011,[.raw 2 0x35f7ff5 14 0x13502013c013a0130020c04060a]⟩,⟨2,0x14cccdf954300c0fd835f5e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x3a536c37a1f7ceb72e3460,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x3fc3d98021cc7d6a2eba80e,0x2100111100,[.raw 2 0x3fdf55f 14 0x13c013a01300206080133020c04]⟩,⟨2,0xcf015800c3bde3a1edd994,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404013302]⟩,⟨2,0x13f41ac0d02ef8764d37944,0x1000110121100,[.raw 2 0x1fd775f 8 0x13d022404012e02]⟩,⟨2,0xd4066ea55db202c5621076,0x110210000101,[.raw 2 0x35f7fdd 35 0xa3e6e3a0f393c360a3541302d2d022a0182240220161f1010040e01af1b013c020604]⟩,⟨2,0x134b0d034c5edc2f858f52a,0x110211000101,[.raw 2 0x35f5fdd 25 0x53b053a05390536052d0a240220041f0219020e0f15013c02]⟩,⟨2,0x42dce5c29f92273a10aacf6,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa3e053c053a053205250a2304190415020d0a0c1415013002]⟩,⟨2,0x39c272793e9c6de9ebc38ec,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xa59e36bb8735f7424baa8c,0x1011010200011,[.raw 2 0x1d77ff5 31 0x283e4b3c143a193914383736233514320a244623021d1c156e190130020604]⟩,⟨2,0x601a976d30077f720817254,0x110101001112,[.raw 2 0x35ddf57 35 0x13e020204143d3c3c323a55390f382d376e360f35042b01280182232c19141202931b]⟩,⟨2,0x4d9c1d24fbd2c620335acda,0x110211000011,[.raw 2 0x35f5ff5 16 0x133022404013c013a0130020c02060a]⟩,⟨2,0x1f4db8e4b1bd3b7d2c48dec,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x29c03338bdefd7213398e48,0x1001010100112,[.raw 2 0x1f777d7 17 0x1380130012f020c08193e012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5459.length) := [(0x44f4d4f8445a6726624161e,6,41),(0x58ced0b653d98fa05f11894,6,42),(0x1ab9fd5a7293df0bcbc26c88,13,53),(0x3d6df582598c3b809379999e,13,62),(0xa6ff49c6b70211044650d90,14,14),(0x14617afed5afe67c7d9251bc,14,54),(0x8fd706f747be8240e6f1c4c,16,16),(0xa0d6e1f7dcedb4b2c56be74,17,17),(0x2ae46b25be12333a1c00aec,17,24),(0xf6c17cc1449b23a4ab569e,17,43),(0x4f0173fc97d0a7ddd22cc64,18,33),(0x160846e9b869e8c02cddeb6,18,43),(0x26084a5a842d0e94db0192a,18,54),(0x7cd48985a94f24dc9457000,20,25),(0x26f7e11f6861abfbb9206bc,21,25),(0x2c907ec902d5bdd9d063160,22,31),(0x640b5bf227bcad1834f29cc,22,54),(0x3e031197a38f9e8359f10a2,22,61),(0xc94cab7ddf2a63446517920,23,58),(0xb36efcc8d602f6881b0ca98,23,60),(0x748172d25f04dcd7e90bf58,25,25),(0xa7e5bc2da89d2895d301280,25,29),(0x60185566b979ad3816e3360,25,32),(0x77d8551753e0b966d9db048,25,50),(0x850b6f72968ccab6189f22a,26,54),(0xd6cfb6d76f2fdb911abc772,26,60),(0xdb01fa5e0f8820e84c7fa8,26,62),(0xa48e9649f594dd0f7bb4c52,27,58),(0x95de17c496593783712ea56,27,62),(0x658825b9ce3f88f4e301acc,29,44),(0x1035ef883c5b5973ec20e4,29,45),(0x8ae687ff9767a74b555c590,30,35),(0x28dc215d55a23fc565e3838,30,50),(0x122d0c37fe7377c768ad240,30,60),(0x6b4e203e7ab1402f879b7d6,31,52),(0x9e72652bddef4797e07cb62,31,53),(0x20f590b6fc88c9f719e2c026,31,58),(0xc60bff1bcbe02d09ab4d622,31,60),(0x68381a6cb4d5f3000da6d76,31,62),(0x1c5d810d39b21362c1517cc,32,32),(0x1b44a413517c03a997a9f71c,32,48),(0xfe4facc817edb820d6bc566,32,57),(0x91acb18fb51b4016d6a3548,33,56),(0x33d78dfd718f9831f117f360,33,62),(0x56cbb13d800781b8dc44b1a,35,43),(0x9484496fc69f22de17fbe0,36,42),(0x35d65968fe21d646e4b8197,38,56),(0x1b3f41fe3fb8ffb17bb1cfa,38,57),(0x25177f4eec1bf1dc1699d3a,38,60),(0x793d217f54062573a0083d7,38,62),(0x231c191ec67adcbee82be94,40,54),(0x142800d08a976b2ba4a0e32,40,58),(0x1954f1334f029b3df0811ac,40,61),(0x2131eaac2e641f0d8ebce26,41,62),(0xaf193f38223e7e6666b617,42,61),(0x1f75dc285a32f14ef7d8a,43,43),(0x170e65e7e8263839e5c2488,43,45),(0x14749d2e80fff5c6c36333,43,48),(0x731096ebdb8d361d6a00da2,43,54),(0x5b0ffdc3ab1ca1f17b02645,43,56),(0x17ffc6a4db147612270c658,43,57),(0x22889ff8fc8ca674d75d38,43,58),(0x43a0159e55167849b39bb63,43,62),(0x2a9ec6561b61ac8104c9e70a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5459

namespace W113Vega13.C08.N5460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x90d4d5cef1b755f683fcc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x2ca3cafdddf198f27eb014,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x157ae04f36fe05b890bfc,0x100100211100,[.raw 2 0x37dfd5f 23 0x130021e3d053a01260a230c19081602140a0c0a031e13]⟩,⟨2,0x95a46ff4611e36c806dfc,0x112011000011,[.raw 2 0x35f5ff5 14 0x13302013c013a0130020c02060a]⟩,⟨2,0x344335e6618c3d02eebcc,0x1110011020011,[.raw 2 0x15f5ff5 16 0x1360206020106013c013a0130020608]⟩,⟨2,0x28f708463c557b5967d1b0,0x1001010210001,[.raw 2 0x1f77dfd 36 0x643c643a7d3919384b3701c8361935062b012801fa2350191418281203db1b013b020104]⟩,⟨2,0x5a5bd488cf391e29e9ecc,0x1001010111002,[.raw 2 0x1f7757f 32 0x193c193a14381e373736012b32230e190a1802160c1201a0036e19013d020204]⟩,⟨2,0xa98b30d172b40c2cd3f90,0x112010000011,[.raw 2 0x35f7ff5 14 0x13502013c013a0130020c04060a]⟩,⟨2,0x27de3cb8db554935220c4,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0x744992e1e326d9c684bd4,0x110210000101,[.raw 2 0x35f7fdd 30 0x323d4b3a323932363230192d012b012a1e1f0a100a0f019617013c020604]⟩,⟨2,0x2daa012861f73f89d81698,0x110201010001,[.raw 2 0x35fddfd 13 0x193d012b012619070131020104]⟩,⟨2,0x14a7c6bcacb6e6109fb5c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x8f1e9a16a25f1767a0b98,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x13c4a8a64afb4a0bfcf810,0x2100111100,[.raw 2 0x3fdf55f 14 0x13c013a01300206080133020c04]⟩,⟨2,0x1e46738d8a37a54d679d4,0x110211000011,[.raw 2 0x35f5ff5 27 0xf3d05360533021f021e021904180f0f013c013a0130020c02060a]⟩,⟨2,0x4fe51ffb2213176e4c120,0x110101000112,[.raw 2 0x35ddfd7 32 0x13d020204193c193a14381e373736012b32230e190a1802160c1201a0036e19]⟩,⟨2,0xb293401b8076a0e7ec2b8,0x110101001112,[.raw 2 0x35ddf57 38 0x13d0203020206643c643a7d3919384b3701c8361935062b012801fa2350191418281203db1b]⟩,⟨2,0xa64178133fa413020c0,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13202373d373c05343c30052e012b78231a1902130c120c11220e0c0d7d1b]⟩,⟨2,0x506c4b4507b0d25f32000,0x1001210100110,[.raw 2 0x1f777d7 15 0x139020104193d012b012632031909]⟩,⟨2,0x3767efd7c251aa42659ac,0x110201000111,[.raw 2 0x35fdfd5 14 0x13d020204013c01370136020608]⟩,⟨2,0x2af932c83cfe46ee5778,0x110101001012,[.raw 2 0x35ddf77 25 0x13d02030402ac39192b072a0d2602ac2301821a3c0e04f10f]⟩,⟨2,0x4de85c8f65dac49995630,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x928634fdee31c4dc7c58,0x110200000111,[.raw 2 0x35fffd5 18 0x13d0130012f020c08013c01370136040608]⟩,⟨2,0x65a2f75d3a62f46a764b8,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x5cab1dec8a2233dba1a18,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0xeffe6cc7154f5bc32688,0x1011010200011,[.raw 2 0x1d77ff5 25 0x1e3d1e3c1e3a1e381e3601293c230a160c1455130130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5460.length) := [(0x88c1f1016a9a1defc5f360,3,13),(0x235082be2bb2f43b5388e8,3,26),(0x53b3c294d2fe196d17ea88,3,33),(0x11623f7a813004510cf844,3,38),(0x7cde9f047ea2392e5f2d0,3,40),(0x2d54b6bae2affce958d88,3,41),(0x120c272bdcc259e576d8ac,3,43),(0x2988ad50e852c3df6f7f0,6,40),(0x116774a0dd517185c05a4,6,41),(0x16631d52163e142e674f10,13,18),(0x873a3ebe23801da69902c,13,51),(0x33c5260f6ff11839661544,13,53),(0x35c227e40c07c460fdb128,13,61),(0x16d0dc7975b2d08e81c83c,14,14),(0x1dfdd03b35271c767186b0,14,54),(0xa3c0b0d26f2f9958786a4,16,16),(0x1e12c84e327503312aad50,17,24),(0x968507ff60be9d53f27f0,17,33),(0x7d0140fabd61601ec868,17,43),(0x31059acb93e459c326acc8,17,60),(0xed80c0b86d66990468b10,18,32),(0x691ef6e3074152047f470,18,43),(0x18005aacab8e777bd0bf0,21,25),(0xc6997e121fcbdb2a17bd8,22,30),(0x153db04a7c3733cdd84198,22,54),(0x17a4b7daecf58f112a838,23,32),(0x1c78f97ea06036f9813434,23,58),(0x349d3cf28fe97cecd5d0c,24,57),(0xef6ac9ab2213a260eb0d4,24,60),(0xa155e449b264a20dd1498,25,25),(0x17ea22717fd3e1eb71b68,25,29),(0x9222450a2cd8227af9538,25,32),(0x43613187b82cb28ba591e8,25,60),(0x1a3a47e803fc4716b360a0,25,61),(0xe2ebab7d3d51ee113218c,26,60),(0x31b684248c6555aad2ded0,27,61),(0x145806631d74d68bb9c48,29,44),(0x1ae86ba8110dfbbec8afd8,30,59),(0xcb53e049d0d49a387e3d0,30,60),(0xaebcacb686b7fe10ab434,30,61),(0x18795b003bff57e1ce6d30,31,58),(0x744d8eb47139ccd56c3ee4,32,48),(0x80380e600197467af0958,32,56),(0x135c4b3ecc462bd6385898,33,60),(0x3d240dbe719feb25db578c,33,61),(0x91d4cd9125dc985074404,35,43),(0xbc17eab23aa50ff4cda0,38,44),(0x3486d77d5f51d307c6034,38,49),(0xe990cfe6b61a4826d794a,38,56),(0x10e6729df414be419b868c,38,61),(0xb8013d04387bdb59cd62,40,48),(0x2b498cf67e53c1cdd5670,40,54),(0xfffaaf6fb2e092a1816,40,58),(0x208cd704fbee2412c2d4,42,58),(0x2511c731d8ec78e5075f0,43,48),(0x1a3dcabf85d7a214c7bd2,43,49),(0xfe8840cbf89f3211fba08,43,54),(0x583b356acf554a06433c,43,55),(0xf7da89ea1c2687e512b28,43,56),(0x85c7f791281687fbf1b92,43,58),(0x100d029b1c84fb35bee196,43,61),(0x61ba40df882ba56de427a,47,56),(0x7d5a14c5064e0f3c5c7a73,50,50),(0x557f9050ddeff6d6cc109,51,51),(0xcdfc7b71471901ae45b83,53,53),(0x2bec937f416cb5f0deb6b3,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5460

namespace W113Vega13.C08.N5465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdea4959dace2d3d224b2,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x99243e53b7a049ed6a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x9f65971422e1a1e4918a,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x41d4795c29606c745d28,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x53150c76c20fb7f1250e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x7441aade03e4f3b5f1ee,0x100100211100,[.raw 2 0x37dfd5f 27 0x13002233e053d323805362832012946230220121d0c155a0c6e17]⟩,⟨2,0x39a81f9bc7a5921c8576,0x100100111200,[.raw 2 0x37df57f 25 0x130020a40053f053a0539041d02190211020e0a0c0a060f15]⟩,⟨2,0x3470c487bfa6bf358c00,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x712f3effb31f1113f586,0x1000110121100,[.raw 2 0x1fd775f 21 0x540053f0536053014240219061802111411012e02]⟩,⟨2,0x40f137d8d5a61b21194e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xa15a99f8e73a9f740c04,0x1010010001211,[.raw 2 0x1df7f75 25 0x14002053f053d0a390f300a2d0420041d04190411040e1915]⟩,⟨2,0x3f756cf58cb24ae49026,0x111020000011,[.raw 2 0x357fff5 23 0x1350205400a3f0536052d14240219041804110a060f13]⟩,⟨2,0x4023ef9002ee0a116bb0,0x1001010210011,[.raw 2 0x1f77df5 23 0x53619351930012b021a16190c140213280c3c13013b02]⟩,⟨2,0x778cd0d5c612094f0954,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x5db7b57dc6069bb0e3cc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x866ff46c94582d2c088,0x110101201100,[.raw 2 0x35ddf5f 23 0x13b02053619351930012b021a16190c140213280c3c13]⟩,⟨2,0x6ed36f3d32f7a2e0c64e,0x1010020001111,[.raw 2 0x1dfff55 16 0x14002013f01390136012d012c02010c]⟩,⟨2,0x47595c0d25d0cc9a2aee,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5465.length) := [(0x38e5b02e95a9da8e4bc4,1,42),(0x85a7aabe49066e44e6c2,3,38),(0x1fab42f8c86e469f088fe,13,53),(0x8194b65be2388cc23524,13,56),(0xbfb4b067cd241dc8e286,13,62),(0x7094bac4cf587a39c91c,14,56),(0xc4bc247bcbb6aa3b40e,14,62),(0x238159b32af4d22fde51c,16,48),(0xa16db82a7cccff9f0b88,16,64),(0xb3e7b3388c5c79cfcb30,17,17),(0xd936b1597127b75a110,18,25),(0x11129f1428cea1d14998,18,45),(0x3fd319cf7d163adc8664,19,25),(0x1eab18e3a21a43555c920,19,36),(0x229b562423ee38f917102,20,45),(0x150188adbb54e72715ac0,20,56),(0x13ec9c7e2cc5091a132ce,20,63),(0xb7c9595466185e2e5598,21,56),(0x1643527f8c3ead62e964,22,25),(0x69e3148a81c15acbb86dc,22,36),(0xc040ddd11f9ac2b0626,22,63),(0xe718f194cbe85181bf00,22,64),(0xb9f414b3ee4456a6bc74,24,35),(0x2487d4979902c42215474,24,56),(0x1b87b321844799834bb30,25,35),(0x8563056aaf1daa311134,26,56),(0xcbf628aebc3ce7ecf570,26,62),(0x11fecd823edcc28ebc45e,26,64),(0xbe5d90bf55e03ce505f4,28,36),(0x71ce6e7ebd29d7d7dffc,28,45),(0x5a372c8a2b1b72faa554,28,63),(0xeb44f805757bb3448e18,29,29),(0x2ba1d8391770848fc3a9e,29,56),(0x193d94dddeb41d535ef3e,30,63),(0x179d3aa24b7b39480cace,31,53),(0x780dbcaa92640c17e586,31,62),(0x587679b4ba05779316ce8,32,36),(0x3efb2375592ebb292abe,33,64),(0x3acc6898691d301ca684,34,43),(0x3e4c209c807d0f321636,35,43),(0x3a66b04a9a41ab5501b6,36,42),(0x880230d251a803c71704,36,43),(0x115022781c02b1b82882,38,53),(0x1d0777a1c2fc743c377,38,56),(0xd4e899ab24b5e30e30c,38,62),(0x174941f7268fbaa62ba3,38,64),(0x18dd22ded3973150c034,40,44),(0x7645e7a6fcd3b673154,40,45),(0x363b3d7226162e11234,40,53),(0x2cd3448deee59129b167,40,55),(0x3454e9b4a2aa9cf6e327,40,63),(0x332f864d2585944aae37,41,48),(0x592953d04fb97be06da,41,53),(0x97224b63f24bb7f3628,41,56),(0x2640b374caf4f488204b,41,64),(0xa9da6f15a2a620af88b,42,45),(0x1bd9c06268874a712808,42,63),(0x36b13fa3bc5b218c2976,42,64),(0x497cf679055704bd64a7,43,44),(0x8dcce363f176c1b5df2,43,50),(0x9a3619e8747b8ce5915,43,53),(0x3ac81d933ba86efeef60,43,54),(0x74e97947f9882e1615f,43,56),(0x4b9acf0cacd33311cc65,43,62),(0x5a788533fc16d86e1e6f,47,53),(0xdbc5658e3599bd654c68,50,50),(0xc2a6a8119d59a4582889,53,53),(0x266226e0e78c8d71fa34,53,61),(0x30cf9995e021e58f9aaf,53,63),(0x6258a05fc29bbef15a18,55,58),(0x5c725fb9f23691ae8012d,55,61),(0x13371c49af8bbafa4db61,58,63),(0x14946853b74bbb26c6c02,61,63),(0xdcec38071cad0cd4395e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t5465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5465

namespace W113Vega13.C08.N5467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3db6c04c0af86270b59592,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x9ce52c0fd9bedbc3656f8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x2599940797b5171e2f051c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x24c0756170340cd50904ec,0x100100211100,[.raw 2 0x37dfd5f 27 0x13002233e053d323805362832012946230220121d0c155a0c6e17]⟩,⟨2,0x24470ecc803b855acd42e,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x37d0f047640133eb9d3f4,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x1f94ae31c10412958060,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x9aa502cefa783bc2e8058,0x1012010001111,[.raw 2 0x1df7f55 12 0x13e0130012f020c08014002]⟩,⟨2,0x234e55fd7dcfa36f20042,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x24e99a3417bdf4757c6fca,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xcab3cd84eabdd6cfcfb14,0x10210001111,[.raw 2 0x3df7f55 14 0x13e0130012f0224080140020c04]⟩,⟨2,0xf5170198fd721a2a685a,0x1001010210011,[.raw 2 0x1f77df5 23 0x53619351930012b021a16190c140213280c3c13013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5467.length) := [(0xa33840c3f4d96d1ad49a0,1,18),(0x5e5c24ea68dc44be8b0e18,1,29),(0x2d656b70d7b7cf2ef7c,1,40),(0x13477c4daf6d4935664cd8,1,45),(0x30abc999cf3ce7c5e7a5a06,1,53),(0x218b357911dcba6e2c9292,1,59),(0x8e5162e309c5ef8d8997e4,1,60),(0xa58f9341d5a68eb3d2ad98,13,36),(0x5a2fecababd05b91236b18,13,65),(0x20e92226d954c294c9bf8,14,45),(0x168840dde87d19bb1eba3e,14,62),(0x1705e22cd01326cb16ea58,15,36),(0x21bf81a8c3f3a2e2b88c6,16,43),(0x1fd224ba4feee94a600a52,17,52),(0x40ce0fd4c64188b8d95cf6,17,56),(0x2c0e47e2f6404ddce218,18,43),(0x1356eb97942c47705d508,19,43),(0x120978b83170cf954506a0c,20,36),(0x637a926f29555a9f707a8,20,48),(0x907e0bf6bcf1e8cf3888a8,20,56),(0x16b1d51c4f70825c8532c2,20,63),(0x52adfe4cf44b19a8d63b0,20,65),(0x8f3962bc75cbfc0628ec64,22,36),(0x7171f9d1ca6aa57111dadc,24,53),(0x1cccecc9aa2f2c51f07674,24,54),(0x1ee1bd571e0a225b6d65ae,24,55),(0x2c663247ae40e5cc42088,24,56),(0x3b154759975d010ccd85aa,24,65),(0x1dcf8d3d690e67e36e668,25,43),(0x2803c132628a5f8c50bfac,25,56),(0xdb6ad720e0496a6649488,25,65),(0x197e176002f6390d2c1a66,26,65),(0x2e827fc64117d6ee93ba42,27,65),(0x37a23e7036e4f6d8a086ce,29,45),(0x3be6b2bf969fd74e82f974,29,48),(0x6012866719836ce61dbcc6,29,56),(0x1e5cf7ca5e61ad3060c766,29,60),(0x7c0446af16809b94980a2,29,63),(0x3570224ee6be624a1e5a56,29,65),(0x2b877cec755b80b1fd9ba6,30,65),(0x68a4b2f76c39efb8c4d69a,31,53),(0xf9d2f25d0f77c403caf60,31,62),(0xdba9a34b6455305d162950,32,36),(0x53f0675f7fdcdc7380e37a,32,48),(0x16826676a5e65868501eb0,32,52),(0x149a54d37209b110724a5c,33,36),(0x8a290beed259d634132fd8,33,52),(0x78d382960af4f1c126b3e0,33,56),(0xf22b7820217040e0e95548,34,63),(0x225513b598e03e9962c294,35,43),(0x2ae31dcd0705c5b92939a,36,38),(0x9d845a58cb5d7af49efc6,36,41),(0x2e945d7ceeb5f1352791fc,36,43),(0xf41c19106a3f02b223774,38,65),(0x31382c7df6c47284bf83,41,43),(0x4f80fa4506ca67c471d65,43,44),(0x5b6d8a5dd53984da79490,43,54),(0x2fd511199f035682a79e,43,56),(0xcc36acfce3b5f45daf3f,43,62),(0x16addcc00dadff9ae5c93,43,63),(0x18e8fb9e937553f226e522,43,65),(0x1c81af0927cea2b5a9742e,44,48),(0x329acdc4a1d0dba9fd7ad5,45,45),(0x658d1d169c68438a1e7627,47,53),(0x93772d15921d94a084a42c,47,56),(0x57865906166c2490b6a4c6,47,60),(0x226e920e69b04923f073d4,49,62),(0x24b88d015da416bd654a78,50,63),(0x58ff9744e6fbef73130798,52,54),(0x256283e5468934c1fa2e98,52,60),(0x900119ab55161d30e91ab0,52,63),(0xcddc844fdacabd3caf17c0,53,54),(0xa0d2490c3b863c3741999,54,57),(0x66b185d2907a143c72f328,56,63),(0x70631cffee0fae65f79264,57,58),(0xbfa318f390cb15af3d5861,59,63),(0xd9a8230823f2989c10c586,61,65),(0x599bd7c3dd93237c7eb3c2,62,62),(0x2434c5e6d47964fb36c3c,63,65),(0x64bdb6d8a9d7fbd121fdda,65,65)]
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
theorem conclusion : AffineWireTree.Solves t5467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5467

namespace W113Vega13.C08.N5469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xcd97b5b7ad964d9de6a036,0x211011000011,[.raw 2 0x3d75ff5 10 0x133020141013e013006]⟩,⟨2,0xf7cbfa828cbd7e07e35896,0x1211011000011,[.raw 2 0x1d75ff5 10 0x141013e013306013002]⟩,⟨2,0x7ce13d97be991abb7ed52a,0x210010000111,[.raw 2 0x3df7fd5 10 0x142020141013e012c06]⟩,⟨2,0x11e594ac928db3e3062685e,0x210010001111,[.raw 2 0x3df7f55 14 0x142013e01300601410140013e06]⟩,⟨2,0xbf4605810f63233e0ade28,0x20110101100,[.raw 2 0x3fd775f 10 0x132020141013e012e06]⟩,⟨2,0x2f2b2906c059bddfcee6e4,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020141013e013306]⟩,⟨2,0x42616a7ff5c35edabb4846,0x1200100111100,[.raw 2 0x1fdf55f 10 0x141013e013006013302]⟩,⟨2,0x63eaf35417909639c3a48a,0x100100211100,[.raw 2 0x37dfd5f 27 0x130022d41503e053d323805362832012946230220121d0c156e17]⟩,⟨2,0x12d9e134b65d31d23c1c4e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x141013e012f06012c02]⟩,⟨2,0x28a3ad5cff5378220a8688,0x1012010001111,[.raw 2 0x1df7f55 12 0x141023e0130012f08014002]⟩,⟨2,0x11e4ab9e975776ec248c8b6,0x100100111200,[.raw 2 0x37df57f 12 0x130020141013e012f020608]⟩,⟨2,0x28ad68cca4c20ad405e036,0x1200100110100,[.raw 2 0x1fdf5df 10 0x14102013e0133013006]⟩,⟨2,0xba55908809832fe012cae4,0x1001010210011,[.raw 2 0x1f77df5 25 0x14410f3e14350a30052c012b021a1019081402102d15013b02]⟩,⟨2,0xbbbf639b517d99895a98d0,0x110020000111,[.raw 2 0x35fffd5 23 0x142020a40053f0f3e0536052c14240219061802111413]⟩,⟨2,0x13ae0d7dfb40fdd80fa7fee,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x9ffbb0d98d02c3427cae00,0x1121001010011,[.raw 2 0x177ddf5 10 0x141013e012e06013202]⟩,⟨2,0x12c6cc1ee7e7c66b58b3c6,0x102101011001,[.raw 2 0x37ddd7d 14 0x13e0130012d060141013e013d06]⟩,⟨2,0x30b6839280d8a80fe97dcc,0x1101001211001,[.raw 2 0x177dd7d 16 0x141023e0130012d02230a013d022404]⟩,⟨2,0x826de8fb1b3a469587b384,0x1001010101102,[.raw 2 0x1f7775f 16 0x141023e013a013802300a012e022404]⟩,⟨2,0x34c59321aee4e5baddb934,0x10210101110,[.raw 2 0x3df7757 10 0x127020141013e012d06]⟩,⟨2,0x1f1e87a8f6ecc4f5db2cf2,0x1012010101110,[.raw 2 0x1df7757 12 0x141023e013d013008012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5469.length) := [(0x10c827771ec6d77baf6a16c,1,13),(0x3968ac1dfd335e154860fc4,1,14),(0x4185f9010a5b49cda422b4,1,16),(0x38fb777149e9007dfd4f968,1,19),(0x35562b6efcd16f814d9e2,1,41),(0x33ab1b38f2d634edd9a3730,13,52),(0x32d1e01fa3343b41ead9cae,13,53),(0x1445590e4f892b09de5634,13,56),(0x116fd2ddf1de5eebfb5eea0,13,62),(0x13d144b6480b969a2d30ec6,13,66),(0x2a39ae57287d3568fdfcbc0,16,36),(0x27d111c5d9335061850c96,16,43),(0x43a48f03ce3fa1a2ab4f7e,16,48),(0x11488d2ce7371afe759408c,17,17),(0x1fe5d2cb54498af3c12674c,20,36),(0x3380642e55f25ac3bb2dfb0,20,56),(0x272f8e72981a6fff9c2204,21,62),(0x660dc777ab2ed0f440d676c,22,36),(0x7fe74062cbd7a30c87f6ec,22,62),(0x20d58158ed30d1c91dcc528,24,53),(0x236f9c05f1d216370be95d8,24,56),(0x2999260bd653ca3358d2cc,24,58),(0xc9903c09f4c7a593d15700,25,35),(0x3e29bd70e7c9d79cb567c2,25,43),(0x5ecfbb945a6e4340a7985e,25,47),(0x23c52622a149927f164cd3a,25,52),(0x448584a1b293a10b0b8157c,25,56),(0x2938d5f9848c507f2b9c74c,25,58),(0x29145d0825c6407b1218ebe,26,62),(0x2b95ee2ebdd43ea92342ee8,27,62),(0xb5bacd4daa197dcd390aae,27,63),(0x18b73ab307f7fa5612e56f8,28,36),(0x157dd81228b6c16a5ca0b4,29,29),(0x42a9e09a2e451e751010cd8,29,36),(0x4f6f8d34a053d27656be082,29,45),(0x478ba447d978b2fb9f96fdc,29,56),(0x3230390cb737192d90b2d96,30,63),(0x40c873554e03a782e6b1fec,31,53),(0x31880d24e76836b7eeaede,31,63),(0x3e7b8d97205e92bfe5a11f4,32,36),(0x1a96d799276a78fae4da3d4,32,48),(0x220ca620ff614dd8c41798,33,53),(0x3400ee3e82668b4cc8935e,35,43),(0x1204f109b28e906f2f3e9c,36,42),(0xda47ea49224cbe8c655a00,36,43),(0x6ee437b9a59ee9fe4d67016,36,52),(0x132608b8211e8fde22fafe,38,55),(0x106eddf96707f63e3afce2,38,56),(0x5c07b0fa9785e91fd26415,38,62),(0x305909eda2a7760dc895cf,40,62),(0x3c753e19b63a0519d9e4db,40,63),(0x2ae5f3d0765e5b61513ea,41,62),(0xf55e1cc3841d2b49885f0a,43,44),(0xadb23e959a22889348d228,43,54),(0x3d81f993d56102e4931c98,43,62),(0x2237d9598390196de75102,43,63),(0x1f426e325339ceade17d72,43,64),(0x16885ccd1fb38caacc079be,47,53),(0x106ee53245c82cd250e4a59,48,65),(0x1fc609cde8f5642d1e79efa,50,50),(0x2e2ed2c23b81beacdc5cc82,50,55),(0x2c8ad6f765ce5f77189461c,52,54),(0x23836ea6abdac67ee5d0da,52,64),(0x6e56e2a16e9d724f78fe35,52,65),(0xaa4d0ddab7b7cde8cfb240,53,63),(0x608ac9c7c47c251bbc163cc,54,55),(0x440f9cbb00cb2af6d3d6ba7,55,61),(0x19e40c76f4355648a4600de,55,63),(0x133d740ff7a67da4a319e8c,58,63),(0x1677115ad60631ced191de1,59,64),(0x44f0a99cc7d6f7a15b65211,66,66)]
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
theorem conclusion : AffineWireTree.Solves t5469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5469

namespace W113Vega13.C08.N5470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x669ab56d098a9254449e3120,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020141013e013306]⟩,⟨2,0x2ba010590db24a566b14cc0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x141013e013006013302]⟩,⟨2,0x1f619fbe25413a40261835e0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x14202013c020104]⟩,⟨2,0x1a057e81ca73305fdbe0a1f0,0x1002101111000,[.raw 2 0x1fdd57f 35 0x14202193d01fa3501e13001962f012b01260a210a1d1e1b141a14160a0f640e03f41b]⟩,⟨2,0x5543b88d69f787fa11340b60,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c020104014202]⟩,⟨2,0x39bae4a9626134d48d218130,0x110210000111,[.raw 2 0x35f7fd5 21 0x14411435142f012b2824081f0a1b0a104111014202]⟩,⟨2,0x121a514a2ab279799a7d9dd0,0x100100121100,[.raw 2 0x37df75f 25 0x1300228420f41143f0f3e232f012b28240214020e180d3c15]⟩,⟨2,0x193a076dfa9aa97ba573e3d0,0x100100111200,[.raw 2 0x37df57f 23 0x1300228420f41143f0f3e232f012b282402141a0e3c13]⟩,⟨2,0x30bc2fbb75cd3d04fcab05f0,0x1100100111200,[.raw 2 0x17df57f 27 0x141013e0130060a420f3f053a142f0a2d0a2402210219060e1e13]⟩,⟨2,0x2b6fe4e51fe444a886f301b0,0x100200111100,[.raw 2 0x37ff55f 17 0x13002143e0f391e24061d0215020d190d]⟩,⟨2,0x24c03ec1f3bcf81099dd7010,0x1011011020011,[.raw 2 0x1d75ff5 25 0x28420f41143f0f3e232f012b28240214020e180d3c15013002]⟩,⟨2,0x34b8c701bffda4cc27aec7a0,0x1001010110002,[.raw 2 0x1f775ff 41 0x1e14202c53902933602933501af31162b022804a623018219281814161412079d19013f0134012d06]⟩,⟨2,0x51be8037206b45b810c8aa80,0x20110101100,[.raw 2 0x3fd775f 10 0x132020141013e012e06]⟩,⟨2,0xbbf14efcc9b21450bd58420,0x1001010210001,[.raw 2 0x1f77dfd 41 0x1e14202c53902933602933501af31162b022804a623018219281814161412079d190140013f013406]⟩,⟨2,0x22a34dad6d888b73d1821310,0x1011011200011,[.raw 2 0x1d75ff5 42 0x6874201e13f08b33e08cc3d06eb3b0c8e3805a33604a6341a2b332901c823321d02ac1518ce1b013002]⟩,⟨2,0x378c8660ce35ece78eb8490,0x11011001211,[.raw 2 0x3d75f75 27 0xf3f143e053a053705300a2f0a2d0421021a0211020e1e17014102]⟩,⟨2,0xe10276cbe6805adc4d04c60,0x211011001011,[.raw 2 0x3d75f75 10 0x13e0133013006014102]⟩,⟨2,0x6ddff1cffcab60e22e41ef0,0x10110201100,[.raw 2 0x3dd7f5f 14 0x132020141013e01380130012e0a]⟩,⟨2,0x23f06b4356d9c91adf3312e0,0x110010200111,[.raw 2 0x35f7fd5 29 0x693f053d733573300a2b072a018223081e021630101a0e01f517014202]⟩,⟨2,0x2d949bf57583ecf63e4fc860,0x110010200101,[.raw 2 0x35f7fdd 40 0x2ac4108b33c03903a05a335058a3203c2302d2b202a0328119823781202b6101198190142020104]⟩,⟨2,0x354336dfbc3daa1bd2d9a0a0,0x1001100111200,[.raw 2 0x1f5f57f 16 0x1420141013e0130012f0a013c020104]⟩,⟨2,0x287c6ff88ca43d537df5b580,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x6524bb3562a37f73f799e10,0x1001120111010,[.raw 2 0x1f5f577 27 0x2342053f0a3e0a361e350f301e2404190e1802105a012d17013c02]⟩,⟨2,0x23faa0a3ecfe238280d5420,0x10110201110,[.raw 2 0x3dd7f57 12 0x127020141013e012d022308]⟩,⟨2,0x224a5e4a9f71ed5aab736bc0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xaed3606bc10ca425ef03040,0x1012010000111,[.raw 2 0x1df7fd5 10 0x141013e012f06012c02]⟩,⟨2,0x239c697ed8470d027f0e8c50,0x120101010011,[.raw 2 0x37dddf5 20 0x12e02240401420241013f023e013a013501300e]⟩,⟨2,0xbefa933ad5770c50b4fe250,0x110101010012,[.raw 2 0x35dddf7 16 0x12e0224040141023e013a013802300a]⟩,⟨2,0x36e0f3b3286727f2673ce2c0,0x121001010011,[.raw 2 0x377ddf5 17 0x12e020142013f0139013601340132020d]⟩,⟨2,0x24e55f124d82ac6472a7340,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xfcb203be9330c0cbf851490,0x1121001010011,[.raw 2 0x177ddf5 10 0x141013e012e06013202]⟩,⟨2,0x1c5473988ce616bd0f352e10,0x1101001210001,[.raw 2 0x177ddfd 12 0x141013e012d022308012702]⟩,⟨2,0x1aa2b608da110a11e9b12990,0x110101001112,[.raw 2 0x35ddf57 41 0x13f0134012d0601e14202c53902933602933501af31162b022804a623018219281814161412079d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5470.length) := [(0xbfbbcf51211cc870079ad9d0,13,52),(0x9d79d9ea05af7c9e807c98f0,13,53),(0x12cba1e45cef18da569ddd9e0,13,62),(0x278f16f61e0a4de9bea218e0,14,14),(0xe9cc591951c2fb76a7155840,14,53),(0xea4e73ca3dbdbff578bf6bc0,14,60),(0xc1a535e40c54a100e3217480,15,52),(0x134f2575a2943deef7fbe2d20,15,53),(0x4e09a723e401df205ebb060,16,16),(0x1e5f2be8ad0bc3f63dd6ed80,16,22),(0xf50b1c7910a42f660359446,16,43),(0x5b0317beed96a250878bfe10,16,52),(0x16e35785fb6052910ba2e910,16,58),(0xa41ddaa6b8dd118643f4bd20,17,65),(0x6146df60cd4555addc2140,17,66),(0x126b5cd5319ef3256a202a08,18,43),(0x18549651a7fffebfea0bf1d0,18,66),(0x57029c77983102cf548e7da,19,43),(0x13b52b6ebfc5abd3c974d7e10,20,56),(0x4195a55c92a42c57dd0692a0,21,53),(0x7907ab5415fa01198afe210,22,62),(0x432ccd6affc3d0f062df4190,22,63),(0x1f0d597dee2d18d7273831f60,24,35),(0x9d6991a9a0c39bcff526400,25,29),(0x7fc1c9aa35bb0bb1c54e880,25,43),(0x56d36b9f688bb1d2b21b29b0,25,58),(0x5f99af1532ff60301f3fddc0,25,61),(0x1c012584358b1867360a6a80,26,53),(0xe7344fce3bc8f498da74a80,29,29),(0x7e6d4bec11af3ea46e6db6,29,43),(0x1768f2960ec85b27e6a1632a0,29,45),(0xd25c218d2edf42d4254d666,30,43),(0x239ad186c48bb1ddc27bc60,30,63),(0x121e5a735e4db6a93157c3db0,31,52),(0xf8ceb899bcd99939a21da080,31,53),(0x54a7a040ad09cfa1f03dd4c0,31,60),(0x17e4b3b95575e85e1d616ae60,31,63),(0xaa3bd3e1872b2758956cb660,32,36),(0x2f2d200326293317479a3cf0,32,48),(0x1ade1d538fa6abd19848b560,36,38),(0x3287e59cca18f9904996dcd0,36,42),(0x330cc41e071265c2672f024a,36,43),(0xdc8816280e39e7a11933b70,38,48),(0x116ad6de31c8e0cfcaae8c0,38,56),(0x18577af86ca86028fb1c66c,40,43),(0x89dc1d1ee148a6991009198,40,63),(0x212540df1779ec9aa0c171a8,40,66),(0x2ba08068f0a020eb1a25b7c0,41,63),(0x27dbd43637d4a8ac031041a0,42,53),(0xf9c739b8168b3c03ccad00,42,58),(0x19577d158c4bc13542c87d00,42,63),(0x12102b0fdd7dcc1e9d05c40,42,65),(0x9c72074250f06bf57e262f,43,43),(0x41bd58fc72b307d9a02602d1,43,53),(0x2dd7f68d355a54d026a5f3d4,43,54),(0x1a3e8fa447b3e0b9e622926f,43,56),(0x14a195e01a9ebf8ec6515c0d,43,63),(0x383e00f306d7e118a28fd6e60,50,50),(0x90d5a9de066c32234cbfecf0,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5470

namespace W113Vega13.C08.N5472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x56c9e07c38310da7842cde6a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x6c04b1b9d8f8ec058b0ed08,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0xcaa62205d08f916f4fa3fc86,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x83f001303f57c2b7f5947c0,0x100100211100,[.raw 2 0x37dfd5f 27 0x13002233e053d323805362832012946230220121d0c155a0c6e17]⟩,⟨2,0x153f7b433f693d58425ea506,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xa0ea363cf22df1f1e8cbbcda,0x1001010210001,[.raw 2 0x1f77dfd 39 0x5d53f7d3e01963a01963702ac3603a932062b012808fe2302e81978180a160ac619013b020104]⟩,⟨2,0x6623625368f43d6265068db2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x1b983d8f7243cc38c671a738,0x1001010110002,[.raw 2 0x1f775ff 43 0x5d53f7d3e01963a01963702ac3603a932062b012808fe2302e81978180a160ac6190140013b012f022408]⟩,⟨2,0x634e8ded78d942f4b5de63f0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x88cad0ce8bc0f84ab2fbf1f2,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x172b438435dccd05cc7bb388,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xb42bb607ca999e6d3fc071a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x56d5f400d2627bed1f71ddf0,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x175f23c8bfcd29096ccc9fd0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x339ca6ad598072136828d638,0x110101001112,[.raw 2 0x35ddf57 43 0x140013b012f02240805d53f7d3e01963a01963702ac3603a932062b012808fe2302e81978180a160ac619]⟩,⟨2,0x1d795b2f1b1767d88830f1b8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x94f31276a5a85526e551868,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01380130020c02030a012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5472.length) := [(0x247e5e8c75df17e81a748054,6,29),(0x4d9295dacac29e7cf52f857a,13,53),(0x1b94749e7c157b0d0b7338a08,13,56),(0x984543ff4f019531425a10c,13,58),(0x2af0f33444959dbf0f9863de,13,62),(0x1c9d70c3f5d3b3547c9c4cf44,13,64),(0x6fe4effda96d22b4e23c8a4e,14,52),(0xa21793ae462a3b0df5f4b6d6,14,58),(0x3dff9b0f19b5f3b50925288a,14,63),(0x7a70d6452ee04c4045c8cf70,14,64),(0x3ed1393991c1c613d112414c,16,16),(0x82aea58ea2582bf2aacc4e7a,16,48),(0x1f743161c51797e79ec9f934,17,64),(0x9eb4ea8505248f259ee7328c,20,58),(0xacdd78ef373b95705fef5d74,20,64),(0x1ba0c17308c887a4fe00d5f24,22,36),(0x139f3983e2f0687a4198a97b8,23,64),(0x2b21b54753fd9078cd5844498,24,35),(0x2e30f37e896a895c61479dfa,24,52),(0x3121c9a8d0a4b45dc8dc51e7c,24,56),(0x10a7603cdf77769dac7637fea,24,59),(0xd792ba7e14c5abe5b6515156,24,62),(0x2a059a45a76513e22a1d1b0b8,24,63),(0x22788bd6c1d480c5bbb78492,24,64),(0xf4c1faa6206fbb806f94438,25,56),(0x2b9c07d8b913932a953ca66fe,25,59),(0xe2b9eb9c2e0c5a447e3fe1f8,25,63),(0x8dc1f011b548b45ed09c8a1e,26,62),(0xaaf93ae50038175e3e88cc4,27,58),(0x10ce122b36f260d45588a39c8,27,62),(0xfa144bfa05e3f8f44eed900c,28,36),(0x5b7068d07b5a78add7a42eac,29,29),(0x4236676447f0fc80a0f19baa,29,60),(0xc1dc819f47271916fc60dd80,30,35),(0x42c966c11a02316b99115eb4,30,53),(0x105265293ea82e0f56e4e3300,30,59),(0x3bd1748e5b8ebd75ce670088,31,54),(0x60cbb6d9a76ceec3aad43450,31,62),(0xdf7b66ea6d9dedc4d637dfe8,32,36),(0x1e6deb69033fd0ee61ef7aa6a,32,48),(0x9b8e9c30e38df54fd664cec0,32,55),(0x3e63348be096f16a8bb27e4a,32,59),(0x8e4204a0f4ef3fa35b91d6e,33,52),(0x40acfbf2650ec6846195e088,33,59),(0x2b70afbe86f8b94be4512822,33,63),(0x54299d34c6dd42cf90cd8b10,33,64),(0x89a5fd950eb6383e807788e0,35,43),(0x5290c8d1d86b295dcda08b2a,36,38),(0x9066bab10f4126df2d7c9606,36,42),(0x570802194091c4e6cb640418,36,43),(0x34f2a97433bfba5cde94f82e,38,58),(0x135336f325d3af7f8a82d059,38,64),(0x690aa178730f9d326eda02,40,60),(0xe18672132e10d541bc34da1,40,62),(0x1259bbbb5eb6e00c787e7fef,42,47),(0x1115771c1bb37cc742729d42,42,58),(0x85b07377ac7549aa11cfdb4,42,60),(0x38035711409cbdbd8009f2a1,42,64),(0x1c8a1e95a00754393e588dc,43,43),(0x224b2cd8e17cbaa095ca7c83,43,53),(0x9f038cbd9d6043f6c0c4438,43,54),(0x268f66fa21290cdf3d0a5bec,43,56),(0x2fb412c1093e82332b523819,43,62),(0x2e0ca92144b628c7c7cfd3db,43,63),(0x205cd206c9d3f8e8f416a376b,47,52),(0x2bb56aef6253a97d9c0336d37,50,50),(0x179bdfc6f53b7aae7d1ea40ac,52,64),(0x2cedf307339bbe038372acb7,53,54),(0x23773b933f803f09765fbaf30,53,60),(0x9322dfe8d0f4ea6f88c5fb7b,53,62),(0x81ee22e885d4af672f380254,54,55),(0x16c6e9f040e399e7dd0c6e07c,55,61),(0x5cd420f11578fef13e71840be,56,61),(0xe8aa81f680ba51061aefdb8,62,62),(0x3fed22ea8a17c088e0323d3,63,64)]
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
theorem conclusion : AffineWireTree.Solves t5472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5472

namespace W113Vega13.C08.N5474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd40b6915f8477cac591c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x27da53c5098dc7513bb2,0x100100211100,[.raw 2 0x37dfd5f 23 0x130021e40373e053801293c23021d0a150a130a0c5513]⟩,⟨2,0xa05fe51cd15404c0a85c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x2ae3fa9feae79aebb5b8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0xba9cdfeb3eb478ff622,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xd4637f8103702592b3e4,0x1001010210001,[.raw 2 0x1f77dfd 39 0x5d53f7d3e01963a01963702ac3603a932062b012808fe2302e81978180a160ac619013b020104]⟩,⟨2,0x2e1be92464c4b158acf0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x634d2990ce6d3aafe8,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x8ccba414824ccee814c4,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x3b70dc384751f404f1f8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x2e9c6de12b0fe1ffd854,0x1001010101102,[.raw 2 0x1f7775f 16 0x13e013a01380230020c0a012e022404]⟩,⟨2,0x47dc35a68a5fc0d76b90,0x1001020110001,[.raw 2 0x1f7f5fd 39 0x5d53f7d3e01963a01963702ac3603a932062b012808fe2302e81978180a160ac6190141020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5474.length) := [(0x183f890e29d1540b0861c,1,29),(0x50232637bb388be716ca,1,52),(0x2200f1e5d7a203d2b50,1,60),(0x10128956afc2435cc8a0a,6,52),(0x93ca5540ed7b05f856da,6,53),(0xc2df3b5551aa488ae0b80,6,56),(0x176d6145eddba45239f8,12,43),(0x6bd6b8c4f75fc7af46ec2,12,52),(0x10b160efeb5fe4edc29b8,12,53),(0x48b6fa65853dc133a0674,12,55),(0x357fa40196920ca78e5ee,12,56),(0x23760dbcb45d695438d32,12,58),(0x143a859281f245d1dd0da,12,63),(0x222ebff186cd43ee2a476,13,56),(0x1110d8a30049bc4e89994,13,62),(0xf3ed07e5482d5b4d39fc,14,52),(0xaad775e57fe532d6dfc4,14,62),(0x1675312a8337ea7e6a7a6,14,63),(0xbbd236b9ec2144a5034a,17,63),(0x43f242ddf2b4a09be3c,20,43),(0xaca418250e72a1af16e8,20,62),(0xb2fbf5e6f2142364d696,24,48),(0x4bbdd93437d2bc283432c,24,56),(0x178264725ed5adb383f12,24,62),(0x1c54dd2356d57fe4fe612,24,63),(0x35e96c6c1fa681ef6cac8,25,52),(0x2610bd4ec917123ecfbf2,25,53),(0xac825652f0c6cea45b9c,25,58),(0xbcffbfe29e6ae81151ec,25,63),(0x6aa15540ac8f6a5289e0,26,62),(0x10da4430d6de4f6a70e1c,27,62),(0xf066e4510736b10d9248,29,36),(0x39e84d1b38d4f9c6266,29,43),(0xd274c3fdb1ceb8766fe6,29,45),(0x39656edabc06018cc890,29,56),(0xfa7e63cfc4656653674e,31,62),(0x7f4fb1e1a1e119f9fdf4,32,36),(0x10a2499888847f15f99c,32,43),(0xfd72a900a42a11112660,32,48),(0x55a7d0ef3dc17aa96514,32,56),(0x9588a4a1f183e988d0ec,34,36),(0x522a42c54f94e6353cbc,35,36),(0xd2f3ddc02e36e2462f88,35,43),(0x3208d09727a46193c35a6,35,65),(0x7e89d17a03ae54c52b00,36,43),(0xf9e78a421043ac84ec44,36,44),(0x3ced9b83f921aa5af4038,36,53),(0x1cf469bd69999807deb5e,36,54),(0xf0d2da3428ab25b18dae,36,61),(0x379d355e599e6a4cc922c,36,64),(0x16a86e7e6c3f3e728691,40,62),(0xfb06b88cd457c593b2,43,43),(0x1fe7ecbc04aff4fec05,43,59),(0x597030f9ff1475c68e39,43,62),(0x7aa7a7e5657a424306ee,43,63),(0x88abd42583c917540f,43,64),(0x2084d43560d24770f88f1,45,46),(0x2038fdfcad6766257bae0,46,56),(0x29ec2cc1cd24b390af2ff,47,60),(0x1657787f6e45592df736,48,50),(0x49e52aa076bd82fc2b6d,50,50),(0x533b2187821f2fb335bfe,52,65),(0xf88c406ef81c6f543c75,53,62),(0x313ae07325a0c7ecfa683,53,65),(0x9b806681d7f1166bf290,54,55),(0xbdeacb5a433c6e38b7ee,54,58),(0x10e732e8796acdc06c545,54,63),(0x133dd43feb28c63ddbc5f,54,65),(0x1784c4baafdff8dad6307,55,64),(0x177216e85812beed63453,56,61),(0x39b32676f083e829193b,57,58),(0x17ea973b9e917d62c1405,58,58),(0x2397343a862eb98caf88d,58,65),(0x5052569c463c3d8ea94cd,59,65),(0xecfc32f4ddf130fb1a9c,60,63),(0x2b314847584b69e8277a4,62,63),(0x11de02c8e7855cf2abafa,62,65),(0x1ae3b92d303bbc301c9d4,63,63),(0x56ed3632474c8607fb39c,63,65),(0x3e303775574adefdb7c7,64,65)]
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
theorem conclusion : AffineWireTree.Solves t5474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5474

namespace W113Vega13.C08.N5475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xda3c536,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0xc0cd803,0x1001010210001,[.raw 2 0x1f77dfd 31 0x324105391e3728361935012b142210190c180216021206106919013b020104]⟩,⟨2,0xc26808a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1af1fc9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xb05f46,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x9433d31,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x401814f,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x5c39b23,0x1001001110002,[.raw 2 0x1f7d5ff 32 0x1410201c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719]⟩,⟨2,0x5bd38b,0x1001010101102,[.raw 2 0x1f7775f 16 0x13e013a01380230020c0a012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5475.length) := [(0xc1936,0,0),(0x1832dc,0,1),(0x183204,0,2),(0x183601,0,3),(0x1834f8,0,4),(0x183785,0,5),(0x183392,0,6),(0x1836bd,0,7),(0x1835db,0,8),(0x183540,0,9),(0x183487,0,10),(0x183102,0,11),(0x183417,0,12),(0xc1932,1,1),(0x1832f2,1,2),(0x1835af,1,3),(0x1833e6,1,4),(0x1834d7,1,5),(0x183372,1,6),(0x18367d,1,7),(0x183770,1,8),(0x18364b,1,9),(0x1834e9,1,10),(0x1832e8,1,11),(0x183401,1,12),(0x1362bf15,1,36),(0xd9d7d2a,1,45),(0x146cae28,1,48),(0x34ee8663,1,52),(0x9af3e3bf,1,53),(0x44f64e0c,1,56),(0x23540b1c,1,59),(0x9a55cfc0,1,63),(0x32fcc91,1,65),(0xc181f,2,2),(0x183741,2,3),(0x183688,2,4),(0x1838e1,2,5),(0x1835cc,2,6),(0x183541,2,7),(0x183647,2,8),(0x183564,2,9),(0x183459,2,10),(0x183014,2,11),(0x183313,2,12),(0xc1912,3,3),(0x1832b3,3,4),(0x183188,3,5),(0x18348d,3,6),(0x183492,3,7),(0x1834b8,3,8),(0x1834e5,3,9),(0x1834f8,3,10),(0x1837bf,3,11),(0x183500,3,12),(0x92c0666,3,43),(0xc18f4,4,4),(0x18318b,4,5),(0x183282,4,6),(0x183665,4,7),(0x183631,4,8),(0x1835a2,4,9),(0x183517,4,10),(0x183668,4,11),(0x1834f9,4,12),(0xc168e,5,5),(0x183361,5,6),(0x183456,5,7),(0x183660,5,8),(0x18358f,5,9),(0x183594,5,10),(0x183a5f,5,11),(0x183512,5,12),(0xc18ef,6,6),(0x183667,6,7),(0x1835f8,6,8),(0x183641,6,9),(0x1834c1,6,10),(0x183572,6,11),(0x183611,6,12),(0x1bbd620a,6,52),(0xab04a8e7,6,53),(0x1aebd158,6,55),(0xc193c,7,7),(0x183267,7,8),(0x1832ca,7,9),(0x1834d0,7,10),(0x1835d7,7,11),(0x18347a,7,12),(0xc1855,8,8),(0x1832ba,8,9),(0x18340d,8,10),(0x1835e8,8,11),(0x183632,8,12),(0xc1a35,9,9),(0x1833f8,9,10),(0x183561,9,11),(0x183551,9,12),(0xc1a65,10,10),(0x183427,10,11),(0x1834a0,10,12),(0xc17a0,11,11),(0x18337f,11,12),(0xc19c0,12,12),(0x1cdddfab,12,36),(0xe63f05f2,12,48),(0x1bd4705a,12,55),(0x53c72d33,12,56),(0x122d9989,12,62),(0x107ccb19,13,56),(0x2044fc93,13,62),(0xc52ca12,13,63),(0x1d85b736,14,62),(0xb654a82,14,63),(0x332a10,16,43),(0xc73640f,16,62),(0x6e7b04e,17,36),(0x993c6f9,20,62),(0x9a7888b,24,36),(0x17582c17,24,48),(0x1550d074,24,52),(0xc42abf1,24,53),(0x3e5f72c9,24,56),(0x232b1cd2,24,62),(0xbeb820e,24,63),(0x1bfe8735,24,65),(0x1145b892,25,52),(0x14dc943f,25,58),(0x82b2f9,25,63),(0x147888c4,25,65),(0x12d6ad8,26,62),(0x3a2f8df,27,62),(0xac20c52,29,48),(0x4a4ed22,29,56),(0x1232427a,31,62),(0x55af647,32,36),(0x134427f9,32,48),(0x252c5a78,33,36),(0x3134253,33,48),(0x573c44d,33,56),(0x2ea0c32,33,62),(0x3d51400,36,43),(0x1968f01a,36,46),(0x42ead545,36,61),(0x1bdb1f2b,36,65),(0x21e30ea,38,55),(0xf435bc,43,44),(0xc6ea5b,43,50),(0x38b3c6d,43,53),(0x588e9f,43,54),(0x19a30a1,43,59),(0x35b0106,43,63),(0x24bf27b,43,65),(0x28005367,46,56),(0x2db43c8,47,56),(0x1f9893a6,47,60),(0xa7cbdf2,47,62),(0x24c717e2,48,61),(0x16afbf10,52,54),(0xbd3a6ca,52,60),(0x14efb798,54,55),(0xf5906ab,54,62),(0x26790166,54,63),(0x5ee5a33,55,58),(0xe627f47,58,60),(0x21a7768f,60,63),(0x198aaea3,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5c5e4,![14,-15,-1,2,9,-9,-40,9,2,-17,-2,-11,39]),(0xa4f3a,![4,23,3,3,18,33,8,-10,-40,-25,-4,-6,10]),(0xb0730,![24,15,35,-22,-14,-38,-4,-9,-11,-5,3,40,10]),(0x37f28e,![18,12,-9,5,26,-1,40,-33,-7,-8,-2,3,-20]),(40118,![7,-10,3,40,25,-4,-25,-20,-13,-2,-3,6,31]),(0x17c4a9,![14,8,-3,-9,10,11,-15,17,-26,-40,12,-10,-7])]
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
theorem conclusion : AffineWireTree.Solves t5475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5475

namespace W113Vega13.C08.N5477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x89e58d3d468f703beee38,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x14683df14ab6cdb792798,0x110201011011,[.raw 2 0x35fdd75 25 0x193f052c012b282402210820101d0214460328014115013902]⟩,⟨2,0x2a02131e333559f379bd6,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0x1c695bfdb999ffbed2e56,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f0139012e06]⟩,⟨2,0x320b602edfd719d70d2ae,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x19a5a7f1be1ea8cbf3e4a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x5329a4f9d3c2f3c8d20dc,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13f0139012e06013002]⟩,⟨2,0x1b17fb4ffe6b38dc078f8,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x2d8403657ef668e816860,0x1001010210011,[.raw 2 0x1f77df5 23 0x53619351930012b021a16190c140213280c3c13013b02]⟩,⟨2,0x25e2f8da68328d9fc0ea6,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xba165fe0b7b1c194ab42,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x40ee1f82f568d8acad6c4,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01380130020c02030a012e022404]⟩,⟨2,0x11664602f683eb8e1b13e,0x1001010100102,[.raw 2 0x1f777df 31 0x13a01380130020c08193f052c012b282402210820101d0214460328014115]⟩,⟨2,0x850c2c2f8fb5f7ac81282,0x210010000111,[.raw 2 0x3df7fd5 12 0x13f013e012f06012c020c04]⟩,⟨2,0x781cea3864e41b307110,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x63e3fc95aa80976bfb24,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xc408bdf327ba2d5324f0,0x102101011001,[.raw 2 0x37ddd7d 10 0x12d020304013d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5477.length) := [(0x1530eaf1b83ca22dff078,1,42),(0x2e700da3dd09397baaab50,1,53),(0x22645b932ad94eebdf7d30,3,18),(0xc28ddfca5b27c96d655cc,3,32),(0x103549dfb7022d2637e350,12,17),(0xd140965bc164a65f8d394,12,48),(0x16a7175b85a52f27e32f18,13,56),(0x13cc9d5f1f3bf2e89b35e4,13,58),(0xee0681be4be3fd682719e,13,63),(0x8eb28768127979b8ea648,16,62),(0xf15e0215b81ab88351f24,16,63),(0x3e96c6e011419dca6dec,17,17),(0xae2b5a02fd6a8f049a470,20,36),(0x12c1b5927f0f2753d95c72,20,56),(0x145f1efdbc79e1bccd3688,20,63),(0xb1bc1e5399ca10e44ee24,22,36),(0x542c78b6e5f8d86f6c9ae,24,56),(0x362d174ea75d08027146c,24,57),(0x103d28135eb44d28a3a2ee,24,58),(0xe43b423db2f3ff6e9dfe,25,43),(0x196ab4cf599f453d28a40,25,47),(0x1228dcdffe4de1534c4c30,25,52),(0x14ec8b5f491fe14beccda,25,53),(0xeaea55e0606c2dbc81732,25,55),(0x17ad2318e1b8f3e8927df0,25,56),(0x393551469b83b56d37454,25,58),(0x447d342430abf7e6491f4,26,63),(0x9c95d095fc73ebc28a2f2,27,63),(0x47e0c2351a6a2612e0b14,29,29),(0x19bf28a7dc0195f0bfecb4,29,36),(0x104b596b0a76eafb167eca,29,45),(0x67ea35bb90bb3b5dc6d4,29,58),(0x779fe54425e3ca644fd5c,29,63),(0x536321b5bbdfaa509e7cc,30,58),(0xc116ca18cc2feb2ab136,30,63),(0xa6b8d918f79c66fa6f792,31,61),(0xd521b6f1a9e6197d76964,31,63),(0x39ddfc825bac2e90b1a78,32,36),(0xd60e947ea1a93c9287ae8,32,48),(0x1b263ae527386732e577c,32,52),(0x1ea19f6225bb53e4e26cd0,32,56),(0x7179c461f6a1bd3379f32,32,59),(0x69fa5bf5407bb556b7e08,33,62),(0x88738010da9aeace13efa,33,63),(0x64b1e9bf93007d882d38,35,43),(0x6a49794d4b1769fae65be,35,48),(0x31247c12d68f130939c36,36,43),(0x5f36d39911b2d2156ab68,36,52),(0x7cb04c9e4a14b1283582c,36,54),(0x173e327b121f5ce70b7bf6,36,58),(0xa72ed31df50059dd09f58,36,61),(0xda9ec0c5553b0386919,38,52),(0x2c6fe684668846dd0879,38,55),(0x3a8baee780af5c207572,38,58),(0x26cda8d6b9dcaaca1b015,39,58),(0x2838eb3c663f93ba628f,41,63),(0xc332670090e977c9a43,43,43),(0x1a6b12b7b94d866b2686b,43,44),(0x7390e5719dfb8cea714,43,50),(0x128338eab2abd07a582de,43,53),(0x99beb55f2873f57846d8,43,54),(0xcb026ea9410830314e26,43,61),(0x11ae4a37d1f08f7a254aa,43,62),(0x4543a8be3bddd3e0d9c3e,43,63),(0xe1ae9aca3e374a907fee,44,52),(0x186b4c6e23957713b1176a,46,56),(0x1b0d946b6802d2c7b53fbf,47,51),(0x90f12945b2861ff2f177f,47,53),(0x126bf264086e4cb16fa380,50,50),(0x140410e98afa540483e713,50,58),(0xda5ffb71073b6e86f5d69,53,63),(0x64141291973335df7e44f,54,55),(0x1a7541788f45960dadc525,55,61),(0x149e3153187c9f67919ec,56,61),(0x4a44a1829ea216d22b020,60,61)]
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
theorem conclusion : AffineWireTree.Solves t5477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5477

namespace W113Vega13.C08.N5480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5aa76408f811de26d5058e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xc8b72ce6be3ad8fbfd8016,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x202746bbaa58868591ed50,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x3c2ce82b0dff3d408fe1dc,0x1011011020011,[.raw 2 0x1d75ff5 8 0x140020a04013002]⟩,⟨2,0x31ac71db8035acb64b4eb8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x6fc6856d265c9bf14a6c88,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0xbbabc9f16ff9edf1b1067c,0x1101001011012,[.raw 2 0x177dd77 11 0x141021932012b012a1907]⟩,⟨2,0x1b63723ef04436bc1cbe474,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2cd9a1698c5ebc3b1dfbc,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x6a84e95a59778be0912e98,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1b6721505bb4aa47af1395c,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f01380136020308013b020104]⟩,⟨2,0x37526e3d83bd419621a130,0x1001010110002,[.raw 2 0x1f775ff 18 0x13f013801360203080141013b012f022408]⟩,⟨2,0x113622b62f036289369a8fc,0x102101010001,[.raw 2 0x37dddfd 10 0x12d02013d020c020306]⟩,⟨2,0x11edd6d5aab36cc23438a,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x56b6f47b65d9d514ecbc46,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x3dfa263eb91f8b3e5ef544,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x770973a7689f28821dc4c,0x10210101100,[.raw 2 0x3df775f 29 0x1320246411e400a3e2d3905360a345a241a1d0a1306110210060e7819]⟩,⟨2,0x1981e0eb3bcd26071cc5e18,0x10120101100,[.raw 2 0x3ddf75f 37 0x1320202de41038b4001cd3e2d3c3c3601a53501912d0926381f721908186410280e05bc1b]⟩,⟨2,0x803ea94615789dbf7cbde0,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x93b834001f5f8e2df716c8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x7d6abc2c353455e7fcdbdc,0x110011000211,[.raw 2 0x35f5ff5 12 0x13c020104013f020c020306]⟩,⟨2,0x71fcc8c30612c23982a208,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01380130020c02030a012e022404]⟩,⟨2,0x6fa873ac26e3e4dabc6900,0x110101001112,[.raw 2 0x35ddf57 18 0x141013b012f022408013f01380136020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5480.length) := [(0x152aa11dc7ae51b2538464,3,40),(0x1e67b345d716f325d496780,13,56),(0x1312ef81a63a8d8c8f484b0,13,59),(0x537c4672df95d93eba9e540,13,65),(0x2130dd28e71a61e24a1dff0,16,36),(0x9161c35770041a7243904,17,43),(0x10a39afdf4abe13154950e8,18,63),(0xff8b39e372b7e6f9975c94,18,64),(0x39e96712406c4da4b445278,20,58),(0x267cdc39ef293cde9fdbc04,21,58),(0x58ea421ff56f0e2eb1df50,22,36),(0x1b8d0bacb25c3d3173bd334,22,64),(0x29bf4548d9655bafb3ae000,24,35),(0x105a9addc822a3ddaaae1d8,24,59),(0x747eccee1e84edeeaa22,25,43),(0x25f1b4ee2e3fec292e6d314,25,56),(0xdec969ed8aca74f7e9450,25,59),(0x113edcd75e71b9fbed1c44,25,62),(0x15e3f316ddc368b8a538f48,25,63),(0x2ac84f654a4294296c1be,26,43),(0xf7c1bda65ad18af7a152bc,26,52),(0x37364c5af968a23bd15866c,26,56),(0x2fd455fc9715400fab9ccb8,26,65),(0x4cbc2301e389818f5ce724,27,58),(0x1225afc6e88150558d6cebc,27,65),(0x1f0cd6fc6f3a86042aad1f8,28,64),(0x11310bbeab8c599a22bd510,29,29),(0x1258188d76e575e2bcbd318,29,45),(0xde3b9d1acd9aaa67d70dc4,29,56),(0xe5c46ddc057118f1449114,29,59),(0x6aac9888d89ba774e2ababc,30,59),(0x51818af5cdf8457f91b430,30,60),(0xc227972f04625a2ac15958,31,35),(0x10c803ba75d0c83b4b638e0,31,52),(0x7794fea072ed6b307f1398,31,53),(0xa2ab80bdc59a6c0aa5365c,31,58),(0x2eaaa5645b5321927c2ec4,31,60),(0x53dad73efbe81ff9304340,32,32),(0x2bbee54137eaf4dc6ce2a74,32,62),(0x541bf94a988b754162bc48,33,65),(0x185170b53f16167c3052b0,35,43),(0xa4f3c5173f6ccd4e935a20,36,38),(0x9636aa7db5d8bbaf5c8db8,36,41),(0xb9ea5959b5b529d2d63b98,36,42),(0x208050cfd18691bdf114e,38,43),(0x619e90a1df4d7edda29836,38,65),(0x2fa268957993d324eef46,40,43),(0x3dda213b89e5f60924b3a8,40,50),(0xa0018e0eb7e5aff159a38,40,58),(0x2e01000af424558356e642,41,58),(0x18fbde26e38330e0623126,41,65),(0x370c3ea501af56a4360ac4,42,58),(0x72475efd7b125a65ebf15a,42,64),(0x1e1d3b44a13aad93768d1a,42,65),(0x27b67f49660096f3772bb,43,43),(0x1fcbad7a399c038dccefc9,43,48),(0x1ac031ddac1f81967c3c6a,43,53),(0x6a18aa1cad3db7e79e77ac,43,54),(0x39274cf922371d73cc7b36,43,55),(0x2f1fb8cd556671fc1c390b,43,60),(0x6cb7f4d05c050e166f0a3f,43,65),(0x13d915df3c96d4b562b968a,52,52),(0x7b1567e224ced5b931e518a,53,60),(0x852ba6b98118bb5242602e8,53,64),(0x615e59029c32cd0135648f0,56,61),(0xd199f621a37fcccffedbcf8,59,64),(0x1fc4904c4fa096cfc71c7da,60,60),(0x15281f0877a3dd4548a2356,62,62),(0x2094990c74f22b6716b7010,63,63)]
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
theorem conclusion : AffineWireTree.Solves t5480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5480

namespace W113Vega13.C08.N5482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1601f68,0x1011011201011,[.raw 2 0x1d75f75 10 0x138020a020306013e02]⟩,⟨2,0x1f712f,0x1101001210011,[.raw 2 0x177ddf5 21 0x140013e01380134012e012c0223020c0211013202]⟩,⟨2,0xc12ea2a,0x100100111200,[.raw 2 0x37df57f 17 0x130020140013d013a0134020c0406020d]⟩,⟨2,0x12ac5f2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x17304c6,0x1001010101102,[.raw 2 0x1f7775f 21 0x142013a01380134013101300223020f012e022404]⟩,⟨2,0x6ba010c,0x1001010100102,[.raw 2 0x1f777df 23 0x142013e013a0139013801340223020f012e0224020306]⟩,⟨2,0x8b083f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x5a4fba9,0x1001010210001,[.raw 2 0x1f77dfd 17 0x142013f013801360222020b013b020104]⟩,⟨2,0x1101ca5,0x1011011000211,[.raw 2 0x1d75ff5 17 0x140013d013a0134020c0406020d013002]⟩,⟨2,0x4530d48,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x3d542a8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x292976c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7d08304,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x2bf7cda,0x110101020011,[.raw 2 0x35ddff5 14 0x12e0224040142013d0130020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5482.length) := [(0x6c86e,0,0),(0xd989b,0,1),(0xd96ba,0,2),(0xd9aae,0,3),(0xd9884,0,4),(0xd9a50,0,5),(0xd97d5,0,6),(0xd9763,0,7),(0xd9834,0,8),(0xd9765,0,9),(0xd93b6,0,10),(0xd94a9,0,11),(0xd969f,0,12),(0x6c77a,1,1),(0xd9cd9,1,2),(0xd962f,1,3),(0xd95a5,1,4),(0xd9ac1,1,5),(0xd975c,1,6),(0xd9394,1,7),(0xd970f,1,8),(0xd94c0,1,9),(0xd9231,1,10),(0xd959a,1,11),(0xd9826,1,12),(0x5fedc0f,1,59),(0x6c88a,2,2),(0xd9620,2,3),(0xd95ba,2,4),(0xd9172,2,5),(0xd971d,2,6),(0xd99b1,2,7),(0xd963e,2,8),(0xd988b,2,9),(0xd9c8c,2,10),(0xd97fd,2,11),(0xd9493,2,12),(0x91320852,3,3),(0xd97a0,3,4),(0xd9400,3,5),(0xd93df,3,6),(0xd94e3,3,7),(0xd956a,3,8),(0xd96e3,3,9),(0xd97fa,3,10),(0xd985d,3,11),(0xd97af,3,12),(0x10fc956de,3,36),(0x9202dc76,3,60),(0x6cc51,4,4),(0xd9654,4,5),(0xd985d,4,6),(0xd966f,4,7),(0xd9332,4,8),(0xd9377,4,9),(0xd9888,4,10),(0xd98eb,4,11),(0xd9265,4,12),(0x6c7d6,5,5),(0xd970b,5,6),(0xd9975,5,7),(0xd93f5,5,8),(0xd95ce,5,9),(0xd9e54,5,10),(0xd9985,5,11),(0xd9379,5,12),(0x6c93d,6,6),(0xd90ee,6,7),(0xd9991,6,8),(0xd9c52,6,9),(0xd92f3,6,10),(0xd9660,6,11),(0xd9bf6,6,12),(0x955df9a2,6,53),(0x6ca42,7,7),(0xd98b9,7,8),(0xd98e8,7,9),(0xd91e5,7,10),(0xd953e,7,11),(0xd9c5e,7,12),(0x6cb98,8,8),(0xd963c,8,9),(0xd99b8,8,10),(0xd96a9,8,11),(0xd960d,8,12),(0x6ca02,9,9),(0xd988d,9,10),(0xd964e,9,11),(0xd947e,9,12),(0x88413a4,9,66),(0x6c6ad,10,10),(0xd9415,10,11),(0xd9c59,10,12),(0x6cb19,11,11),(0xd969a,11,12),(0x6c944,12,12),(0x9e25ca4,12,43),(0x12dd22823,12,52),(0x272ee830,12,53),(0x64e83bb3,12,55),(0xeb14d3dd,12,56),(0x824cb17e,12,62),(0x487d7244,12,64),(0x8a849139,12,66),(0x37533e1,13,56),(0x1578155d,14,56),(0x125ea64b,16,58),(0x5f60930,17,52),(0x267974b,18,66),(0x18c95b3f,19,66),(0x663e97b,20,56),(0xaf6d567,20,66),(0xf033c6,22,56),(0x12b20944,22,66),(0x68b792b,25,56),(0x133aed0d,25,66),(0xb0a627a,26,56),(0x5c061c6,29,45),(0x2767841,29,66),(0x70cdff37,35,36),(0x24ed0ac,35,43),(0xae3f854,35,52),(0x7f5dbd6d,35,55),(0x30c10878,36,44),(0x3bb9627,36,53),(0x1d35dab3,36,59),(0x2ecd152b,36,63),(0x1b8d4eb,43,45),(0xa74a9b,43,53),(0xb622b9,43,54),(0xd34fde,43,59),(0x203e0d3,43,62),(0xb8337e,43,66),(0x1839d121,45,53),(0x189a7e3a,45,64),(0x11d8b6dc,46,56),(0x2d6067f7,46,66),(0x144d361b,47,62),(0x54000ba5,52,53),(0x2572d0c,52,62),(0x778d330e,52,64),(0x12c4e556,53,56),(0xcc6bc4b,53,58),(0xb0f7ac,53,63),(0x50f945d2,53,64),(0x22e68ee4,53,66),(0x178d725,55,65),(0x3c62a238,56,61),(0x3162ced0,56,63),(0x38e48317,56,64),(0x491785e,58,58),(0xd2f1b70,58,60),(0x2a2d508,58,62),(0xb0ae0ef,58,65),(0x4c13d9b7,59,64),(0x970f8f8,61,62),(0xdcff6ca,62,63),(0x516d781a,63,66),(0x4e43a97e,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7dadf,![9,7,-32,-7,15,1,30,-40,35,10,10,-12,-7]),(0x5d372,![18,-25,23,-10,6,21,-25,-40,5,17,-35,3,26]),(0x99832,![5,-40,10,-2,-30,8,12,10,18,-3,8,-24,-13]),(98006,![40,-9,-1,-39,-6,-36,-9,-3,-10,-8,25,12,5]),(0x210a09,![11,4,12,-5,-5,-4,31,-40,6,27,-8,10,1]),(0xbb2f7,![17,-25,16,8,-22,-1,40,14,-20,-33,15,10,-29]),(0xf0a07,![19,33,-40,-8,-7,-36,-1,7,-8,15,40,18,-18]),(0xdac3a,![4,2,-6,10,40,9,-10,-21,-27,-13,-7,21,-17])]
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
theorem conclusion : AffineWireTree.Solves t5482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5482

namespace W113Vega13.C08.N5484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8171e70fedb8,0x100100111200,[.raw 2 0x37df57f 17 0x130020140013d013a0134020c0406020d]⟩,⟨2,0x60af9a13ce44,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f01380136020308013b020104]⟩,⟨2,0x17368c3d6ebc,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x125330af481e,0x100100210100,[.raw 2 0x37dfddf 10 0x13e020138020a020306]⟩,⟨2,0x640cdfc00b34,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x60732d8d124,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x12358433bd10,0x1011010000211,[.raw 2 0x1d77ff5 17 0x140013d013a0134020c020b0130020604]⟩,⟨2,0xb222a65e58,0x1011011000211,[.raw 2 0x1d75ff5 17 0x140013d013a0134020c0406020d013002]⟩,⟨2,0xd521c0e88b6,0x110201010001,[.raw 2 0x35fddfd 10 0x1430224040131020104]⟩,⟨2,0x8e478b76c648,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x7f972eab2072,0x120101010001,[.raw 2 0x37dddfd 12 0x143022404013d020c020306]⟩,⟨2,0x1c2a56de3e8a,0x1121001011011,[.raw 2 0x177dd75 10 0x12e020c020306014102]⟩,⟨2,0x17900dafdf1e,0x1101201011011,[.raw 2 0x177dd75 10 0x1400134012c06014102]⟩,⟨2,0xb67e011589c,0x1021010101110,[.raw 2 0x1f77757 12 0x13d020c0203060143022404]⟩,⟨2,0x39fc77240c40,0x1001010100112,[.raw 2 0x1f777d7 23 0x1400139013801340130012f0223020f01430224020306]⟩,⟨2,0x350a6cfd23c4,0x110011000211,[.raw 2 0x35f5ff5 12 0x13c020104013f020c020306]⟩,⟨2,0x688bea0a58c,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13f020c020306013c020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5484.length) := [(0x12e5a9175538,1,14),(0xa195c7caf04,1,60),(0x2bf664a0d9c48,3,25),(0x1ea60a6949d6c,3,26),(0xfd0d6d0959fc,3,27),(0x90c8f1bdde18,3,30),(0x148f40822da94,3,31),(0x603dc9729c2c,3,40),(0x396f4ad38ae6,3,42),(0x1cd7e8041d46,3,43),(0x9e092b48e4e6,3,53),(0x1ed0b623b2d0e,3,55),(0x32c8e61c3c7f0,3,58),(0x2d8f8d1bac174,3,60),(0x3d62a6d56c82e,11,64),(0x9d10226947f48,12,52),(0x76b0ec1e09f7e,12,53),(0x9617d7d55064e,12,55),(0x99c3836c37166,12,56),(0x3f6dad924b27a,12,62),(0x912da9fc4e74,14,52),(0x44d7db530a32,14,66),(0x5e11ac231d12,16,52),(0x17a142eb27b0,16,53),(0x8ef4ff46041e,17,52),(0xc116b33e25b6,17,56),(0x1bbe6fa0304dc,17,64),(0x4969a01548e,20,45),(0x96a923bc95e,20,53),(0x126d255e2abe,20,55),(0x1f323a7bb836,24,56),(0x4ea5da94ed1f8,25,36),(0x1550a4cf86b80,31,66),(0x347d2569be36c,35,36),(0x5a94a3a57baf6,35,48),(0x719c72e14210,35,52),(0x7915c57e429a0,35,56),(0x26de08c8ecb50,35,58),(0xde4be6ecfb6,36,43),(0x691baaf0a2c4,36,53),(0x1426c174952de,36,65),(0x40e1db278c7a6,36,67),(0x22c12b694cd6,43,48),(0x1b3553575e56,43,54),(0xe3dda10719b3,44,64),(0x2b366d802b486,45,46),(0x3cd9962eed37,45,61),(0x4676d29a6430,45,64),(0x6a6b957e3202,45,67),(0x4109825eeae4,46,60),(0x2cfcc0b90d36,46,64),(0x97ae0d154110,47,60),(0xbbc1be0c4bee,49,56),(0x26b015df8a46e,50,56),(0xc50f63d9eaa3,50,58),(0xa6ed95a7dae4,52,53),(0x6d222e55115d1,52,64),(0x60eda08342ff,53,53),(0x17339518b8f63,53,58),(0x3334b0cbc7c1b,53,64),(0xd029c2f1ccb1,54,58),(0x9de08756d2c6,55,63),(0x23d9df4d3e871,55,66),(0x561dfc160acd6,56,58),(0x10eb3caa13ef6,56,60),(0x4495e3237ea91,56,61),(0x11c27bd477e88,56,63),(0x999993d9c088c,56,64),(0xb3ac8f7d91b0,58,58),(0x5a747aff15d8,59,59),(0x1d610d7d4b61e,59,66),(0x161571a3e46ca,60,60),(0x1d605a968835b,62,63),(0x11691f0fcc472,64,64),(0x4adb236d025f1,64,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5484

namespace W113Vega13.C08.N5485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x21c391c313d2d18344ce564,0x100100121100,[.raw 2 0x37df75f 8 0x130020140020a04]⟩,⟨2,0x8a9fbcb90d4185e74e30888,0x10210100100,[.raw 2 0x3df77df 10 0x1410201400134012c06]⟩,⟨2,0x875fa8bc68a6d7a38e40af8,0x100100111200,[.raw 2 0x37df57f 17 0x130020140013d013a0134020c0406020d]⟩,⟨2,0x3aa1979d4d79332078caba0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x59afed5f7bc5ae3485e970,0x1012010101110,[.raw 2 0x1df7757 10 0x13d020c020306012d02]⟩,⟨2,0x4400c4c20edc04fa1ab3b84,0x1012010100110,[.raw 2 0x1df77d7 10 0x13d020c04012d020304]⟩,⟨2,0xb7e5b7e0ed814b7b6c7480,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x2bf2aee2550f172a5fec094,0x20110100100,[.raw 2 0x3fd77df 10 0x14102012e020c020306]⟩,⟨2,0xcfa6e4706c0ec2bc7ecdd4,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x8cedbe7e5d736b71aa16c0,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020140020b04]⟩,⟨2,0x3ad7793f6878c12e326be38,0x1101021010011,[.raw 2 0x177ddf5 8 0x140020b04013202]⟩,⟨2,0x4ba37434bc816e2d84d3c44,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f01380136020308013b020104]⟩,⟨2,0x1565f8a9339a54661c4170c,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13f013801360403080142020604]⟩,⟨2,0xf08ce19201c96450fadafc,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1785ee292812b0e55f91bac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x8153b356dc6295247719fc,0x1001210100100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,0x1663507b47a1421c3618f4c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x3fe60314a2e3514a2e91fb4,0x11010001211,[.raw 2 0x3d77f75 12 0x12f020304013e020c020606]⟩,⟨2,0x6a9c532c9532eb91ed3e64,0x100101110200,[.raw 2 0x37dd5ff 19 0x13e0206040140013d013a0134020c0403020d]⟩,⟨2,0x1ac5c6a739fff0904a08328,0x100101111200,[.raw 2 0x37dd57f 17 0x1300206040140013d013a0134020c020b]⟩,⟨2,0x2bc374cf809b9c62f6eb5e4,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x11e6421b2e57afda02c0a48,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01380130020c02030a012e022404]⟩,⟨2,0x52119b26a436c4fcda367c,0x110011000211,[.raw 2 0x35f5ff5 12 0x13c020104013f020c020306]⟩,⟨2,0x772de35d40380b2dcb1a94,0x110011001211,[.raw 2 0x35f5f75 12 0x13c0203020106013f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5485.length) := [(0x41f71232bd6272e4f081dcc,3,40),(0x325092382fb00332e46f998,3,41),(0x37a15a213e17efc82af5eec,12,43),(0xb801166cb74537c45adfa4,14,52),(0x5cc7f6b39fdf8ddf3b2e864,14,60),(0xa7318fc818b270d258077a0,17,35),(0x1be4b51410746be550054c,17,56),(0x5c71411671d2c5903dac4ac,18,45),(0x8d1e12ac0a8fb02e9cacb50,18,63),(0xe8510289c6909af3fe34da0,18,64),(0x31e8bf9d2e8d9da440a298,19,45),(0x94899189b3f7b0d76cd70a8,20,58),(0x2a5801276c2b326e37c3838,21,56),(0x707f0631fcf4384f09b9f9c,22,45),(0x1650b979ad97c058e5cfbefc,22,58),(0x3f315966e8d48284b66fbc,22,64),(0x33ee9514ccff62e0f8bc89d0,22,67),(0xa827b01eaa71e45963c7d24,23,56),(0xe1d6f967659b1db2a50fb28,24,35),(0x4e3310d70abd03b43f6be80,29,29),(0x201196b95a94832ffe3c38,29,53),(0x1205c93d55e74a7d0819a8e0,31,35),(0x2fa2b50c13d824fb63a30e0,31,53),(0x39dac1aa97747f215997140,31,58),(0x9afb5ca5a082783948ccdc,31,59),(0x182232ace5ad9192d84a3478,32,67),(0x5fd558ad5dc52dea4c63bec,33,59),(0x2bd74cf82a3e1acdf25fec0,35,43),(0x8db77863a33ec24f857f48c,36,61),(0x681186d3999efbefbf2c5e,38,67),(0x1b45953ed1f7b5d961364be,40,58),(0x12f8f687dc2e5de608feb7c,40,67),(0x2d962dd0f437f2c5afa630,41,58),(0xbb12c9b4a7c2338534bdec,41,67),(0x26772b727fda7bbb46a898,42,58),(0x7260dc70351dc32e816d7a,42,64),(0x105b923551457a13bfa0e06,42,67),(0x1b8cffd9f24923e7a3a633,43,43),(0x2e736f4d1ecb25c54e4adcc,43,44),(0x160b3c3588ab1880d4643d1,43,50),(0xe3158546f6f15a4b62aa45,43,54),(0x5913e1765de07511d97c84,43,63),(0x82732fd1d0a3dfb778a841,43,65),(0x87b748b1950ba363b4b73,43,66),(0x1d7b64b97e1ead07b128d7,43,67),(0x97e27c0d92a649e5821340e,44,63),(0xbfb955b205d31d5d4d8ac74,45,52),(0xb84dbe926503aa4bb6b4782,45,66),(0x11b849ef163aeb51f7590c8,50,53),(0x1fe6a75c3621135045c25060,52,52),(0x348f322c871d220217a17bfe,52,64),(0x29138a236f152950623a0aa8,53,58),(0x32d59c172bb5c8587f89fe30,53,64),(0x63a3ac977b9e30224cc6e36,54,54),(0xe97e36ec1141253a2e94c62,55,56),(0x28b44063aba8045cb03f4ae,55,66),(0x15e620d856356335f0015f90,56,58),(0x18f52d4b18fdb4f4e9352c82,56,63),(0x3183b0601d3b03475c6329c2,56,64),(0xb6bdd24dc5ca4448fd45060,59,64),(0x7fb75a8c850d51970b1eb78,60,60),(0x10d09e56e7b1e38175c6b246,60,61),(0x2b69ce8300a5458a5f97bce,62,63),(0x20b454928cbaa3843d473318,62,67),(0x2db7aa3dd9268013f5df79a,63,63),(0xce9bef7ae761335a7ef6d2c,63,67),(0x1123b7f50bcb9ace60143390,64,66),(0x1b201a07dd742534da822d68,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5485

namespace W113Vega13.C08.N5488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,96461,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x29636,0x200100110100,[.raw 2 0x3fdf5df 10 0x13e020133020c020306]⟩,⟨2,23534,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0x1c45d,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f01380136020308013b020104]⟩,⟨2,0x1875b,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,51528,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013902]⟩,⟨2,845,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x13f020c0206060142020304]⟩,⟨2,30791,0x1011011200011,[.raw 2 0x1d75ff5 8 0x138020a04013002]⟩,⟨2,58249,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1df21,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,20925,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,46371,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,11971,0x1101001210011,[.raw 2 0x177ddf5 12 0x1380130012e020c08013202]⟩,⟨2,49296,0x110010000211,[.raw 2 0x35f7ff5 12 0x14202013f020c0206020308]⟩,⟨2,6822,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01380130020c02030a012e022404]⟩,⟨2,95032,0x210010000111,[.raw 2 0x3df7fd5 8 0x14202012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5488.length) := [(685,0,0),(443,0,1),(921,0,2),(870,0,3),(611,0,4),(444,0,5),(766,0,6),(2024,0,7),(494,0,8),(1393,0,9),(930,0,10),(248,0,11),(1221,0,12),(470,1,1),(1344,1,2),(959,1,3),(452,1,4),(1461,1,5),(1253,1,6),(1163,1,7),(1329,1,8),(526,1,9),(1157,1,10),(435,1,11),(576,1,12),(0x8f902,1,36),(25451,1,52),(0x2f371,1,59),(0x5b110,1,60),(0x227d2d,1,64),(410,2,2),(958,2,3),(984,2,4),(1129,2,5),(881,2,6),(539,2,7),(1063,2,8),(550,2,9),(957,2,10),(1203,2,11),(720,2,12),(464,3,3),(857,3,4),(889,3,5),(920,3,6),(908,3,7),(960,3,8),(920,3,9),(956,3,10),(974,3,11),(0x7a630,3,12),(0x3ce3b,3,17),(0x2bf4f,3,22),(0x79f7e,3,32),(9777,3,38),(10683,3,40),(29318,3,43),(0x1720ff,3,46),(0x10adc2,3,52),(0x2645da,3,54),(0x1168ab,3,65),(583,4,4),(743,4,5),(1183,4,6),(669,4,7),(765,4,8),(1730,4,9),(705,4,10),(1255,4,11),(1376,4,12),(895,5,5),(1300,5,6),(524,5,7),(1577,5,8),(38,5,9),(1100,5,10),(736,5,11),(261,5,12),(514,6,6),(298,6,7),(1194,6,8),(569,6,9),(914,6,10),(1146,6,11),(653,6,12),(0x18742,6,20),(12465,6,43),(0x57b8e,6,53),(0x17a3ab,6,56),(0x393c5f,6,64),(1026,7,7),(620,7,8),(401,7,9),(1078,7,10),(78,7,11),(703,7,12),(723,8,8),(342,8,9),(1050,8,10),(830,8,11),(481,8,12),(915,9,9),(587,9,10),(1751,9,11),(1610,9,12),(528,10,10),(746,10,11),(721,10,12),(0x445f0,10,36),(957,11,11),(1447,11,12),(712,12,12),(0x1a9ca,12,17),(0x658a40,12,36),(0x1b1b01,12,49),(62384,12,52),(0xf5f04,12,55),(35654,12,56),(0x12d7dc,12,63),(0x4e88a,13,56),(0x47392,24,56),(10279,24,64),(0x48ae4,25,36),(2239,25,43),(0x349d6,25,45),(0x1caa4,25,58),(18727,29,43),(1194,29,45),(3133,30,58),(0x18fa7,32,56),(95343,33,53),(0x2b1fe,33,56),(0x5f0f1d,35,36),(0xc3534,35,58),(0x1024b0,36,36),(0x1e7f2,36,43),(0x138be3,36,46),(0x253087,36,64),(26482,43,44),(5781,43,51),(32854,43,56),(0x81576,44,63),(0xb1cf9,47,56),(51097,47,60),(0xe3bfc,50,55),(0x2373d,50,58),(0x6adcf,51,52),(74347,52,53),(0x957fb,52,54),(0x20d02,53,58),(0xdc468,54,58),(208,54,63),(0x8ef41,55,64),(0x27735,56,61),(0x371fa,56,63),(0xec1fa,56,65),(0x22a42,58,66),(0x47ead,62,64),(0x148a85,63,64),(0x415cf,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(288,![5,-14,-27,0,27,0,3,-12,38,20,-8,-40,-4]),(0x5204c,![1,3,0,0,-2,-4,3,0,2,1,2,1,0]),(430,![40,40,-35,0,30,-3,-26,-26,-7,-30,-7,20,-11]),(919,![7,-22,-6,0,19,-31,-8,-11,-21,40,-10,27,28]),(677,![29,-4,-8,0,-10,-19,-17,40,-14,-1,3,-25,2])]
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
theorem conclusion : AffineWireTree.Solves t5488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5488

namespace W113Vega13.C08.N5489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xc5186f24fa8d010c89ab6d04c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1caab39cace8631edb45b1676,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13e020c040133020304]⟩,⟨2,0x1e0afb54121cc8f9bb3c4fca2,0x1001201111000,[.raw 2 0x1f7d57f 27 0x142020a3e0a390a350a2f012b1424081f041d021b0a10040e2d17]⟩,⟨2,0x2a8923c98920dd33684d873fa,0x1001102111000,[.raw 2 0x1f5f57f 8 0x14202013c020104]⟩,⟨2,0x1a1f14d0b79efaa6eb1e29a34,0x1001101211000,[.raw 2 0x1f5dd7f 39 0x1420202ac4003a93e01963d02ac3803a9353f2b082a05bc2302d41e6e1601e61002840e0b9119]⟩,⟨2,0x12f90c4a90ce48f4ce79ed23c,0x100100210100,[.raw 2 0x37dfddf 10 0x13e020138020a020306]⟩,⟨2,0x3202777c77e49082beef1c2dc,0x100100211100,[.raw 2 0x37dfd5f 8 0x130020138020a04]⟩,⟨2,0xe31b8025aa66efbbd2225c16,0x100100110200,[.raw 2 0x37df5ff 12 0x13e02012f020c0206020308]⟩,⟨2,0x16a3abd87ec7a518796f53c2a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x14ec05cb4e94e7a70777eed32,0x100100110210,[.raw 2 0x37df5f7 14 0x13e020104013a020c0206020308]⟩,⟨2,0x14fb63cba16af041ec60c5394,0x1001120111010,[.raw 2 0x1f5f577 12 0x14201410135022408013c02]⟩,⟨2,0xe8aea52dfc5616e453256f60e,0x1001010210001,[.raw 2 0x1f77dfd 39 0x1e14202c53902933602933501af31162b022804a623018219281814161412079d19013b020104]⟩,⟨2,0xaf3ad7d92231a6a1a633c3e4,0x1001010210011,[.raw 2 0x1f77df5 28 0x2842283f193641350f34022b141a3419041404131a1001a517013b02]⟩,⟨2,0x16072a3f9ce123dc5f301aab0,0x2100111100,[.raw 2 0x3fdf55f 12 0x1420130012f060133020c04]⟩,⟨2,0x22dc5f47e8a4244c9dbde2b72,0x2100111110,[.raw 2 0x3fdf557 18 0x1420130012f0201080142013c0135020c08]⟩,⟨2,0x948858d3d48e2a666d4ee9ea,0x1021011010011,[.raw 2 0x1f75df5 14 0x1420136012f020602010a014002]⟩,⟨2,0x8089a0d6b9a41eea3cce5d40,0x1001100110210,[.raw 2 0x1f5f5f7 12 0x13f020c020106013c020304]⟩,⟨2,0x23309ff1c528d63475e2411aa,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x213ff24cfc1e3812916b5d47e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1d187fda43ae25599de7629fa,0x1000120111110,[.raw 2 0x1fdf557 12 0x1410224040142013c013506]⟩,⟨2,0x4ca26de105540ac483ca0636,0x2110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x5916871688a588ebf0c58df3e,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x213a23f6770aabbca84bea3aa,0x110010020111,[.raw 2 0x35f7fd5 31 0x1e411e3e143d143c23360a350a2f012b0c21081f0210060d3201501b014202]⟩,⟨2,0x1899495fdd53fe294ef110df8,0x110010200111,[.raw 2 0x35f7fd5 39 0x2ac4003a93e01963d02ac3803a9353f2b082a05bc2302d41e6e1601e61002840e0b9119014202]⟩,⟨2,0x6099f0dfd886eef742d0181d6,0x110210000111,[.raw 2 0x35f7fd5 27 0xa3e0a390a350a2f012b1424081f041d021b0a10040e2d17014202]⟩,⟨2,0x3df19d4e77d5a32dc0a96e9ee,0x112010000111,[.raw 2 0x35f7fd5 26 0x1940193e69351e30372f01260a210a1b141a200e01b915014202]⟩,⟨2,0x43396d72d440190f96e0f6b6,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13d022404012d0223020c020308]⟩,⟨2,0x3f9966feb34ab29cfaa8c2ffe,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x18728ee5b80437df5bc2ec586,0x110101010012,[.raw 2 0x35dddf7 16 0x12e022404013a01380130020c02030a]⟩,⟨2,0xa4a3d0164fcb5c971484a1dc,0x110101011012,[.raw 2 0x35ddd77 16 0x12e0224020306013a01380130020c08]⟩,⟨2,0x104acd2a601b9aaadd9ef9e36,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x197281bfb802fe172e9b6b4a6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5489.length) := [(0x2f787d02a7f5e57b37d46f54a,3,38),(0x3b9a4d8329992c57d8182804,3,41),(0xacda29722c125f59e8de73bae,13,52),(0xd918317557e25a5b6896c7b0,13,53),(0x163ba34a638b9eb62ba743480,14,14),(0x1701db2dfe0e44db9cc07c3c0a,14,53),(0xc222ab0ac68111970376d278a,14,58),(0x7b1298ee237727d5a32432680,14,60),(0xef7758b88c37d4d441444720,15,64),(0xda1642120f18ff088cb7cd9c,16,16),(0x1fa6b80122cb43c439b35e18e,16,43),(0xdda23ef3c48de59affec3684,16,52),(0x1010e4410b53d9f291d4e53ac6,16,64),(0x68cd5cca1bf81507b09d458fe,17,48),(0x4e073b44ad678964438cd1b44,17,52),(0x14e70e3f83684e1fe6ff6030e,18,43),(0x699c5301d6919c1d5b109ff8c,22,54),(0x1369278efa6adc8eb38cd7092c,24,35),(0xb32a4da7454ba56e69b79624c,24,52),(0x2db745f56695350b494a69aeca,24,56),(0x315addb9b4c8a40267cea6d1a,24,58),(0x285202ccf2a8c490d775902d7e,24,64),(0x5df27ff08ce3ee2d0a6c952e,25,43),(0x12de3951befc4ef8fe6c35f0e0,25,58),(0x24e8ffa4d6354ba90aa536b2,28,66),(0x1d1554cf369ab50797d7b5614,29,29),(0x179c3813fb7e733b99daf19cc,29,44),(0x20fb14d3578cc257edf42d480,29,64),(0x1b5c1c710687eaba9b8eb62bc,30,64),(0x47d37c419490ea64c422d28dc,31,53),(0xbb08a9081f67fa0a370ebe9c4,31,60),(0x15b9e18ea6aa9d841d326ea31e,32,62),(0x49feca46dac32f0c3b810d936,32,64),(0xbbd3bf7dbccff7e8de434d1a0,33,45),(0x980e94065cbbf57412a829c2e,33,52),(0xe7463eba0ad5a2d6ad9eb6ff4,33,53),(0x36aeef2874a24855e7923ddc,33,56),(0xad48173582216fcdb8e41d4,36,41),(0x19912af20e0dbad37d570f5,38,52),(0x176929b02c1836ed35bf6bc9e,38,53),(0x4d454a6d11ad3f89f20be714c,38,66),(0x225e035834141aebb365cabf96,39,39),(0x3551c675555b9b292b22b54f2,39,56),(0x2358eacef484fd73f225c950,40,43),(0x52937ee3e476a9d21fbd1b1a,40,58),(0x20bdd2df2e61649cc7a23fb7,42,47),(0x3160e610c1cc9bcdc6427d69,43,43),(0x4b9fa611ac57a2e4dee5e8bb4,43,53),(0x1ae398fbe1a4145aa7aa6875c,43,54),(0x27928f4d38a86eb0578c05602,43,55),(0x1543ac145b111272bb90075f2,43,56),(0x5d5f628427aab2c3abc6a68ac,43,66),(0x835b6b9e5daa58a14e63b0e36,48,62),(0x2e7d7dc271db21635cc774ae14,50,50),(0x1e87bf832a24eab9329b242d5a,52,54),(0x24cb7d8b2185fc6cc6015d4591,52,65),(0x7ffb478adba54ee3bb6cdfb32,55,61),(0x16b56ee76129186f47fd6511b,62,62),(0x8b37c0ad6169bf38534eb374b,63,63),(0x33c278887ebc668f1e326acb2e,66,66)]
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
theorem conclusion : AffineWireTree.Solves t5489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5489

namespace W113Vega13.C08.N5490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 40 → CachedRows.Data := ![⟨2,0x4d43d1eac3a8a51e0bd222,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x12ca4fec01858c03265aa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xa59b9b6ff3997c24b3f04,0x110011001211,[.raw 2 0x35f5f75 12 0x13c0203020106013f020c04]⟩,⟨2,0x25dabdff8c7dd4e6280f4,0x110011000201,[.raw 2 0x35f5ffd 12 0x13c02013f020c0203020108]⟩,⟨2,0x6d8fd7edf4214a4dadf46,0x112011000011,[.raw 2 0x35f5ff5 10 0x13302013f020c020306]⟩,⟨2,0x240ba37768e40a6ed1bb8,0x1110011001211,[.raw 2 0x15f5f75 12 0x13c020c0203020108013f02]⟩,⟨2,0x7c8631bb9fbd8a6d2ea1e,0x1110011020011,[.raw 2 0x15f5ff5 12 0x1360206020106013f020304]⟩,⟨2,0x170cc7924b87c87f11c5fe,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x691b5515ee663185c588c,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0xcae26c9641005d6bc70aa,0x1110021010001,[.raw 2 0x15fddfd 10 0x1360206040137020104]⟩,⟨2,0x2caf78444e425b59d32cf4,0x110201010001,[.raw 2 0x35fddfd 28 0x2c5410d2b0129072602ac240a213c203c1d3c0d058a130131020104]⟩,⟨2,0xc1741514e90b3417a93ea,0x110201011001,[.raw 2 0x35fdd7d 31 0x2ac410c2b0128062602ac240a213c203c1d3c0d09b00304f1150139020104]⟩,⟨2,0x5ced2978df2dd79cc9820,0x110211000011,[.raw 2 0x35f5ff5 12 0x133022404013f020c020306]⟩,⟨2,0x216bca0f270252cfe9866,0x211010000011,[.raw 2 0x3d77ff5 10 0x135020130020c020606]⟩,⟨2,0xc9d2360bc3778fc860a2e,0x1001010210001,[.raw 2 0x1f77dfd 31 0x1941053f05380a361935012b32230c19161802160212280c4119013b020104]⟩,⟨2,0x28a5d490845eb2e1103ab0,0x1001010210011,[.raw 2 0x1f77df5 23 0x53619351930012b021a16190c140213280c3c13013b02]⟩,⟨2,0x12b0202d1a8961cbe81fd0,0x1001010211001,[.raw 2 0x1f77d7d 40 0x194105361935012b32230c19161802160212280c6e033c170141013e013d013b020c02060401020f]⟩,⟨2,0x300212cddbaf539f325f6,0x1001010110002,[.raw 2 0x1f775ff 42 0x1941053f05380a361935012b32230c19161802160212280c4119014101340130012f040602030201020f]⟩,⟨2,0x14b71bd86d49787e17224,0x1001010111002,[.raw 2 0x1f7757f 38 0x194105361935012b32230c19161802160212280c6e033c170141013e0134012f04060201020d]⟩,⟨2,0xa5bb78c29494ffd5498e,0x2100110100,[.raw 2 0x3fdf5df 10 0x13f020133020c020306]⟩,⟨2,0x2e1b0cabce4e6f1b467276,0x2100111100,[.raw 2 0x3fdf55f 10 0x13f0203040133020c04]⟩,⟨2,0x407aab642f7abfee80a52,0x2101111100,[.raw 2 0x3fdd55f 12 0x13f02060203060135020c04]⟩,⟨2,0x8198e32359eb648b3c63f,0x1001210100100,[.raw 2 0x1f777df 23 0x13902054105360a2402210220041d0219280314011413]⟩,⟨2,0x22d0254d93e4ef97584de,0x10110200110,[.raw 2 0x3dd7fd7 35 0x13d022404464105364635052e032b01aa231e190a123c11040e018c0c02c00301af19]⟩,⟨2,0x15850d1b2125e3157653de,0x1011010200011,[.raw 2 0x1d77ff5 32 0x784114366935052e042b01dc2332190a166014061301b40c01fa170130020604]⟩,⟨2,0xb4cce127be2189e31ecfd,0x1001210100110,[.raw 2 0x1f777d7 31 0x13902010402ac410c2b0128062602ac240a213c203c1d3c0d09b00304f115]⟩,⟨2,0x7a59cf66b504094d0a702,0x110101000102,[.raw 2 0x35ddfdf 27 0x14102020414350f30052c012b021a101908140210280c50032d15]⟩,⟨2,0x78a76d91c7c59a0d0e174,0x110101001102,[.raw 2 0x35ddf5f 34 0x141013a0134013004060203020d053619351930012b021a16190c140213280c3c13]⟩,⟨2,0xe06a4906b7366929b656,0x110101001112,[.raw 2 0x35ddf57 42 0x14101340130012f040602030201020f1941053f05380a361935012b32230c19161802160212280c4119]⟩,⟨2,0xbd7f1914a464c36a667f0,0x110100200100,[.raw 2 0x35dffdf 38 0x1410140013e013d020c020b01261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0x26203f047ec7a5d3bcd4c,0x110101200100,[.raw 2 0x35ddfdf 36 0x141013e013d013b020c0206020d14350f30052c012b021a101908140210280c50032d15]⟩,⟨2,0x3b74af53fb6c307f470c0,0x1110100200100,[.raw 2 0x15dffdf 37 0x1410140013e013d060c020b053d05332d2f322c022b0221141e021a2819021701c8036917]⟩,⟨2,0x7a5de598ef05b09b92ee,0x110201000001,[.raw 2 0x35fdffd 29 0x141020221011f011e031d031a03190918021402110310010d14011919]⟩,⟨2,0xb6e13fc0a6daef72c0ef0,0x110101000002,[.raw 2 0x35ddfff 27 0x14102012a0229012802261e210a1e01a21a0a140a120a0e02ca15]⟩,⟨2,0x7093bf59b4ee83b854928,0x110101001002,[.raw 2 0x35ddf7f 30 0x141020304323f193e022b02290a21321a14190a180a1514101e0e01af17]⟩,⟨2,0x722a68050004cb0a99eba,0x1110201001001,[.raw 2 0x15fdf7d 23 0x141020c020306053e053d021f021d021904180a010a0f]⟩,⟨2,0x3257fa25d60bd36470378,0x11010200011,[.raw 2 0x3d77ff5 33 0x19410f40143d1935052c012b05270a23101902160a141e0332190130020c020606]⟩,⟨2,0x561b7cf9bbdef66efa220,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0xbdf8630e977fc6e547f22,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2ce482372f5a2dc15ecfc,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013d022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5490.length) := [(0x234b18cf728734438fc8ad,1,40),(0x3d62de58953365dbfc086a,3,38),(0x2fb07b7b407efd62fbe8de,3,43),(0x7b18304b5d80b72f3c13a,6,42),(0x604a3546f0bae0b89b47c,13,14),(0x1a93a12768f53dc3e84d30,13,18),(0x79da6d87042ccfbf04d022,13,53),(0x1daa9b8b818148b36e3ba4,14,14),(0x22bac151e1ccae6e95e91a,14,54),(0x227d69a47f6f16dd4f4d0,16,16),(0x196a87147a1741b2f8dde8,17,17),(0x37e25328d63dfa82720ea8,17,24),(0x3ad3d4075635b74f70c34,17,25),(0x168791f4d944579bfb5c4a,17,62),(0x865e0c2969fc0f17d0d98,18,43),(0xfa2cdff0c4f7ecb1fcd5c,20,30),(0x57664456772e3c55178c4,21,25),(0xc2206bb8946fe41858fea,21,65),(0x267420069a7a53ca68cb0,22,31),(0xe9799fb48e73dc0988c1c,22,50),(0x1afe7381366b2c64dd6bb2,22,54),(0x335b9adc55cb1a8649590e,22,60),(0x4038a9e4b334f03e4622ec,24,24),(0xfdc4408a18a4595fc21e8,24,26),(0x111937eb7afcb66f0a34b8,25,25),(0x14dfd92426767ae5ff4a1c,25,29),(0x8c044e75ca145cd421ee0,25,38),(0x633f490304a63d67b3b35a,27,65),(0xbf6452ae2818b8484b486,29,46),(0x16a6bf3c33f91b61a44f4a,30,65),(0xbcb5b7352db820fa04438,31,47),(0x636d9c2e5576716f1f840,32,44),(0xd44b0db08bc895f49442e4,32,48),(0x1149a860bb89be3029bdcc,32,55),(0x7b7391689b065bd497fee,32,64),(0x6cce5fe0b2e4d68e212ece,33,65),(0x1ec5244265c2c560f17d02,35,38),(0x1782dff7bd9a2ff3c6ccac,35,43),(0x3f37c403bcdbce0eb5730,38,48),(0x3f60a60c78ca45081ea789,38,65),(0x95b494124fbb19148d49,41,65),(0x39638161582d032a29815,42,61),(0x8acfdf2cde08a5d4cb68,43,43),(0x106f13ecc9a645461026d,43,49),(0x51a664ae9c5ef59e384ec,43,52),(0x8059d050ac69c23fc581a,43,53),(0xb8affa18542f9634c9ed6,43,54),(0x192914ded87c2c81a72a82,43,56),(0x2079eaecf3b64340d58eab,43,65),(0x97243bf013658f61a9fb31,50,50),(0x2803e71bf3da55d8df9e3d,52,54),(0x80b42ebdd60823d3109f13,55,61)]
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
theorem conclusion : AffineWireTree.Solves t5490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5490

namespace W113Vega13.C08.N5491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbdc76870156c16140db6,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x137038786d8d0ce39b78,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x33bd628e19b175dcf384,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x4a54e123b9169c1799f6,0x1001010210011,[.raw 2 0x1f77df5 23 0x53619351930012b021a16190c140213280c3c13013b02]⟩,⟨2,0x5391eef67db3ce0ba398,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x7f6122db090b6a730158,0x110201011001,[.raw 2 0x35fdd7d 12 0x13d0132012e060139020104]⟩,⟨2,0x3c57e8ef0e4dbb41bdf4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x7dba8f3d3bff3cd8518,0x2110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x15d876ab8cc5e08867da,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xef467f63696c84e2ad6,0x10210101110,[.raw 2 0x3df7757 10 0x12702013d0139012e06]⟩,⟨2,0x5f237ea904217831f4a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x23b6a9961fdc20bcc8b6,0x1101001210001,[.raw 2 0x177ddfd 12 0x13d0139012e022308012702]⟩,⟨2,0x15209277bb84b8b0268,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d0139012e06012702]⟩,⟨2,0x2f5a130144518c45e0e,0x11010000112,[.raw 2 0x3d77fd7 23 0x12f02193d1438012b0920011e011901150b120a103213]⟩,⟨2,0x6b7084857b4a8e6528c,0x1001010100112,[.raw 2 0x1f777d7 16 0x1380130012f020c08013d0132012e06]⟩,⟨2,0x1eb4c7324f0a6f39751a,0x1001010101102,[.raw 2 0x1f7775f 14 0x13d0131012f022308012e022404]⟩,⟨2,0x581b68d6a6e1c78e26a,0x11010000201,[.raw 2 0x3d77ffd 12 0x13a020130020c0206020108]⟩,⟨2,0x1400731e96f856944e0,0x1011010000201,[.raw 2 0x1d77ffd 12 0x13a020c0401300206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5491.length) := [(0x22ea5b8e00db28db6cec,1,42),(0x54c28142d6fb8624b7a4,3,13),(0x2c3b5fee60997a55e4,3,14),(0xfbdcd514f0a695cda768,3,16),(0x2c3b5fee60997a55e4,3,26),(0xaddb436a0fc009a648e,3,38),(0x47432d75ab207fb1efcc,6,29),(0x337749f009635be482a0,6,42),(0x16de34962249877a83586,13,53),(0xfe81c344ea539742776,13,55),(0x15344d7a17fbdc049dfbc,13,56),(0x7cccfdaa47095d1039f8,13,58),(0x173e3c1124c3b2cf0a246,13,61),(0x4151a0fb4d06b8391ccc,14,14),(0xa4687a5e285bc2a9543a,14,61),(0xe50857cb75dd8d8fe84,15,35),(0xa575cc9886dffef6820a,15,61),(0x4022768318b689deb804,16,35),(0x22e935b7eeb8556f7962,16,39),(0x12c224c653ec05c7b714,17,17),(0x593b9ff5935f973a8970,17,25),(0x58bdc7d045019b2b0b70,17,61),(0x11563fe8c23a74f858dc,19,25),(0x7c9c0bd6e44d7e86d548,20,61),(0xa27b5c19ea538e750214,21,58),(0xd9a5579d1c43ec9f7da4,24,35),(0x2c26b582acc8ab4de08,24,44),(0xe36c4d467703f56a76c0,24,55),(0xcb2944df3caf0886c47a,24,56),(0x421148737b3abf1fd39c,25,29),(0x30b33e0f4233aa0bd104,25,44),(0x2f210434343b211b19e4,25,55),(0x11ddbe49e23bf8b7ac68c,26,35),(0xbb8b55d32701819b834e,26,61),(0x434bb31cda80a41e484,29,29),(0x41ab00477ef5893c36d8,29,58),(0xfd36561aa5f70ad7ba26,29,61),(0xe420a92467635914df4c,30,35),(0x3f7a68d9af10f56c3a02,31,47),(0xaf505552b1cd3e30e570,32,45),(0xe1cc3d571562feb368b6,32,48),(0x53e05569d1efa41be28a,32,53),(0xd0a6cd3a17384faa02ee,32,56),(0x3c9400e2e4b4e40e5b50,32,57),(0x1a5954a5132069cfbb0a6,32,59),(0x2d62ac1745643164181e,32,60),(0x9be67cab1452a072892,32,61),(0x1b5bd94775fd98774b44,33,52),(0x14a80bfe63e78f83dcda0,33,53),(0xf4129deae19f0f4b5b7a,33,56),(0xcef24e473c969ee6cecc,33,61),(0x70273b18173375f3fe9c,35,43),(0x21c6adf3a5299ae68e6a,36,43),(0xbd22f919dc386708d90,38,55),(0x5006659103adb3fbf5e,38,56),(0x3df940ca2aa7f48faeb,38,58),(0x219a5f334e28b5c9d43d,38,61),(0x8395007eda278a7ed89,40,47),(0x35e9c36317e6ee4ef43,40,58),(0xd3353f119bdb279f4c,43,43),(0x104e74db1a6afa11ed41,43,45),(0x4812382b672f4ec4422,43,48),(0xf80f1b6fd8c482f0a3e,43,53),(0x13601d8fd648bd29b6c1,43,56),(0x18032c26053bb07d9980,43,59),(0x3d6da34f71957a4ffff0,43,61),(0xbf6e9c0cc00dae18ec0c,45,46),(0x516e59a929d74ca93de,50,50),(0x1317c81294ea3c81910e,50,54),(0x4003bd78a69b3dbb2107,52,60),(0x653b2d3bf63f983f2320,54,55),(0x573962285ddba834231f,54,59),(0x78e4032338bd48df432,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5491

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5491 : AffineWireTree.Solves t5491 goal := N5491.conclusion
theorem solve5490 : AffineWireTree.Solves t5490 goal := N5490.conclusion
theorem solve5489 : AffineWireTree.Solves t5489 goal := N5489.conclusion
theorem solve5488 : AffineWireTree.Solves t5488 goal := N5488.conclusion
theorem solve5487 : AffineWireTree.Solves t5487 goal := AffineWireTree.combine t5487 l5487 goal solve5488 solve5489
theorem solve5486 : AffineWireTree.Solves t5486 goal := AffineWireTree.combine t5486 l5486 goal solve5487 solve5490
theorem solve5485 : AffineWireTree.Solves t5485 goal := N5485.conclusion
theorem solve5484 : AffineWireTree.Solves t5484 goal := N5484.conclusion
theorem solve5483 : AffineWireTree.Solves t5483 goal := AffineWireTree.combine t5483 l5483 goal solve5484 solve5485
theorem solve5482 : AffineWireTree.Solves t5482 goal := N5482.conclusion
theorem solve5481 : AffineWireTree.Solves t5481 goal := AffineWireTree.combine t5481 l5481 goal solve5482 solve5483
theorem solve5480 : AffineWireTree.Solves t5480 goal := N5480.conclusion
theorem solve5479 : AffineWireTree.Solves t5479 goal := AffineWireTree.combine t5479 l5479 goal solve5480 solve5481
theorem solve5478 : AffineWireTree.Solves t5478 goal := AffineWireTree.combine t5478 l5478 goal solve5479 solve5486
theorem solve5477 : AffineWireTree.Solves t5477 goal := N5477.conclusion
theorem solve5476 : AffineWireTree.Solves t5476 goal := AffineWireTree.combine t5476 l5476 goal solve5477 solve5478
theorem solve5475 : AffineWireTree.Solves t5475 goal := N5475.conclusion
theorem solve5474 : AffineWireTree.Solves t5474 goal := N5474.conclusion
theorem solve5473 : AffineWireTree.Solves t5473 goal := AffineWireTree.combine t5473 l5473 goal solve5474 solve5475
theorem solve5472 : AffineWireTree.Solves t5472 goal := N5472.conclusion
theorem solve5471 : AffineWireTree.Solves t5471 goal := AffineWireTree.combine t5471 l5471 goal solve5472 solve5473
theorem solve5470 : AffineWireTree.Solves t5470 goal := N5470.conclusion
theorem solve5469 : AffineWireTree.Solves t5469 goal := N5469.conclusion
theorem solve5468 : AffineWireTree.Solves t5468 goal := AffineWireTree.combine t5468 l5468 goal solve5469 solve5470
theorem solve5467 : AffineWireTree.Solves t5467 goal := N5467.conclusion
theorem solve5466 : AffineWireTree.Solves t5466 goal := AffineWireTree.combine t5466 l5466 goal solve5467 solve5468
theorem solve5465 : AffineWireTree.Solves t5465 goal := N5465.conclusion
theorem solve5464 : AffineWireTree.Solves t5464 goal := AffineWireTree.combine t5464 l5464 goal solve5465 solve5466
theorem solve5463 : AffineWireTree.Solves t5463 goal := AffineWireTree.combine t5463 l5463 goal solve5464 solve5471
theorem solve5462 : AffineWireTree.Solves t5462 goal := AffineWireTree.combine t5462 l5462 goal solve5463 solve5476
theorem solve5461 : AffineWireTree.Solves t5461 goal := AffineWireTree.combine t5461 l5461 goal solve5462 solve5491
theorem solve5460 : AffineWireTree.Solves t5460 goal := N5460.conclusion
theorem solve5459 : AffineWireTree.Solves t5459 goal := N5459.conclusion
theorem solve5458 : AffineWireTree.Solves t5458 goal := N5458.conclusion
theorem solve5457 : AffineWireTree.Solves t5457 goal := N5457.conclusion
theorem solve5456 : AffineWireTree.Solves t5456 goal := AffineWireTree.combine t5456 l5456 goal solve5457 solve5458
theorem solve5455 : AffineWireTree.Solves t5455 goal := AffineWireTree.combine t5455 l5455 goal solve5456 solve5459
theorem solve5454 : AffineWireTree.Solves t5454 goal := AffineWireTree.combine t5454 l5454 goal solve5455 solve5460
theorem solve5453 : AffineWireTree.Solves t5453 goal := AffineWireTree.combine t5453 l5453 goal solve5454 solve5461
theorem solve5452 : AffineWireTree.Solves t5452 goal := N5452.conclusion
theorem solve5451 : AffineWireTree.Solves t5451 goal := AffineWireTree.combine t5451 l5451 goal solve5452 solve5453
theorem solve5450 : AffineWireTree.Solves t5450 goal := N5450.conclusion
theorem solve5449 : AffineWireTree.Solves t5449 goal := N5449.conclusion
theorem solve5448 : AffineWireTree.Solves t5448 goal := N5448.conclusion
theorem solve5447 : AffineWireTree.Solves t5447 goal := AffineWireTree.combine t5447 l5447 goal solve5448 solve5449
theorem solve5446 : AffineWireTree.Solves t5446 goal := AffineWireTree.combine t5446 l5446 goal solve5447 solve5450
theorem solve5445 : AffineWireTree.Solves t5445 goal := N5445.conclusion
theorem solve5444 : AffineWireTree.Solves t5444 goal := N5444.conclusion
theorem solve5443 : AffineWireTree.Solves t5443 goal := N5443.conclusion
theorem solve5442 : AffineWireTree.Solves t5442 goal := AffineWireTree.combine t5442 l5442 goal solve5443 solve5444
theorem solve5441 : AffineWireTree.Solves t5441 goal := AffineWireTree.combine t5441 l5441 goal solve5442 solve5445
theorem solve5440 : AffineWireTree.Solves t5440 goal := AffineWireTree.combine t5440 l5440 goal solve5441 solve5446
theorem solve5439 : AffineWireTree.Solves t5439 goal := AffineWireTree.combine t5439 l5439 goal solve5440 solve5451
theorem solve5438 : AffineWireTree.Solves t5438 goal := N5438.conclusion
theorem solve5437 : AffineWireTree.Solves t5437 goal := N5437.conclusion
theorem solve5436 : AffineWireTree.Solves t5436 goal := AffineWireTree.combine t5436 l5436 goal solve5437 solve5438
theorem solve5435 : AffineWireTree.Solves t5435 goal := AffineWireTree.combine t5435 l5435 goal solve5436 solve5439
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
    have v5435 : Valid t5435 x := by
      refine push_valid 38 t5289 ⟨negLinear l5289, true⟩ x v5289 ?_
      change 0 < evalLinear (negLinear l5289) x
      rw [evalLinear_neg, e5289]
      exact neg_pos.mpr (hneg 3356 (by decide))
    exact solve5435 x (fun j => hw.nonneg _) (weights_mass w hw) v5435
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
