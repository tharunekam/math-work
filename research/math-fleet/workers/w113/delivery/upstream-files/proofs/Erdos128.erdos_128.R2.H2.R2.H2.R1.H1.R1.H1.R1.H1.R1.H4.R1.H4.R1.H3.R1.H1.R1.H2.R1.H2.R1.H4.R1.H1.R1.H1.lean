import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
def t13009 := AffineClosure.positive t13008 l13008
def l13009 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13010 := AffineClosure.positive t13009 l13009
def l13010 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13011 := AffineClosure.positive t13010 l13010
def l13011 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t13012 := AffineClosure.positive t13011 l13011
def l13012 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13013 := AffineClosure.positive t13012 l13012
def t13014 := AffineClosure.negative t13012 l13012
def l13014 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13015 := AffineClosure.positive t13014 l13014
def l13015 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13016 := AffineClosure.positive t13015 l13015
def l13016 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t13017 := AffineClosure.positive t13016 l13016
def t13018 := AffineClosure.negative t13016 l13016
def l13018 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13019 := AffineClosure.positive t13018 l13018
def t13020 := AffineClosure.negative t13018 l13018
def t13021 := AffineClosure.negative t13015 l13015
def t13022 := AffineClosure.negative t13014 l13014
def l13022 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13023 := AffineClosure.positive t13022 l13022
def t13024 := AffineClosure.negative t13022 l13022
def l13024 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t13025 := AffineClosure.positive t13024 l13024
def l13025 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13026 := AffineClosure.positive t13025 l13025
def t13027 := AffineClosure.negative t13025 l13025
def t13028 := AffineClosure.negative t13024 l13024
def t13029 := AffineClosure.negative t13011 l13011
def l13029 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13030 := AffineClosure.positive t13029 l13029
def l13030 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13031 := AffineClosure.positive t13030 l13030
def t13032 := AffineClosure.negative t13030 l13030
def l13032 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13033 := AffineClosure.positive t13032 l13032
def l13033 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13034 := AffineClosure.positive t13033 l13033
def l13034 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13035 := AffineClosure.positive t13034 l13034
def t13036 := AffineClosure.negative t13034 l13034
def t13037 := AffineClosure.negative t13033 l13033
def t13038 := AffineClosure.negative t13032 l13032
def t13039 := AffineClosure.negative t13029 l13029
def l13039 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13040 := AffineClosure.positive t13039 l13039
def t13041 := AffineClosure.negative t13039 l13039
def l13041 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13042 := AffineClosure.positive t13041 l13041
def l13042 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13043 := AffineClosure.positive t13042 l13042
def l13043 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t13044 := AffineClosure.positive t13043 l13043
def l13044 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13045 := AffineClosure.positive t13044 l13044
def l13045 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13046 := AffineClosure.positive t13045 l13045
def l13046 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13047 := AffineClosure.positive t13046 l13046
def t13048 := AffineClosure.negative t13046 l13046
def t13049 := AffineClosure.negative t13045 l13045
def t13050 := AffineClosure.negative t13044 l13044
def l13050 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13051 := AffineClosure.positive t13050 l13050
def l13051 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13052 := AffineClosure.positive t13051 l13051
def t13053 := AffineClosure.negative t13051 l13051
def l13053 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13054 := AffineClosure.positive t13053 l13053
def t13055 := AffineClosure.negative t13053 l13053
def t13056 := AffineClosure.negative t13050 l13050
def t13057 := AffineClosure.negative t13043 l13043
def l13057 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t13058 := AffineClosure.positive t13057 l13057
def l13058 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13059 := AffineClosure.positive t13058 l13058
def l13059 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t13060 := AffineClosure.positive t13059 l13059
def t13061 := AffineClosure.negative t13059 l13059
def t13062 := AffineClosure.negative t13058 l13058
def l13062 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13063 := AffineClosure.positive t13062 l13062
def t13064 := AffineClosure.negative t13062 l13062
def l13064 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13065 := AffineClosure.positive t13064 l13064
def t13066 := AffineClosure.negative t13064 l13064
def t13067 := AffineClosure.negative t13057 l13057
def t13068 := AffineClosure.negative t13042 l13042
def t13069 := AffineClosure.negative t13041 l13041
def l13069 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t13070 := AffineClosure.positive t13069 l13069
def l13070 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13071 := AffineClosure.positive t13070 l13070
def t13072 := AffineClosure.negative t13070 l13070
def l13072 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t13073 := AffineClosure.positive t13072 l13072
def l13073 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13074 := AffineClosure.positive t13073 l13073
def l13074 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13075 := AffineClosure.positive t13074 l13074
def t13076 := AffineClosure.negative t13074 l13074
def l13076 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13077 := AffineClosure.positive t13076 l13076
def t13078 := AffineClosure.negative t13076 l13076
def l13078 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t13079 := AffineClosure.positive t13078 l13078
def l13079 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13080 := AffineClosure.positive t13079 l13079
def t13081 := AffineClosure.negative t13079 l13079
def t13082 := AffineClosure.negative t13078 l13078
def l13082 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13083 := AffineClosure.positive t13082 l13082
def t13084 := AffineClosure.negative t13082 l13082
def t13085 := AffineClosure.negative t13073 l13073
def t13086 := AffineClosure.negative t13072 l13072
def t13087 := AffineClosure.negative t13069 l13069
def l13087 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t13088 := AffineClosure.positive t13087 l13087
def l13088 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13089 := AffineClosure.positive t13088 l13088
def l13089 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t13090 := AffineClosure.positive t13089 l13089
def t13091 := AffineClosure.negative t13089 l13089
def l13091 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,1,-1]
def t13092 := AffineClosure.positive t13091 l13091
def t13093 := AffineClosure.negative t13091 l13091
def t13094 := AffineClosure.negative t13088 l13088
def t13095 := AffineClosure.negative t13087 l13087
def l13095 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13096 := AffineClosure.positive t13095 l13095
def t13097 := AffineClosure.negative t13095 l13095
def l13097 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13098 := AffineClosure.positive t13097 l13097
def t13099 := AffineClosure.negative t13097 l13097
def t13100 := AffineClosure.negative t13010 l13010
def l13100 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t13101 := AffineClosure.positive t13100 l13100
def t13102 := AffineClosure.negative t13100 l13100
def l13102 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13103 := AffineClosure.positive t13102 l13102
def t13104 := AffineClosure.negative t13102 l13102
def l13104 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13105 := AffineClosure.positive t13104 l13104
def t13106 := AffineClosure.negative t13104 l13104
def l13106 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13107 := AffineClosure.positive t13106 l13106
def l13107 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13108 := AffineClosure.positive t13107 l13107
def l13108 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13109 := AffineClosure.positive t13108 l13108
def l13109 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t13110 := AffineClosure.positive t13109 l13109
def t13111 := AffineClosure.negative t13109 l13109
def t13112 := AffineClosure.negative t13108 l13108
def t13113 := AffineClosure.negative t13107 l13107
def t13114 := AffineClosure.negative t13106 l13106
end W113Vega13.C00

namespace W113Vega13.C00.N13013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6d69ba29047dd639a5428,0x101001020011,[.raw 2 0x377dff5 10 0x13c0201360224020a06]⟩,⟨2,0x27a8590241bda96ada67d4,0x101001010021,[.raw 2 0x377ddfd 23 0x13c02053805300a2b0a240a2302200218021404101413]⟩,⟨2,0x2bd409e0939964447b496c,0x101001010012,[.raw 2 0x377ddf7 14 0x13c0201360133012b022402220a]⟩,⟨2,0x626314d8e5c13eb9424ee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x892106e1b9b5157924faa,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x2917cadad3919de8f2392,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x1083e15371160fc3767924,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x114dca1e24ddb1c82b8e0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1482deebffdfb964b1f288,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x6647a6ee0fd8fb901414c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14034131b3de8464b7a944,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x10816eef139eb02fef99a4,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502053c053205300a220220021e021804100f11]⟩,⟨2,0xa615575e11ba4bd9b8fa8,0x110110001112,[.raw 2 0x35d7f57 10 0x1390132013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13013.length) := [(0xf61af2e761d4e53895516,13,51),(0x193eebe875dc7105ed0ce8,13,55),(0x31a6f9cff97cb359557510,14,35),(0x1e532e6b767a6ee7366bf2,14,45),(0x6b944a3a4ed45f3338236,14,51),(0x653e7b742320e18946a9a,14,55),(0x12851c3070cee2baf7f3ee,15,51),(0xfad83ec176672ce94d7a2,15,52),(0x29ffe781ebf041b5a41d64,16,35),(0x95bb66cdf582a09fd129bc,16,57),(0x3a43c4fa1a45237a179f0,20,39),(0x2c5ab8341435fadfee0812,20,48),(0x52982038b7ead08b1b46e8,20,53),(0xb48c7f4e49e42923d05a,21,51),(0x285b18a547427f89bdeccc,21,60),(0x17284a4cadadff905c6a7c,22,25),(0x248cb693b55d2452a39f4c,22,43),(0x31c9ec269684245362f8cc,22,48),(0x5a8ae6c6691553919e58e,22,53),(0x1500c9a7f2b6c7ae2ee004,22,55),(0x30aa86fd45baa680a30bd4,23,34),(0xa1dfc01257377fa13f7ec,23,53),(0x73137e2e278e049d0f77ee,23,60),(0x207c1c67a8aba8c2cdb7b8,24,24),(0x2dab2e72e21a9da44d8b0,24,28),(0x6f267ed24a90489a361b0,24,29),(0x2142baf7d2244f46464cd4,24,32),(0x4cee1979766a59135d59b0,24,48),(0x1affd099cb5834acd1b0e4,24,53),(0x240d7618934f25f348a9b6,25,47),(0x25594da402d56f925117d4,25,53),(0x11535408cdcba52e851442,25,60),(0x38310781b50eb934e80e9c,26,51),(0x1585903fab115084f3bb54,27,48),(0xd8c58eb139860275c8828,28,32),(0x1e55c7adabbfae7c6bdc2e,28,48),(0x3254a98ccb9c691baeee0e,28,53),(0x387b8e5fbd8e9aa896704,29,32),(0x934a8615aa20eafa754e8,29,44),(0x13fee1df1fdcba9f4311e0,29,48),(0x2c2e4b5580e638c559db88,30,34),(0x21520d7bc201e9ffe58d9c,31,34),(0x35ede752ff78739ef4314,32,39),(0x210390aaff2193107432a,32,40),(0x1b0fcde6b8db7abcb73fa4,32,50),(0x387d28d04b8b862f8543c4,32,60),(0x63ece4a9aa889827286b54,33,34),(0x52ca7c98cf246ba076cdb6,33,51),(0xd052f3b1560754d88a22,34,40),(0x75f40bda5dff64cffaa14,34,41),(0xb9231baaf21b1cad850,35,39),(0xac4024acd18497b2c752,35,40),(0x1c29e7a3fda96db00f8f2,35,41),(0x44811ee02d0c737c3780a,35,42),(0x7e3ad98065777ae9a56aa,36,38),(0x1edaf4d3dfc5b61e36641,38,48),(0x922fcd28f35dc65c9b312,38,53),(0x576b67e9def3eecf3caa,39,39),(0x33b01021599ebd974b3b8,39,43),(0x11ce0dd6bfb5fcffa848bf,39,48),(0x66c55be51985b3e9bc4e5,39,53),(0x106be98f6dcf5cf3108ec,39,56),(0x287df5ae84d508912729d,40,44),(0xfbbf1f91d0db5971aafa3,40,46),(0x141ee62c00921d125619ed,40,48),(0x9077c848bb15f1ad03f6e,40,53),(0x87a2898ab1ba3114bbfae,40,54),(0x33789c73b9af146eed970,40,56),(0x16fef4d6ec30c6e9bb6d0,41,53),(0x40c2e7d4c72bc47734316,42,46),(0x4ba996f5fca95d2b49bff,42,48),(0x3a1d6e5804804bafd067c,42,53),(0x4d45da9fe49682d4493fbf,44,51),(0x26bac90be9ecf67e29a7fa,45,46),(0x2c21a3791c4542fddba80b,45,51),(0xd144336bb3af6941cdc13f,46,60),(0xbdb946a27f707d6fe607ca,51,56),(0x95fd2e03f058d57f857abf,56,60),(0x1e8c3ccf4058a374279739,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13013

namespace W113Vega13.C00.N13017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36b03cd0a1840d0c7eec14c,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13f02013c0139013206]⟩,⟨2,0xe660d13d8a772ba38838b8,0x2101001010011,[.raw 2 0x377ddf5 10 0x13f0139013206013c02]⟩,⟨2,0x18942cdeb585a845fc07070,0x1001002010011,[.raw 2 0x1f7fdf5 23 0x13f020a3c05340a330f32052e0a2c0a23061e04181913]⟩,⟨2,0xa659e900e7985a6ffd7ac6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0xe3d64893456d9cb6e39c60,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x4027d2e4c0fa1dc1600a2c,0x111012000011,[.raw 2 0x3577ff5 12 0x13202013f013c012c020308]⟩,⟨2,0x222b0c155a370a82a13955c,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0x82a986ee4258bf35d549a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x30012f83e9622e47f247d04,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x181cba79d2e64d5f7a49e00,0x110201010001,[.raw 2 0x35fddfd 23 0x13e02053f0a3b05310a30052f0a2c01270a2202181413]⟩,⟨2,0x1da54db4170f854ee078a42,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2807f86b5994a92fdbbbfe,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x361ef40edcb25d788331de,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x4197988d2c86cc1b0564ca,0x1001210101110,[.raw 2 0x1f77757 23 0x53f0a3b05310a30052f0a2c01270a2202181413013e02]⟩,⟨2,0xa1c32f2dfd9ffb9409a5e8,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩,⟨2,0x1975156fb7eec2fb4a89c84,0x110110001112,[.raw 2 0x35d7f57 10 0x1390132013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13017.length) := [(0x238f504f3899fc5d4f1eb04,13,59),(0x6d1cb98572fec9c1db0c98,13,63),(0x57ffeb0feb9fa23dd4c55c,14,14),(0x8441cbedc53c37f6e48e8c,14,16),(0x1e14765517b10e677643140,14,49),(0x5677815cde8c2c9eadfc802,14,59),(0x29479723fdb88a8c03d2860,14,61),(0x895ff0bfb0804aa1f52aa6,15,51),(0x55d850dae926206a43e3a6c,16,34),(0x2adb52da9fa05a5db212fa6,16,51),(0x8a63f8e677544bae3c7b8e8,16,57),(0x1b713dfe55038c3374c67d2,16,61),(0x7ee70a4c7728c99971aeb9c,17,63),(0x7977d636bd4e244946536c,18,29),(0x2dad75b3cc5a2559f1bdc4,18,32),(0x26874023f677bb3a9d1792c,18,61),(0x6624f54b1940a9cb077f48,18,63),(0x10441e6314d6b626d08695c,19,35),(0x2d617efc60a01f8689c7f1c,19,51),(0x589c2fc9e6ad0bf0a75c424,21,50),(0x2868b8d8732b07a937a5f8e,22,49),(0x1304e20941c6372428a6980,22,59),(0xce5b43d05283cc282acf98,23,24),(0x659a3619735be85f5dda0ca,23,50),(0x2a8a78aa4392bfd73b354b4,24,24),(0x174820b0c741eeb9183d6c,24,39),(0xa6ae7e77247e541bdf516a2,24,48),(0x354f259b2ffec58aef52b3a,24,53),(0x5eae5e61e2f8a1172959760,25,63),(0x179c717026fd37bb0238e358,26,35),(0x6b5e5f4ebf577c544bc56a2,26,51),(0x241f27f6467925be37e4a7a,26,63),(0x2af8b382ae8121a0a0848,27,51),(0x253f6fcad634c4732184a6e,28,44),(0x103252d248d85bff5f0aae4,28,55),(0x2eb0489fb47b1081c9133a,29,39),(0x97851aa9426240b35782b38,29,44),(0x27356e9bb55a563ed95f566,29,50),(0x4808843772523d72cd5e030,29,55),(0x31c979d66ced2bd316e762,30,44),(0x584ad5d7f98f3eeeb5b5308,30,50),(0x759a7d86f53eb35d5091c4,30,51),(0x1aa6c467d20204377e7f302,30,53),(0x47ed7930137b5d9b3afd764,31,35),(0x8bf8468a9129c03048f9a8,32,52),(0x50e8f3506d0fd4f2f7bbeea,32,55),(0x77fe7f2974e9ed6662b9fa8,33,34),(0x46436f9560b7f841d17af82,33,50),(0xeecca705ad7181162f66fdc,33,51),(0x19a6b3c10da68f8458db10a,34,38),(0x265e57e1eec86de113b2174,34,39),(0x8ad62db1993a92b4130cd0,34,40),(0x237a50672453e52b30ed7ca,34,41),(0x288136095d529628fccc66,34,42),(0x399ef2790fdb3864ad4708,35,42),(0x746b08d8e863768f0150c8,36,38),(0x79e1e8bb641dfea4fba1dd,38,53),(0x136dfaa4e08c0822841226,39,39),(0x11c1069a12a0bcb83f90012,39,44),(0x17a43060235bc2906c9fbf2,39,48),(0x11c7b7e41fc79dd29f265c2,39,50),(0xa754f810583dfef6a2e46f,39,51),(0x1bdd7a31f903905b925471b,39,63),(0x21468c8a5b9deab49c94f3,40,46),(0x2469f764a93605d979dec2,40,59),(0x45909d60addc5faa7faedc,40,61),(0x45831b2f1d0811a1ca112,40,62),(0x7087f6e8a50ae0a612ae3,40,63),(0x139bc288678afa1e5d614ab,41,51),(0xf69dbdd58b204e8049dcb9,41,63),(0x2bb55d4801b04294106364,42,51),(0x1020157bfd6b55c58d4d990,42,61),(0x494c1840897ffa363ca509b,44,44),(0x1350b47435e0ac3d312884e,46,59),(0x9fc963654de720eee8b84a2,55,58),(0x7110d24e2cea7537a6b15e6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13017

namespace W113Vega13.C00.N13019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18b011cf1798b4cfef78,0x110101020011,[.raw 2 0x35ddff5 19 0x193e1e3d193801290a240a1f0c1d550f013602]⟩,⟨2,0xa517333a05b40ee1e6e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x1c768ea1f947112cb4fa,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c013b012c06]⟩,⟨2,0x578d8c468f36eaaa876,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x46489ad49d9d3056c322,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c013b012c06013202]⟩,⟨2,0x1a75cd9784a1f1a332f4,0x110101020001,[.raw 2 0x35ddffd 29 0x13e02143d0a3b053a05380a3605310530052c01270a23041a08181e19]⟩,⟨2,0x47e368a8096609f7281c,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0x7774f01234117f5b82,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x5377386b4d7c02bfede,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x720bfa84d2cec39ad33e,0x110010001112,[.raw 2 0x35f7f57 36 0x14002193e01af3809b03501963301962f132a062706d22401f01d01b4180182170bf517]⟩,⟨2,0xe348d4381814c284eea,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f90dc3eebab948297ca,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b012c012b06013f02]⟩,⟨2,0x2a9927240a5fdc57062,0x120001010011,[.raw 2 0x37fddf5 8 0x13d02013c020904]⟩,⟨2,0x111387b4a2eeae4563b6,0x110101001102,[.raw 2 0x35ddf5f 12 0x13302013b012c012b022208]⟩,⟨2,0x6ea6bfe7771dc439d1c,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013e020304]⟩,⟨2,0x19c6672ec90be53a8d26,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13019.length) := [(0x847b63c9b9adc172c6c,3,38),(0x39752a59c6608301091e,9,39),(0xbc78e3625901848882ae,11,56),(0xd3d2eb61b2adc35d10c,13,53),(0xcc838087c4e835ad1e2,14,39),(0x57da22c04631879af74a,14,56),(0x52fb7fb446d94795d00a,14,59),(0x112904814f8c0cc28daee,14,61),(0xaf01c9924fccff92faf8,14,64),(0x181978cfd66d55516d4c,15,51),(0x80d65a31ee1b1da0b090,16,34),(0x10af3a12e4f4f07a3d6,17,39),(0x1e1a3c381ece9a870c9c,17,59),(0xad8b3816b5efee00bede,18,61),(0x27e2aa2058d4fad09f790,20,36),(0x14e0523db45ae96228,22,39),(0xa567de65c3e099fe3bf4,22,64),(0x22a77953aab1b4328e10,24,44),(0x638c6dc19be4e3b632de,24,48),(0x39eb064cfe5fedd068da,24,59),(0x622480b82aea0a34754,25,50),(0x1fa53bca088824d69dd4,26,44),(0xaa4807b0277da113d418,26,53),(0x5b46c00182e035b09cde,27,53),(0x3228a4885e155fc79246,28,53),(0x2cd433e91e06418e4b98,29,29),(0x38104fd5e34fe2fd0efc,29,36),(0xfe9ae427f206c6e40a38,29,44),(0x455b9d4466bf02998a68,29,50),(0x4e5cda507186047e718,32,39),(0x1dbab55f32bb13cd66ce,32,55),(0xe199b2810650f5649032,32,64),(0xbccf8b3da10a336fd90,34,42),(0x10a43f3a9649702ea0e2c,34,46),(0x1e5d815eecc8322f5e8d6,34,47),(0x18735d7a4cfb609c32ca,34,57),(0x18735d7a4cfb609c32ca,34,60),(0x92051d4f68018b8568a,35,39),(0x1a1aa151f20d3e9338632,36,46),(0x2f899356e58db1c86b1e4,36,60),(0x4848e36f98d1c518114,38,51),(0x1a02256b2ce3e8a87e2e,38,53),(0x5538aeca9e7e6c5aeed,38,59),(0x68c3040985dfdc0749,39,39),(0x15154a79c4f538abf7d5,39,49),(0x8eef7270bc8c64185f6,39,50),(0xf3f1bd8f77b6610ab28,39,51),(0x30f0533c6a7a53687de,39,54),(0xb2a2895b7fd31443c00,39,58),(0xdf819916554dad2c3d8,39,63),(0x363763ef89ec8147ac8,40,61),(0x1fb2e499981c2f073d41,41,53),(0x43f40c4eb3b364bd98f,42,53),(0x1ae9fd5283808d367848,42,61),(0xd3428fa73f4e7fd89be,44,48),(0xfed9ae7d5810baf42e2d,44,56),(0xd3c00592f3cfd5976c6d,46,47),(0x1effa4343585e5e0c3e6,46,51),(0x12fa3a26e66bf5f8c15a3,46,61),(0x3ad2802fc7186fa2bbb5d,48,50),(0x5875bf86c0f96a4f2944,48,55),(0x103b7e568652ed6a421f7,49,49),(0x1ef2e779133d9c85a42f6,50,53),(0x1d4a55a4bf50c4037d7b,50,56),(0xdfb37029b1795535aec3,51,54),(0xa6df0c9509773472a4d9,51,57),(0x15109d24a290ab9b7303f,51,64),(0x495b276901574483989e,53,58),(0x592466c7b48c0c74de90,53,64),(0x128681cd5414d115e2fa4,54,59),(0xa65081ae7ebf6c100d7f,56,64),(0x543e82c72c08a4db736e,57,57),(0x12aa59a82c0ce46b15922,57,64),(0x1eb7ea5495bfd36c9021d,58,59),(0x71212651f2cf446dd66e,61,61),(0xc697c4e1718a08cf6ef4,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13019

namespace W113Vega13.C00.N13020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,87277,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020140020304]⟩,⟨2,65410,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,35,0x111021000011,[.raw 2 0x357dff5 10 0x13202013c013b012c06]⟩,⟨2,0x1c546,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x2cc2d,0x110101020001,[.raw 2 0x35ddffd 29 0x13e02143d0a3b053a05380a3605310530052c01270a23041a08181e19]⟩,⟨2,0x1c14c,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,60602,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13b012c012b06013f02]⟩,⟨2,0x18ad4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x140020304012d02]⟩,⟨2,0x29fc9,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304014002]⟩,⟨2,28278,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04014002]⟩,⟨2,61208,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380135013206013f02]⟩,⟨2,9738,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13020.length) := [(9202,0,0),(19114,0,1),(19005,0,2),(19663,0,3),(19199,0,4),(19108,0,5),(19154,0,6),(18623,0,7),(18868,0,8),(18706,0,9),(18873,0,10),(19407,0,11),(19168,0,12),(9289,1,1),(19197,1,2),(18529,1,3),(18661,1,4),(18790,1,5),(19338,1,6),(18951,1,7),(18594,1,8),(19632,1,9),(18923,1,10),(19223,1,11),(19412,1,12),(9752,2,2),(18756,2,3),(18976,2,4),(18722,2,5),(18818,2,6),(18582,2,7),(18749,2,8),(19249,2,9),(18728,2,10),(19512,2,11),(19503,2,12),(9115,3,3),(18692,3,4),(18824,3,5),(18874,3,6),(19466,3,7),(19041,3,8),(19205,3,9),(19230,3,10),(18424,3,11),(18587,3,12),(0x16ab30,3,57),(9409,4,4),(18920,4,5),(18960,4,6),(19044,4,7),(18992,4,8),(19082,4,9),(19060,4,10),(18874,4,11),(18849,4,12),(9461,5,5),(19092,5,6),(19102,5,7),(18918,5,8),(19003,5,9),(19095,5,10),(18775,5,11),(18891,5,12),(9033,6,6),(19184,6,7),(19557,6,8),(18238,6,9),(19363,6,10),(18591,6,11),(18689,6,12),(0x12a9f1,6,61),(9466,7,7),(18929,7,8),(18763,7,9),(19122,7,10),(18924,7,11),(19121,7,12),(9324,8,8),(19311,8,9),(18925,8,10),(19000,8,11),(19172,8,12),(9199,9,9),(19005,9,10),(19160,9,11),(19076,9,12),(0x110312,9,44),(0x220d6b,9,50),(9442,10,10),(18780,10,11),(18647,10,12),(9554,11,11),(18957,11,12),(0x12ca8a,11,48),(0x35886,11,56),(9215,12,12),(0x1229f0,12,59),(0x32044,14,35),(13754,14,39),(0x6c584,14,61),(69624,17,59),(0xa4a10,18,61),(10823,19,61),(0x490d6,20,36),(0x27150,20,57),(81099,21,59),(46349,22,36),(97316,22,50),(0x4b67f,24,34),(0x827d2,24,51),(71635,25,59),(0x4eb4a,27,61),(0x3c676,29,53),(0x1c787,29,57),(3374,31,61),(26364,32,51),(93517,33,61),(0x2fc9c,34,34),(0x294f25,34,35),(0x3d0afb,34,46),(0x2b0f54,34,53),(0x208b8,34,54),(0x65827,34,57),(0x9f697,34,60),(0x2ec271,35,49),(0x2724a3,35,51),(0x105262,35,57),(0x3852a,35,59),(0xa590e,36,48),(36735,39,51),(14294,39,53),(11937,39,56),(10747,39,57),(20277,39,59),(69584,39,64),(0x496ce,43,51),(30954,43,59),(0x665b4,44,49),(0x6fbb1,44,58),(0x6fc5f,45,48),(0x152381,46,51),(0x9ecad,46,53),(0x35fc1,46,61),(0x7a5b3,48,49),(0x225474,48,50),(0x2821b,49,50),(0x53929,50,51),(0xccebc,50,54),(0x5a669,50,56),(0x16ca8a,50,58),(0x77e7d,51,54),(0x5374b,51,55),(0x685a2,51,60),(0x1429ca,53,59),(0x17ad49,53,64),(0x172266,54,59),(0x4dcae,55,59),(0xbadfd,55,61),(0x2e05d,56,59),(0x1ddcf,59,60),(0xdfeb2,61,62),(0xf84e3,61,64),(0x5d7ff,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![4,-15,-13,-8,-7,-5,-18,-8,0,-10,27,4,40]),(0x194da,![1,2,4,-2,0,-1,-1,-2,-1,1,-2,3,2]),(180,![5,18,40,-17,-2,-12,-14,-18,-7,14,-18,29,18]),(78322,![1,1,-4,0,-1,2,0,-4,4,4,-1,1,0]),(515,![5,26,6,-1,3,4,-40,4,24,-30,6,-8,-16]),(824,![33,-16,5,-40,-16,-7,-6,18,3,18,4,-17,-15])]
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
theorem conclusion : AffineWireTree.Solves t13020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13020

namespace W113Vega13.C00.N13021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x70ddc4113a0c94f750f36,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0xa079af32777ece1bb2c6,0x111012000011,[.raw 2 0x3577ff5 14 0x13202013e01350130012e012c0a]⟩,⟨2,0x52a6259a62e4203e4dab8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x261c6abef42d97a30a32a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xa1aa2d428b4b30a91aec,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3d01293c240a210c1d550b013e02]⟩,⟨2,0x7b5d4198ff7e6d8ee7914,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0xc60d9d462c5436821a72,0x101101210001,[.raw 2 0x375ddfd 14 0x132012f012c06013e013d013c06]⟩,⟨2,0x1951433a66ebef1cd0192,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x14ac531b989621fc6fa64,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x3690ec9f43644d3f755da,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3bebad7d3e20ae0f0a640,0x1010010201110,[.raw 2 0x1df7f57 14 0x13e013d013c060132012f012c06]⟩,⟨2,0x8c72c68ede1f2caec062,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x4cd7db523cf05a7ad254c,0x110101210001,[.raw 2 0x35dddfd 39 0x4d83d323c03a9351933323202f73003a92c0e2a1f2803c22406d2220196205a1d09c91b013e02]⟩,⟨2,0x23ebe2712099fb83feff0,0x110110201110,[.raw 2 0x35d7f57 16 0x13e01320130012e012c02220c013502]⟩,⟨2,0x48ce44beebaed58b63f72,0x1001010101120,[.raw 2 0x1f7775f 15 0x13e021e3d01293c240a210c1d550b]⟩,⟨2,0x3f6f6a36327e67ee782b6,0x110112001110,[.raw 2 0x35d7f57 14 0x13e01320130012e012c0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13021.length) := [(0x1c651d0bca2e753c20b58,14,36),(0x69566c8d4ca8f182aee2,14,44),(0x97ace20db7e1ddc2d93d2,14,45),(0x297e0644e5600d0d1598,14,49),(0x42298e475c86d1b78757a,14,50),(0x4410029b383cbbe070eba,14,51),(0xf84de2c2bba194576e20,14,53),(0x2913b5ffc2cb5929c5f618,14,61),(0x790d8b2a22994779c77c8,14,62),(0x96aaeb4f1265b1e7ab3a0,15,34),(0x55109c8c31e6db1ab17a0,15,35),(0x1f1fe0753fd6910483e4d4,15,36),(0x1053ef691cbda9c2f863b4,15,51),(0xc83f9517b42725f4c8bae,15,61),(0x12fe2b1a2576cf14134f86,15,62),(0x5ba5c738523aac5235fc,16,48),(0x16ed04c3de25b31acbcd0a,16,61),(0x55b2ec4277cc71ea013b0,17,51),(0x2d06969b4dbd36f4530c,17,53),(0xf056e3a35b3f61a98a4c,18,29),(0x69566c8d4ca8f182aee2,18,44),(0x1601b885cc687cd6aaf6f8,18,53),(0x429a03ffeb166a978ad66,18,61),(0x415624098b6696144ea82,21,62),(0x1e9f20eb290a446f31a064,22,36),(0xa39cf9d6d97da3cdd547e,22,62),(0x5ce25d0a3c83df910d7f0,23,24),(0xdad2e6a2aadb3b1e52fa0,23,34),(0xd28002572ca87d1ba7a,24,39),(0x6de4cb1f383835ec909c,24,40),(0x74f56e040040d492c204,26,51),(0x8d3678e60873d3ddf8e8,26,59),(0x33cf028db877e5f0d0112,26,61),(0x167ba6511ebccd66f358c,26,62),(0xd45c2aeff327f01ad0c2,28,46),(0x546a3ff2f3b103a939e8e,28,55),(0x2d59b2f4967ce5def6134,29,29),(0x233558364aa69800edb7da,29,44),(0xbdee68d87ad934fbc723c,30,34),(0xac83fae7f95c0a31d6750,30,51),(0xf7028f51418e70aa2adf8,31,51),(0x7217cba65edb5ab73e06a,31,57),(0x68838ddd3abd90481c62e,31,59),(0x1a284b5999d51804ec262,32,51),(0x446455a2fe75bb161b08,32,52),(0x24104dc7acb56bf13798e,33,51),(0x611c194dd71fd329cee,33,59),(0xd233018f61720ead6b622,33,61),(0xe78eedb7e6d7d1be2c54,34,40),(0x6edfe209a349d55352878,36,38),(0x14927d844f5d5f5ab22c8,38,50),(0x1863ff96e297821f8218,38,51),(0x8cccaf54aab8277ba740,38,52),(0x602fd86d070556990a4c,38,53),(0x29609c5174f04f8e6b43,38,55),(0x1c62f4c00dfbac915d77f,38,62),(0xb3e8a5781277b7c02be,39,39),(0x108b8c8527a2b90b7b66,39,50),(0x69d4cae8d5c9ac3a8cf0,39,62),(0x6344a9653fae57a6e9a0,40,46),(0x28566aa57cfac7bf97b02,40,51),(0x41e4e356c3514cda20430,40,61),(0x1d274742de33f9e43e210,42,51),(0x1014e11f6f555b5e828f4,42,53),(0x11db8e955e7ef082e6bfc,42,61),(0x17c9c25f61642ce44a739,42,62),(0x107580f613fa65bc6b535,44,47),(0x564f58246573de9e5d840,44,53),(0x143985611ae3b56148bef5,52,54),(0x283efad3e2b4a5a038618,53,53),(0x22094fee009f81ff02c1c,54,55),(0x2c25b71fb8cda11f3155e1,55,58),(0x2f0619cb3a6b7b6a980602,57,57),(0x1743847c59a3aa2cf3cb2,59,59),(0x1894f8cab93dcd6bf2e75c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13021

namespace W113Vega13.C00.N13023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ae102a5,0x2101001010011,[.raw 2 0x377ddf5 6 0x13e02013c02]⟩,⟨2,0x47f1d2e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xa77aba7,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x4f817d8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x7fd6d48,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x1f1fba3,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19f3c81,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x1350201390132013006]⟩,⟨2,0xf80d7f,0x110110001112,[.raw 2 0x35d7f57 10 0x1390132013006013502]⟩,⟨2,0x4433c4,0x1001010021011,[.raw 2 0x1f77f75 10 0x13b02013c013a012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13023.length) := [(0x87a06,0,0),(0x10f3fa,0,1),(0x10f42f,0,2),(0x10f3c5,0,3),(0x10f2e1,0,4),(0x10f5fd,0,5),(0x10f3ce,0,6),(0x10f360,0,7),(0x10f589,0,8),(0x10f423,0,9),(0x10f737,0,10),(0x10f2d1,0,11),(0x10f4e0,0,12),(0x660088aa,0,35),(0x879e8,1,1),(0x10f5b5,1,2),(0x10f3f1,1,3),(0x10f4bb,1,4),(0x10f441,1,5),(0x10f51e,1,6),(0x10f5aa,1,7),(0x10f419,1,8),(0x10f3dd,1,9),(0x10f29d,1,10),(0x10f613,1,11),(0x10f3e8,1,12),(0x6daf16d9,1,50),(0x878c7,2,2),(0x10f622,2,3),(0x10f3ec,2,4),(0x10f49e,2,5),(0x10f457,2,6),(0x10f2a9,2,7),(0x10f511,2,8),(0x10f6c7,2,9),(0x10f88e,2,10),(0x10f244,2,11),(0x10f2e5,2,12),(0x879ff,3,3),(0x10f608,3,4),(0x10f4c4,3,5),(0x10f42b,3,6),(0x10f45d,3,7),(0x10f491,3,8),(0x10f253,3,9),(0x10f0e8,3,10),(0x10f6f2,3,11),(0x10f553,3,12),(0x17690316,3,50),(0x4fa5e4cb,3,53),(0x87d3a,4,4),(0x10f514,4,5),(0x10f3b1,4,6),(0x10f0c9,4,7),(0x10f53e,4,8),(0x10f1ec,4,9),(0x10ef6a,4,10),(0x10f904,4,11),(0x10f4af,4,12),(0x879cc,5,5),(0x10f215,5,6),(0x10f51f,5,7),(0x10f451,5,8),(0x10f39b,5,9),(0x10f3e0,5,10),(0x10f2c8,5,11),(0x10f6b3,5,12),(0x87cf6,6,6),(0x10f77a,6,7),(0x10f1ef,6,8),(0x10f865,6,9),(0x10f329,6,10),(0x10f76f,6,11),(0x10efb6,6,12),(0x879fb,7,7),(0x10f458,7,8),(0x10f7f8,7,9),(0x10f961,7,10),(0x10f315,7,11),(0x10f168,7,12),(0x87a70,8,8),(0x10f2aa,8,9),(0x10f386,8,10),(0x10f36c,8,11),(0x10f6cc,8,12),(0x87ae1,9,9),(0x10f2e8,9,10),(0x10f68a,9,11),(0x10f292,9,12),(0x87a42,10,10),(0x10f132,10,11),(0x10f849,10,12),(0x87c8b,11,11),(0x10f04b,11,12),(0x87b98,12,12),(0xc05c59d,14,59),(0x13bd76c6,17,53),(0x2c8ddee,20,53),(0x42993eb6,24,53),(0x9674a21,25,53),(0x562d6d3,26,53),(0x19695990,29,35),(0x7ee9d9f,29,36),(0x8a6ff,29,39),(0x75ba2ac,29,43),(0x21c73534,29,50),(0xbe562c4,29,55),(0xb80348,30,53),(0x35347de,33,53),(0x14f4aff3e,34,35),(0x4ee1a9ec,34,36),(0x3c29b3ae,34,43),(0x53729a84,34,46),(0xae02386f,34,48),(0xa2e25f54,34,55),(0x4912a87d,34,56),(0x7ba4acd4,35,36),(0x941294b3,35,44),(0x8dcfa72f,35,45),(0x47f049a9,35,49),(0x642aad69,35,50),(0x934b50fa,35,51),(0xe2dad5d,35,52),(0x45fe1315,35,59),(0xa81db020,35,62),(0x624406d5,36,51),(0x16c111301,36,58),(0x573528f1,36,62),(0x128e0af,38,53),(0xd9adfa,39,44),(0x142a72c,39,48),(0x27107a3,39,53),(0x1f8fedd,39,59),(0x43fc4410,43,51),(0x31203070,44,46),(0x2e00d191,44,50),(0xa39ee2f7,44,51),(0x1921782c,44,59),(0x670b7443,44,61),(0x549b2695,44,62),(0x4e105710,45,51),(0x7c58b138,45,59),(0x12cde132,45,61),(0x1fff9067,46,48),(0x37544abb,46,51),(0x5a8f0f08,46,59),(0x8d0be40,46,61),(0x13217b30,48,51),(0xbc5078b3,48,61),(0x461d34f,48,62),(0x3bae973c,50,56),(0x50a5e788,50,58),(0x5d457f1b,50,62),(0x3d2cd577,51,56),(0x889f50b7,51,58),(0x4d28e542,51,59),(0x745dca4,53,56),(0x714f8deb,53,58),(0x25e0ed76,53,59),(0x26dbac91,55,59),(0x21d1f4d0,55,62),(0x4fb0e1e9,59,61),(0x1514f6aa,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30d94d6,![2,2,2,-1,-3,-1,0,-1,-1,-1,-1,0,4]),(0x8ac27be,![4,0,-1,4,0,-3,1,0,-2,0,1,0,0]),(0x6013b7d,![0,4,-1,0,-2,0,1,-3,0,0,1,0,2]),(0x13b0fa,![0,40,-5,0,-18,-1,14,-28,-1,0,5,3,16]),(0x2baebe6,![1,-1,0,-1,-2,1,-3,0,1,-1,3,-4,3]),(0x1217bc,![14,-9,4,-8,-21,10,-30,1,10,-13,29,-40,28]),(0x21b84a,![11,4,2,-11,-40,-19,30,38,-19,36,22,-15,-19]),(0x8caaf,![9,-12,34,-20,-4,-7,-1,28,-9,-22,-40,15,21]),(0xf5220,![3,-40,3,-1,16,11,-35,23,8,-17,21,-38,-2]),(0xcd9db,![27,10,-7,6,-13,-38,6,40,-22,32,6,-23,-3])]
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
theorem conclusion : AffineWireTree.Solves t13023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13023

namespace W113Vega13.C00.N13026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x5bef9c3f6441486b1b807dc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c013b012c06013202]⟩,⟨2,0x30b43823e77141cbff6ebee,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013202]⟩,⟨2,0x717e714fa9f66d30f857e6c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x740afde5b43d275c8e0de56,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0x562814be883fbbaa1e394fc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4957213e4e4e3532e7dd1b2,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x2de9e9d8f00927ba89b980e,0x1101001210011,[.raw 2 0x177ddf5 12 0x13801350132020b08013e02]⟩,⟨2,0x310aee1a270f410b911f6a0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x54d20ace588a988ec37828a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x51a97d3dc72896a88a0ee4c,0x1121001010011,[.raw 2 0x177ddf5 23 0x53b0f3a05380a350a2e0a22021d0210060e1913013e02]⟩,⟨2,0xf06dc275683e9dfe5e2aed0,0x20110101100,[.raw 2 0x3fd775f 23 0x13e02053b0f3a05380a350a2e0a22021d0210060e1913]⟩,⟨2,0x20f29a87d20816c0781626a,0x10120101100,[.raw 2 0x3ddf75f 12 0x13e02013b012c012b020b08]⟩,⟨2,0x1aef44f00586105a44d16d6,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e02013801350132020b08]⟩,⟨2,0x9c4b9fd8883e3be6f59ab66,0x1101021010011,[.raw 2 0x177ddf5 12 0x13b012c012b020b08013e02]⟩,⟨2,0x476045948926d98b9593126,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0xba7c27293da0ca2c8bf9e24,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x26e6a1e72ad4b69027d0e4,0x1001210101100,[.raw 2 0x1f7775f 8 0x13d02013a022404]⟩,⟨2,0x15a240d608885da8f00ea28,0x110100121100,[.raw 2 0x35df75f 14 0x13e013a013906013b012c012b06]⟩,⟨2,0x2692388f8012c3e4c2e4b78,0x111001020011,[.raw 2 0x357dff5 10 0x13a02013c013b012c06]⟩,⟨2,0x217818d13e7abbdc7c77ca8,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1380135013206013e020b04]⟩,⟨2,0x9fb7dec41ed6d8cdbb6dec8,0x110010001211,[.raw 2 0x35f7f75 10 0x14002013f012c012b06]⟩,⟨2,0x117d3946511c9530bb885066,0x110010001112,[.raw 2 0x35f7f57 19 0x14002193f053d3c35012a3c240c1d0a17550f]⟩,⟨2,0x4bb8d80c583eee6dd0aa968,0x110101001102,[.raw 2 0x35ddf5f 12 0x13302013b012c012b022208]⟩,⟨2,0x2bfc23ca270b86f7116f25c,0x10110201110,[.raw 2 0x3dd7f57 12 0x13e01380132060135020b04]⟩,⟨2,0xd05f8b6173c9da587e1458,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x135020f40052f0a24021f021d021b021802101411]⟩,⟨2,0x2695fd72632b506cf6c8e6a,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1350205400a22041e021d021802100f0d]⟩,⟨2,0x6fe309a3bfae3ef9186034c,0x1011010001211,[.raw 2 0x1d77f75 10 0x140013f012b06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13026.length) := [(0x1c4984200c1192e56526f48,2,39),(0x519276957cb20f2d38fe108,13,59),(0x23ffc3cb33a8c8978f54244,14,39),(0xbaf197974e774843e9393e8,14,43),(0x2ab4623bac68f11f27212d7e,14,64),(0x228d0f79b5983c225684c016,16,56),(0x12c10db4bfa0d2de76216b46,16,64),(0x4116815d924675466b0a5ec,17,44),(0x9130d37ad47e62ae58973ac,18,58),(0x70203f9ccacba0cbd567404,18,59),(0x1a6814028ccecca3d949d16a,21,59),(0x104c3771c7b3ba37e59cf394,21,64),(0x195249e324a8bd90c8980a68,22,36),(0xe87ad48143a7e12144ded3c,23,35),(0x5a8a35e14748b17b2f8194,24,39),(0x109e83a20565a293e24aed74,24,53),(0x57b1004f4ba16bbca00207c,24,56),(0x127edb7cf24112e54b019b8,25,25),(0x89ad655ee2c66f07853497c,25,35),(0xc66fccf323811c3027b4ef6,25,53),(0x6a4168a5a35c09f0c2510c4,26,59),(0x21bf0aa9258134cc8d6f9428,27,53),(0x1581d48fe64c31a85edfdf48,28,44),(0xd6d99928b1a494f635ae5e0,28,46),(0x151a8ddf1509eebbb8970400,29,29),(0x75f5508c0cbb150ceb599850,29,36),(0x3aad29097128d8df131c096,29,39),(0x64145920c7cd55c1bb7cc2,29,40),(0x14e2583b6516e0a2d5a5ec2,29,41),(0x3f2f8060e43b853b2ac8b16c,31,35),(0xe097b2ef192ec98ebf250ce,31,53),(0x23148d3288c49f3584a200c4,32,44),(0x151d695742a093f6f6cb4a56,32,46),(0x615df5ef583845c6f0e0484,32,51),(0xde60ab72ee2e52a4d923e2e,32,55),(0x3b850bf1c190cacd8d23b550,33,64),(0x5705fb10b19bb40dc67fd8,35,41),(0x232a812f0595d6e618af9d8,35,42),(0xdca9e879e08e1455a389f7,38,51),(0x56bd8e3f053d49c5647cd4d,38,53),(0xa5a6e76dd7399d88ac41e35,38,59),(0x13ceba89a3681f2037efb9,39,39),(0x32b5077e61fbbfa836ec5f9,39,43),(0xa285bcf2814007b418c42e4,39,44),(0x13bc0396d32b20c4871f304,39,45),(0x204b6350b583bd6041e1e71,39,54),(0x4144dc6972e247dd03ed05,39,56),(0x8081791de0413c36f5efd71,39,62),(0x310659621d8c300b7ac4282,40,56),(0x1a0b21071f8733d4998ffc1,40,59),(0x3f0f78caea4275bdf372624,40,62),(0x5fb2ada0bc92f72495040d6,40,64),(0xc5bb5511612c7daa78ed99d,41,53),(0x19c6668655500cfbd7b089,41,59),(0x6992d59e0f5002158d22cd,41,62),(0x52c1c97041e5400f11f16e6,42,56),(0x2f8055b9b3fa2eef62267c1,42,62),(0x3b889c6a5780f34b79d477d,42,64),(0x2554d8473aea821daa99ac38,43,43),(0x1c0057f4230eb25c0abbdf2a,46,46),(0xb50ee13331f5911fb68f46e,46,51),(0x1a89da554bb0557a0b063169,46,64),(0x9f1cb6c3b1556fc5c531839,55,58),(0x4f2bae2907111412c8bb3754,57,57),(0xbf4a5532dba31d8ad4e4264e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13026

namespace W113Vega13.C00.N13027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1dea1,0x1121001010011,[.raw 2 0x177ddf5 23 0x53b0f3a05380a350a2e0a22021d0210060e1913013e02]⟩,⟨2,6350,0x1101021010011,[.raw 2 0x177ddf5 23 0x540193b0a32052e0f2c0a240419060e1e0b1e13013e02]⟩,⟨2,52243,0x1101001210011,[.raw 2 0x177ddf5 12 0x13801350132020b08013e02]⟩,⟨2,39281,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,96799,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,98730,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,6197,0x20110101100,[.raw 2 0x3fd775f 23 0x13e02053b0f3a05380a350a2e0a22021d0210060e1913]⟩,⟨2,78137,0x10120101100,[.raw 2 0x3ddf75f 23 0x13e020540193b0a32052e0f2c0a240419060e1e0b1e13]⟩,⟨2,65050,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e02013801350132020b08]⟩,⟨2,18207,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,14434,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2486f,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,73992,0x1001102111000,[.raw 2 0x1f5f57f 8 0x140020304012d02]⟩,⟨2,68754,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x1ac73,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13027.length) := [(4970,0,0),(10064,0,1),(10162,0,2),(9612,0,3),(9449,0,4),(9654,0,5),(9889,0,6),(10689,0,7),(9644,0,8),(10056,0,9),(9837,0,10),(10020,0,11),(9357,0,12),(4782,1,1),(9618,1,2),(9728,1,3),(8263,1,4),(9849,1,5),(9605,1,6),(12969,1,7),(9903,1,8),(10114,1,9),(10249,1,10),(8974,1,11),(7331,1,12),(4411,2,2),(10134,2,3),(9971,2,4),(10439,2,5),(9243,2,6),(9153,2,7),(10427,2,8),(9090,2,9),(11385,2,10),(8688,2,11),(10663,2,12),(5101,3,3),(10661,3,4),(9974,3,5),(10397,3,6),(8993,3,7),(9938,3,8),(10194,3,9),(8843,3,10),(10488,3,11),(10309,3,12),(5653,4,4),(10232,4,5),(10354,4,6),(8546,4,7),(10164,4,8),(10073,4,9),(8774,4,10),(9785,4,11),(11026,4,12),(4860,5,5),(10337,5,6),(9839,5,7),(9710,5,8),(10362,5,9),(8822,5,10),(10581,5,11),(9736,5,12),(5005,6,6),(9300,6,7),(10396,6,8),(9772,6,9),(9592,6,10),(9587,6,11),(9762,6,12),(5082,7,7),(9839,7,8),(9321,7,9),(11582,7,10),(10187,7,11),(9022,7,12),(4847,8,8),(10373,8,9),(8842,8,10),(10637,8,11),(9702,8,12),(4785,9,9),(10179,9,10),(9490,9,11),(9793,9,12),(5181,10,10),(10533,10,11),(9830,10,12),(4226,11,11),(9325,11,12),(0x3df26,11,29),(0x21f03b,11,56),(0x13ff7e,11,58),(6118,12,12),(1392,13,59),(0x37800,14,35),(0x4e65e,14,59),(0x92362,15,59),(66213,16,51),(0x1f06d,18,59),(0x25ee7,23,35),(1452,23,59),(0x57ccc,26,59),(0x33c9b,29,46),(82378,29,51),(0x120ca6,29,53),(12422,29,57),(0x2b28e,30,35),(91461,30,51),(0x7a585,31,35),(68423,32,51),(0xdc2b9,34,36),(3434,34,39),(0x16207a,34,44),(0x4dc1e,34,45),(0x18a9f,34,46),(15000,34,50),(0x15d715,34,51),(10991,34,53),(0x61415,34,56),(78412,35,42),(0xce26f,35,44),(0xd04ac,35,45),(0xd0703,35,49),(0x115ec6,35,53),(0x35a8c0,35,55),(0x3cc10d,35,57),(0x14210a,35,60),(0x1cb157,36,51),(0x11a0a7,36,58),(0x7392a,36,59),(0x18a246,36,63),(15712,39,44),(10219,39,45),(36670,39,48),(39325,39,53),(3853,39,56),(21793,39,58),(0x1a892,43,49),(0x108bd3,44,51),(0x40b3e,44,53),(85261,44,61),(0x1c6d7a,45,51),(0x8dbf7,45,59),(0x106fc5,46,51),(0x6af6f,46,56),(1663,49,49),(0x56434,49,53),(0x4680f,50,56),(0x13cef1,50,58),(0x188d55,51,59),(0xb57af,51,62),(19769,52,59),(95380,53,53),(0x43c6a,53,57),(0x3a2a2,53,58),(0x136916,53,59),(0xb3df9,53,63),(14846,53,64),(0x3373d,55,59),(0x54d92,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(445,![1,15,-20,13,3,14,14,0,14,8,-28,5,-40]),(1397,![11,40,-22,-2,5,9,-6,-38,9,-15,21,3,13]),(59532,![1,4,4,-2,-3,-1,2,0,-1,1,-2,-1,1]),(68393,![0,4,-4,1,3,1,1,-3,1,-1,-1,2,-3]),(762,![4,-24,-32,15,-2,19,-11,5,19,-13,22,-40,-9]),(1719,![12,39,-3,-19,-37,-7,-11,40,-7,-3,26,0,-35])]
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
theorem conclusion : AffineWireTree.Solves t13027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13027

namespace W113Vega13.C00.N13028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1de576597d8e9cba888421a,0x110101020011,[.raw 2 0x35ddff5 19 0xa3f053805350a240221061d020f140f013602]⟩,⟨2,0x7a883718cfe850431ffde4,0x1001010121100,[.raw 2 0x1f7775f 19 0x136020a3f053805350a240221061d020f140f]⟩,⟨2,0x22a06fcdfc573a351a136ae,0x110101011002,[.raw 2 0x35ddd7f 29 0xf3f0a3e0f3b0539053505340f33052f0a2e052c0420061d1e19013102]⟩,⟨2,0x173874e1f8a12afe7966ac,0x110201010011,[.raw 2 0x35fddf5 19 0xa3f053805350a240221061d020f140f013d02]⟩,⟨2,0x12ef9419d302a9f15c0c6a2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xff7cd29822859e1b316ff2,0x111001020011,[.raw 2 0x357dff5 25 0x13a020f3f053c05390a38053705350530052c0818020f1915]⟩,⟨2,0x3821b62b8816ec4abfa21cc,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0x33753bbe2ca69dbd6eebd36,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013d02]⟩,⟨2,0xd450a97aa4f89195c8bfbe,0x1121001010011,[.raw 2 0x177ddf5 23 0x53b0f3a05380a350a2e0a22021d0210060e1913013e02]⟩,⟨2,0x2453b442085a0a210e9674e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x22d7a83a3019396482a28aa,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x28ffc3648d5a66fb3eb73f8,0x1001210101100,[.raw 2 0x1f7775f 19 0x13d020a3f053805350a240221061d020f140f]⟩,⟨2,0x175dae00b7a4c101f0f054,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013a02]⟩,⟨2,0x40152b410e3c429ae77cde6,0x110021000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x53cfa63a57562dee2ef2a7a,0x210011000011,[.raw 2 0x3df5ff5 10 0x13f02013d013a013906]⟩,⟨2,0x9cbe91773fc7722944c80a,0x20110101100,[.raw 2 0x3fd775f 23 0x13e02053b0f3a05380a350a2e0a22021d0210060e1913]⟩,⟨2,0x145ffa87b5e3a471679b9c6,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13e020a3f0a3b0a3a05390538053528230c130411040e2d15]⟩,⟨2,0x13963ae72efe1c8310251e,0x110011000021,[.raw 2 0x35f5ffd 10 0x13f02013d013a013806]⟩,⟨2,0x5275a896ededa04f3f20bae,0x1001010100112,[.raw 2 0x1f777d7 29 0x131020f3f0a3e0f3b0539053505340f33052f0a2e052c0420061d1e19]⟩,⟨2,0x297733cd970ba68a7280d12,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13028.length) := [(0x987c44ff5c51d8a7178980c,13,59),(0x5ed4408367e9ba6d1a6f592,13,63),(0x2396b0390ad35d17a0580ac,14,14),(0x62d6bd8d0d051af1120346,14,39),(0xb9e03168a9436de11414170,14,49),(0xc9ea68fb200bfdbfb51ed90,14,56),(0x9a3949e567a464ad84afa0,14,63),(0x40cc7fd1a123806329e1ac,15,56),(0x66f7aca4868007f622ba226,15,57),(0xa506e71be2d638d6ea07ef6,15,63),(0x76023305fb26d8219b1ac1c,16,51),(0x317ab09ad41c7db6145a106,16,56),(0x204f78cef32ac2c8d546a10,16,57),(0xe688060515d420b09d189c,17,17),(0x3fd3de712e726ceb4033d32,17,53),(0xb07b983632ce79eff4db27c,17,56),(0x538cecdc60228eb407d5874,18,56),(0xe45896ea4401468d5656be8,18,58),(0xaf61c6cd4509ce980d5dfbc,20,61),(0x86e9880bd8e60f948be10d0,20,62),(0x3484fffb3aa02723ba53842,21,51),(0xc9b5ff46c12810d6a5c5a8,21,53),(0x3dd92ed8d3c65a8e630b144,22,43),(0x16a2ccb42007c7b9ea5c8be,22,46),(0x417ac40f651d8b533f2e0ba,22,53),(0x546270f0db4bd2d60057d12,22,55),(0xd3d2b10f5257fbbe56686d8,22,56),(0x13cd9c321a69c4b1d8b058ce,22,63),(0x91cabc32ea999198878b5ca,24,53),(0x10a3563950d5fa16582b0c32,24,61),(0x1e4eb49a9eb18ff45248750,26,59),(0xe992d5af89e9bf71d8bba1a,27,63),(0x4eb4122651608703d15b010,28,59),(0x665861543b8dab5e323c158,29,29),(0x79ab08f5964455ae11afdc,29,39),(0xc7c899339f3efdd5d0bf0,29,40),(0x26fb8a414ab555b528c297c,29,46),(0x321b7aaa8fc41ace7fc0966,29,55),(0x2a089e12667cea83bf7428,32,39),(0xa48138197ad7f659249f90,32,47),(0x2a334d9182c47953507d03c,32,51),(0xc942e8d435553850b2684,33,39),(0x95247db1c91258b98e63582,33,51),(0x601db623c3e4eceb42091d0,33,57),(0x3e821d2008f0ae30054eb1c,33,59),(0x87ee9814c01b72248659882,33,63),(0x299c6e3b2ab842143f895d4,34,38),(0x3a5274a793b0467f1fb2044,35,42),(0x346ad16c4799f17ff263c,38,47),(0x204c5b065171baf619059a5,38,53),(0x2abd740178dace242c94645,38,63),(0x36537df46246d956f2964,39,39),(0x34bb63b414a20dbaa2eca8,39,43),(0xa9912a476368b317a3cd50,39,46),(0x7d460922c9128724d31d4d,39,48),(0x7d04635f98239262d27f22,39,51),(0x3575ef4a6e4a75e3fd2a2c,39,56),(0xf42f33d147bbd6bfb5c96d,39,58),(0x2b00e68b80b733644856d5,40,47),(0xbafefdfb0e41774ec94a1e,40,51),(0x1178f6d8c593934f2e9a0e7,40,59),(0x172bdacebe759f37568a5f,40,62),(0xecfd729112ad58034aa56f,41,51),(0x2e23be48faa9b9791cc61a,41,59),(0x100d7b1b59c35cff9c00793,42,53),(0xe9de98c8dbd95c8776d397,42,56),(0xc26770a383c8301d9ade27,42,62),(0x4bb2373e35921e5e353cc2f,46,46),(0x10e95ab2deccda02f15d6df9,46,51),(0x41d169539ae20fe96b06fa2,57,57),(0x2a721d8e73c0deec3255fd5,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13028

namespace W113Vega13.C00.N13031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8c1dd12c90b10,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3d01293c240a210c1d550b013602]⟩,⟨2,0x3e904ab7ce476,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x29375008454e0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x435e98063c3ee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x24a7d63ba8c0,0x120001010011,[.raw 2 0x37fddf5 23 0x13d02053b05330532052e052b0a220618021602140f13]⟩,⟨2,0xdb55149ea4c44,0x110010001112,[.raw 2 0x35f7f57 38 0x13c02193b03c23819803503903303902f192e332a0e2711fc24058a1d03e01802de171feb19]⟩,⟨2,0x56f9e7dca5002,0x111001020011,[.raw 2 0x357dff5 8 0x13a020136022404]⟩,⟨2,0x21a6154c78882,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13031.length) := [(0x1b2f86de02c7fe,3,24),(0x5ee5c91c2770ed,3,46),(0x4e8da2b5c5eaf7,3,50),(0x5844cc36e5aad9,3,54),(0x3883504777eb7b,3,59),(0xed9d11a65c0,9,39),(0x1582540b398036,13,53),(0x199bac89a6b0a,14,39),(0x1a8f0020f6396,14,47),(0x7fe331e538160,14,56),(0xfd802cc90ac98,14,60),(0x50b6d8bc4ecb8,16,34),(0x195c2a99083b6,16,47),(0x3eef6a0496e32,16,53),(0x132ac52285852,16,59),(0x208233b50b7db4,16,61),(0x664cfa3af66d4,19,34),(0xfeba3b79e9480,19,61),(0x5af1c515d2a4fc,20,36),(0x3e9af0101ff2a,20,49),(0x51379058fb592,20,50),(0x578a4db4ae0ae,22,60),(0x2bfc3239ef16c,22,61),(0x4be46d116d26f4,24,36),(0x139e23004239fa,24,48),(0x27e5c17d3a538,24,50),(0x3b36554e92ac6,25,53),(0x453b80df4732,28,61),(0x24c241281485c,29,36),(0x62fe7321155e,29,39),(0x6683980a894ae,29,49),(0x18af197295400e,29,61),(0x9c733d123e102,30,59),(0x524d72a451976,32,50),(0xe1bda270543a,33,61),(0x131c7bb8c82748,34,36),(0x3ae238da120a6,34,39),(0xd0e69366a434,34,42),(0x2f261b42d145f4,34,47),(0x2ce731cf233d58,34,56),(0xa2636c9315904,35,43),(0x1d08573c1adcc8,35,48),(0x106c758b8d2e8a,35,51),(0x322580b2f748e4,35,55),(0xb67b466753cde,35,59),(0x3600f70bada0c8,36,43),(0x4cb4f5513b854c,36,46),(0x5b0d5ebac14c0c,36,59),(0x106b22c24d6d,39,39),(0x5f384ba4c936,39,49),(0x4beb83a811719,39,58),(0x13486479ca934,39,59),(0x144eea862b182,39,60),(0x27c93f20610a8,41,53),(0x27fc7d2ee98e6,41,61),(0x134089643640c,42,53),(0x1f31fcddd35b4,42,61),(0xdb7fb383e28,43,53),(0x6dbfd9c1f14,43,56),(0x105958b0020932,46,47),(0x9cf1180211cfd,46,48),(0x234a205c16c3a,46,50),(0xdf66aec8d75c4,46,51),(0x1f329342372ad6,46,60),(0x1d10df385dc74,47,57),(0x1f643d153352f4,47,59),(0x4cad767754f96,47,61),(0x9ce67395bbd519,48,50),(0x1ca31f5e9bd60,48,55),(0x28ebb4fe9a583b,48,61),(0x1594106432cf94,50,53),(0x1137505449709,50,56),(0x7ff26093551f2,51,54),(0x26f83210dca265,51,60),(0x312d4f672b9124,51,61),(0x410764780d5456,53,60),(0x1e28eec9bdbdcb,54,60),(0xdf66aec8d75c4,56,59),(0x59d3252a80fcba,56,60),(0x3d7aea67df5a2,57,60),(0x25d3f42c5227e4,59,60),(0x51b260c7cfcb8d,60,60),(0x49b3558f978c6d,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13031

namespace W113Vega13.C00.N13035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7fa66ed52cd74c0e5c547e,0x110201010001,[.raw 2 0x35fddfd 12 0x140022404013d0138013206]⟩,⟨2,0xbd56bbca2149e82781244c,0x110101020001,[.raw 2 0x35ddffd 12 0x14002240401380136013206]⟩,⟨2,0x146661692aa5e4908f21248,0x110101010002,[.raw 2 0x35dddff 10 0x1400224040131020304]⟩,⟨2,0x17e66417489e94a390d9e96,0x110101000211,[.raw 2 0x35ddff5 10 0x13f013b013006013602]⟩,⟨2,0x8c55994c484d07708393ae,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x4e42b5a02066efbfe798c2,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013d02]⟩,⟨2,0x142179ef39e8bc54a78e106,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x66e74be7a4d9209372f45c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x577ce2a5d8e039f82b07c2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x60547771349ca5edc264fc,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020140013d013806]⟩,⟨2,0x116407fded27ece751f0de8,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013a02]⟩,⟨2,0x19a02a6e98a3d3e12e61ea,0x121001010001,[.raw 2 0x377ddfd 23 0x14002053805300a2b0a240a2302200218021404101413]⟩,⟨2,0x706a699a67294c420fc36e,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013b013006013402]⟩,⟨2,0xa3d90fe98b0509a7ebc482,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013f013b013006]⟩,⟨2,0x7458037e7ae1447aef2c14,0x110110001112,[.raw 2 0x35d7f57 25 0x193e053d3c3c1939323001280a24021d0a1b0a106e15013502]⟩,⟨2,0x7d0d8b8b98a31f3fb59e9e,0x110110201110,[.raw 2 0x35d7f57 17 0x53c0a22041e021d021802100f0d013502]⟩,⟨2,0x7ba8234be99be9f5d42e1a,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013b0138013206]⟩,⟨2,0x1605260d03b11eb9fcc9a4c,0x1101001010012,[.raw 2 0x177ddf7 10 0x13f02013b0134013006]⟩,⟨2,0xa487c4f1fcf5e5b53f60ae,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040140022404]⟩,⟨2,0xbc7bac81fd758bcf364e48,0x110010001211,[.raw 2 0x35f7f75 14 0x13c020140013d0138012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13035.length) := [(0x77284bf2cb87fd93f67b7c8,3,25),(0x25135ec1a5e6e03e532ccc,14,34),(0x3924d777eb8428d0e6b8bf8,15,34),(0x1bce70910a9031b8a6e3be,16,46),(0x174a0eaf121ab831ed34fe4,16,56),(0x7b9caa9f6a3fe6aa97718ec,16,60),(0x151437ccdacf8abe31933f8,18,35),(0x1888a9f4e467000f12178f2,18,60),(0x4a8d5229f2ffe0f08764eb6,18,64),(0x424b70c8ed29a35d23f5864,19,64),(0x24cbc6a763741dfc473c90a,20,59),(0x41669898bd6e4a503b1ff38,21,60),(0x417e2b738e6a8ad36bfcfdc,22,35),(0x2027a59bc549bc3454c548,24,39),(0xde9f6a9f3ff8fe62f54570,24,56),(0x473f8564c2bbd3cdf216606,24,61),(0x202e5a3acdfaff42aa6808,25,39),(0x6bc4f35f26fea1cba65500c,25,53),(0x1979c350a5163b9e83d7f54,25,60),(0x745bd20019faf9b75272e6,25,61),(0x27fea7fa25c19a0374f7370,26,35),(0xe046c721e9532e14d0bf12,26,60),(0x3e4023edb77db06e3aa4f0,29,29),(0x1fac2f5ab85afa771ee5e0,29,39),(0x30ff027797e94032f579976,29,43),(0xebb7524cc58618b8c94dc,29,46),(0x367bce94da23352610f99f6,29,59),(0x43fc1959150fbed29fce14,30,32),(0x37570ec70644bf53d53d0a,30,39),(0x53822ef046a989da75caf8,30,55),(0x63caae3ad9018739b6e7446,31,64),(0x6c2796cf8aa95109ec88da4,32,36),(0x254bdecbd1cc783495aa46,32,39),(0xbab49f5e84dd5515400cec,32,55),(0xa39266dc8b4ed1ee70bbe2,32,61),(0x1037f29294eff06f4a5e7f8,33,36),(0x5473c828a78948a94811c,33,60),(0x48a9f512e3db2d120b30f8,35,40),(0xbdb4a3d60b01b9babf2c074,35,55),(0xad3cdc41c84d1259f7312,36,38),(0x10822f7dccd68bbd4a2604,36,46),(0x2207e8def06f9923b516440,36,51),(0xa096b1e83cf5ea6a5a3666,36,64),(0x18324ea20f7d204c7565ba,39,43),(0x3cba04a571633faac0ff58,39,54),(0x394984ea64187f7543ee25,39,56),(0x9225b2e2d2f9a4ec0630f,40,48),(0x179ce56e636ba4378fb733,40,59),(0x7e50e47018be70d1467862,42,43),(0x5b76d2e98c74480e74a0e5,42,56),(0x2f432b1b9b334d7729c722,42,59),(0x532c34bc92bb85548f50523,43,43),(0x12ac53bd16de79a5af453ce,43,47),(0x6f3ca3c2f6d5532d31a308a,44,56),(0x5ed03c18972fd5c539191d5,44,62),(0x15e97ae0768b35704197467,45,47),(0x7576a87e6062d18a5d25fc8,45,51),(0x15d057be89427c6c56bc488,46,46),(0xaa8cae05cd4922c2d09e275,46,47),(0xc019a3d15759739f4bf1a0,46,48),(0x3ae09cb488e59b431199e97,46,51),(0xa8740b3333de1895d04b0cd,48,55),(0x12dc0e2c7eb0851809cfc5c,48,59),(0x3f8c620d8fa838e3672b28b,50,56),(0x20ee06c40a4081e565eff65,51,59),(0x86d5f2c8e0bd0ec860624b,55,55),(0x3e1158ce4747b878aaf18d4,56,57),(0x3709849758746f85e53a409,56,60),(0x79d6291afd458deb93868fb,56,61),(0xa3243af8a3290b9c17f5c31,56,63),(0xd06b394910a6e0cc9fb208,57,60),(0x6e508e0308095e8abe81084,60,63)]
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
theorem conclusion : AffineWireTree.Solves t13035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13035

namespace W113Vega13.C00.N13036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x579112b,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa30827,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x180655f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x45116c9,0x110201010011,[.raw 2 0x35fddf5 8 0x13a022404013d02]⟩,⟨2,0x29bd6eb,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x87544c,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013a02]⟩,⟨2,0x2733726,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x52ba513,0x1000110101120,[.raw 2 0x1fd775f 6 0x14002013a02]⟩,⟨2,0x24afe29,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013d02]⟩,⟨2,0x84ab372,0x111001020011,[.raw 2 0x357dff5 8 0x13a020136022404]⟩,⟨2,0x3823210,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013f013b013006]⟩,⟨2,0x406182a,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013b013006013402]⟩,⟨2,0x3a5a334,0x1101001010012,[.raw 2 0x177ddf7 10 0x13f02013b0134013006]⟩,⟨2,0x6b3f2d,0x110110201110,[.raw 2 0x35d7f57 17 0x53c0a22041e021d021802100f0d013502]⟩,⟨2,0x4eb2fc7,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x9d11f1a,0x110010001112,[.raw 2 0x35f7f57 32 0x13c02463d193b6438049c353233322f192e092a02d424761d3c18461705cb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13036.length) := [(0x6eb29,0,0),(0xdd6e4,0,1),(0xdd67c,0,2),(0xddaab,0,3),(0xdda90,0,4),(0xdda22,0,5),(0xdd47c,0,6),(0xdd566,0,7),(0xdd60c,0,8),(0xdd472,0,9),(0xdd578,0,10),(0xdd94f,0,11),(0xdd808,0,12),(0x6ebf9,1,1),(0xdd7fa,1,2),(0xdd8a7,1,3),(0xdd7d6,1,4),(0xdd7e2,1,5),(0xdd760,1,6),(0xdd696,1,7),(0xdd801,1,8),(0xdd7fd,1,9),(0xdd660,1,10),(0xdd64b,1,11),(0xdd404,1,12),(0x6ecd7,2,2),(0xdd553,2,3),(0xdd24e,2,4),(0xdd3fc,2,5),(0xdda50,2,6),(0xdd9e0,2,7),(0xdd91e,2,8),(0xddac4,2,9),(0xdd8ba,2,10),(0xdd28d,2,11),(0xdd704,2,12),(0x574e05a8,2,60),(0x6e8ef,3,3),(0xdd585,3,4),(0xdd3f7,3,5),(0xdd7e9,3,6),(0xdd67f,3,7),(0xdd945,3,8),(0xdd58b,3,9),(0xdd971,3,10),(0xdd6d0,3,11),(0xdda63,3,12),(0x2870bbbe,3,46),(0x6ed00,4,4),(0xdd7ec,4,5),(0xdd7d4,4,6),(0xdd276,4,7),(0xdd93a,4,8),(0xdd1bc,4,9),(0xdda7c,4,10),(0xdda4d,4,11),(0xdd62e,4,12),(0x70178fbf,4,53),(0x6eb2c,5,5),(0xdd896,5,6),(0xdd44c,5,7),(0xdd9a0,5,8),(0xdd42a,5,9),(0xdda0e,5,10),(0xdd8f9,5,11),(0xdd5b6,5,12),(0x6ea2d,6,6),(0xdd860,6,7),(0xdd30a,6,8),(0xdd9ea,6,9),(0xdd34e,6,10),(0xdd895,6,11),(0xdd95e,6,12),(0x6ed5e,7,7),(0xdd906,7,8),(0xdd886,7,9),(0xdd848,7,10),(0xdd37b,7,11),(0xddaae,7,12),(0x6e899,8,8),(0xddb46,8,9),(0xdd1a1,8,10),(0xdd763,8,11),(0xdd8fc,8,12),(0x6eba7,9,9),(0xdd9ab,9,10),(0xdd421,9,11),(0xdd952,9,12),(0x6e8ff,10,10),(0xdda27,10,11),(0xdd750,10,12),(0x1c04c68f,10,60),(0x6ed8a,11,11),(0xdd2fb,11,12),(0x6e9d4,12,12),(0xa5ac34a,13,53),(0x6c77a82,13,60),(0x9bdc1,14,60),(0xacbe743,15,60),(0x901bd3,20,36),(0x5b5bceb,21,60),(0x79dc791,22,60),(0x8d590b4,25,51),(0x200b47e5,25,53),(0x2553c2b5,29,36),(0x10191610,29,59),(0xb94ceb6,29,63),(0xc84892c,33,60),(0x5e930c48,34,35),(0x70239880,34,36),(0x60473d62,34,53),(0x21547baa,34,55),(0x41cd2211,34,64),(0x136482a,35,39),(0x1aaf698b,35,46),(0xb864fbce,35,50),(0x11132cf4,35,51),(0x11d92433,35,59),(0x30527c8a,35,61),(0x7304ca,36,39),(0x48db76be,36,47),(0x20708e6b,36,59),(0x1b10f16,39,44),(0x19519d,39,46),(0x1889e76,39,48),(0x77ea4bb3,43,50),(0x5c78c79,43,53),(0x2447f04c,43,59),(0xf4414c3,43,63),(0xbb0533b,44,47),(0x29a3b4d7,44,51),(0x5284deb,46,48),(0x47f6ee9,46,51),(0x3c5ae8e1,46,53),(0x3d3ba332,46,60),(0x17bea21,46,61),(0x11714bb7,46,64),(0x3928043e,48,50),(0x1b27964e,48,53),(0x20c7d46e,48,59),(0xd7c1c43,48,63),(0x1d1b3ae7,48,64),(0x631fb862,50,56),(0x82abbc1,50,58),(0xc16f7e3,51,54),(0x227d420c,53,54),(0x7460875,53,56),(0x7da912,53,58),(0x1ce2427c,53,60),(0x6e77c8f4,54,64),(0x322e3daf,56,59),(0x1ff7c98b,56,60),(0xe5f9081,58,60),(0x3215540,58,63),(0x1b2533c,58,64),(0x134dd6e,59,59),(0x2e460fc0,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4cdce,![1,31,17,-40,-2,-8,-19,-19,-1,-6,-13,18,32]),(0x2fd44,![22,4,-40,1,-3,7,-3,-12,9,-35,40,-11,27]),(0x15068e,![0,40,16,-26,-3,-2,-7,-22,3,4,-11,4,6]),(93727,![21,7,-40,6,33,23,-15,-33,-3,-40,11,27,1]),(0x28bf1,![9,-1,-8,-20,-18,-21,28,-9,40,-20,33,-7,-11]),(0xe2675,![4,40,-12,-23,-8,3,-1,-23,-4,-17,14,8,35]),(0x489b6,![34,-3,-11,16,40,-16,-14,-21,-9,-8,-20,3,6]),(0xc5e50,![36,6,-11,-40,-8,-24,16,12,-11,34,0,-12,-15]),(0x26b19c,![8,4,1,17,-12,-8,-12,22,6,1,-6,-40,31])]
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
theorem conclusion : AffineWireTree.Solves t13036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13036

namespace W113Vega13.C00.N13037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12e5a14de5ede2d37bf22ee,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020c04013f02]⟩,⟨2,0x35c1742809d1db2da8fe272,0x121001010011,[.raw 2 0x377ddf5 8 0x13a02013f020c04]⟩,⟨2,0x271754e1ddd59cbc0b773ea,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x13ec395dc3eab243caf84c2,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1a77fe31be786e9075e1916,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x778ea4cba0bb1387274b3c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x5a1ee17fc5d19a574c7c4e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x1270c54b9c0f20813e78f68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x29b3f58a3fd2a9e039bd794,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x10cabee76e2209b3aa0c840,0x110201010011,[.raw 2 0x35fddf5 8 0x13a022404013d02]⟩,⟨2,0xb4ce1c16bdb56f133bd730,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013a02]⟩,⟨2,0x10b576af8a69d608be8fcd2,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b0138013706013202]⟩,⟨2,0x349c5933d2733454fd08ff0,0x20110101100,[.raw 2 0x3fd775f 8 0x13f02013a020c04]⟩,⟨2,0x30b8031330b6b5ec0e687c0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13f02013901380135023208]⟩,⟨2,0x121604880ec227a01817bdc,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x70060373a7cd67c5510195c,0x110010001112,[.raw 2 0x35f7f57 32 0x13c02463d193b6438049c353233322f192e092a02d424761d3c18461705cb19]⟩,⟨2,0x1b6b6cc69487e87e424e3f4,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013b0138013206]⟩,⟨2,0x1b4fa008d9a1ef2ec5996ee,0x1101001210011,[.raw 2 0x177ddf5 12 0x13901380135023208013f02]⟩,⟨2,0x112b2076f63a4b1af51fc6e,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩,⟨2,0x18bb2ce75ee9aa7d7319964,0x1001010100112,[.raw 2 0x1f777d7 14 0x13102013f013e013c0135012e0a]⟩,⟨2,0xb4e55860393f122f99332,0x1010010101102,[.raw 2 0x1df775f 12 0x13f013c0135020c08013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13037.length) := [(0x14108d1fdf33f0de45f7014,2,39),(0x1218401c6c85102bfb50118,3,38),(0x5229be3bb0d844f25ab57e4,3,44),(0x45ead7759e770797bc64692,13,51),(0x60c839fa9029da23aec1e44,13,53),(0x63fa6d3d418270dd4cee644,14,56),(0x10d2e553f2320fb2c7777408,14,60),(0x5daed3766b8f437a4bb25c0,15,60),(0x4f8467ca5ab41e79139f28a,16,56),(0x8f91a9c36c58a88e000354,17,35),(0xd2ae3e15ecf180e7dac44e,17,53),(0x4e093a3e406cf37c6b3fb26,17,60),(0x27fd55db92dec80cb9f9866,17,62),(0xf168f1933a3a7e28724d7c,18,35),(0x21ddcdde695fe0b3cdc537e,18,44),(0x189a31ccd148f773dfe73d6,18,57),(0x6b2cbd2b672992c35b64a60,18,60),(0x37c2f3cea618922e42420c6,19,53),(0x7a61b60e908767976c6f5d0,21,60),(0xdcdf6aa0294c4ee5a27420c,24,53),(0x19a560e63f209ae51480788,25,51),(0x6f841b1ad53353c802ec36a,25,53),(0x2ac559f63dff699cb6b1e88,25,54),(0x243eafc64f216f471018032,25,60),(0x5377c6978e3725f75bda0e,25,61),(0x1cc1bb3b084e9a0b7de4e32,26,55),(0x47ee01c9ecd37528dace128,26,60),(0x44007b01f9e5fe6edc6aece,27,53),(0x3d3ba9f4d0b42749ca99a2,28,44),(0x8d9b539d5044e31f520aa6,28,46),(0x2f8dcd57a77dd2a4fa7811c,29,29),(0x1dfc8cce8f9755c2840f5f44,29,36),(0x6617315d999a43944df972,29,39),(0x3014c3b5b44dd8e68dda590,29,46),(0x40573524338155e5b07724a,29,59),(0x39789a3f71abb9885de4f6e,29,62),(0x1a5792de136d538d78e51598,31,35),(0x1b36177a14d589445318450,32,36),(0x17718fdf325c60c74f3d3f8,32,55),(0x5cd1af5ad90f6898285e5f2,33,55),(0xb0191a1cfe63a0ee3ea35b8,33,60),(0x9ae9d0d493b7f8fc09922,39,39),(0xc7bd028620700a2220c829,39,43),(0x1df8a16c1778254acddbb78,39,44),(0x7e44213d63cd1408c14602,39,45),(0xeb73d5f1b9b638230e0fa9,39,48),(0x2e3940564ea3c804c04e70,39,49),(0x611a65206b06426f982604,39,54),(0x1ae51a9d9d65fa0a93b473,39,56),(0x7a1d55e23fdb0afeb3acf1,39,58),(0x3102c7ed1a49ed0224a5e6,40,56),(0x26c83785dc4fb0dd0c2c895,41,53),(0x339f22af1eb7db3c25f32d,41,56),(0x1039c0b0655f684b8163547,42,56),(0x1e4885f95184c32e95d2b034,43,43),(0x1b8e8c9ff891e1aa210c2ed,44,47),(0x9a742b2146f6160b55cee55,44,51),(0xd4ca30a2aa57263d813f5d0,44,53),(0x9a561c7ce20c8a4daa683b7,44,56),(0xd6d4dddf54f9787f4f14f33,46,46),(0xdc256557b7b5359c4068496,46,47),(0x5d7018b28b425175bdd2010,46,51),(0x1287c36a74d62f62d0311f94,46,60),(0x8bb63acc1cd094e885d108b,46,63),(0xb54ac167fc7cd38f61aa86d,50,56),(0xe7257d9f2310da6eead4d00,54,55),(0xee869fc9a393d9002ecea9,55,55),(0x87d64cd71e66d617a105e6f,55,58),(0x1f33b478661782301e61973e,56,57),(0x21fd0ea45d1e59adcb10b8fd,58,62),(0x26cf5cb1206a1f304ef12b5c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13037

namespace W113Vega13.C00.N13038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10619992dae82cafdf074,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1390135013006013202]⟩,⟨2,0x250833936357c96a02480,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53e053c05380537052c142402190618020f1913013202]⟩,⟨2,0x39e218cd5d997ee24a340,0x110010001112,[.raw 2 0x35f7f57 32 0x13c02463d193b6438049c353233322f192e092a02d424761d3c18461705cb19]⟩,⟨2,0xb035872ac623267963d8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x17f11ff6597ff3f55de0,0x111012000011,[.raw 2 0x3577ff5 10 0x13202013b0138013706]⟩,⟨2,0x3dd408d803e529d733bf4,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x1bc43203669873fff4cec,0x1020110101100,[.raw 2 0x1fd775f 35 0xaf83e02c53b7d3804a630642f02c52e162a1228089a2402841801aa1412c717013a02]⟩,⟨2,0x2691351dfcb072d558b4,0x1020010101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1276fa881214cc969de30,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x11d9ef01411a029b37860,0x110110201110,[.raw 2 0x35d7f57 17 0x53c0a22041e021d021802100f0d013502]⟩,⟨2,0x114e318f708a536be7898,0x1010010201100,[.raw 2 0x1df7f5f 12 0x13e0201380232012f012c08]⟩,⟨2,0x5a10ff444fb834ab8024,0x1001010101102,[.raw 2 0x1f7775f 12 0x13d013c013506013a022404]⟩,⟨2,0x1aa2da0e719b6991fb9ec,0x121001010011,[.raw 2 0x377ddf5 35 0x13a020af83e02c53b7d3804a630642f02c52e162a1228089a2402841801aa1412c717]⟩,⟨2,0x21956dd4519e70db0870c,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013b0138013206]⟩,⟨2,0xab8a9c3d4a572473c440,0x120010001111,[.raw 2 0x37f7f55 21 0x13c02053e053b0535052e041d0219021802140a11]⟩,⟨2,0x1c195ca733a975e6cc7a0,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13502053c0a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13038.length) := [(0x4303a3854c5b37646448,1,39),(0x8504baf02bb9d0834ebd8,3,15),(0xa32b981a719e783921b90,3,24),(0x22de9d83cfc02979494d50,3,44),(0x16c6d86729a53700338e02,3,46),(0xd0cce7e94e17408df58,13,39),(0xd24d63ff9a99dc1faec78,13,53),(0x1948c75f8dc772c04eed8,13,56),(0x1286166ec730c4f2b1658,14,35),(0x59aa86cb1f8c5c1d8324,14,39),(0x4d12ec51fe01cf7ef9ee8,14,53),(0x1bcbf77970aad6772648c,14,56),(0xe80ea0bd78dc108c40e4c,14,60),(0x9a3763ace56a5624c4084,16,56),(0x37db7a4e9a488eb569c64,16,62),(0x109b6025c87b9c1b62390,17,44),(0xe6c23c7ca68350f13290,17,60),(0x17dd9b4a84aa5df37bb28,18,34),(0x106b62f871a8ecc16d624,18,62),(0x9fd4b221c507b037f2b0,23,62),(0x1afbb87d4522781f428b0,24,51),(0x3cebe5d2b1ece9e9388d0,24,59),(0x55bc996afc26eb9265df8,24,61),(0x6df46e7664d06b9f6b08,25,49),(0x57f3873deda36711de084,25,53),(0x54f21ecd356acb3bbbb50,25,61),(0x58f4c34784ece49a85360,26,60),(0x2b70b26ee7552e452f5f0,29,29),(0x19b43f6cfac33efc97b198,29,36),(0x69a542980ccddcc5d1d0,29,39),(0x6a364a28e29797c7f3614,29,44),(0x97239ef4fe030c87e5252,29,46),(0xc60cb33ea4106b17ef03c,29,50),(0x33cbf8102be241f08f0,30,62),(0x92ad1eb49059d557d0668,31,35),(0x9e2f92d155e5efc2cf5b0,31,62),(0x7dac033c1c5d0f82cbd8,32,44),(0xa27eabfa8bbbcf9dc07a2,34,46),(0x20f46bef9849eddcc1bd4,34,47),(0x474d24ae8cef57adbf4a8,35,36),(0x17f42ebdacd6806dbfb08,35,46),(0x10d8ab5e1e0733b09307dc,36,58),(0x34215357fe4d1124b38720,36,62),(0x450eb77fa50392027c0,39,39),(0xcf67e7f7592f09b32cc2,39,44),(0x5f5c82a57854921d856a,39,45),(0x66b87993e7375952379f,39,46),(0x86872fdb2b2dae087512,39,50),(0x9ecab22ed586a2174546,39,60),(0xda35767922e857d8f972,39,62),(0xb40741b16bb2d6da72c6,40,62),(0x7ed6c33f6e6f372ae802,41,53),(0x8970d112fd3e508f5502e,44,51),(0x2babf8c01fde2dab98b86,44,53),(0x661dd594131f1c4836874,44,55),(0x15d77a95e430de0b39f6a6,44,56),(0x6d34cd93b4c8838103680,44,61),(0xec8398ad42e9abd59f2e,46,46),(0x6d5e8bff0d46948f008ec,46,51),(0xd092e41eade6107ff9549,46,56),(0x244022e1329f37230fb1,46,59),(0x14f065917fa668cc4c39af,46,60),(0x1365b916bb5fdd1f6738a,47,57),(0xba300833c144bcbcfe56,48,55),(0x11187ba6eb02c6fda9a1c0,50,56),(0x47ca1080a88eb9a3de620,51,52),(0x204eeef60bf6a78dba23a,51,54),(0x4e793fcd6339a7391ff3e,51,55),(0x19de4264a9827b136f97e,53,55),(0xf8c3fcefb969037914e30,53,57),(0xd38d3cf5f76e3700446ac,55,55),(0x193575d9747c2e3a88e0e,55,59),(0x38631157eb79cffc2239a,56,60),(0xd7d9728fa5b25c63ea1de,57,57),(0x13b3eb94bc39bac6aed760,58,60),(0x95ff6aa45438d5adfdade,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13038

namespace W113Vega13.C00.N13040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb9eee58,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xa55fc39,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x3a25c1b,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x2e592d,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x4885346,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5dcdacb,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x82bb0af,0x111001020011,[.raw 2 0x357dff5 8 0x13a020136022404]⟩,⟨2,0xab9e9b,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x8068896,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013b0138013206]⟩,⟨2,0x19fe1fb,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x46eb860,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8389da,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13040.length) := [(0x18eb3,0,0),(0x313c4,0,1),(0x31734,0,2),(0x318cf,0,3),(0x31272,0,4),(0x313a2,0,5),(0x30ff0,0,6),(0x31863,0,7),(0x314da,0,8),(0x31173,0,9),(0x3181b,0,10),(0x31551,0,11),(0x317dd,0,12),(0x18e33,1,1),(0x3136c,1,2),(0x30df1,1,3),(0x316b6,1,4),(0x3102e,1,5),(0x31b44,1,6),(0x3165f,1,7),(0x311e8,1,8),(0x31cf7,1,9),(0x3167b,1,10),(0x315d3,1,11),(0x31535,1,12),(0x32dc6b8,1,35),(0x18c96,2,2),(0x317c1,2,3),(0x3164e,2,4),(0x313ba,2,5),(0x31750,2,6),(0x313f5,2,7),(0x313a6,2,8),(0x317ef,2,9),(0x310af,2,10),(0x315c1,2,11),(0x31ad5,2,12),(0x18ce7,3,3),(0x317d5,3,4),(0x31aa6,3,5),(0x31179,3,6),(0x3144e,3,7),(0x316e4,3,8),(0x31364,3,9),(0x31044,3,10),(0x312a6,3,11),(0x31862,3,12),(0x22a0ece7,3,35),(0x2fd49696,3,44),(0x18a6f,4,4),(0x31a60,4,5),(0x31262,4,6),(0x3132d,4,7),(0x31922,4,8),(0x3105f,4,9),(0x31843,4,10),(0x3191d,4,11),(0x31189,4,12),(0xd1f5b3b8,4,61),(0x18a09,5,5),(0x315c2,5,6),(0x31835,5,7),(0x317e4,5,8),(0x3187c,5,9),(0x310db,5,10),(0x314c0,5,11),(0x315ad,5,12),(0x18d7b,6,6),(0x31405,6,7),(0x314f0,6,8),(0x31619,6,9),(0x318d5,6,10),(0x317f7,6,11),(0x312eb,6,12),(0x18ab4,7,7),(0x31745,7,8),(0x312ec,7,9),(0x317b2,7,10),(0x3119a,7,11),(0x31664,7,12),(0x18b2b,8,8),(0x31798,8,9),(0x312a5,8,10),(0x31332,8,11),(0x31345,8,12),(0x188ce,9,9),(0x31aae,9,10),(0x318ca,9,11),(0x311e2,9,12),(0x18b24,10,10),(0x31280,10,11),(0x31804,10,12),(0x3e00af40,10,61),(0x18b8f,11,11),(0x319fa,11,12),(0xd0acfc5,11,48),(0x378799af,11,56),(0x18ade,12,12),(0x335b9a5e,14,35),(0x15747167,16,35),(0x13bc57e1,20,35),(0x926e820,20,44),(0x18360ef,25,51),(0x7138b28,25,53),(0xa8af3c3,25,58),(0x89f0ce6,29,35),(0x14e7abf,30,53),(0x7dc9136,32,53),(0x8a42ffc8,34,44),(0x106e17d9,34,45),(0x84bef59e,34,55),(0x82947122,34,56),(0x1efe0a5,35,39),(0x1fa7205f,35,46),(0x23a78211,35,48),(0x2656aff0,35,57),(0x2f5a2a81,35,58),(0x5866bd9f,35,61),(0x87503823,36,51),(0xd9a5fdb8,36,54),(0x1d3c44e,36,56),(0x49bdf3e1,36,58),(0x84c2cb,39,44),(0x3493deb,39,48),(0x5500be,39,51),(0xb9007f,39,55),(0x77a49d,39,56),(0x107d0693,43,53),(0x1ec41fee,43,61),(0x264b5a85,44,46),(0x236f71cb,44,47),(0x58faa84,44,51),(0x194f6e12,44,59),(0xc377217,45,53),(0x83cb810,45,61),(0x812199b,46,49),(0x33724e81,46,61),(0x34901dfa,48,50),(0x6e76c48,48,53),(0x147dded3,48,61),(0x1b8dcafc,49,51),(0x1dd69640,49,54),(0x4d66c4b,50,51),(0x157af242,50,56),(0x1a6f6ce3,50,58),(0x7edc50cf,53,54),(0x2995270a,53,55),(0x2a6d85cf,53,56),(0x181f8042,53,58),(0x15186bc5,54,57),(0x1f96c07e,54,61),(0x140500eb,56,60),(0x480c453f,56,61),(0x59c06c07,58,61),(0x2ec1063b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x64982,![14,-19,-39,-15,40,6,-35,9,5,-28,34,-4,-10]),(5518,![30,-40,15,29,-16,-7,-4,15,-8,-17,-2,-3,15]),(0xcf7f9,![28,-22,-10,20,16,11,-40,0,5,-17,-4,7,0]),(0x7030262,![1,2,1,1,0,-1,0,0,-3,-2,1,0,4]),(0x12273e,![0,21,-12,-34,-6,40,-9,-31,12,-27,20,-19,3]),(0x1b3a2,![8,-6,-40,-1,24,-12,16,-11,14,17,-15,-30,31]),(0x105b1d,![40,2,-12,-24,-7,8,-1,16,-38,26,2,-12,-19]),(0x485d3,![31,5,-29,-22,4,-9,-18,3,-11,-24,40,-19,36]),(0xc76d9,![26,-24,15,40,-13,8,-31,27,9,-6,-21,-34,8]),(0x1941b66,![2,3,-2,0,-3,-3,2,4,-1,3,1,-2,-4]),(8847,![7,-19,-4,-20,32,-18,16,3,-19,40,-34,-20,30]),(0x76f60,![2,-4,40,13,-1,-18,2,-11,-21,8,-21,29,28]),(0xc2b3f6,![1,3,-2,-1,4,0,-4,-2,0,0,-1,4,-1]),(0xc3741,![29,-3,-20,40,7,-9,-27,18,-9,-22,6,-20,36]),(0x10f4b2,![40,36,-1,-34,-27,-28,3,18,-33,18,23,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t13040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13040

namespace W113Vega13.C00.N13047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb0f0e1d9d9d2b8546494bcec,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,0x6f3c84e98784f6f1aaad949a,0x110101010002,[.raw 2 0x35dddff 10 0x13e0224040131020304]⟩,⟨2,0xb4935981c21f124d05996e20,0x110101000211,[.raw 2 0x35ddff5 10 0x143013b013006013602]⟩,⟨2,0x23e38b0a314eb055ba2475ac,0x110101001211,[.raw 2 0x35ddf75 10 0x1380133013206013d02]⟩,⟨2,0x535e6d3e32287da4b0462f00,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x6f82e6ee565c08e13ef1cdd4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xdc1136a2548b72f746bc40a6,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13f02013b01380132020308]⟩,⟨2,0xc8c33a5360e401da035e8d6c,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0x3d009a407d9ac1bfd487b686,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0xeba6abc18f9b5fcef47fa956,0x1101001010012,[.raw 2 0x177ddf7 10 0x14302013b0134013006]⟩,⟨2,0x310dc00c4f579b3f32e0f6e6,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020143013b013006]⟩,⟨2,0x84de176b60b54e72dba97ca,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x61c516197691ae4df1dd4248,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0x1cb648e7265403e9dd9c42e2,0x1001010100112,[.raw 2 0x1f777d7 17 0x131020140013e0130012e02240223020d]⟩,⟨2,0x8d7f99d37902da00dcbc29c6,0x101201010001,[.raw 2 0x377ddfd 21 0x14102053c05380a300a2b0a230220021806101411]⟩,⟨2,0xcddc19b3cfcf373a6cf679e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x75b91a80adeeca685638dfc,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x38ea81749160addd1bf693a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x17fdc827b1b9c02bb6360a7a,0x1010010121110,[.raw 2 0x1df7757 16 0x13d013801320130012e02230c014102]⟩,⟨2,0x37cb6ec89fd7a6c876f50efa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13047.length) := [(0x2a7c60b660d9cb2be5fe86172,13,51),(0x82686e7fdcb396d5b07341ba,13,67),(0x133022824a1b5bec11c4316f8,14,48),(0x3194c73b60e08062ec2dbc00,14,56),(0x1151f927ba3a316027b61be58,15,36),(0xde17d98a1793cfbac6139f4c,16,46),(0x37ba7edc677c553b6a34d146,16,55),(0x79150609b5bb253023d50b06,16,67),(0x4218160474ae7b07b6902434,18,55),(0xfba6dd31a1ebe16647553574,18,61),(0x4ff73f142b2420a2cd57ae2,18,62),(0x47fbed6bd1be1c8e958aa4e0,19,46),(0x39d3b606c7995ac4d11447e2,20,46),(0x1cf0a53bacb6d1e359e7517a,20,60),(0x3fece248063405fffa3f43b4,22,35),(0xf8a63a193303f17dcc273034,22,55),(0x756397d294312de4d5dddb3c,22,56),(0x1416482327cfb89cbc5334642,23,62),(0x5804a5c530b4f8b6edff9f354,26,35),(0x1673fee03f7865673a36b2d6e,26,67),(0xcef44442d12a14a2ec7b60d0,28,46),(0x455b40080c478ce8a97daf18,28,55),(0x3cfaf567797c708c640e5c72,29,46),(0xb9a75318aede1902a709591c,29,55),(0x2a048bc16391b17f604d9f28c,29,60),(0x14a86bfe6657d7da39a7f6144,29,62),(0x2dd483635116da23529487e2,30,39),(0xdbfbb2ce1f693e5fd3675ae,30,51),(0x4869092d0bb8f465f6ea9b7c,30,64),(0x16956563a417ed93ead196c08,30,65),(0x18187c92bd884531f7854ba4,31,31),(0x1624310564aa8d68f3e91156,32,39),(0x21e403a0279cd2a0ef254b0a,32,47),(0x98fd60b1358ea279fec89b50,32,51),(0x91d201ab10f3bbfc08f74da8,32,59),(0xa8871ebcafff0db82b2b7770,33,51),(0x7e1bc79a785eda8b59dca7b6,34,38),(0x37bd6f28bce8e41056e29820,35,40),(0x4dbe2dd8524fc2cf940ff232,35,41),(0x33ee8c2108c6f2929195cc42,35,42),(0x2a70ee3fd6bb7f0c7a0ab8d6,36,38),(0x3801d871ce97098de0851fc2,36,40),(0x17edec003fdfa0d27b817b8,38,65),(0x581788edc2e01dc2b15e810,39,46),(0x4e375f37d268f15cba66f6c4,39,48),(0x39a47d58affdc4c422d36140,39,54),(0x8b079b7a50042cfbaceb8a8,39,55),(0x172bba497ea0e6d8505434b1,39,56),(0x21347640e355b6b7e2d8f487,39,60),(0x544ea93a0b8c0371b1badf08,39,61),(0x2c8042535b3ce7b1488d9774,39,66),(0x188bd70aa129eb3f68f12208,40,48),(0x617c29657af8778ed8bd637,40,50),(0xd99dafacb0332e469833f2b,42,46),(0x116c566c7de3abc51ac9799e,42,48),(0x2a1a684e7724c0b63df96d4d,42,50),(0x21b56f7bc0d6645c1fb53bdf5,43,43),(0x29ea7a8884aa726bcfd959420,45,67),(0x9e4ca35f981b23d87b07be8f,46,46),(0x13fcb544555290f3d7c5a85d8,46,47),(0x38a071d93bbacecc6fa4a522,47,54),(0x204c179f5759b2bb42db31866,47,55),(0x5bdda10ede5d9b4e72e000d63,47,61),(0xe2b8327c932c78fdffe54838,48,51),(0x1b4b9d86732442b5221089025,49,61),(0x1447272285eb53d670566b051,50,65),(0x46e341b9710b2bcb68f5ed20,56,56),(0x35402ea397e179d6564283db1,56,57),(0x570c9a9cbc9a93dca7f14aeb,57,57),(0x22b0b0057abb01e0081ac4dcf,60,60),(0x1893f0e04442012bb38a171a6,63,63),(0x2cb9d0920d68b2b0e5dcbc595,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13047

namespace W113Vega13.C00.N13048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5245c0d536272825028,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,0xa4c3308a9c4dec3d0,0x20110101100,[.raw 2 0x3fd775f 10 0x14302013a0139012b06]⟩,⟨2,0x1245691cb831241e530,0x10210101100,[.raw 2 0x3df775f 12 0x1430201410138012b020b08]⟩,⟨2,0x21a375b39121714a1f0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14302013801350132020b08]⟩,⟨2,0x1d47111a74edc9e48f0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1014daaa02464632900,0x110101011002,[.raw 2 0x35ddd7f 17 0x140013e0130012e02240223020d013102]⟩,⟨2,0x527ee5b6afdb53e5e0,0x1101201010011,[.raw 2 0x177ddf5 12 0x1410138012b020b08014302]⟩,⟨2,0x29ec0c38a8a7605bc,0x110101021001,[.raw 2 0x35ddf7d 21 0x140013e0130012e02240223020d013d0138013206]⟩,⟨2,0x80b0f42341141e66cc,0x110101021011,[.raw 2 0x35ddf75 21 0x140013a013801320130012e022402230211013d02]⟩,⟨2,0xb73ccde9e144039f20,0x1101001210001,[.raw 2 0x177ddfd 12 0x135020b0401430138013206]⟩,⟨2,0x3243e33f4bb19e9cf90,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0x254d55ccc21308c910,0x1001010120100,[.raw 2 0x1f777df 21 0x13d020140013a013801320130012e022402230211]⟩,⟨2,0x547b16dcc026069560,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x16c00fdd6b11a272440,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13502014301380132020b08]⟩,⟨2,0x15a92ee9b69b550e6f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x91a67283fd59d3db10,0x101201010001,[.raw 2 0x377ddfd 21 0x14102054305380530052e02190215021404101411]⟩,⟨2,0x994650bd49ce202550,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x2e4926bfa1f7014380,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x16c223b2fcb912e56d0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13048.length) := [(0x91f47a16105b1317be8,1,55),(0x186190600832f44c4228,1,64),(0x41d6320e10fb03d2b38,3,13),(0x27aca09f756fec71468,3,14),(0x214e68baf0287f288324,3,46),(0x55402fd06ca2ad8ea88,3,57),(0x1b53452efb7acb5ba80,11,64),(0x23c56d79a2a3b7d2240,14,14),(0x7183e3a0bcebfdfda0,14,45),(0x46e9e1bfd5264e7caa8,14,56),(0x16e6b71642b4ec5c180,16,62),(0x4e78d2e006d0e739880,18,56),(0x60357e5d8582a8938ec,19,56),(0x49e8296bfe059817d00,19,62),(0x25f35383ceaeffd1c2,25,39),(0x95eb5e3e6415124b920,26,35),(0x1c52a4f7cc34b071a2,26,39),(0x3a1b31cfc7d1c4e3350,26,65),(0x1ef2da15a82cb6685a,28,39),(0xc92cc5aeed949ca4c,29,39),(0x2a43358ff347aa1b7a,30,39),(0x79af6897577839794a,34,39),(0x7e77c37858a2701cfa,35,39),(0xc866ae572b4f4f06000,35,47),(0x371330c4c3b496ed9b0,35,49),(0xb474a1a939b9f62e2d0,35,55),(0x2c814203ba9b1570e8c0,35,57),(0x3a4500629ea98b408070,35,63),(0xee442762ae69aec08f4,35,64),(0x15b657ab8d0f5916406c,35,65),(0x2139f7e926ff760e05f0,35,66),(0x4f7d116a988f2cdf2680,36,62),(0xb09cf4dfa1a29af5d6,39,44),(0x4e9142a8bc7ae0e1e0,39,48),(0x234a5091e09f7acc9d,39,49),(0x1331bb63cd49695201,39,50),(0x588a12e9871cf1dec0,39,65),(0xb58e6d8a9a88fd156,39,67),(0x343702315c3030f7048,43,62),(0x33bb40f5461ab1eef98,44,64),(0x5e62f681ef4e18905d0,45,45),(0x13a829b33433a3939dc6,45,56),(0xbbdd707cf8b507c6a20,46,46),(0x12f67f307b658b2ca9a0,46,47),(0x243a983a19ccee8a380,46,48),(0x571bd179fb332ff90d0,46,51),(0x98ce0679f571437f120,46,67),(0x1bf7a16efdc6332bdea8,49,55),(0xa97aedf7bab586b08c8,49,57),(0xa43cc52863325c3820a,50,54),(0xf143a15a854bd97dc4,50,55),(0x229fb8a2b16da0cbe30,50,58),(0x22545f4886e1b0e9e54e,50,62),(0x5b5ae9f0ca47831d526,50,65),(0x8d3beba55387f188578,51,55),(0x41f445712cdd9d85720,51,61),(0x2c6df9cd191d41255610,51,62),(0x99d47f61d506946808c,53,56),(0xab037493716227fe1f8,53,61),(0x138d0796c8a1c00725d8,53,62),(0xeee65b67db1829fe1ae,54,64),(0x59273a1b58889a5e442,54,65),(0x9712b4e6d3a9faf0cf4,56,56),(0x5bf46e1f225aeef2848,56,57),(0xb3af940401ec4d324b0,56,64),(0x99e358f31fc3f141930,57,57),(0xbce270be5f93cddda60,58,65),(0x827d6d5c9a987d52bf0,60,60),(0x4095503ed8fcdcbb870,61,65),(0x59c5beab4c65a4e9dd8,64,64),(0x54ad5fc00702ab37b00,64,65),(0x14170547dbd454830fa0,64,66),(0xa9e76538171ad1f2e68,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13048

namespace W113Vega13.C00.N13049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x3b09cb5abd927a735c55fa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x541d2922deb85cb09dab6e,0x1002100111100,[.raw 2 0x1fdf55f 19 0x2420141013d02380137012b0209020f013202]⟩,⟨2,0x6aa0e819bc12ea98c02952,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1235278edc9baa10c3b538,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xaa0a7190f3816a13e81d5a,0x120101010001,[.raw 2 0x37dddfd 14 0x13e02240401420136012b020108]⟩,⟨2,0x391139962377592012f7e0,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x50891b5621af6820c992b8,0x110101000211,[.raw 2 0x35ddff5 14 0x14201410138012d012b0a013602]⟩,⟨2,0x4782e390c29365c5f7384c,0x110101011002,[.raw 2 0x35ddd7f 17 0x140013e0130012e02240223020d013102]⟩,⟨2,0xea7de975c9a2c6b2270c6,0x102101010001,[.raw 2 0x37dddfd 12 0x1410201420136012b020108]⟩,⟨2,0x16b9617f38a5e54489c61a,0x101201010001,[.raw 2 0x377ddfd 21 0x141020542053805300a2b02200219021804100f11]⟩,⟨2,0x2c31a3385eab6b956cae14,0x110100201100,[.raw 2 0x35dff5f 22 0x14202012a01290128012701261421141a461901af11]⟩,⟨2,0xa6e38902e3a50cb7623b4a,0x110110201100,[.raw 2 0x35d7f5f 10 0x1420207040135020104]⟩,⟨2,0x31824bc14bbbad2b39f5f8,0x110110201110,[.raw 2 0x35d7f57 10 0x1420207020106013502]⟩,⟨2,0x2e6d2f7685da29b4ae6800,0x120100101100,[.raw 2 0x37df75f 23 0x14202053d0530052e0a2b0220021d021a0219020d0f13]⟩,⟨2,0x1a24faece58322bbb43bde,0x1020110101100,[.raw 2 0x1fd775f 29 0x23420f3d053b05380f370a30052e142b14240419021804101e19013a02]⟩,⟨2,0x55d76deeb6c06bcf0f9894,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x870187972b96f4d050f0b2,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13f0201420206020106]⟩,⟨2,0x47bd0663c55f46a25afa56,0x1001010210011,[.raw 2 0x1f77df5 10 0x13f0201040142020604]⟩,⟨2,0xcf4902a2c6e53ebdc15c08,0x1001010110002,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,0x2969f8f00c69ce6ce3e68a,0x1001010111002,[.raw 2 0x1f7757f 14 0x13402014201410138012d012b0a]⟩,⟨2,0x7c3d828298eee4cada55de,0x120100111100,[.raw 2 0x37df55f 8 0x142020404012b02]⟩,⟨2,0x10d4c7aad84275794b12c8,0x110110200110,[.raw 2 0x35d7fd7 16 0x142013d0132022402010a0135020304]⟩,⟨2,0x326f8697e64c95b5c95692,0x110101200110,[.raw 2 0x35ddfd7 8 0x13b020104013402]⟩,⟨2,0x1bf1858c776d31aa9d7a62,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1350201040142020704]⟩,⟨2,0x8f69cf429244b635b6c7d6,0x121001010001,[.raw 2 0x377ddfd 21 0x13e020542053805300a2b02200219021804100f11]⟩,⟨2,0x2da9d5857e75116f519b26,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x1196717b161264de024c0c,0x112011000011,[.raw 2 0x35f5ff5 19 0x1320202420141013d02380137012b0209020f]⟩,⟨2,0xe1f865c876e21cd543342,0x110101200100,[.raw 2 0x35ddfdf 8 0x13b020134020104]⟩,⟨2,0xa33f0941992eb276710ca,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x7b5d1cc7d4502f7f83eb5a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13049.length) := [(0x1306d9396fd6b75eafec3be,13,46),(0x18aa8748089ab0a2981810c,13,64),(0x101f346f397b15db09b2a44,14,14),(0x1cb74e56260b3151d7414c,14,16),(0x37404f6cfeadc99630c498,14,45),(0x67927d0d81e8f83a38d502,14,50),(0x3425d8080ab4664225a494,15,56),(0x1baec92599b3e617d5c862a,15,66),(0x38f128ae8cda3d7a3b5180,16,35),(0x10efbf0057e13e29409470,16,46),(0x1ef7fd4316a5a6e3654e7de,16,56),(0xb7a91ff5ba7d2e9619e52e,16,62),(0x494758f4cf02de17ac33de,18,55),(0x4957c3e49286917cceaa610,18,56),(0xd11169b2fc4096ee51aa7e,18,61),(0x8387dc7d729a4cfd867150,19,46),(0x3494212d7a0588764cbcac,19,61),(0x2388599091c7fa0b236a5e6,19,62),(0x3604cdee46ee0c6370be45e,24,53),(0x3675db23228b97835a7c4c,25,25),(0x36a7a4add140cc4ae4c2dba,25,60),(0x227ad02f4acd4ab39245e8,26,26),(0x98b72e2330a03aafade1f0,26,55),(0x1e71c686547a3d713c2869a,26,57),(0x46d748e2e4b9a6dd6f736,29,39),(0xb8ca2eb757ee534a504a4,29,46),(0x2a0bf02e79a4b1356605a18,29,65),(0x14bb36b5dfa2e3f6be1558,30,39),(0x1ed3a47dd3cc1b545e5910,30,43),(0x75d9aac935f1c04a7b03ae,30,60),(0x5a4a838e73f9274a348588,31,51),(0x5b0ee28cd9bbd18959c8d2,31,62),(0x950ea1feb9f5ff6bd43208,32,36),(0xe9fdd49220f06b25c61a7e,32,43),(0x9726bfc991a7d70a9a3410,32,48),(0x2eb6c1e6aa70aac918f5f98,32,56),(0x43046383a86558712de8fd4,32,65),(0x1fc8bb101914ad898e354f2,33,46),(0x1857621cffa1a7958f1d68,35,40),(0x2b60e553c7f6592801379a,35,41),(0x449d87f1b4cfb19460b50,36,39),(0x562e05a123b44f5b1903e,38,56),(0xc4f36f01beaa419a493ae,38,65),(0xb7b4f6b2374b1c3f9ad77b,38,66),(0x1757bacabe787861cfa37,39,39),(0x12eb29000a573b3b6908e9,39,44),(0x34ac5b057cbcfcfdaadcc6,39,46),(0x42fa93b0db34afe1c4e7bc,39,48),(0x1a3f127fd11b5e7b07abc3,39,60),(0x422d107bb1ead5f38e709a,39,61),(0x7556d04376a118ba8e9804,40,55),(0xa441fc644fb8078b48846,40,56),(0x3cf0756e896a250ce50eee,40,66),(0x4c5ce0c0f06b7ab1088978,41,66),(0x2971275281b416e0af0339,42,55),(0x1a61ef2e5f707551041b4b6,46,46),(0xcdfcf184bbda7ea09d34eb,47,61),(0x8e17d59383a662c68d64f6,48,59),(0xb7325e6405872b3b2e81ab,57,57),(0x7e020875ad95d5166b260,58,64),(0x205e359576ac2b309978b6b,62,64)]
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
theorem conclusion : AffineWireTree.Solves t13049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13049

namespace W113Vega13.C00.N13052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x1a4df62d6f5ae353d6322e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1410140013c06012d02]⟩,⟨2,0x7a1a217f36961d2761c56a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x41f1d57f122fe9cc15ec4d8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c0201410140012d06]⟩,⟨2,0xca5d6620b0c95c4b6a9a30e,0x120101010001,[.raw 2 0x37dddfd 29 0x13e02240405430f41053e053d0f3a05380a3605300127081604143217]⟩,⟨2,0x15f7f09a938f0613f1065e2,0x1001010101112,[.raw 2 0x1f77757 12 0x1410140013106013e022404]⟩,⟨2,0x84290d2ad6cd621b92e8d2,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x262612f1f70211dc97e6ee,0x100102111100,[.raw 2 0x37df55f 10 0x1410140012c06012b02]⟩,⟨2,0x1ba29cad9f278cb02c169bc,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5430a41053d0a390a370a300a2c1e2402190618020f2817013202]⟩,⟨2,0x71c11f0a8d48b7e0988015c,0x1001020111000,[.raw 2 0x1f7f57f 28 0x1430219421930412d192c022a012950240a21141f1a1b0a0f01cd17]⟩,⟨2,0x782a0297c2dc1cdfdad054,0x1001010211000,[.raw 2 0x1f77d7f 19 0x143020f3b0a30052d0a23022102160613140f]⟩,⟨2,0x239153cb2132f30fc818662,0x1001010121000,[.raw 2 0x1f7777f 28 0x14302233f3c3d233b2338232d012a0129462448211c1d0e0e01be17]⟩,⟨2,0x335aba9ce8c76a7093e1178,0x1001010112000,[.raw 2 0x1f775ff 10 0x1430201380133013206]⟩,⟨2,0x10e1c59fc0ead2e31c62a22,0x1001010120100,[.raw 2 0x1f777df 21 0x13d020140013a013801320130012e022402230211]⟩,⟨2,0x7b92b5d5a68061d8ca7c2c,0x1020110101100,[.raw 2 0x1fd775f 14 0x143013b01390130012b0a013a02]⟩,⟨2,0xe5909ea3e46e84f985a40a,0x20110101100,[.raw 2 0x3fd775f 14 0x143013b013006013a0139012b06]⟩,⟨2,0x252b39ada22d52af2e26796,0x10110201100,[.raw 2 0x3dd7f5f 16 0x143013b013006013801350132020b08]⟩,⟨2,0xa8180b6acbf2e0896bb4e4,0x110110201100,[.raw 2 0x35d7f5f 16 0x143013b0130020b0801380135013206]⟩,⟨2,0x3353506cbd78aa153272ff4,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x135020143013b013801320130020b0c]⟩,⟨2,0x28f553de65a7cdf880962f4,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0x9f0d0ac8313aff3f4dcdc4,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1310232430a3b053819330f2e32243c230420081e121d3715]⟩,⟨2,0x37496cf5fd781f67121ec16,0x1010010201110,[.raw 2 0x1df7f57 23 0x141023c400f3f143b192c012a3c22061d041c0c195513]⟩,⟨2,0x1646baba3bae86c1d51a70,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13c020130020b04]⟩,⟨2,0x8859392b4ddf74692bce0,0x121101010001,[.raw 2 0x375ddfd 28 0x1e3f323e143c053b3233052e01282a1d0a1b0c18080f019b17014102]⟩,⟨2,0x20d8fe2789723ef0d8a8fa2,0x101101011002,[.raw 2 0x375dd7f 12 0x140020141013e0131022408]⟩,⟨2,0xc7d90a644abdde6b571f5e,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x530ee3d384510e14897036,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x130556c2c1a0fac07807482,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f0201410140013b013801320a]⟩,⟨2,0x2652870f63490068fb4aea,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13801350132060143013b0130020b08]⟩,⟨2,0xfd6eaac2923da0f0d43024,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013c020b04]⟩,⟨2,0xf27ecf85deed31283b8c32,0x1101001110002,[.raw 2 0x177d5ff 8 0x135020b04013002]⟩,⟨2,0x2cd1d59edf4888200e77ab4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201410140013c06]⟩,⟨2,0x163a7b1f79a746155afc7c6,0x1100100121100,[.raw 2 0x17df75f 23 0x13902014301420141013e013c013a01320230012c0213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13052.length) := [(0x6f4033967a0747e3dd859cc,13,64),(0x2176d632bb6e12dac3b15f0,14,14),(0x35fa5443fd193e5f1be6f4,14,16),(0x108df442758473c015382d0,14,19),(0x346991d8db446904f60c3a0,14,22),(0x907837b6319140b836d03c,14,26),(0x97b0fe254b76920788f86f6,14,49),(0xcbe84df01cd9e35a79c0abc,14,50),(0xb7042b92e9d9dc7a7eb3c64,17,57),(0x56f3fdd112636c42eadde2c,18,46),(0xc987bdcd765bf05423ea26,18,57),(0x161ee52a9f5ff49886316f8,19,44),(0x242a0119c896ae9a87e39a2,19,57),(0x83017b304e2f9a79a37a71e,19,61),(0x1a32ad7a24dd66e1dfe5d32,20,59),(0x92b419cd0800bfaa10a22a,22,46),(0xcde83f74fa35952d8952292,22,65),(0x5e1d37750a51b34c388ae88,23,35),(0x97a60d7a87dafaa658d44,23,67),(0xc18d7aa04ade9a3ffe0ea6c,24,35),(0xd21cf47d1c7f75d54d6d188,24,59),(0x4448dd3b8f602735e6e292c,25,49),(0x11afe6d49e3f67e00c0586ca,25,53),(0xf2db32d25a25e5d87a642e4,25,64),(0xe13fc126690624dd7e0462a,26,57),(0x8f6d1cbaf14f8554073198,29,39),(0x441b0462b8c256ffefd053e,29,44),(0x58f82512eba80ade98e03a,29,46),(0x40ee934e549b0e879310728,29,59),(0x8504d2b818d47c2d15a9e32,29,60),(0x441b0462b8c256ffefd053e,31,45),(0x66badd6766896408bdf8522,31,50),(0x6527a996eb28e3b707f7cb4,31,51),(0x65ceb3b082f446ecc47ab7c,32,51),(0x671d8abab85779aacf0eefc,32,64),(0xe72f26fa76e27b40f57face,33,46),(0x896951a06ccd4195945e918,33,57),(0x7d4370e38c2522b5fcf5fa,34,38),(0xb9e3d0e1e04ed7a91ac92,35,40),(0x328c0991d8f894f8774e9f0,35,42),(0x6154b80675d3fb097f1e004,36,39),(0x32ebad59022af38302e6c6,38,56),(0x1dd929752e83c1005283b0,39,39),(0x19d2c69a78791aaf48b5d37,39,48),(0xff322447a508e078b3c97e,39,49),(0x131b71e399a93e87d2f8fde,39,59),(0x1c930814851ac0f034dcbf3,39,61),(0xd623c4ab76faa9b1bcc70d,39,67),(0x491b328b23fde488672acc,40,51),(0xb9c0622f35b264556ec14a,40,62),(0x2ba57113c4a96d5b36c9a46,40,67),(0x23797a5a8594cdce7f0463a,41,56),(0x1057304b13cbdd4349534cc,41,62),(0x36c0d869656972b99adf0b,42,50),(0x5fc331ef1c08378392261a,42,59),(0x11acb63939fb76db8944926,42,62),(0x166548e25daa39fa12e7a78,42,67),(0xbe546aa370e32373ae553fb,44,64),(0x7519bf247c33f75348b79a7,57,57),(0x517ef1aaf6ff5816b84689a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13052

namespace W113Vega13.C00.N13054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4412c754bd77592c5f5efa3ee,0x110101000211,[.raw 2 0x35ddff5 6 0x14302013602]⟩,⟨2,0x123d3ac832cdc93dffa7be194,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040136020104]⟩,⟨2,0x753cbc44d05d57a3f97dddba0,0x120101010001,[.raw 2 0x37dddfd 10 0x13e0224040141020904]⟩,⟨2,0x10736ef6e0634577e8058002a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1ab40e69d38efc649ad8e42e6,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x4edbec8a02e0411e64b2aef1a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201430141014006]⟩,⟨2,0x21d4200da66a1b08fc1ee426a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602014302]⟩,⟨2,0x3a3c4a3c8dc68ac5bbf807f52,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13f0201410140013b020108]⟩,⟨2,0xf4ff05515b239435c2aed5ca,0x1001010121110,[.raw 2 0x1f77757 10 0x136020104013e022404]⟩,⟨2,0x479b6c871ba08f0a252158594,0x1101001010012,[.raw 2 0x177ddf7 10 0x14402013b0134013006]⟩,⟨2,0x3e4a1ec11d0422cf3dcba01c,0x110101001112,[.raw 2 0x35ddf57 10 0x1430141014006013f02]⟩,⟨2,0x34c2efba72cb4e803dc4ec3a,0x1001010101112,[.raw 2 0x1f77757 12 0x1410140013106013e022404]⟩,⟨2,0x135026d729d4e185415650eca,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x356f53a5bfe879c4287015dc,0x121011000011,[.raw 2 0x3775ff5 21 0x132020141013e013d013b01380130012f012e0211]⟩,⟨2,0xadf1c6c43b0564c8ad0e183e,0x1001010100112,[.raw 2 0x1f777d7 17 0x131020140013e0130012e02240223020d]⟩,⟨2,0xe118458ef5c31d9a7ca8f064,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201410140013c06]⟩,⟨2,0x235484568a4a74b04bc24e0c,0x111011000021,[.raw 2 0x3575ffd 6 0x13202013802]⟩,⟨2,0x117405589dc6a9c0d8f0e0580,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x1ba70381d14daeddae0799a7c,0x10110101102,[.raw 2 0x3dd775f 10 0x13b0134013006014402]⟩,⟨2,0x4ceec89733ad19eac112e4b2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c0201410140012d06]⟩,⟨2,0x1c32d2b9aaea9e1b74b7fc642,0x1010010201110,[.raw 2 0x1df7f57 23 0x141023c400f3f143b192c012a3c22061d041c0c195513]⟩,⟨2,0xadd32dc4010e195f5ec8245a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201410140012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13054.length) := [(0xd940977364fddf76162aa72c4,13,51),(0x885b023e9f6474cd588951bc,13,64),(0x2f759a0691af207f90eccf8a2,13,68),(0x7f430f5138e0a106d052bd46e,14,48),(0xbd485fed8bcfc3f67fd54074,15,34),(0x3c15e1a8a30a3c82090c8dd8,16,35),(0x58e36e0f837415eda3beb06a0,16,56),(0x8bdabd0c319cc53640102741c,19,35),(0x58ac70fd186def8842db6632a,19,61),(0xea4f4bf2817a9f95ed29b91c,19,62),(0x5a140b0cf66d45e5195bc04c,19,68),(0x7d460ea8fb536748e33c6d79c,22,55),(0x9819db5b682e11c76a4376362,22,65),(0x385f15cb787975c4fcd07f0cc,23,62),(0x7445d38d9c613568c7cd98c8,24,39),(0x754369de693c212e5a150edfc,24,47),(0x9bdb59013b819f5d72167c506,24,59),(0x25f7007ec613fc1468fbafe20,25,34),(0x50427ffb568cbfe404cb330c6,26,63),(0x11121c5cab09375d04ebe2e12,27,50),(0x4fb5704df0759afdf08d272dc,28,55),(0x147a260654ed92631d9cae76,29,39),(0x6b5411cbfa168eb18bf4b1dc8,29,46),(0x25ef2439001571438071078ae,29,55),(0x97009ddb746db60d5e9dec786,29,60),(0x8c2aac2b8bacdeae7ffe1cf4,30,39),(0x4c5563d141d75584cd10a0fbc,30,51),(0x17aaeff132c5dda09dd9561a8,30,59),(0x93fcf7030a329e20f30bfdc98,30,64),(0x26faaec509f78cbf6bb2cb376,31,62),(0x141b5196f57801687de75768a,32,46),(0x3a1e3c58d277840240f8ef46,32,57),(0x72d4b8d629660e7cb48846306,32,59),(0x6925eb8bed3b96032686e176,33,46),(0x6bfd59f42e6f980bf3dce6dc4,33,51),(0x307c66cc818c1255404cca620,34,38),(0x121a99d01cb50ace84ccbf62,35,40),(0x19eb2a0e35e10a62b1f8a2c5e,35,41),(0xdc86eb7f493d29f0f35e1aba,36,38),(0x5e3f095b95e075462766ef58,36,40),(0x2389da5d4c8dfd157fa92fb2,38,48),(0xe4ec2977c5406029cdfef38d,38,64),(0xcb3988b4a1024174eb23b74,39,39),(0x1e9b18ee0efba5f08d373bc38,39,48),(0x7bdef75cf8cfbaccbcd859f8,39,50),(0xb28ef847b05f0b1ce0e2806c,39,60),(0x170d79a8226d45401a86dcdc4,39,61),(0x81de1067ab2e2db0471eec05,39,65),(0xc23baef21994ae7c8d9e077c,39,66),(0x18d5e4ee303ca5e4e5b65320,40,48),(0x782078faad8440a253c2cb9d,40,63),(0x6903a863321cfb6da50666db,40,65),(0x4ed40b6467ef54bdeb380364,41,62),(0x5e4076b4240a1076aec91995,41,64),(0x11ee13428be7dd7058b60a264,42,50),(0xefc90e86c4102c90f5a2ce4,42,55),(0x5296fede2d4d03bd466f8d88,42,61),(0x1813c4fea971eb42ad801a30e,42,65),(0x58ecbd2955e263a45e0091a71,45,68),(0x975a4f0bbda3bb0963e22dd21,46,46),(0xc5bc425b81f376813c2ee18f,46,47),(0x5d66fa11e95fc353c44e6288e,46,48),(0x8f99e891261eebe0d37ccc312,46,56),(0x9cdd1e234e6f118c6e80661f1,47,61),(0x1d7fde770cc893be3978b47f,48,51),(0x1410c2e3fc94f14651e1fbbf4,56,57),(0x11e9b9bf045e7ba4eb033ba61,56,59),(0xb13321d79a5311ce738b9b6b8,57,57),(0xbd42ab7322d500e55d497ba9a,60,60),(0x72bf164587a8ba13f9685e289,68,68)]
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
theorem conclusion : AffineWireTree.Solves t13054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13054

namespace W113Vega13.C00.N13055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18a34404ce46e5d6cd8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x48f317e6a58e4b22e24,0x120101010001,[.raw 2 0x37dddfd 10 0x13e0224040141020904]⟩,⟨2,0x241d00a8f187b084ab8,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040136020104]⟩,⟨2,0x1b3803d9b07d09ed784,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x3b06566e31e940a348,0x20110101100,[.raw 2 0x3fd775f 10 0x14402013a0139012b06]⟩,⟨2,0x39d07e1f099889ef870,0x10110201100,[.raw 2 0x3dd7f5f 10 0x144020135020b020106]⟩,⟨2,0x159aac512bf8041a59c,0x110101021001,[.raw 2 0x35ddf7d 19 0x140013e0130012e02240223020d013d020104]⟩,⟨2,0x1d923436fe97fbbe48,0x110110201100,[.raw 2 0x35d7f5f 10 0x144020b040135020104]⟩,⟨2,0xca88f9f7330261058,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b040144020104]⟩,⟨2,0x3050e8417217d2923fc,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201430141014006]⟩,⟨2,0x756c93c794acd188ac,0x10110201110,[.raw 2 0x3dd7f57 10 0x1440201040135020b04]⟩,⟨2,0x202caf531b9e02806c4,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x135020144020b020106]⟩,⟨2,0x1aa341953d09af2c6bc,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1410140013c06012d02]⟩,⟨2,0x30d69487bbab8d85b48,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x9240994e3c9de61a8,0x110012001111,[.raw 2 0x35f7f55 10 0x1410140012d06013c02]⟩,⟨2,0xcc00a67fa814a1e4fc,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13055.length) := [(0x44f5d04a70bbdea7610,13,64),(0x11c9f4b4c2088cf1f00,14,14),(0x71a249f2bc8081220b0,14,35),(0x558d51cc2c2b44758cc,14,45),(0x1089ac539d9db71b8d34,16,65),(0x55a5b290ddb4ba6fc30,17,64),(0x2b3ea875915eade3a38,18,65),(0x5604c98a69006d2c1c0,19,35),(0x41ca0ba4b469214874c,19,56),(0x159df79b6e67ace248c,25,56),(0x8c6fdca7f7e40ddee6c,25,64),(0x4f7d09adbdbc1eb420,26,35),(0x2d3a0371db43260256,29,39),(0x2b02f60eedd006e6f04,30,64),(0xb03f97e7cb313dde32e,34,46),(0xc7dbf5cf792ad44b3c,34,62),(0x1d1f94c74f19196ddc0,35,49),(0x10a79f95b3ff27757a7a,35,53),(0x1f8ad2e181faeb8ca3e,35,57),(0x150a829ff1e7319c3faa,35,61),(0x3c6facc5d9773ac3272a,35,63),(0x113870d9d43a3837e85a,35,64),(0x7de8442319b72593cec,35,66),(0x98f2a9eff949296cc,36,39),(0x2ee28b4b91b5ca1fff8c,36,56),(0x99666c1df9f145161f4c,36,62),(0xf221e405a402dcfb2e4,36,65),(0x446592561d8d2c51,39,39),(0x211e3c7fcd42382bb9,39,44),(0x14760676d85a7b214b1,39,49),(0x1785ebe96659c64afd,39,50),(0xa93721cc4dc715d563,39,56),(0x7479e11d321f37e72a,39,59),(0x96007a6cec87a4376e,39,60),(0xcc526bffb890e47824,39,64),(0x27a124844baffa1f15,39,67),(0xd97a0b9106b6a62379,39,68),(0x109b69d09a60ef4dda2,43,55),(0x4077fb9c12243a3b090,44,51),(0x78f40c47e32c3ac4d6e,44,56),(0x1d1f3202575c129d327c,45,56),(0x2d2b0796217de74b6a,45,64),(0x8fe0ec36aa0e841e197,46,46),(0x4361972959bf0565896,46,47),(0xa72e432bfc4cc3fe7b7,46,60),(0x40630454cf61747719f,46,62),(0xf127c20b1826b8519d1,46,64),(0x1247b033fa2b00d74813,46,65),(0x6c31e47b6725ff942c0,46,68),(0x18eefede2c22cc989f4,47,65),(0x1b9ae67106a04f1c3424,49,55),(0xda40d3f25ddbd462eb8,49,57),(0x43775bbe216c722dbc,49,66),(0x12d17f07d8b60576efa4,50,50),(0x1108c4814144ef42cab4,50,54),(0x63c827e601e063f67aa,50,57),(0x817fcd77e006ecc6862,50,58),(0x13ad57b0f85e80e1076c,50,61),(0xd9b579653bb8fe03988,50,62),(0x123ea13e7a4a428a2e24,51,55),(0x34d784b57cdb1a047fa,51,61),(0x2f04bed9ceacadf08314,51,62),(0x1929ab8411e1b753c5ce,51,65),(0x44266a7520615504530,53,55),(0x1e235861bffcd0f75674,53,56),(0x16982e38c2fbf50addda,53,61),(0x106fba3a4ab65091a026,53,62),(0xc0ba2674e3c1039ee62,55,65),(0xf95c3b62649ec925f74,56,57),(0x12fbbc9de64b7a0f3b78,57,57),(0x19951cb349d38a4a0198,57,64),(0x14f655cf57abc9697510,58,64),(0x24cb2a35b0a3f6ac0cc,60,60),(0xaa83953025c43033b86,64,65),(0xd5845a82586b1a78f7c,64,66),(0xafc313055b1428e33b4,68,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13055

namespace W113Vega13.C00.N13056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xbad62ad2e208e7ca4ef94,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x16b75b9540ded688cc0d98,0x1002100111100,[.raw 2 0x1fdf55f 14 0x1420140013d0138012b0a013202]⟩,⟨2,0x14d321d2cd50f2b33f3310,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1267c0d0e7cee0d6ae625c,0x120101010001,[.raw 2 0x37dddfd 10 0x13e0224040141020904]⟩,⟨2,0xf45ce5bde5604bdc1a974,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040136020104]⟩,⟨2,0xd6cff5db7ecfc31b1653a,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x682a58c7f6c832cf980b6,0x110101010002,[.raw 2 0x35dddff 12 0x13e02240401410140013106]⟩,⟨2,0x14b19ec3948a4922cef132,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x167e0881f4eab33f15d600,0x120100111100,[.raw 2 0x37df55f 8 0x142020404012b02]⟩,⟨2,0x20727ade92f66c0a345012,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13f0201420206020106]⟩,⟨2,0x8a2544895336db0acc47e,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1350201420207020106]⟩,⟨2,0x1e209ea33b8b80339c2bd8,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0x26e8220dc7886077b6feb6,0x1001010110002,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,0x31703558a1710acd9146ea,0x110110201100,[.raw 2 0x35d7f5f 10 0x1420207040135020104]⟩,⟨2,0x10dd7dacd9eeb54719c20,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1350201040142020704]⟩,⟨2,0x316a6aa625738ed71121e,0x1020110101100,[.raw 2 0x1fd775f 29 0xf420f410a3f0a3b053705330530052e0f2b1424081802102319013a02]⟩,⟨2,0x25e59c00cbe6ec291a520,0x121001010001,[.raw 2 0x377ddfd 30 0x13e027341283c32385a30192e022a01290a1e0a17141410100a0f01ff19]⟩,⟨2,0x1a206c687fb7c8351265d0,0x121001010011,[.raw 2 0x377ddf5 29 0x13a020f420f410a3f0a3b053705330530052e0f2b1424081802102319]⟩,⟨2,0x26d9cd85c6c70b0c5a606,0x101101210001,[.raw 2 0x375ddfd 26 0x464246402d3f2d2c012a0a1d081c081b1c190813018715014102]⟩,⟨2,0x2066bf84da3706694c0e4,0x101101011002,[.raw 2 0x375dd7f 12 0x140020141013e0131022408]⟩,⟨2,0xe90ab6b0187b85c4bbd30,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201410140013c06]⟩,⟨2,0xd3fdd21d1cd8332c5daa0,0x110210001111,[.raw 2 0x35f7f55 10 0x1390132013006013c02]⟩,⟨2,0x2e3d6c6cd38402e9e000,0x110101201110,[.raw 2 0x35ddf57 10 0x1420206020106013f02]⟩,⟨2,0x8503b93e6661d5fff34b2,0x110101201100,[.raw 2 0x35ddf5f 10 0x142020604013f020104]⟩,⟨2,0x12bbab13f9546367a783c0,0x120100101100,[.raw 2 0x37df75f 29 0x142020a410a3e053d0a300a2e0f2b0421041d081906180215060d2819]⟩,⟨2,0x28b552d6b286d5eed422e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c0201410140012d06]⟩,⟨2,0x11a6a1e4277d02f9f9f14e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1410140013c06012d02]⟩,⟨2,0x227643702f3ecb669001a,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13c0201390132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13056.length) := [(0x20c34053a463632a3f0c3e,13,55),(0x8cc07dac02d8c001253a1e,13,64),(0x281bc8cf10a8bb8081ced4,14,14),(0x13e1c5abc425b646acc04,14,31),(0x2681a4b99bec3acdf1054a,14,45),(0x427f181a94b3bf817c766c,14,46),(0x3ec7e6003997889b6a3510,14,50),(0x8fdd56d33f7de13d95858,14,55),(0x124bbef509cd75be88d52a,15,56),(0x3da154c83e78ff4d4355ee,15,66),(0x345742ce8a61cbaa2352d6,16,62),(0x809ced824321b8bf8b4a60,16,65),(0x789bf16d8e6c306de5f40,17,46),(0xc4ff7be34e4d8a0454ac6,17,56),(0xf5293abb73e2efc015006,17,64),(0x64fdbc7a9a1b4036cd3d84,18,56),(0x76adae0377efca8a868afc,19,56),(0x725d66fd2baa71530c9814,19,62),(0x5a59f42bbce05434df8654,22,55),(0x2ca0003a58815b9af5e7dc,22,57),(0x11c25293fee8b48ac1148,24,25),(0x60d143ecd9ce863c86b5b4,24,35),(0x3a6be7c5f4a0b1a61ad70,24,39),(0x4975ed1f40d23b936594e4,24,53),(0x158843ec6633fde5d5c12c,25,25),(0x62ca857cb193a87046e44c,25,60),(0x6ea8ce477be760b1de6ea6,26,57),(0x1d78c8dab67ab2dd720c4,26,65),(0xf21db5fd24b4d5238b1b0,27,66),(0x13f8753860984593e4551c,29,29),(0x2f1d54bc0d49b2eb667a8,29,39),(0x2e5b00c501978e3b814f0,29,44),(0x6756698abc306ffea2ab4,29,64),(0x480a79194ce2d960658dc8,30,43),(0x24265137f63d38779a2a34,30,56),(0x1492fc5cbb2dc79ae92c3a,30,60),(0xa822aa3e404db97b99c70,31,62),(0x87e86cae5612bd2ca5089c,32,36),(0xf782c80be8266ca4ab8d8,32,48),(0x9172ee312a446efdd459aa,32,64),(0x2abc178b182ffa9fb60a74,33,46),(0x39bf0fd5c67f4b0990458e,33,66),(0x2ff4b9819d93e939de2c,36,39),(0x9efc6905b2505ed2d4c40,38,56),(0x35e06a517b541b6b3f980,38,64),(0x1aff21acb6e44d1043e172,38,66),(0x634ff2ba567f0b1b98c4,39,39),(0xbfc38c708802d9ff76450,39,44),(0x81695297a68f0e8f8d245,39,48),(0x885602a54c297598c431,39,56),(0x603c8efe7185c2c850bed,39,61),(0xb4e3c8a841e170733ad84,40,55),(0x21ca7ce0fc3d4732a06ed,40,65),(0x2dde713ce5d8985ca514b,40,66),(0x8b2f5a63ba0e9d8fe3d4b,41,62),(0x122ae13cf4814e9017fe85,41,66),(0x8c1820de2bde13ad1cdc7,42,55),(0x7c2f9537817a86b7d8f8d,42,65),(0x5f9188510b3ec946d99f8,42,66),(0x34cc631f8a1fbf3f1aad25,45,48),(0xae1d59dea987a4d31d5422,46,46),(0x1fee8ae827091fff4eedb6,52,52),(0x679bb7f51673702f0a16e2,57,57),(0x63d7c06747f25964380e5e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13056

namespace W113Vega13.C00.N13060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1dc74b6a02c04aa272d674,0x120101010001,[.raw 2 0x37dddfd 14 0x13e02240401410140013c020308]⟩,⟨2,0x8e93ab9bad5e232ef5468,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,0x3ca15d83977d761ffbb4c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201420140013306]⟩,⟨2,0xecaa4fb47b44ba81f7768,0x110101000211,[.raw 2 0x35ddff5 10 0x1420140013306013602]⟩,⟨2,0xf43ee3ee15bc7412f1ba6,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f020143013b013006]⟩,⟨2,0xbaf606092bd352bcf76d2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1182b24451a42b04ee7100,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360201420140013306]⟩,⟨2,0x66a59de8d2e7c54662f30,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x933b0ef2fcfa4e2e3916e,0x111012000011,[.raw 2 0x3577ff5 10 0x13202013b0138013706]⟩,⟨2,0x73bf240867eeee733f8b2,0x110101010002,[.raw 2 0x35dddff 10 0x13e0224040131020304]⟩,⟨2,0x9bdaeb0089cb01042b5d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x14c362de6e40d780444880,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13f02013b01380132020308]⟩,⟨2,0x3f28b9077b8f2c5409ca4,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0x4095b0fb832976717df56,0x1101001011012,[.raw 2 0x177dd77 10 0x14302013f013b013006]⟩,⟨2,0x2da42ba41ab4f1cda549e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0xcc37f6e223e3f65cb53e4,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xa91a8543c633475426b18,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020304]⟩,⟨2,0x6a06a3d9517d460461a60,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0xaa143ee5266b2bade18a4,0x10110100102,[.raw 2 0x3dd77df 10 0x13f013b013006014302]⟩,⟨2,0x10142c7d259bd6de789f2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x51d469fa018aeed6e158c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0xa8305dccd63caef787834,0x1010010201110,[.raw 2 0x1df7f57 12 0x1400203040132012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13060.length) := [(0xab8f9b3f5226c95aed41f0,7,51),(0x88482083b21c681863b64,13,67),(0x446c080cf192c91cec836,14,48),(0x1cab44b8d71dd2e7cf107e,14,50),(0x3e5ace427a254290ddb96,14,64),(0xb9df7e1f53dd09cdc190a,16,64),(0xb54e96c6b86b190f2b766,18,62),(0x54929ac9e00eb08d2ea68,19,62),(0x5bac2bb273944cb733ee0,19,64),(0x156adeb21f5ad7b57987f0,21,50),(0xd6c23357e5af2080d20aa,22,64),(0x1953ef32f96ab5b8c149d4,24,34),(0x461cd26daa2849d2101fe,24,39),(0x834150cf7ccd0cbefd52,25,39),(0x3895eba9de839baa11a510,25,62),(0x12cc4f9da2caf4d3d02ad0,25,64),(0x129df290d4036c98a4122,28,46),(0x227e74ef0b51f4b9b01110,29,44),(0x304786052dcf9eba8c16d6,29,46),(0x362846edb52952cd3089c,30,39),(0x13bdcd68705007754bdf86,30,62),(0x6b92e2b031a87cb83278,32,39),(0x2ac30e053eb1cd7b0df68,32,46),(0x21cf3f4b18c4cbec944db2,33,64),(0x27646493828dadd776106,34,40),(0x25c739f82d78b5315576b0,34,52),(0xaea7ca3df495cbb2c0b8b0,34,55),(0x978926def3975133bf7224,34,57),(0x2f7fbfb4511e1dbe36b456,34,63),(0xc4d1479860356e18e55a,35,39),(0x17129fa33275741d7ec534,35,47),(0x96a9072aaa6cedef617f5e,35,57),(0x8039b4b3c0845a9e12da44,35,60),(0x144b41002247e4f96513d0a,35,63),(0x87ca41a330ae45d14220c,36,46),(0xb5fc9b48b32f6f9b465738,36,62),(0x15396877f53c42be4cccd,39,48),(0x1dd30e592c8b1c5208259,39,56),(0xf48dd8d3b694b5b07a5e,39,60),(0x325941a65bbe6f2bf33ff,39,64),(0x425912f5e988eacb39d87,42,64),(0x54dba6231e240406be61b7,43,50),(0x4eeefb53d29b6b30c85cd5,44,47),(0x28efcd26dd6d3860b8ce0b,44,59),(0x8e1a6cc217cf2bcbae373c,44,66),(0x9b64b195d4c92957ac63a2,45,51),(0x60786551d5d671372d497c,45,67),(0x1cc4515452bd492adfc05f,46,46),(0x4740db406ad6185f3c76a0,46,47),(0xa68a621c169e196737279e,46,51),(0x12d3711da7efc4a3b95a86,46,53),(0x4da042e7b4c6d6a623f265,46,56),(0x63a67c2dc4426b8649b5d6,47,55),(0x751c0b4f30540065cf3f52,47,61),(0x8c1de0ead75579c0f596a,48,55),(0x5b6b36c22d353b6d1a903a,49,61),(0x11f84e805fcd4054ab364c,50,51),(0x3b6be870a5ff8d7ceb7e2c,50,53),(0x4e61e87d073606915125f3,51,61),(0x350b26a61a03b1715e0810,51,65),(0xf3f8a95a20e496e7f252a,53,66),(0x2e8cd594a7baafc7a1dc5a,56,57),(0x18b925c42002a5483d732e,56,63),(0x67483b090e62afbcc39dd7,56,64),(0x47271cb35b3aeb2f62d835,57,57),(0xdfd138c69c3c9e6ebf725,57,67),(0x3e2b3c9490eaeadb5fabb9,60,60),(0x2a3f74111d61c9b1893ddc,61,66),(0x47d2e0f471d790431d8dc5,63,67),(0x8acb7ac9af3bff3ce43ecf,67,67)]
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
theorem conclusion : AffineWireTree.Solves t13060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13060

namespace W113Vega13.C00.N13061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x209e7d41079c696375ca92,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,0x5f69ce47e7646fe6915e,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0x10e3f70e2e3dd08f5d2b26,0x120101010001,[.raw 2 0x37dddfd 14 0x13e02240401410140013c020308]⟩,⟨2,0x602c93c97c60ebb94d4,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1430139013801370207020b013202]⟩,⟨2,0xcb66b6ddde27155daaff4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x186f10fa605db639737a3c,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0xeb0f2cf01ba8d5c25e1fe,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13502014301380132020b02030a]⟩,⟨2,0x1304905de457daea467050,0x10110201100,[.raw 2 0x3dd7f5f 14 0x143020304013801350132020b08]⟩,⟨2,0x12c9727dff561a7ec1238,0x20110101100,[.raw 2 0x3fd775f 12 0x143020304013a0139012b06]⟩,⟨2,0x934c9d96f644b086d900c,0x10210100100,[.raw 2 0x3df77df 12 0x1430201420139012b020308]⟩,⟨2,0x120993ae683de77abf61e,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0x26f95209420e9659b42c,0x1001010120100,[.raw 2 0x1f777df 12 0x13d0201420130012e022308]⟩,⟨2,0x328829f79e7fdfc16cd34,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x1628b0ded2cc4607b48b4,0x110110201110,[.raw 2 0x35d7f57 14 0x14301380132020b02030a013502]⟩,⟨2,0x6c821c40924405c1d6790,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0xe5dbed5ef3f50972ccd2,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x2469be9886146b6c8a8a8,0x101101210001,[.raw 2 0x375ddfd 27 0xf431442053e0534053205310a2c0a23021c081223150140020304]⟩,⟨2,0xf22f7e9970a080acfd994,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x36249d2d83f9742e8434c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x2fda5c5baa0f6c131eaa6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13061.length) := [(0x2de7b701ee67d343d4ac70,3,16),(0x23563aded6257fc9f6360,3,39),(0x4c2a57d6894e1dd3662e8a,3,46),(0x1077582f90d028186789aea,3,55),(0x58473cdac8c421ebe61da0,3,67),(0x7b4c1a5108e246fd05430,14,14),(0x5f7e1e33d5d95038d84ca,14,65),(0x3525e98992e3ba813d1cee,18,62),(0x4e627fa265fb9e6db72a,23,39),(0x7025861daeaac7d088c,24,39),(0xae2799e2f9bbec1bdafe,30,39),(0x713394cbc3031ec1a47288,35,49),(0x544dba47471ae84d5296b8,35,53),(0x106b3d3afb041a3a5330c24,35,55),(0x1271599ca896ee25ed5464a,35,57),(0x64a67556b3f8146068f27a,35,60),(0x118999e1d1fb2c73f8f4d18,35,63),(0xfaa4a02d455aaf0b20ce9e,35,66),(0x11e46a04618bd60350e8fb4,36,56),(0x28dc0b27cef198ab3e37cd8,36,62),(0x235cfaae6edb25683e532c,36,64),(0x3538f7465ec4be06e234,39,39),(0x61e2c02b4bb71c01e7b0d,39,44),(0x617799e24b3a3a3f78042,39,47),(0x453ae4c1b12b4b1ec952e,39,48),(0x21ab193c7c96151a234ce,39,49),(0x2cb0bd7d2c93682b1669b,39,51),(0x6bdd838087f973a8f687,39,53),(0x1ff4c6cbdb83b382b5d8d,39,56),(0x74392a1e867ac866acb09,39,66),(0x63f4aca6863cf5c1ec682,43,55),(0x20542be392f00cbd44b99,43,64),(0x23a1b6fc34a6c5d44c1db7,44,66),(0xaa6ab6fcc72ba26d6880,45,45),(0x43a41b7b746d40d8ce58cd,45,51),(0x45959c987374cae73e64d0,45,65),(0x143af301769d80ead24f52,45,66),(0x5230ce33fe9cc11b043d80,46,46),(0x47399570c1560f64a59c06,46,47),(0xc12c965baf8ea3abb9d67,46,48),(0x29d47eac2cc8b87d70f60d,46,51),(0x21952e7805c99221b7cd59,46,62),(0x43772bbc395717a9cea7db,46,64),(0x3718123e3c4b24fe3be3b4,46,67),(0x116155502e3f9b90767b48,47,62),(0x91d1b92a47e9c1f8018618,49,55),(0x3f0f469f1d484219d63a90,49,56),(0x617535eb8e5d8e8284baee,49,57),(0x64764047dc875654be4585,50,56),(0xa23cad5b0a21972f59e172,50,61),(0x709945d4e26a30959c6da5,50,62),(0x566d128efdf2539207a6a3,50,65),(0xcb7630a2b99b7fd5ba7d53,51,55),(0xda1dc047a04ecc36d1d313,51,56),(0xabb41dfc5219c6d08018d,51,61),(0x167e3e8f7cc55111252ad33,51,62),(0x7f04c0e41938dc350dcacd,51,64),(0x28c95f29a2ad6f5ac4f277,51,65),(0x4eb653e4d99534cab0e67b,53,55),(0x7cc81c8be447ccee39d85f,53,56),(0x6ca8a0aa8656e384a1ae64,53,61),(0x3100f2a35f8164ce1ff0a,53,66),(0x3f98299c6c19b1d99890af,55,56),(0xcf46793e12f74d06e063fe,55,66),(0xfaf160aa1d499ed2488a8a,56,57),(0x11ce34fc634da01cff4e7e0,56,66),(0x5613f4453f0a199cc06839,57,57),(0x1dea125529485ff24e807b,57,65),(0x2cae5cc3418edd39ee821b,60,62),(0xc765dde6885fa7d25fe7b4,62,66),(0x4deb313aacbbfcce78ab3f,66,66),(0x40858a42756e4751e33b54,67,67)]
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
theorem conclusion : AffineWireTree.Solves t13061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13061

namespace W113Vega13.C00.N13063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x24c000a7b4ce4db9732a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x2bbeab3b7dd99e00af0c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2ab0f5e90b4be79e935fc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x18e339dad2aa86e79a2d0,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1006356f50253f27641d6,0x1000120111100,[.raw 2 0x1fdf55f 29 0x54305420539053805370530052d052c142402190618020f1e19013202]⟩,⟨2,0x213798e651c5fae509928,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02013a0224020306]⟩,⟨2,0x148772d709b2fd144201e,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0x1581394b34d5174f02252,0x1001020111000,[.raw 2 0x1f7f57f 21 0x143021930052d192c01290a240a1f021b0a0e3c11]⟩,⟨2,0x31cd4457789ab0c89a0e8,0x1001010121000,[.raw 2 0x1f7777f 33 0x1430201af4001af3f02933d01af2c0b2a042902de2403d621018c1d460e08b315]⟩,⟨2,0x507a41eca38418d1bfa8a,0x1001010211000,[.raw 2 0x1f77d7f 19 0x143020f3b0a30052d0a23022102160613140f]⟩,⟨2,0x61c5bdcb3a27f44b50a26,0x120101010001,[.raw 2 0x37dddfd 29 0x13e02240405430a420540143a05380a3605300127021a061604142d17]⟩,⟨2,0xc7c36cf8c5abc11baed0,0x110110201100,[.raw 2 0x35d7f5f 16 0x143013b0130020b0801380135013206]⟩,⟨2,0xcfeb7f1b47fb359fb2d4,0x110110201110,[.raw 2 0x35d7f57 21 0x54305410530052c0a22041e021d04101411013502]⟩,⟨2,0x345cb1fe6bc9c592c9ca6,0x1020010101100,[.raw 2 0x1ff775f 22 0x14202012a01290128012701261421461d141a01af11]⟩,⟨2,0x283371048fb49731716f0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0x1b18a4be89078c547442,0x10110201110,[.raw 2 0x3dd7f57 16 0x143013b0138013201300a0135020b04]⟩,⟨2,0x172a990f0caa4b9f0f98e,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0xe85a05cf8b66d994d9a8,0x101101210001,[.raw 2 0x375ddfd 14 0x132012f012c0601420138013206]⟩,⟨2,0x7c34bcf399de1337725a,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502054305410530052c0a22041e021d04101411]⟩,⟨2,0x49beca64f8181effa756,0x1100200111100,[.raw 2 0x17ff55f 10 0x13902013c0132013006]⟩,⟨2,0xc7a6e00cc7dca7a9cbe2,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1310232430a3b053819330f2e32243c230420081e121d3715]⟩,⟨2,0x15ec9fd89d83249849b58,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x1b945fdd8a43b04a561de,0x1010010201100,[.raw 2 0x1df7f5f 12 0x1420201380232012f012c08]⟩,⟨2,0xa6a4e5ab805e0cb84a62,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0xfcc38264fe9fb0d17b0c,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013c020b04]⟩,⟨2,0xfa32d1336b78695481be,0x10210001111,[.raw 2 0x3df7f55 8 0x13002013c020b04]⟩,⟨2,0x780d5998e4c90580b440,0x1001010201101,[.raw 2 0x1f77f5d 31 0x14301330131060a430540053b0a380a32052e052c14241423021e081d1417]⟩,⟨2,0x1407dc0df39d63c767392,0x1101001110002,[.raw 2 0x177d5ff 8 0x135020b04013002]⟩,⟨2,0x3aaef92de93c0f2acc78,0x110101210010,[.raw 2 0x35dddf7 31 0xa430540053b0a380a32052e052c14241423021e081d141701430133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13063.length) := [(0x279194be1d93301e62b0,14,19),(0x8e434f7b0aecb36cc018,14,22),(0x91853928e498b462a5430,14,65),(0x22e3b43f48d934d2a14dc,15,51),(0xb1a26142acb0ea8510ee4,15,56),(0xeccf295bb8a80b1b911e,15,65),(0x90b6df4a50d1e28b411ca,16,65),(0x2f3fd11bc5306490c38d4,17,19),(0xdf43851b088e3f17aaae,17,44),(0x37eb440142febd8794a22,17,57),(0x2f1baf86feec88bf668fa,18,44),(0xa92984ad9ace5a5060c5c,18,64),(0x3164576fd3133e2b35a46,19,57),(0xe2fdd1ac6b9945f9e10c,19,62),(0x85e92706f79ee6b69cdda,20,64),(0x105d18ccf99a23d13f4a4,22,45),(0x39181282c942496c2de0e,22,64),(0x2c47d82cdbbc9cc7742aa,22,66),(0x677530f37914ee7af3f8c,24,35),(0xadd3cffb684244b36340,24,39),(0x229c50dad945dae7d4b2c,24,44),(0x93df55b5cebe6fb125f26,24,59),(0x7f001802d49224099e448,25,49),(0x2e80a5fc9f84b9fefcc78,25,53),(0xcda7aae438173b9506ca,25,55),(0x14b3ebf144955fe73fd38,25,67),(0x1d61a48e157ca303c2abc,26,49),(0x2cc859c01bae1c9132da,27,39),(0x4dfb48e962567d7073808,29,29),(0xa890d86872203e12898de,29,44),(0xe448c1cff1d2106d973a,30,51),(0x2332852f8a84065ecf8a0,31,31),(0x5cc0f25c69088d3fb514,31,39),(0x6edf0cb727e95b5baf2ec,31,65),(0x1d165ffb07376020266ae,32,51),(0x5d353e5787e66281af40e,33,46),(0x4a1e5dfea468f7e9d05f8,33,51),(0x6b0053414b81b1309926,35,42),(0x6ce5ec2aa4ac9e573650,36,39),(0x588dc68324966f3638c3,38,51),(0x56bd66196874c64ec082,39,44),(0xdb62c313bc6925c6687,39,45),(0x4f2af67907d3eb6e88c1,39,46),(0x5b509fa072f690481418,39,48),(0x1034c61711a4df4861909,39,59),(0xdec73f18773ff3e5a454,39,60),(0xb24137ae95dd69ca1c6c,39,64),(0x136510281e8083b978b68,40,51),(0x47ef894e70fe85cf003b,40,56),(0x2fbffb6f3f5363244e15,40,62),(0x2e1b7ce3276c96c4b03c7,40,67),(0xbca7f3420ab53649f94a,41,51),(0x89d9326d2093ca6cd3c,41,56),(0x78db29ad7a042757e2e0,41,62),(0x745c015772321e8f8a2c,41,67),(0x190573abd96efc277a9a,42,45),(0x54ce4112bce8a3cd07a7,42,49),(0x8d0d013269e2e231436b,42,50),(0xaf14ac51c28f864c217a,42,62),(0xce2ea9daa420735cb8ef,42,64),(0x13e63494a6d3074217d28,42,67),(0xb374d0e1edbd1baf8a5a6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13063

namespace W113Vega13.C00.N13065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1d402eedacba4603360100148,0x110101000211,[.raw 2 0x35ddff5 6 0x14302013602]⟩,⟨2,0x3ee577fdfecc247320435c66,0x1001010110002,[.raw 2 0x1f775ff 8 0x13f020143020304]⟩,⟨2,0x316d84ac2041b14de050953d8,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13f02013b0203020106]⟩,⟨2,0x13ae1ec333a05dd68c238934a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602014302]⟩,⟨2,0x2060e4fad1dfcd393c956e9fc,0x120101010001,[.raw 2 0x37dddfd 14 0x13e02240401410140013c020308]⟩,⟨2,0x15a8a665b9c8ffc4f715c2f24,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040136020104]⟩,⟨2,0x38493b49443b6d40939fdb4a,0x2101001010011,[.raw 2 0x377ddf5 35 0x144020af84202c53b7d3804a630642f02c52e162a1228089a2402841801aa1412c717]⟩,⟨2,0x5946a8de4b7c9287c0a104c2,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1390135013006013202]⟩,⟨2,0x1c06283fa2e743fa2503ea57c,0x1101001010012,[.raw 2 0x177ddf7 10 0x14402013b0134013006]⟩,⟨2,0x43314c92f9019038855be108,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x80fea5a8233f0f93631a12f2,0x111011000021,[.raw 2 0x3575ffd 6 0x13202013802]⟩,⟨2,0xa0748e44d27570183541a986,0x10112101100,[.raw 2 0x3dd775f 16 0x142013c01320130012c02030c014402]⟩,⟨2,0x6da1bcd7d3c2acccb2401a62,0x1020110101100,[.raw 2 0x1fd775f 35 0xaf84202c53b7d3804a630642f02c52e162a1228089a2402841801aa1412c717013a02]⟩,⟨2,0x733d7c603b53c183af370d96,0x1001010100112,[.raw 2 0x1f777d7 10 0x13102013e0224020306]⟩,⟨2,0xea8afaec9f5b1cc8d53a2628,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0xa01e1f2b8152d39d7c9b080,0x2110010001111,[.raw 2 0x35f7f55 12 0x14401420141022408013c02]⟩,⟨2,0x8934fc18021f9b84050bccaa,0x1010010001112,[.raw 2 0x1df7f57 14 0x14401420130060132012f012c06]⟩,⟨2,0x5dc4a67b6e446ad676b53944,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x1eb1fcadf065897878c87c24,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020304]⟩,⟨2,0x4da406a81f256a99f383ca48,0x2010010001111,[.raw 2 0x3df7f55 12 0x1440142013006013c020b04]⟩,⟨2,0x8b4d704840eef89c3d73fc38,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020141022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13065.length) := [(0x4ff0232327cfd3a06ac5ab0,1,42),(0xb26927a8d0c114034d969c3a,3,38),(0x5cc2acf408acd145072383c6e,13,51),(0x14dfa004f91ca56b436d134f0,13,68),(0x1a7848b3e7537e5dc8fbce33c,14,48),(0x14a2216fb47af3e70d081e3fe,14,56),(0x1d1d60382452892556028c398,15,47),(0x496a62199a9bb80f757c9abe,15,51),(0x1764664081aeba18aaf2c0dd8,15,57),(0x703b6d18b0088ed705934a68,16,26),(0x53790deb416292e1c772bb4,16,68),(0xeea2d9a7a9652989bff921b4,17,56),(0x16d7d098e1cfa23d72fe2f1e8,18,25),(0x119ed41c9ec5b250bc035fc90,18,61),(0x244630f225332210c47348e9a,18,64),(0x49fe708d85191bafc9f0dfbf0,20,66),(0x20a84bb2a8d62e8c9b507a520,22,55),(0x979a31ef7df6a7752d2b6558,22,66),(0x11882c855af7c217fa657caba,23,62),(0x319dc284932299683f1e1a88,23,66),(0x3b20efeceb8ab6b9d6b2ce60,24,24),(0x58d7838ecaeda4c267a37352,24,39),(0x1296db01b8126b8b660d965ae,24,47),(0x1a6ee9cd4c00b539a08018a32,24,59),(0x3cc16bc4cd75a779de9946676,24,60),(0x25d6c022450a6dbc0bdb32ef8,25,34),(0x1f75dc8d9b87cca3795c4c2c,25,39),(0x3f449069a2e22edf7e269550,25,65),(0x4c25837f4dad40d24cbd8896e,26,49),(0xcdd6991327e1411f248a8ca0,26,57),(0xa6ec96b53fdee777c16eaba8,26,66),(0x2938fbbc846dbab4556f6122,26,68),(0x184959f78684143feb7f329e8,28,55),(0x1867f6bf6cb4e62f9025d4bc,29,29),(0x2db0d2a5df6e4e61eb21d2a4,29,39),(0x1892554b90cf30046f82afd94,29,46),(0x6e3fed216786ea3f4e3ba3a8a,29,60),(0x636c80cc26fcf3ab91fe6738,30,39),(0xdd1184e3163af9f5a69164a8,30,44),(0x32c8506a91e944a450a98edaa,30,51),(0x1d1c5f18578ecc6dbf72b0cc2,31,50),(0x65622caf103489085c42937c,31,62),(0x21a3c9873fbd4f1d6e7035148,31,66),(0x224dee6cd627284ec06383bd6,32,44),(0x1af80523780aba6448be3643c,33,46),(0x1078e62494f4d10405b8bda82,34,38),(0x9faaaa3126b0ed43e3465b6,34,40),(0x15e7ff620be1ebb5a21641cc,36,38),(0x13fec6074793c0206513788c,38,47),(0x31b32395a7f5f57661b3ae35,38,48),(0xa0306a07abc2282442fbbf,38,56),(0x363ea558cb5125ca110cc58,39,39),(0x2b96dec4e80b16492e846b65,39,44),(0x1c74a920ce3ad6789f833865,39,48),(0x4c380b67578ecb82b3604fd,39,55),(0x639700a75a3fd969fbfaf86d,39,56),(0x22da490bbc177585a3a22952,39,60),(0x14c7cff8a9d2e82f2db77f5d,39,61),(0x725eff47a0201e3afbab8d8,40,48),(0x370210d418ecb6d5deddd847,40,52),(0x6b06115e6c158d1e5e002bb8,41,62),(0x24a7fac8c8a71c33398b5159,41,68),(0x9bb3d26a1b0dc9ff9cffc2d6,42,50),(0x1fc5f639b0cfaab160b1c405,42,55),(0x77f2a2b08f9afa5aecdf887c,42,64),(0x3fb8a147229fa7a88148e9cc,42,66),(0xd95cf30931338d34ac919a3c,44,44),(0x598413c1d93d14ab27e3442ca,46,51),(0x1d882e049f4f1238e9ccbb630,56,57),(0x318866bcdd7b81a9d88e67958,57,57),(0x97bbcb5a869d197cf6016f2e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13065

namespace W113Vega13.C00.N13066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1f7372284f0b27e5686c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1b15223a615dc8b56648,0x110101000112,[.raw 2 0x35ddfd7 6 0x14302013402]⟩,⟨2,0x23ae96d009193db574c4,0x110101000211,[.raw 2 0x35ddff5 6 0x14302013602]⟩,⟨2,0x23e9b8aee5363672dc8,0x110101020001,[.raw 2 0x35ddffd 10 0x13e0224040136020104]⟩,⟨2,0x114cb3467e650083f9ec,0x110101021001,[.raw 2 0x35ddf7d 12 0x13e0224020306013d020104]⟩,⟨2,0x461ec5afe51c1b26f13c,0x1001010110002,[.raw 2 0x1f775ff 8 0x13f020143020304]⟩,⟨2,0xab8b99d1189e8f9ebd24,0x10110201100,[.raw 2 0x3dd7f5f 10 0x144020135020b020106]⟩,⟨2,0x2ee405d6ab49282efc50,0x10110201110,[.raw 2 0x3dd7f57 10 0x1440201040135020b04]⟩,⟨2,0x7acde97ed42267162984,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x398238554c680971af14,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,0xbd449e40cd906163ee58,0x120101010001,[.raw 2 0x37dddfd 14 0x13e02240401410140013c020308]⟩,⟨2,0x2edc07746fd4f199bc74,0x110110201110,[.raw 2 0x35d7f57 10 0x144020b020106013502]⟩,⟨2,0xb76f37b8c0b5109f194,0x1001010120110,[.raw 2 0x1f777d7 12 0x13d020104013e0224020306]⟩,⟨2,0x194efe1e508361474d84,0x110101001112,[.raw 2 0x35ddf57 8 0x143020304013f02]⟩,⟨2,0xa5730f1744d3278eae8,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x135020144020b020106]⟩,⟨2,0x455d057658db94bb6c0,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02013a0224020306]⟩,⟨2,0x638328c8895d90dd9204,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x10fd8c1db60993f29f80,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0xc3beaf6498e729cc1c4,0x110210001111,[.raw 2 0x35f7f55 8 0x141022404013c02]⟩,⟨2,0x2928ccff6f4ab0bd7f1c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x470512927a4fa5c3a68,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020304]⟩,⟨2,0x58e9523f4d928e72dbd8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13066.length) := [(0xf0da2fc1aba23bacdf0,3,16),(0x6ad7fababd5f4602a3a4,3,40),(0x4ccc30f6608f9f102c030,3,46),(0x9a7580afb49578314ec8,3,55),(0x28d1dd5163413b7ff9ed8,3,57),(0xfc04ba7552451feebd5c,11,65),(0xa8fc3c751d16e5f9950,14,14),(0x2424796969a2c3784754,14,55),(0x9bd5aacb40b09b15a30,14,65),(0x8fc0f97e36603dbe11c,14,66),(0x746b304bb7f92de3ed30,16,56),(0xc6c9d773590102159d9c,16,66),(0xf4dee0cc9309425a8538,18,35),(0x433b8e250ed758d380a4,18,62),(0x67c667fd446f555ef8,19,39),(0x62461aee1bceb58880,20,39),(0x48e70749733bdb5bb58,22,39),(0x10ce7ab180b7450737840,24,66),(0x40f41cea599dba665e8,25,39),(0xf52f7b4513a8e1d8b98,29,46),(0x1344ab70815ef6c8220ac,29,68),(0x4ccf4b2402a16609724,30,39),(0x2252c6a6cf01826477f3a,31,56),(0x969242be04e8e7527098,31,66),(0x78a6891be60d1afab8a,32,39),(0x6f74f47e0d21cd6ec50,34,39),(0x4d88c8d923a97dd4ca340,35,49),(0x63cda5652637ef8d98b18,35,55),(0x6177f6f0f5231c214ed24,35,57),(0x54a5cb9e34570c55fc804,35,63),(0x780fdef76ee747b66f6e6,36,56),(0x14b070b01e60f86d854d80,36,62),(0x14c0b781ab6f87f772,39,39),(0x1520a0672094500e159,39,42),(0x235d502bba9b47057bb8,39,49),(0x4fb185b8347cc48c95b,39,56),(0x3e83582e88b869b68df,39,59),(0xed6578007cd8d34c082,39,68),(0x46d13535f58fba08a3a,40,66),(0xace28b63d916b51af382,44,51),(0x1386618d3274aef78fa18,44,53),(0x169958b1754aaf08ae16a,45,45),(0xa2b52d80ff2fe933d7a8,45,51),(0x4dbb358d724a1ab572c1a,45,65),(0x1dbac7c978ee9200a6a0a,46,46),(0x1f754d024227df66503be,46,51),(0x4e86aa9a153210de6702a,48,66),(0x402b2b49eb1a0f04c44b6,49,55),(0xc902537610e6f07b9ad5,49,56),(0x2237abb1714d13f0d8026,49,57),(0x7e9adb9a7442828f299c,50,55),(0x3ee76fcb51a265b59ba8,50,58),(0xe46bac6b4a1b5250fad0,50,64),(0x16ff23457abbee7a9ce64,50,65),(0x1f297d11b9a432388a12,50,66),(0x43289ce537727f466024,51,55),(0x10911bf9ce9f63a69f838,53,55),(0x5e5d812b2a20420666bc,53,57),(0x305540f72abca844d71e,53,61),(0xa2eb8976cfc2fe6f533b,56,56),(0x322ac20330df598a5f468,56,57),(0x128201e56ee431f0b6d87,56,67),(0x194be800582adb123f684,57,57),(0x27ac7330e60be993bb30,63,66),(0x2e6ee5e1b30532d1e4cc,64,64),(0xd8b2547b804896a4550,65,65),(0x1fc328a6fe903b89e0dc,65,66),(0x886db2943989c56ef7e2,66,66),(0x3078688aa629e79e0f9e6,66,68),(0xa662f76c5b6281e02afc,68,68)]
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
theorem conclusion : AffineWireTree.Solves t13066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13066

namespace W113Vega13.C00.N13067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,23806,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x35818,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,28578,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,31448,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,3366,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,37511,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d0224040132020304]⟩,⟨2,8293,0x1000102111100,[.raw 2 0x1fdf55f 31 0x284132381e3719360a3523330530052d0f2c01270221062004155a1b013202]⟩,⟨2,60691,0x1001010121110,[.raw 2 0x1f77757 12 0x1380136013206013e022404]⟩,⟨2,17258,0x120101010001,[.raw 2 0x37dddfd 12 0x13e02240401400209020306]⟩,⟨2,14791,0x120101011001,[.raw 2 0x37ddd7d 12 0x13e02240203060140020904]⟩,⟨2,0x26266,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,2421,0x111012000011,[.raw 2 0x3577ff5 31 0x13202284132381e3719360a3523330530052d0f2c01270221062004155a1b]⟩,⟨2,10915,0x1000102110100,[.raw 2 0x1fdf5df 10 0x1410202040132020304]⟩,⟨2,82197,0x1001010101112,[.raw 2 0x1f77757 10 0x131020304013e022404]⟩,⟨2,84705,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,11533,0x121101010001,[.raw 2 0x375ddfd 36 0x1af4101af3f05ee3e048d33092a1028142103fe1d461b01e618460f0eba170140020304]⟩,⟨2,33892,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060140020304]⟩,⟨2,5350,0x101101211001,[.raw 2 0x375dd7d 12 0x132012f012c020308014002]⟩,⟨2,7970,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x1fac0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,30122,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13067.length) := [(15751,0,0),(32697,0,1),(32900,0,2),(32556,0,3),(31298,0,4),(33327,0,5),(32875,0,6),(33351,0,7),(31568,0,8),(33100,0,9),(32027,0,10),(31678,0,11),(33454,0,12),(15863,1,1),(31995,1,2),(32364,1,3),(32501,1,4),(32724,1,5),(31923,1,6),(32632,1,7),(31980,1,8),(31889,1,9),(33170,1,10),(32703,1,11),(32825,1,12),(0x1844b3,1,49),(0xe09b5,1,55),(0x1d8fc7,1,57),(15948,2,2),(32458,2,3),(32884,2,4),(32009,2,5),(32108,2,6),(32287,2,7),(32617,2,8),(31888,2,9),(33157,2,10),(32602,2,11),(32250,2,12),(16127,3,3),(32553,3,4),(32616,3,5),(32384,3,6),(32345,3,7),(32300,3,8),(32523,3,9),(32286,3,10),(32774,3,11),(0x2f6ed5,3,12),(42563,3,18),(0x6d8d5,3,24),(86970,3,38),(0x1ec966,3,55),(0x7c79d,3,62),(15368,4,4),(33703,4,5),(32817,4,6),(33931,4,7),(31004,4,8),(33106,4,9),(32241,4,10),(31398,4,11),(33798,4,12),(15418,5,5),(32384,5,6),(31296,5,7),(33989,5,8),(31884,5,9),(32822,5,10),(32743,5,11),(31146,5,12),(16009,6,6),(32287,6,7),(32552,6,8),(31915,6,9),(32955,6,10),(32942,6,11),(32305,6,12),(15528,7,7),(33950,7,8),(32047,7,9),(32364,7,10),(33359,7,11),(31025,7,12),(15625,8,8),(33085,8,9),(32068,8,10),(31865,8,11),(33087,8,12),(15792,9,9),(33323,9,10),(32898,9,11),(31926,9,12),(15704,10,10),(32401,10,11),(32717,10,12),(15589,11,11),(33312,11,12),(0x1dac1c,11,35),(70290,11,39),(0x27df3,11,44),(0x4aa4b,11,53),(0x4c398,11,56),(0x1aa924,11,58),(0x24b267,11,62),(16061,12,12),(0x551ba,13,65),(0x6577a,14,50),(0x5fac8,16,34),(25049,16,35),(612,16,39),(30736,16,44),(0x27287,16,56),(98389,17,65),(34102,18,55),(0x87972,20,65),(0x55ad3,22,50),(0xb325a,24,34),(2679,24,39),(0x4d856,24,65),(98754,29,55),(0x3c74d,29,64),(0x95600,29,65),(82997,30,34),(76564,32,50),(93315,34,34),(1122,34,39),(0x228a66,34,46),(0x5c055,35,36),(0x2e5e97,35,47),(0x12b6b1,35,49),(0xa430e,35,51),(0x173861,35,65),(72275,36,39),(13781,39,44),(5469,39,57),(36396,44,49),(0x3bec1,45,57),(24788,46,46),(0xa094f,46,51),(0x60bfc,46,65),(0x86555,47,62),(0x1a6fd,47,65),(0x3aec8,48,57),(0x199db3,49,54),(0x4c032,49,61),(0x35c5b,49,62),(0x1d3052,50,58),(0xe8662,51,62),(0x1054c1,51,64),(0x5c6ae,53,57),(0x1c18c,53,65),(0x84442,54,65),(0xd9bd9,55,57),(0x94220,56,57),(0x1a3e57,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1178,![9,14,3,0,10,-14,3,-18,-26,-6,8,5,40]),(767,![9,-40,-26,0,-5,12,-26,19,-13,-30,40,4,9]),(1208,![29,0,-10,0,40,-35,-10,-36,35,-21,12,25,-30]),(387,![7,-11,9,-19,10,29,-11,-7,-17,7,-20,40,-5])]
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
theorem conclusion : AffineWireTree.Solves t13067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13067

namespace W113Vega13.C00.N13068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12c4f70754e7f068c2c,0x110101020001,[.raw 2 0x35ddffd 12 0x13e02240401380136013206]⟩,⟨2,0x1661cf69b7bdf802d662,0x120101010001,[.raw 2 0x37dddfd 14 0x13e022404013f0136012b022208]⟩,⟨2,0x1a9c8ebf9a423731696,0x110101000112,[.raw 2 0x35ddfd7 12 0x13f013e0131022408013402]⟩,⟨2,0x235d68909a1da117840,0x110101000211,[.raw 2 0x35ddff5 12 0x13f013e0131022408013602]⟩,⟨2,0x2e5c38acce7ada84096,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1ab2472a3f016a118b2,0x1001010111200,[.raw 2 0x1f7757f 12 0x13602013f013e0131022408]⟩,⟨2,0x59aff3768ff278571cc,0x110101010002,[.raw 2 0x35dddff 12 0x13e022404013f0134013106]⟩,⟨2,0x24c38edf1db31079804,0x1001010111002,[.raw 2 0x1f7757f 12 0x13402013f013e0131022408]⟩,⟨2,0x424fde52d31b9667860,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13f013d01350130012e02220c013202]⟩,⟨2,0xd6fc73864d28a115632,0x110110201110,[.raw 2 0x35d7f57 10 0x13f0222020706013502]⟩,⟨2,0x428b56e8cb344eec524,0x110112001110,[.raw 2 0x35d7f57 8 0x13f020704013502]⟩,⟨2,0x43fd87611001074f772,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013f02]⟩,⟨2,0x433e97ba5db76ccef86,0x1001012110001,[.raw 2 0x1f775fd 27 0xf3d053b0a370f35053105300a2d052c01280a1902173717013f02]⟩,⟨2,0xb4884e6755a9020d00e,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13402013f013d0132022408]⟩,⟨2,0x36fcf0dcb8fd948bc78,0x110102001110,[.raw 2 0x35dff57 27 0x13f020f3d053b0a370f35053105300a2d052c01280a1902173717]⟩,⟨2,0x1c45db77c18045e7116,0x110101002110,[.raw 2 0x35ddfd7 6 0x13f02013402]⟩,⟨2,0xb9a783cfefa0b054cd8,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x3fd742382605c1d4a1e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13f013d012f06012d02]⟩,⟨2,0x3471a62128445d0b150,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013f0222020706]⟩,⟨2,0x320d75be1e473eb872e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c02013f0134012d06]⟩,⟨2,0x14ff9e1ace72f73b560,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13f013c013406012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13068.length) := [(0x85dc5308bbceb0fd00a4,11,56),(0x50bc8fdab379cf4dc0a,13,50),(0x12a0ade7adccf354acca,13,57),(0x7fb2c428979cd384af4,14,35),(0x3257b7d7337a4544370,14,45),(0x2572dcead6f2640c7c62,14,49),(0xf190fe0a6aef08851f4,14,62),(0xb72d787525c5406a538,16,16),(0xaa843034e575d974b60,16,22),(0x102b78dbeb76ae3f3b44,16,35),(0x6b1261364990de8418e,16,57),(0x979ff11ed2b04c664ce,16,62),(0x17defce26c144911ab26,16,63),(0xe421229502108a1316e,18,46),(0xf9cee1a6c0ac6b22630,19,35),(0x145dd17e642bf22d8b9e,19,56),(0x3c0c1e4071d98a91bb54,19,62),(0x1f3028fdb084bcca04d8,20,36),(0x13507832608dad252994,22,55),(0x31321bc4452950e324,22,57),(0x26fe522bf3945a1feac,24,34),(0x1ab23a3d589607bdc04c,24,59),(0x42f135fa8ca1edd96e8,25,25),(0x6d2d623873af9896870,26,57),(0x223c37b0a5f3723d7af0,27,63),(0x6a8046ba84029ee6508,28,36),(0x83b1f4f95574c2bc36c,29,35),(0x4cab73ff44336b68c7e,29,44),(0x875705ced2a0e71c59e,29,62),(0x6a1e8d5d74c7c2170bc,30,63),(0x33b0ee2261e67c6973a,31,46),(0x3e4f412e6fc6e05d1ba0,31,62),(0x623b684cb2d311b16f4,32,36),(0xf25cc09d7bd2442469a,32,47),(0x11c0f7f1a610463f823a,33,46),(0xde25bda34edfe079210,33,57),(0x48d2712bdf597518e56,34,38),(0xb49fcb560be722d0ce,34,39),(0x44296dcf4d06eb4252,34,40),(0x23548ee8a12b4e2d7ee,35,39),(0x6b760cb63c3a047c136,36,54),(0x2be1c6df95e2a684097c,36,58),(0x1fb620d89c81ff9942,39,39),(0xaaa36e14db8bb8d485,39,48),(0x2111963f6d81ae69325,39,50),(0xa97484141ae5190323,39,59),(0x14963c45feb82c1b458,39,61),(0x14d2630b98401ec475b,39,63),(0x1126d68a5811582f5a8,40,46),(0xb73e510d73459712d,42,62),(0x1b0d89222b72e7f5003d,43,45),(0x11c99e0d2144e05d369,43,55),(0xbdbcd21ae2d6540c2d1,44,63),(0x1c0cc806dae43014d8f4,45,49),(0x3342926bf70ac347ef9e,45,63),(0x8dd5d7259c3f2808a48,46,46),(0xd4cf02ab04efea54075,46,48),(0x340d5b227a38e398d893,46,51),(0x17d3dd10abbfe52e9d5f,46,52),(0x2382e71d32c1ae52a83,47,55),(0xbb22e7507e449ef8c943,47,61),(0x273d916626582f84cbf,49,61),(0x39f484d714faf68b0e71,50,58),(0x27686e9d60cc63f5e88b,50,61),(0x14fd879756959a85a4a5,51,61),(0x17b4ee432df5a62c5a93,52,55),(0x182227eea8036a78ff12,53,55),(0x34389d42448fff640521,56,57),(0x7afd456aace74a37da,57,57),(0x56f95f5cc8ba07f06932,57,58),(0x44c569a1d1c995e937d9,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13068

namespace W113Vega13.C00.N13071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41f71,0x110101011002,[.raw 2 0x35ddd7f 12 0x1400130012e022308013102]⟩,⟨2,46735,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x23124,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x22f0c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x219be,0x1001010100112,[.raw 2 0x1f777d7 12 0x1310201400130012e022308]⟩,⟨2,20632,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013e013b013a06]⟩,⟨2,98145,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,19194,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,41883,0x101201010001,[.raw 2 0x377ddfd 25 0x14002053e053805300a2b0a240a23022004140210020f1915]⟩,⟨2,17122,0x1010210101110,[.raw 2 0x1df7757 25 0x53e053805300a2b0a240a23022004140210020f1915014002]⟩,⟨2,61666,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13071.length) := [(10786,0,0),(21012,0,1),(20499,0,2),(20272,0,3),(20621,0,4),(18491,0,5),(21485,0,6),(20730,0,7),(21360,0,8),(20953,0,9),(20080,0,10),(20530,0,11),(19487,0,12),(10858,1,1),(21333,1,2),(21008,1,3),(20287,1,4),(19828,1,5),(19787,1,6),(20828,1,7),(22055,1,8),(19013,1,9),(20372,1,10),(21606,1,11),(19069,1,12),(10630,2,2),(21815,2,3),(19976,2,4),(19977,2,5),(21192,2,6),(21099,2,7),(20576,2,8),(19710,2,9),(20321,2,10),(18997,2,11),(21672,2,12),(10542,3,3),(19855,3,4),(20923,3,5),(18454,3,6),(21090,3,7),(21669,3,8),(18379,3,9),(21240,3,10),(22246,3,11),(19447,3,12),(0xbf573,3,34),(0x40496e,3,46),(10329,4,4),(19734,4,5),(21006,4,6),(20653,4,7),(20321,4,8),(21882,4,9),(20745,4,10),(21301,4,11),(19890,4,12),(0x1aa1b9,4,64),(11055,5,5),(20433,5,6),(21166,5,7),(18770,5,8),(22095,5,9),(21970,5,10),(20567,5,11),(21947,5,12),(10520,6,6),(19143,6,7),(20804,6,8),(19912,6,9),(20353,6,10),(20589,6,11),(20144,6,12),(10318,7,7),(21189,7,8),(18997,7,9),(20316,7,10),(21116,7,11),(20331,7,12),(10695,8,8),(20382,8,9),(19833,8,10),(20668,8,11),(20184,8,12),(10522,9,9),(20433,9,10),(21663,9,11),(19570,9,12),(10120,10,10),(19488,10,11),(22095,10,12),(10185,11,11),(20413,11,12),(0x1eae5,11,55),(10207,12,12),(0x911e36,12,35),(2859,20,35),(68616,20,62),(9540,22,62),(0x6a894,24,46),(0x5df1a,24,64),(16709,25,64),(0x6436a,29,62),(0x8bade,32,34),(41397,32,46),(0xa78d7,32,62),(0xd7499,32,64),(79718,33,62),(0x6be41,34,35),(0xb5b9d,34,44),(0x74ff5,34,46),(92453,34,51),(0x1de5d3,34,55),(69483,34,56),(990,35,38),(0x19f5de,35,48),(0x700ab,35,53),(0x344af6,35,56),(0x1ad882,35,57),(0x12717a,35,59),(0x24e0e2,35,61),(0x1ee3e1,36,46),(0x6c632,36,63),(0x5cc55,36,64),(4974,39,43),(3209,39,44),(21559,39,45),(21105,39,50),(2508,39,55),(22590,39,59),(3689,39,61),(0xbc866,43,44),(0x23739,44,50),(0x2d25b,45,50),(0xa282b,46,46),(0xf0083,46,48),(14017,46,55),(0x1b9c47,46,56),(0x50cb3,46,60),(0x426e5,46,63),(0x305da,48,51),(0x21a2c4,48,62),(0x1424c4,50,55),(0x7c40d,50,56),(0x4da89,50,58),(57758,50,61),(0x42587,51,61),(59837,51,62),(10284,52,64),(0x28f39,53,56),(0x14da6e,53,61),(0x5e90d,54,62),(74688,55,58),(0x56e6e,55,64),(0x1d0d1b,56,62),(0x1a213a,56,64),(0xbd5e4,57,62),(0xa85f3,58,62),(0x45223,59,59),(17485,59,60),(0x3b58d7,61,62),(0x32122,61,64),(0x1a09d,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1014,![16,14,18,-18,2,-15,-6,-11,-17,-10,-16,25,40]),(383,![7,-22,19,-14,-12,-11,22,-6,-3,-10,10,-40,14]),(168,![18,12,-34,24,29,2,17,-8,-6,22,-40,-34,23]),(749,![5,6,40,-38,-8,-16,29,-18,-20,-22,-1,-5,38]),(203,![20,-34,6,10,34,-25,-40,40,-29,-5,-27,16,38]),(130,![16,-16,10,-25,22,33,-29,-30,18,-40,-10,14,-19]),(456,![40,0,-31,-26,34,-31,30,-23,7,34,-35,-3,-18]),(66,![21,34,20,22,-9,-40,-4,14,32,-32,-13,6,-18])]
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
theorem conclusion : AffineWireTree.Solves t13071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13071

namespace W113Vega13.C00.N13075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x59891b2e57cd732ca6b2894,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xa15cbfb0c045bc033ae0e4e,0x1000120111100,[.raw 2 0x1fdf55f 31 0x54305420f3e0f3d053905380f370a30052c1e2404200218040f321b013202]⟩,⟨2,0xd1f889b898c7a7cb9aedd4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1c5f572edfc17eed8454362,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xdeaeaeb3a9a1e787f0c611a,0x1001010101102,[.raw 2 0x1f7775f 12 0x1430133013106013a022404]⟩,⟨2,0x2bd6c30c3cf399c01ec906a,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x7962478292decad742fb4ca,0x110101011002,[.raw 2 0x35ddd7f 12 0x143013a0133022408013102]⟩,⟨2,0x9dc377667edd82a9074b294,0x1001010121000,[.raw 2 0x1f7777f 30 0x143020a423c3d0a3b233819353c2d022a46243e21261d0a0f040e01be19]⟩,⟨2,0xd1dae45243bdd64ac916ee2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c020140013f012d06]⟩,⟨2,0x1a4380bfe4accb97c552f498,0x1001010211000,[.raw 2 0x1f77d7f 19 0x143020f3b0a30052d0a23022102160613140f]⟩,⟨2,0x6dd6683f1ea6a10850bb33a,0x1020010101110,[.raw 2 0x1ff7757 25 0x1400205430a421e3d053b28330532052e01281e1d02184b15]⟩,⟨2,0x5a2fb6ef74c5bf424cfdde0,0x20110101100,[.raw 2 0x3fd775f 14 0x143013b013006013a0139012b06]⟩,⟨2,0x52e888b3698bede46fd194a,0x10210101100,[.raw 2 0x3df775f 14 0x143013b01300601410138013206]⟩,⟨2,0x57b860e383e304de0bc435c,0x10110201100,[.raw 2 0x3dd7f5f 16 0x143013b013006013e013a0135020b08]⟩,⟨2,0x5747a20838e9ae324bbc1de,0x1010010201110,[.raw 2 0x1df7f57 23 0x140020f423c3f143b192c012a3c22061d041c0c195513]⟩,⟨2,0x1c90dbb8b41ce86bedcadfc,0x1001010100112,[.raw 2 0x1f777d7 12 0x131020143013a0133022408]⟩,⟨2,0x39a9151a3c544ff8ca23cb4,0x100102111100,[.raw 2 0x37df55f 10 0x140013f012c06012b02]⟩,⟨2,0x4aa4a41094849dab072e2aa,0x1001010200111,[.raw 2 0x1f77fd5 25 0x131021e43053e053b0f330a2e1e2428230420041e0c1d2315]⟩,⟨2,0x18031e7c5e5fefbd3a7f418,0x1001010120100,[.raw 2 0x1f777df 21 0x13d02013f013a013801320130012e022402230211]⟩,⟨2,0x8369dacbbdfdbb2138be5ac,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x135020143013e013b013a0130020b0c]⟩,⟨2,0x4af3958a67064dc84fa136c,0x110101002111,[.raw 2 0x35ddfd5 10 0x13e013a013306014302]⟩,⟨2,0xe1e0a790ed5c77914f9f26,0x101101012001,[.raw 2 0x375ddfd 6 0x13f02014002]⟩,⟨2,0x15aa1f32f840c24f2d19602,0x101101210001,[.raw 2 0x375ddfd 23 0xf423c3f143b192c012a3c22061d041c0c195513014002]⟩,⟨2,0x97619ccf22ddb4aca401596,0x121101010001,[.raw 2 0x375ddfd 25 0x5430a421e3d053b28330532052e01281e1d02184b15014002]⟩,⟨2,0x75772f5645a6334200c8f18,0x110101211000,[.raw 2 0x35ddd7f 25 0x1e43053e053b0f330a2e1e2428230420041e0c1d2315013102]⟩,⟨2,0x45e7d8961aa393777d1586c,0x110101001112,[.raw 2 0x35ddf57 10 0x13e013a013306014202]⟩,⟨2,0x1aefb148d4596ee5e507db4,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13801350132060143013b0130020b08]⟩,⟨2,0xb1a7c5e2a8f50f08b80a646,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020140013f013c06]⟩,⟨2,0xc61ff539d31436b8279f52,0x110101200111,[.raw 2 0x35ddfd5 19 0xf3b0a30052d0a23022102160613140f014302]⟩,⟨2,0x116724b2121444b83b7d2a,0x110110201100,[.raw 2 0x35d7f5f 16 0x143013b0130020b0801380135013206]⟩,⟨2,0x5822040a03721d3000a132,0x10010101112,[.raw 2 0x3df7757 8 0x130022304014102]⟩,⟨2,0x10bb871af7e79441a55816a,0x1100100121100,[.raw 2 0x17df75f 14 0x139020143013a0130012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13075.length) := [(0x16fbb91de21ccbd94c9f638c,13,63),(0xc7fb31191dbbb505fc1cbd4,14,14),(0xb38c59242e8911710b41fc0,14,49),(0x706ca72371f89bd5903aa2a,14,50),(0x1eedadbcb69252cd20632e8c,14,58),(0xca0864af125eef916918ece,15,51),(0x12d2cdeca6a694b5c562510e,15,56),(0x179b15d5a34516fb13f43c8c,16,56),(0x150935ac8ea0b0a38ff89a22,17,57),(0xbdfe94dd808a852f50492f2,18,46),(0x9c862d2d477f2358f2db508,19,53),(0x1e588a638d199d950b800e46,19,56),(0x6960fbad6f94aa55883d8b0,19,57),(0x64569bcdcb60ce277e21b1e,22,45),(0x1000b33ad4f57e2243955090,22,46),(0x17ea9c392b4e0b131186eb30,22,62),(0x326e466fb0f4b827e1ddbe,22,64),(0x75f3a084d419567acfce492,22,67),(0x3e487e8df7afd9e8f178f4bc,24,35),(0x36ef6dca5560cd4d0d269418,24,59),(0x4e4a55bd4013efdb1c8660,25,47),(0xa5497a01d854b3eea54f6c0,25,49),(0x16ffc37a198e8ca141449696,25,53),(0x12ece9cc3f95ecc2cdef6322,26,49),(0x25ae74bbfcbc3014264ce834,26,57),(0x1b288db3df9fb0fd2fd6db2,26,62),(0x8beff86372d145745f66582,27,59),(0xc328684b54e77f55b689eac,29,29),(0x1bed3a1dab03ab29d5a9c1a,29,39),(0x104f543fc0699b85b4cef8c2,29,46),(0x151bfa177978d424c30ffdfc,29,59),(0x1f0483f576fac464826db168,29,60),(0x21b5c3b38ea77841dd9d5bae,30,51),(0x739d5ca6b799a7acd65cd06,31,51),(0xe34df7da5b41afd68c1d5fc,32,51),(0x6d2fb804cf1694197e293f4,32,62),(0x2b17c116e4b0eac693fad544,33,46),(0x9b1cba5ebac05dee1a7a866,34,38),(0x8511397852cf8e1786dec56,35,42),(0xbfb58322470c05bb8481f70,36,39),(0x32af9ce74d01d87200134af,38,62),(0x683924c05354f044c4cb1e7,39,45),(0x1dc48a1f99bf8b9aa4f2d32,39,46),(0x4e83711205aa1845a2d79d8,39,59),(0x620d9eefa8823318fa65535,39,61),(0x26b331eb2aed4c8f6cc7f0b,39,64),(0x6428d7a3521393cb4d8eb3b,39,67),(0x4df436ecb6717707f074c62,40,51),(0x902be5e068350f0acc585d2,40,67),(0x10f2e646a9797e399b5fe93,41,63),(0x175692c6d49f8807c9e34c,41,67),(0x4d038d5e296cb3800a9cdd,42,58),(0xa2e009cc0258ae32ecdbd4,42,67),(0x6fe900c6676d38f372805af0,44,63),(0x29b0e96c3fea1b9cab9ef13e,46,46),(0x29cc28ed7ac047822996b6e1,53,53),(0x2a22c5eb356274b766676b50,57,57),(0x3bc00108f7f804773182bfbb,58,65),(0x3514446d08c77c5ebd3c574f,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13075

namespace W113Vega13.C00.N13077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x33dbd,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x26ba5,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,20897,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x366e3,0x1001010110002,[.raw 2 0x1f775ff 8 0x142020143020304]⟩,⟨2,64318,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402014302]⟩,⟨2,20313,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,27744,0x111201010001,[.raw 2 0x357ddfd 19 0xa4405420f3b0a370e1d021c04181e0f013e02]⟩,⟨2,38549,0x101101210001,[.raw 2 0x375ddfd 23 0xf423c3f143b192c012a3c22061d041c0c195513014002]⟩,⟨2,0x1d738,0x2110010001111,[.raw 2 0x35f7f55 8 0x144020104013c02]⟩,⟨2,0x1bb96,0x1010010201110,[.raw 2 0x1df7f57 23 0x140020f423c3f143b192c012a3c22061d041c0c195513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13077.length) := [(5552,0,0),(11139,0,1),(9992,0,2),(11177,0,3),(10751,0,4),(10364,0,5),(11465,0,6),(10974,0,7),(9942,0,8),(10422,0,9),(10453,0,10),(9685,0,11),(11240,0,12),(5111,1,1),(10165,1,2),(10534,1,3),(11276,1,4),(11289,1,5),(10476,1,6),(10355,1,7),(9935,1,8),(10249,1,9),(10224,1,10),(10498,1,11),(11349,1,12),(0x7a37c,1,53),(0x4a426,1,58),(0x6eff9,1,68),(5708,2,2),(9969,2,3),(10431,2,4),(10837,2,5),(9753,2,6),(10180,2,7),(11363,2,8),(10842,2,9),(10739,2,10),(11711,2,11),(9958,2,12),(5435,3,3),(11042,3,4),(10890,3,5),(10882,3,6),(10727,3,7),(9934,3,8),(10321,3,9),(10404,3,10),(10002,3,11),(11237,3,12),(0x2036e,3,39),(82564,3,44),(0xdc2d8,3,68),(5229,4,4),(10036,4,5),(11298,4,6),(10959,4,7),(10428,4,8),(10621,4,9),(10610,4,10),(10032,4,11),(10745,4,12),(4902,5,5),(11031,5,6),(10899,5,7),(11004,5,8),(10881,5,9),(10921,5,10),(10523,5,11),(10129,5,12),(5483,6,6),(10649,6,7),(9659,6,8),(10211,6,9),(10244,6,10),(9880,6,11),(11487,6,12),(5339,7,7),(10221,7,8),(10422,7,9),(10519,7,10),(10233,7,11),(10958,7,12),(5704,8,8),(10833,8,9),(10789,8,10),(11681,8,11),(9933,8,12),(5333,9,9),(10643,9,10),(11029,9,11),(10438,9,12),(0xbdc31,9,62),(5340,10,10),(10866,10,11),(10467,10,12),(5955,11,11),(9711,11,12),(0x14a22d,11,68),(5579,12,12),(0x19657,24,35),(0x41cc5,29,46),(0x80415,29,50),(0x383be8,34,35),(0x40bb6,34,46),(0x5010c,34,55),(0x1f2061,34,61),(0x81861,34,62),(12116,35,39),(0x24554a,35,46),(0x102847,35,47),(0x7e6b3,35,52),(0x12cd98,35,56),(0x6548e,35,61),(0x57ee4,35,62),(0xbace7,35,63),(0x2400d9,35,66),(83308,39,44),(18149,39,46),(49815,39,48),(53992,39,50),(49483,39,55),(73749,39,61),(1296,39,63),(11931,39,68),(0x20172,43,58),(0x1aaa7,44,47),(0x42d00,44,53),(0x61f20,44,63),(76873,44,68),(80,45,51),(0x8ce84,45,53),(0x7df35,45,68),(0xddb6f,46,47),(0xb27dc,46,51),(53684,46,53),(0x103d5d,46,56),(32490,46,62),(0xa4d20,46,64),(0x25f43,46,67),(0x3db81,46,68),(0x41de5,47,62),(0x7004a,48,68),(0x94268,50,51),(0x2adb9,50,53),(0x1b85ea,50,64),(7679,50,68),(0x18aec,51,55),(0xe7244,51,61),(0x95056,53,55),(0x241e41,53,61),(0x2c61a,53,64),(0x7e913,54,68),(0xc95df,55,63),(31631,56,58),(0x4c0cd,58,58),(0x108242,58,67),(0x5a887,59,62),(0xc7ea7,59,63),(0x14d129,60,62),(0x70a88,60,63),(0x14e400,61,62),(0xae02c,61,63),(0x75726,62,64),(0x452de,62,68),(0xcfb88,63,63),(0x15292c,63,66),(0x64d9f,63,68),(0x94900,64,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7075,![0,4,2,-1,1,-1,1,-3,-2,0,-2,4,3]),(825,![4,40,20,-8,6,-9,7,-28,-15,-5,-25,35,26]),(370,![30,14,-33,22,15,-4,29,12,-34,-12,-9,-40,29]),(61,![13,-39,-9,-18,30,40,-27,-17,-15,-13,-13,10,17])]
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
theorem conclusion : AffineWireTree.Solves t13077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13077

namespace W113Vega13.C00.N13080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb84aaf8,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xbb31b22,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x3b7e7d,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x10480760,0x1001010110002,[.raw 2 0x1f775ff 10 0x1420201460144013306]⟩,⟨2,0x2233967,0x1000210101110,[.raw 2 0x1ff7757 23 0x13e020f420a3d053b14330a320a2e0e1d021c04182813]⟩,⟨2,0x110ef64,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x5bde717,0x101101210001,[.raw 2 0x375ddfd 34 0x3c441e4301b44201d23f5f3b3c321e31732c012a78220c1f221c2413039f1b014002]⟩,⟨2,0x3f2153,0x121101010001,[.raw 2 0x375ddfd 23 0xf420a3d053b14330a320a2e0e1d021c04182813014002]⟩,⟨2,0x7b3af7f,0x2110010001111,[.raw 2 0x35f7f55 6 0x14602013c02]⟩,⟨2,0x2fa9d56,0x1010010201110,[.raw 2 0x1df7f57 34 0x140023c441e4301b44201d23f5f3b3c321e31732c012a78220c1f221c2413039f1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13080.length) := [(0x1d054,0,0),(0x3a28b,0,1),(0x3a1f3,0,2),(0x3a081,0,3),(0x3a28c,0,4),(0x3a395,0,5),(0x3a156,0,6),(0x39ffa,0,7),(0x3a42b,0,8),(0x3a287,0,9),(0x3a1e5,0,10),(0x3a2b4,0,11),(0x3a013,0,12),(0x1d2b2,1,1),(0x3a50c,1,2),(0x3a2f8,1,3),(0x3a251,1,4),(0x3a030,1,5),(0x3a233,1,6),(0x3a07f,1,7),(0x39e86,1,8),(0x3a0f6,1,9),(0x3a100,1,10),(0x3a3d5,1,11),(0x3a5c6,1,12),(0x23237717,1,46),(0x1d146,2,2),(0x3a0fc,2,3),(0x3a2df,2,4),(0x3a132,2,5),(0x3a347,2,6),(0x39fc9,2,7),(0x3a1c4,2,8),(0x3a2b6,2,9),(0x3a0f8,2,10),(0x3a2d1,2,11),(0x3a256,2,12),(0x1cf9f,3,3),(0x3a361,3,4),(0x3a3d4,3,5),(0x3a219,3,6),(0x39f13,3,7),(0x3a5e2,3,8),(0x3a368,3,9),(0x3a170,3,10),(0x3a26b,3,11),(0x39e48,3,12),(0xda66ff9,3,66),(0x1d0d0,4,4),(0x3a16b,4,5),(0x3a212,4,6),(0x3a200,4,7),(0x3a0f1,4,8),(0x3a221,4,9),(0x3a159,4,10),(0x3a2f0,4,11),(0x3a325,4,12),(0x1d056,5,5),(0x3a2c8,5,6),(0x3a4e1,5,7),(0x3a0ad,5,8),(0x3a20c,5,9),(0x3a22c,5,10),(0x3a0c5,5,11),(0x3a338,5,12),(0x1d08e,6,6),(0x3a0d6,6,7),(0x3a292,6,8),(0x3a1bd,6,9),(0x3a19f,6,10),(0x3a340,6,11),(0x3a1bf,6,12),(0x1d163,7,7),(0x3a4a7,7,8),(0x3a15f,7,9),(0x3a4e5,7,10),(0x39fbc,7,11),(0x39fa7,7,12),(0x1d13f,8,8),(0x3a37a,8,9),(0x39ffe,8,10),(0x3a269,8,11),(0x3a12c,8,12),(0x1d189,9,9),(0x3a01e,9,10),(0x3a383,9,11),(0x3a070,9,12),(0x1d282,10,10),(0x39f69,10,11),(0x3a412,10,12),(0x1d1da,11,11),(0x3a16b,11,12),(0x1d1aa,12,12),(0x690fd1e,17,46),(0x2a1eeca,19,46),(0x8862381,26,46),(0x3220232a,29,35),(0x6fdf67,29,50),(0x53e700e,29,58),(0x2b05700,30,46),(0x7a3cd51,34,35),(0xf827a60,34,44),(0x6f5374dd,34,46),(0x355b1c26,34,54),(0x4336a6cd,34,55),(0x35898b14,34,61),(0xaf52ff0,34,62),(0x3fb9fabd,34,64),(0x449b0fa,34,66),(0x50572e0,35,46),(0x15346daf,35,47),(0x64c4ea9,35,48),(0x2fc7a85b,35,56),(0x590c3d5,35,61),(0x23a59c8a,35,63),(0x1002247a0,35,66),(0x5adef29d,35,69),(0x10423357,35,70),(0x113235b5,36,69),(0x483910a,39,44),(0x21fd6fb,39,48),(0x19bf938,39,50),(0x3809e5b,39,55),(0x32ae12d,39,61),(0x694eb84,39,64),(0x34b6d49f,43,63),(0x194c76e,44,46),(0x188a0a8d,44,47),(0x657b9b1,44,51),(0x2947376a,44,53),(0xd82fc61,45,51),(0x43bed801,46,51),(0x3a86793a,46,56),(0x580aaff,46,62),(0x63549923,46,63),(0x6944df8,46,68),(0x127ca0d9,47,64),(0x43a7cc30,50,51),(0x1db8699d,50,56),(0x39a6318c,50,58),(0x858f7e5,50,68),(0x2a2c92c6,51,54),(0x157a45db,51,58),(0x1cc01eeb,51,61),(0x14b400e5,51,64),(0x7950386,51,70),(0x26149ef0,53,54),(0x282215e5,53,55),(0x2a102622,53,56),(0x4b95f016,53,61),(0x165c6996,53,62),(0x144cc741,53,63),(0x6c28674,53,68),(0xf2a243f,58,67),(0x391ac3d0,58,70),(0x3dad6a33,59,63),(0x7ad6ed,60,62),(0x4c3fb301,61,62),(0x44dc2110,61,63),(0xa59a4dc,62,66),(0x194f6cbc,62,69),(0xd786efc,63,64),(0x2c791b71,63,66),(0x105405a,63,69),(0x4e3a7ca,67,69),(0xf87c94,68,70),(0x3457ece,69,69),(0x11ab5d0a,69,70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdf3eb,![1,40,24,-1,9,-13,7,-32,-17,1,-18,23,18]),(0x144f3e,![25,-17,9,40,-12,-25,6,30,-29,-1,-11,2,26]),(0xe916c,![17,19,-36,-16,12,-27,40,4,-4,21,-5,-25,-5]),(0x2749e2,![12,-17,3,24,3,-5,5,-12,31,29,-40,23,-35])]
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
theorem conclusion : AffineWireTree.Solves t13080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13080

namespace W113Vega13.C00.N13081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb17ed030f21276bc3cd8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x13e830be6f7d999b90222,0x1000120111100,[.raw 2 0x1fdf55f 17 0x142013e01360130012e012c020d013202]⟩,⟨2,0x16c5ad399593b3dfcfde2,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xc4d3bf84ab9e73bbec0,0x1100100121100,[.raw 2 0x17df75f 27 0x139020146014401420140013d023a013701320230012e012d0317]⟩,⟨2,0xb5194512950c6d1ef1e4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x2ef057440271da834a,0x110101000211,[.raw 2 0x35ddff5 6 0x14302013602]⟩,⟨2,0x7126b5c4036b48e0002e,0x110101001112,[.raw 2 0x35ddf57 10 0x13e013a013306014202]⟩,⟨2,0xe21c77061c9045bba132,0x1101201010001,[.raw 2 0x177ddfd 12 0x14102014601400130020b08]⟩,⟨2,0x723c61dec1e748839ed8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402014302]⟩,⟨2,0x28787f973d27e8b6589de,0x1001010110002,[.raw 2 0x1f775ff 10 0x14202013e013a013306]⟩,⟨2,0x199180bd6a70491c997c6,0x1101210000,[.raw 2 0x3f5ddff 12 0x146020140012f012d020b08]⟩,⟨2,0x8a8355eb3d7b05e3b93e,0x101101210001,[.raw 2 0x375ddfd 33 0x3c461e43784201963f233b3c321e31732c012a78220c1f221c241302e31b014002]⟩,⟨2,0xf63aa0d40f6bb67ec1a6,0x121101010001,[.raw 2 0x375ddfd 25 0x5460a42233d2d330a320a2e01280a221e1d02185015014002]⟩,⟨2,0xb40d5817cb0c9304eb8,0x1010010201111,[.raw 2 0x1df7f55 12 0x140012f012d060146020b04]⟩,⟨2,0x2b5e7a50d0ca4f74d46a,0x1110010201111,[.raw 2 0x15f7f55 12 0x140012f012d020b08014602]⟩,⟨2,0x3e3e439e93966cd479f4,0x1110012001111,[.raw 2 0x15f7f55 21 0x140013e013a01370133012d020c020b0211014602]⟩,⟨2,0xbad421bce3caf234ada0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13081.length) := [(0xcc1cc8cb91c397d962c2,15,69),(0x7e60ba8a20aa823631bbc,16,35),(0xa3f9fda78b101930c170,16,46),(0x4aeaa4f77d3fd9fd3d19c,16,64),(0x1590a5d2c69db14d78c86,16,69),(0x788aa2c8efe11f151455e,16,70),(0x2c0baf66bffdb049ea420,18,69),(0x2e82a413e2607e83c3a0c,19,58),(0x10602e219a497b8c0a93c,19,64),(0x9e4c2e2bafbee1105114,19,69),(0xcffb64d12764dd7699e8,20,35),(0x1a0975d92ce8d4be78fee,22,69),(0x4358639cce2cafba0afe0,24,35),(0x1e1ed6f271f11583559a4,25,34),(0x27153d4ed5e590e1bca16,26,63),(0x42558d9d1202d5b891e5a,28,46),(0x7e2da28fbe22e3d87021c,29,35),(0x1d8d4099dcbd669a76622,29,46),(0x35e01d645be3cbd5b14b8,30,34),(0xaf4b959b19aa86b8652a,32,62),(0x18c045da1513ef667f00e,32,63),(0xa6932a55744cd88725be,33,46),(0xcaeaad068c7b291379c4,33,63),(0x213560e8fb81d22d5ec28,34,46),(0x164d1538e5854a16edda6a,34,52),(0x22a621eb8965f3feb598e,34,68),(0x26b8e29819f202538ac8,35,39),(0x4fb7c4c902a3de313a82c,35,47),(0x54e15bc1bf7cfbb104bfe,35,52),(0x12b6bd5ac466b53daa67b2,35,66),(0xbc041f9934e8c57bf1eb4,36,46),(0x318ad52fc07aa8476f6d,38,63),(0x8c87500b8a1380dd68e5,39,45),(0x1d8fb99ad547fd796159,39,48),(0xe03f643507f4d5dc5632,39,55),(0x13c88e206157882e43e,39,56),(0x1fc2425959106e93a76,39,58),(0x4a2eda0a90a610849ed3,39,61),(0x1d7d65941d4e4c711e2e,39,70),(0x11cb587fc8657fbc48c78,43,58),(0x3e16da937f1f9156b957,44,63),(0x758cac4186c0e0718ce95,45,47),(0x26a7cb84b1c691eba85cf,45,51),(0x5a5ae061df62595c31008,45,63),(0x34f4490c3e0fb23579622,46,47),(0x3b4628e0c942b2968c539,46,48),(0x9a08228510ea5b012544e,46,56),(0xa77d27a5dc83311b6dc1,46,59),(0x25bffae5535d195c8cdb1,46,67),(0x96c58fd8622df219a2a0c,47,55),(0x3aaef593d7987be0d559f,47,56),(0x21f87e00bf58c5efa7a24,47,69),(0x8b9dab637e426e8757f0,48,62),(0x26ae302d21775ac02cfa2,49,58),(0xb838887657b21fa46aea6,51,61),(0x295b5656d5d7ef17ce852,51,68),(0x2c7d350398a3767d87edf,53,54),(0xdc3cca0f3bc182fec9885,53,55),(0x2fc03a6a02ff0a6843874,53,56),(0x108e950206590de2ed3c73,53,58),(0x10676c882b2153c5770548,53,61),(0x6cc8a14aded2a0def1651,55,63),(0x2e7993b917f5a5c69ffe7,56,56),(0x1a90af1c9848bdd082c77,56,58),(0x229bf9b8af690d2720eb4,56,67),(0x27213fc9265d78faf2691,56,69),(0x455184132e1b2a63f4d0d,57,69),(0x516578cf464bd1c828df4,58,58),(0x4350b6123fb7cf627aabe,58,67),(0xa0418f3d6a92e7661e25e,61,62),(0x2653a11b258a88f84ad64,62,70),(0xe0cfc27ed523e1e8ec99,63,63),(0x357fada4b68baf7b83049,66,66),(0xf05043dca09506a9a6d,69,69),(0x14d841114fa9eb52befc64,70,70)]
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
theorem conclusion : AffineWireTree.Solves t13081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13081

namespace W113Vega13.C00.N13083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbf8f5d537c3d30cf6e,0x110201010001,[.raw 2 0x35fddfd 8 0x14602013e020904]⟩,⟨2,0xf723546fc29efaed8c,0x120101010001,[.raw 2 0x37dddfd 8 0x146020140020904]⟩,⟨2,0x82ad7b26979ab1cd4,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020146013e013a06]⟩,⟨2,0x84769cdd37e0b94850,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x683d77a886c1457cb6,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x73fc4b049fdfae448,0x1100100111200,[.raw 2 0x17df57f 10 0x1390201450143013d06]⟩,⟨2,0xf5a8cb836c57e79dd6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x146013e013606013202]⟩,⟨2,0x1208257e28918a67940,0x1001010101112,[.raw 2 0x1f77757 10 0x140013f013106014602]⟩,⟨2,0x78d6b438cd56687488,0x1001010110002,[.raw 2 0x1f775ff 10 0x14202013e013a013306]⟩,⟨2,0x4cad2ffdd8d2db09b0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402014302]⟩,⟨2,0x58fcf1c3ef8c8049b8,0x1001010210001,[.raw 2 0x1f77dfd 14 0x142020140013f013e013b013a0a]⟩,⟨2,0x2b7b7841cb4300f702,0x11011002011,[.raw 2 0x3d75ff5 6 0x14502013902]⟩,⟨2,0x82035222f5d598f2c6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x2b7d74b5c2b4972baa,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x4f6af015b0fc9cc81e,0x101101210001,[.raw 2 0x375ddfd 34 0x1e463c4401964201d23f5f3b3c323c31732c012a78220c1f221c2413039f1b014002]⟩,⟨2,0xafa232db4881456ca6,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013f013c06012d02]⟩,⟨2,0x3a8c65fc344343e65a,0x110012001111,[.raw 2 0x35f7f55 10 0x140013f012d06013c02]⟩,⟨2,0x11975b303f8d49c1da,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x376a0b5f04d93df2da,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13083.length) := [(0x2ba0fe57398d0f79a0c,13,35),(0x39a43d4e118ed6c528,14,14),(0x105a9bd987ea773a9e8,14,58),(0x7a6f5fedca9dfe87e8,15,63),(0x4badec27f0d80cc0f0c,17,35),(0xefd006b67659279fa0,18,55),(0x1c3a79336b171533f14,20,62),(0xbc7e48cf26acf4a8bb8,22,35),(0x2967c7879aea2dc2dd4,22,62),(0x970e61a1da4b8c2f250,24,34),(0x155d511d44f8774cc8,24,35),(0x144f947a8ed9b99fdaa,24,62),(0xcb75a0e37a6d008dce,24,69),(0xc902f65a0559e99d7a,25,46),(0x134c0cdf28890334c56,26,50),(0xafa0684532cf1b8c58,26,63),(0x13d46659670403749ee,31,63),(0x2f5392491d1afb25daa,32,46),(0x2f6d61b5160056212a8,32,62),(0x3219b73b593c5d38fc8,33,62),(0xab2b125f0567ff55910,34,44),(0x971b871f0b11c1e36c,34,46),(0xd60a4dd2c87d6c7ad9c,34,66),(0x600f3451a9738a956f4,34,68),(0x38207c8d7c3e0ada288,34,70),(0xf2ce05da734bbec16,35,39),(0x3a3f18244e4c8b442a6,35,46),(0xf82cd3127ea9141184a,35,47),(0x346e941810d70e976e,35,55),(0x17c21dbb10dc0956290,35,65),(0x202dad125735ebadf0,38,63),(0x351cfdf09bbd7c7f3,39,39),(0x27adbef14e85f464c0,39,51),(0x4a11f9f97bf5d9b8d9,39,61),(0x4569ea1ebca07b090f,39,69),(0x5113f8b2e3d7e4e4b,40,46),(0x10a0cfa3f9346c432,40,63),(0x7cae7d034024f7ad6,40,69),(0x482ee576322b86e178d,44,63),(0x10ef6191ae124982292,45,63),(0x8141b3f5da17ef8a743,46,47),(0x214350641356a695e7e,46,52),(0x553899afdf776d3d6fd,46,56),(0x8d7775a487a84db58a,46,64),(0x35190b87e865e50fdd3,46,66),(0x1d4f6259edad22741a9,47,55),(0x2faa3946dd7067eeaf2,50,56),(0x57a90c75499e4b6cd26,50,61),(0x81261e96e49592e349,51,55),(0x5dbe68046ea14d5ec82,51,61),(0x645643f79b92941ca67,51,69),(0x69b7e53c4e96943da6,53,54),(0x18b656f346334a23d75,53,55),(0x1d3dd697b6049a28cd5,53,56),(0x710bf9a3e56b2bd63d,53,57),(0xcbe1d900bc1dc47c5fd,53,61),(0xf714a044e9ab680c49c,54,62),(0x320f953c6e8c53299ad,55,58),(0x3099a8e65255585610e,56,62),(0x6053d2ecf655e1e3ddb,56,65),(0x62c5ffe3478cb9ecee8,57,57),(0x40b35ee89b40e095888,58,65),(0x632dbe7b70718e75d1,59,59),(0x13922551c930b33fcdb,60,68),(0x5a18da57b9387193541,61,62),(0x2f742e40177ae7b39d,63,63),(0x3f12ddc1ffbd8245dfe,63,66),(0x171e27adae34d6daac,66,68),(0x88f62555c70a461cb99,66,69),(0x39e2f03aabd6ae45cb3,68,68),(0xb19029997a20122da8,68,70),(0x3896bfd20797f96415,69,69),(0x760310348b9a9779ec,70,70)]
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
theorem conclusion : AffineWireTree.Solves t13083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13083

namespace W113Vega13.C00.N13084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xd8291b2a2fae9999f5cac,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602014302]⟩,⟨2,0x2c06968da344fbe60f36e,0x1001010210001,[.raw 2 0x1f77dfd 27 0x1420214461e440543053b143a0a382d330a2e2823081e0c104117]⟩,⟨2,0x13f060b7723bfd7b41b91c,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x14202014601320130012e012c0a]⟩,⟨2,0x7a0ef8edcbbbe28a622dc,0x1001010120001,[.raw 2 0x1f777fd 14 0x142020146013a0130012e012c0a]⟩,⟨2,0x4e082388928354dc36bea,0x1001010110002,[.raw 2 0x1f775ff 10 0x14202013e013a013306]⟩,⟨2,0x5ceb2ce67f421359161a2,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404014602]⟩,⟨2,0x58b93fe4fb7cf9b702eea,0x110101010201,[.raw 2 0x35dddfd 21 0x1430142013d013a01330130012e012c0211014602]⟩,⟨2,0x6bfea4aa21eb4312507a8,0x110121010001,[.raw 2 0x35dddfd 14 0x14201320130012e012c0a014602]⟩,⟨2,0xe505eb52a68007b5ef188,0x112101010001,[.raw 2 0x35dddfd 29 0x5451442053f283d0a3b32330a320f2e01280a22261d04186419014602]⟩,⟨2,0x2f5815711c93d8e1c555a,0x1002010101110,[.raw 2 0x1ff7757 29 0x1460205451442053f283d0a3b32330a320f2e01280a22261d04186419]⟩,⟨2,0x49d801e01545054206dce,0x1001010101210,[.raw 2 0x1f77777 21 0x1460201430142013d013a01330130012e012c0211]⟩,⟨2,0x990df56bc67ad2efabd48,0x1001010101120,[.raw 2 0x1f7775f 8 0x14602013a022404]⟩,⟨2,0xcb1aec7dd601f2474a87e,0x2001010110001,[.raw 2 0x3f775fd 10 0x1420201460143012e06]⟩,⟨2,0xe591a9e9a054cf79c8978,0x1000120111100,[.raw 2 0x1fdf55f 17 0x142013e01360130012e012c020d013202]⟩,⟨2,0x3bb3a45be6e2b394dda7a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xaa193683ba0cd4871866,0x1100100111200,[.raw 2 0x17df57f 10 0x1390201450143013d06]⟩,⟨2,0x18b44453ce35dd5e422cc,0x1100100112100,[.raw 2 0x17df5df 6 0x13902014502]⟩,⟨2,0x1103629150e1f8d1a05cce,0x1020110101100,[.raw 2 0x1fd775f 14 0x1460142013b0130012e0a013a02]⟩,⟨2,0x363b11ff78adf117e4e98,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x13502014601320130012e012c02220c]⟩,⟨2,0x2c8f0766b363fcd25bede,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x13502014601320130012e012c0a]⟩,⟨2,0xb259b58bd1bc2ffe6038,0x11011002011,[.raw 2 0x3d75ff5 6 0x14502013902]⟩,⟨2,0x15ce28c213a9f44a6203e,0x11011200011,[.raw 2 0x3d75ff5 32 0x4b451e44234205404b3b23321e30012932231422021d12190c16018c1b013902]⟩,⟨2,0x66d303eab7a130eb7055a,0x121001010011,[.raw 2 0x377ddf5 14 0x13a0201460142013b0130012e0a]⟩,⟨2,0x22f80a9f6ed059a8a630a,0x101101011002,[.raw 2 0x375dd7f 10 0x13f0201430142014006]⟩,⟨2,0x25f331d8d17842d37fa86,0x111001020011,[.raw 2 0x357dff5 17 0x13a020142013e01360130012e012c020d]⟩,⟨2,0x39cb700b2d5417dd8b1d6,0x1001102111000,[.raw 2 0x1f5f57f 29 0x19460f4505440a3f0a3e283c053705350f2f142e082002124619012d02]⟩,⟨2,0xe0621a094a86e1e95a2a8,0x1010010201110,[.raw 2 0x1df7f57 34 0x140023c441e4301b44201d23f5f3b3c321e31732c012a78220c1f221c2413039f1b]⟩,⟨2,0xd66bd8b4b26a674ec5d8,0x110110201110,[.raw 2 0x35d7f57 16 0x14601320130012e012c02220c013502]⟩,⟨2,0x413fde00e6227c7bba8a8,0x100102111100,[.raw 2 0x37df55f 10 0x140013f012c06012b02]⟩,⟨2,0x712df5c37fba22f4e7950,0x110112001110,[.raw 2 0x35d7f57 14 0x14601320130012e012c0a013502]⟩,⟨2,0xbc7c9fe2f569539ea439a,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d0219460f4505440a3f0a3e283c053705350f2f142e082002124619]⟩,⟨2,0x12dfe2515d95c49eb33a,0x110101201110,[.raw 2 0x35ddf57 27 0x14461e440543053b143a0a382d330a2e2823081e0c104117014202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13084.length) := [(0x2dcb8e16a2b347077063c,13,14),(0x2055c5c08abd03f2d49c54,13,53),(0x412f81a6d18482b77309a,13,55),(0xb08f78dca412d8a7acad6,13,70),(0x4238202775644af256436a,14,45),(0x9c96ca265fce50ea24634,14,50),(0x150bdb924b6db4a0f8e8e,14,64),(0x9b5c7c2c271aa8a3f2f7a,15,51),(0x1cbbbf34f64107f4265034,16,64),(0x38af639fe5366fd593c302,18,46),(0x1cc8f314790abe5552a308,18,55),(0x6101e784c06f143879767e,18,61),(0xa2e2758ed43e2701c0700,18,63),(0x20adedc296398e23e6067c,19,57),(0x14ba52b12dda71c59cc5e,19,61),(0x17e6f487c3c2883ffaffe6,21,46),(0xc220189caa23f69e7f576,22,45),(0x6d76edb1ed14f7a546f8c,22,46),(0x27e4f5506a0856170a2d78,22,55),(0x1a91f29d42a9d978304cc2,22,64),(0x286c73eb0e4492ed388814,23,35),(0x2b3a4ae9bd947b346039d4,24,35),(0x22bd1d5b173437d89d74a8,24,59),(0x18c7abf5e0f3d4c6b3d408,26,66),(0x2604ed26ac1b6d05b67f7e,26,70),(0x1134eabaac07619695e4d0,27,50),(0x136eb4dd02df124e9458e4,29,29),(0x5c831048c41a24a525428,29,44),(0x27ced4915f3d70ba22c7ce,30,51),(0x12776ec8037fdc92f936ea,30,59),(0x332d31a6a0355e70a66aee,31,51),(0x314b5a6bd5dd085bdc1dc,32,46),(0x1e58823dada0bc62c5064,32,60),(0xe05f0d24b1d3abff72b44,32,65),(0x2a37f0c2c195b2af4d4bc0,33,46),(0x3afeadb07f92ca9af5c620,33,57),(0x185821036ab65d6466f504,33,65),(0x105cfa0219a53a60e1f756,34,38),(0x535f5c61f8cd6af21de6c,36,38),(0x1bbd62db8426d33db0ceb,38,62),(0x862c9f270ccd280f11fb,38,69),(0x5d860c05d5ce802adbf49,39,59),(0x2bc55f0c5de193539b147,39,64),(0x305aa8eb6024e5f9ae473,39,66),(0x234d0440a6e74a57314a8,39,69),(0x64854ac7972049605c881,39,70),(0x3989685746f3723b4131a,40,46),(0x4efe2e052a04fc6f19b8,40,55),(0xfe5507f6dfe35425076e,40,59),(0x391c6589b7c4d718ad1f4,40,63),(0x1bcb23588bc035c714a95,41,51),(0x14c625ec4dda60a42866c,42,46),(0x1cacfdf3fc410ef0686,42,64),(0x1c6ae92255d89553048d60,44,47),(0x1443959eb75b63930d9bd,48,59),(0x31365bf2206915e48a8674,57,57),(0x512000bb9fe9dd3f1c5e2,58,65),(0x137f00e857f429d3ed2343,59,68),(0x4c02d7cf081093ffce69bc,60,68),(0x10309d569e2bf4a1afc721,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13084

namespace W113Vega13.C00.N13085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b2bb,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e013d01340130012e012c020d013202]⟩,⟨2,0x2271c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,73319,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,62144,0x110101002110,[.raw 2 0x35ddfd7 6 0x14202013402]⟩,⟨2,69728,0x110102001110,[.raw 2 0x35dff57 27 0x142020f3d053b0a370f35053105300a2d052c01280a1902173717]⟩,⟨2,20390,0x1001020111001,[.raw 2 0x1f7f57d 12 0x134020142013d0132022408]⟩,⟨2,0x27f89,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402014202]⟩,⟨2,0x1fa0f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,97217,0x101101210001,[.raw 2 0x375ddfd 34 0x1873f0a3d053c1e3b1e3514320f30462c022a012801b4220e1d161901be1b014002]⟩,⟨2,0x1f39f,0x1010010201110,[.raw 2 0x1df7f57 34 0x1400201873f0a3d053c1e3b1e3514320f30462c022a012801b4220e1d161901be1b]⟩,⟨2,3653,0x101101012001,[.raw 2 0x375ddfd 6 0x13f02014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13085.length) := [(18514,0,0),(36831,0,1),(36580,0,2),(36154,0,3),(36342,0,4),(35716,0,5),(35942,0,6),(35875,0,7),(35553,0,8),(36185,0,9),(36172,0,10),(36417,0,11),(36956,0,12),(18357,1,1),(36477,1,2),(35991,1,3),(36297,1,4),(35879,1,5),(36149,1,6),(35900,1,7),(35642,1,8),(36172,1,9),(36077,1,10),(36550,1,11),(36715,1,12),(0x2318b,1,53),(18216,2,2),(36326,2,3),(36360,2,4),(36064,2,5),(35950,2,6),(35851,2,7),(36129,2,8),(36039,2,9),(36092,2,10),(36503,2,11),(36588,2,12),(18513,3,3),(36462,3,4),(36236,3,5),(35548,3,6),(36021,3,7),(36917,3,8),(35941,3,9),(36336,3,10),(36057,3,11),(36356,3,12),(18166,4,4),(36179,4,5),(35914,4,6),(36003,4,7),(36382,4,8),(36047,4,9),(36202,4,10),(36315,4,11),(36454,4,12),(18337,5,5),(36362,5,6),(36205,5,7),(36729,5,8),(36111,5,9),(36090,5,10),(36398,5,11),(35782,5,12),(18493,6,6),(36639,6,7),(35855,6,8),(36579,6,9),(36214,6,10),(36183,6,11),(35776,6,12),(18492,7,7),(36060,7,8),(36642,7,9),(36551,7,10),(35488,7,11),(35761,7,12),(18676,8,8),(35878,8,9),(36203,8,10),(36235,8,11),(35809,8,12),(18278,9,9),(36379,9,10),(35858,9,11),(36047,9,12),(18230,10,10),(35753,10,11),(36132,10,12),(18586,11,11),(36455,11,12),(18476,12,12),(48435,16,53),(18417,22,35),(0x19466,24,51),(18090,29,53),(0x63e3c3,34,35),(0x928bc,34,36),(0x1f9156,34,44),(0x973d9,34,46),(0x47f21e,34,48),(0x12b079,34,53),(0x197d6a,34,55),(0x1b08ed,34,61),(0x1db154,34,64),(0x11499a,35,43),(0x23af9c,35,46),(5895,35,47),(0x85508,35,61),(0x3293fd,35,65),(41857,35,66),(0xb3cce,36,46),(0xa50fa,36,59),(0x257e6,36,60),(0x13ca2f,36,65),(0x11a9fc,36,66),(535,39,48),(11016,39,61),(14428,39,63),(0xcc3c5,43,48),(0x511ed,43,55),(0x54619,43,58),(0x2ca09,43,61),(0x20438,44,46),(0xcf63b,44,47),(0x4418b,44,53),(0x338b6,44,65),(0x119fc2,44,66),(0xcc82a,45,66),(0x85e05,46,46),(0xa94d0,46,48),(44514,46,53),(0x103356,46,56),(42634,46,57),(0x2ab23,46,58),(0x4eef6,46,61),(0x11b3e8,47,55),(0xcf882,47,61),(0x41d54,48,66),(0x23075,50,51),(0x6bf78,50,55),(67696,50,57),(0xc0bd6,50,61),(0x77743,50,63),(43815,51,52),(0xca907,51,55),(17948,51,59),(0xa0d68,51,61),(95136,51,62),(0xab2ac,51,63),(57200,52,61),(0x807ca,53,56),(0x765f3,53,57),(18281,53,60),(0x100eec,53,61),(94574,53,62),(0xa3b0c,53,66),(0x50995,55,65),(0x52253,59,63),(0x815d7,59,66),(0x1e0093,61,62),(20613,62,63),(0xa8236,62,66),(0x4ffec,63,65),(0x5d955,64,64),(0x23fef5,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20075,![4,3,2,0,1,-2,-2,-3,-2,-1,-1,3,4]),(587,![40,31,22,1,11,-20,-20,-32,-22,-12,-11,26,39]),(63458,![3,-4,2,-1,-2,-1,-1,3,1,0,-1,2,0]),(445,![12,-3,0,26,6,-22,-22,17,-1,7,22,-40,13]),(3179,![11,12,-5,-31,-11,-13,26,20,-40,20,5,-11,1])]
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
theorem conclusion : AffineWireTree.Solves t13085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13085

namespace W113Vega13.C00.N13086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6c4ff8ce652f10a8ae488,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xc3a3f20cd2ee4c60bcd58,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x19f7c456e83c934ed30050,0x1000120111100,[.raw 2 0x1fdf55f 31 0x341033e043d023902380637013501340230032c0e240218020f131b013202]⟩,⟨2,0x9bb89541545a4267c340,0x1100100211100,[.raw 2 0x17dfd5f 27 0x139023c41053c053b1e3528320530052f012a0a1d02190a174117]⟩,⟨2,0xb1b2f837592237742ac20,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xccd25e7d52c700f30ff10,0x1001102111000,[.raw 2 0x1f5f57f 25 0x1441143f233c0f380f370a350a2f0a2e0127021c3c15012d02]⟩,⟨2,0x1082e939ad90bc0b1dc6d8,0x1010010201110,[.raw 2 0x1df7f57 33 0x140027d3f053c143b28351e320f30502c022a012801b4220e1d1219041801be1b]⟩,⟨2,0x5756183498ad574b48fc8,0x110101211000,[.raw 2 0x35ddd7f 30 0x1fa414b3f193b193501962e642c0229032832221e1d1e1201fa17013102]⟩,⟨2,0xf43a91e4e239d49a56258,0x101101210001,[.raw 2 0x375ddfd 33 0x7d3f053c143b28351e320f30502c022a012801b4220e1d1219041801be1b014002]⟩,⟨2,0x2f332ef405e1d6ac8ff20,0x20010101110,[.raw 2 0x3ff7757 39 0x1410205ee3d01c83503a93305d52f06d22e082a1128058a2401fa2203f41d1e0f03a40e0def19]⟩,⟨2,0x9bcaeb9a4b858ec6a1b40,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x1a662a00a40f960667778,0x1000110101120,[.raw 2 0x1fd775f 6 0x13e02013a02]⟩,⟨2,0x93d9d088908de3d693228,0x110110201110,[.raw 2 0x35d7f57 31 0x19410f3f0a320a2c1e22041f041e061d021b021a04181010020f3c1b013502]⟩,⟨2,0x1ee2f39bf60e666ad53d8,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013e013b013a06]⟩,⟨2,0x129d263a39fa1f8c030b8,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x5550a1d48cd6df3522e20,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x47294aeaed5c1b7c4aaa8,0x11011200011,[.raw 2 0x3d75ff5 27 0x3c41053c053b1e3528320530052f012a0a1d02190a174117013902]⟩,⟨2,0x1835537d3da14016367d8,0x11211000011,[.raw 2 0x3d75ff5 10 0x13c0132013006013902]⟩,⟨2,0x7aa0b54477a9f4ea1f6d0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x663e679c190d878667c10,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x445e5f5b1e034e1ec1b0,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c040141013f013c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13086.length) := [(0x2385db1a2026b493e80350,13,46),(0x70216ceb163540b863bc0,14,14),(0x8de5249f15ff2d1617a40,14,50),(0x557a223817c29594590f0,15,47),(0x2b44a6599a9bf7b2707f38,15,57),(0x9bacaffc00e4b0f499a28,15,63),(0x1a202c32d379504fbeccd0,15,65),(0x14cfeb2e70a96b77fc5300,16,46),(0x1c3364d25184051eff27e0,16,56),(0x2d642676d5f52bbcbf6418,18,57),(0x113754d0441364a2f61348,19,56),(0x6491fe734cc8bc0c0800c0,20,65),(0x550410462cfe4d7c279d0,21,65),(0x8af0291e072026d38b0fe,22,46),(0x28ad5386a0ec7f28ac0de8,22,55),(0x8fe9cfb3430fe2c376d0e0,24,36),(0xc4c107e889acbec5824c0,24,51),(0x1bc01c2795122ad2905100,24,53),(0x9041010b3777d41b3c4e8,24,59),(0x23fec7becbfe768bc9480,24,61),(0x23fd342892c4bbbfac55f8,24,65),(0xa3900803ee3e39ff6d038,25,53),(0x881525aaad192ec3f9c88,27,63),(0x732562a5e71d73abd7dbf0,29,36),(0xce65d153cbc2eac68262e,29,46),(0x1be222b433fdcc729057f0,29,50),(0x4b29da12fd4ff1eb285a0,29,62),(0x24725a57fb76e6b02f63c0,31,51),(0x64530ef6e82d65d39a2660,32,36),(0xa37805b4ef1e9e6c3b3f0,33,34),(0xabe1b09e7c0dfedbdb2e0,33,62),(0x20535baaca0cfbee7a7778,33,65),(0x3c512e4dd17e124d251378,36,47),(0x4b40de103cafafef10ae8,38,63),(0xbe4bb4841e17c0ddc010,38,65),(0x71a188da3c444e77837b8,39,51),(0x92586eb0e1199166bb7d0,39,61),(0x1c7006f462a25e99ce9e5,40,46),(0x3660aeba9c8ced33b1ce8,40,48),(0x4cd70c68280170831694c,40,53),(0x5dfa7801bffcae929234,40,57),(0x14951f595aec6a68b463c,40,61),(0x8b71e42110b3f04a4984c,40,63),(0x416ee45e58fc0df4ddc5c,40,65),(0x1c40f7b0900a2eb802a35,41,46),(0xec18d1df477171168ae4,41,53),(0xb6a1fc085cf74915338,41,56),(0x888f4de362a379217885c,41,65),(0xeced285f4075a58f16e4,42,63),(0x3cb9ab5be3f77092d99d4,42,65),(0x2e90af17257630aa8193d0,43,58),(0x3b97e51acafa2270d0a7d4,44,47),(0x2b93f4e2041ab573da8abc,44,51),(0x6801fb6e05c4a1de28c80,44,62),(0x4a5752872c5f019aef697c,44,63),(0x430e6f1302dc532787cb4d,46,46),(0x1bb815f5467850230ffcf6,46,47),(0x5e6b159605fd4ed101fd36,46,56),(0x9f738909905a4ada01dedd,46,65),(0x60d33440f3035a0b849b8,47,52),(0x21e0433a64c5ff00445544,47,53),(0x4fc6c5727bb0fa88357db8,47,57),(0x499e063af2df37186ba52c,48,52),(0x5c7c1422c927fe3232f330,48,65),(0x81e8a85961a3874912f9c,51,51),(0x494f8a41b43ec2ee58cc68,52,55),(0x6a67ab7ffc42ab8ebe7078,52,61),(0x23644de68a028cdf9a5b64,53,53),(0x1901cc12d5d5fded0d3410,53,60),(0x453330032a71cd9feca360,60,60),(0x7fe3d4b17fe0b254eb0c5c,61,62)]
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
theorem conclusion : AffineWireTree.Solves t13086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13086

namespace W113Vega13.C00.N13090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6be28b10d9db034215f0,0x110101020011,[.raw 2 0x35ddff5 35 0x28e423c413c405a3f1e351e2e782d1e2c0529068c24322101e41d0c1907891b013602]⟩,⟨2,0x1618b9ffc5b95fadd748,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x8fcc05fe1483edbeb988,0x111021000011,[.raw 2 0x357dff5 29 0x13202054205410540053f0a3e0a370530052c0a2402200618020f1e19]⟩,⟨2,0x188439abcebb16e91a68,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013d02]⟩,⟨2,0xfc8b0aa6ce1d9400a6b0,0x121101010001,[.raw 2 0x375ddfd 25 0xf410a3d053b14330a320a2e0e1d021c04182813013f020304]⟩,⟨2,0x9abca9631bea13971e90,0x1000120111100,[.raw 2 0x1fdf55f 29 0x54205410540053f0a3e0a370530052c0a2402200618020f1e19013202]⟩,⟨2,0x71e2946a38a50f1645e0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x12cf59a00162933097c4,0x111001020011,[.raw 2 0x357dff5 29 0x13a02054205410540053f0a3e0a370530052c0a2402200618020f1e19]⟩,⟨2,0x92d27da8bc7abcf2e9cc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x759c5ad8bb5fab71da2c,0x110012001111,[.raw 2 0x35f7f55 17 0x142013e013601330132012d020d013c02]⟩,⟨2,0x22e38bf1965d9da9d2d4,0x110210001111,[.raw 2 0x35f7f55 10 0x1390132013006013c02]⟩,⟨2,0x9cc558077599f1ec1f78,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c06013f020304]⟩,⟨2,0x7840b5da38ccfbab6268,0x1001010210001,[.raw 2 0x1f77dfd 29 0x141020f420a3e053b143814330f300f2c02273c23021e0a1d021c3c19]⟩,⟨2,0xf4f89f2b2850469e3a34,0x1001010110002,[.raw 2 0x1f775ff 8 0x141020133020104]⟩,⟨2,0x345a1add39aff79ae7c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x5c964dcb39fbb1b6944,0x1020010101110,[.raw 2 0x1ff7757 25 0x13f0203040f410a3d053b14330a320a2e0e1d021c04182813]⟩,⟨2,0x5542b29e1825630a9c10,0x1001010121100,[.raw 2 0x1f7775f 35 0x13602028e423c413c405a3f1e351e2e782d1e2c0529068c24322101e41d0c1907891b]⟩,⟨2,0x3afc55e9422e16078dc,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b0138013706013202]⟩,⟨2,0x28820bfea630d3e6058c,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1390135013006013202]⟩,⟨2,0x277b1d4e8b7fdfe3b804,0x110010201111,[.raw 2 0x35f7f55 12 0x13901320130022308013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13090.length) := [(0x1ac4ab3f5362c8433cd44,13,66),(0x3e8ebc655c146a167348,14,14),(0x624dc19e8df0f649bf58,14,49),(0x1a550d31e0fceab71f940,14,50),(0x99b1a264615082e999dc,14,64),(0x33676831247fd9c120c92,14,66),(0x144cb5201cfb557700ff8,15,62),(0x10cb8db0038cbdab94a80,15,66),(0x1f5852a3ca438a2a2db24,16,51),(0xf8d848ddbc87017a5c,16,62),(0x2d5d7d722315b31d6ecc0,16,63),(0xa8686eddd5f8aaef4738,17,64),(0x2c7d72becdf6189b9bfc,18,64),(0x2e9f987630360581ad4b6,18,66),(0x6583b4eaf5a359ce392c,19,64),(0x191a24ad3be01ae68b822,19,66),(0x148bbc8c1be7b1594099c,22,62),(0x10167e9aed044f99484d0,22,66),(0x2b1cac0594b960fb590f8,25,34),(0x219306989ec6157e564cc,29,44),(0x2d06dcd19588a64908ecc,29,60),(0x20f8f0defd3a61dc40b46,29,66),(0x224608e03ce408a9e7be8,32,34),(0xd31223688964d79816808,34,36),(0x2c443d28f89423e877f0,34,40),(0x3b8006d5de97cd3a95e28,36,46),(0x1e5f8e3639b12c006f96,39,44),(0x49c8cabd52ac8c1b9146,39,53),(0x28f0133779f82209f630,39,55),(0xcb9e7e6857e6c572df8,39,56),(0x337e14d93944a569a808,39,60),(0x208d9d904860766d4020,39,61),(0x15fa842f2c13b4f0a02a,39,62),(0x2010bc6013992203ef0,39,64),(0x76c823dbe7ccecfd8d8,41,66),(0x66d1397382c6df1f08ca,44,47),(0x12d3b2bf374bf52635ea2,45,50),(0x1bfb98d479aa7886c5060,45,51),(0x285bf56ecbc17c049bd20,46,47),(0x1803c15faf349474800a6,46,48),(0x108787df9ba0ae9ba4378,46,56),(0x43474cafe415044526b64,46,59),(0x214c1b62e737b760b3813,46,66),(0xfefdd48188229faa4266,47,55),(0x35eb533a241618597ef2c,47,60),(0x65224cdf3ce603a48a1c8,47,61),(0x18a788e563a6544a47d2,47,63),(0x1ef7d512461a21e754544,47,65),(0x5dc77fc9d8f986ffd5aad,47,66),(0x68fb94601092f4d8eee3e,49,50),(0x1535b7244f55920f71d60,49,55),(0x37d9d3bd3a424ad5a9bd4,49,61),(0x328f4bd401a81e3db8092,49,64),(0x6e8977c3afd7683d886d4,50,51),(0x2510dacfbd6f2af4c7c28,51,54),(0x481d125199382aa101c46,51,55),(0x3cf38349c50baa68e29f6,51,57),(0x4c0a3b6c86eeb2d0669da,51,61),(0xf1b215da7cf281c6c0fc,53,53),(0x23100d4e5cff42da4dafa,53,55),(0x2b263014f793208477a9a,53,58),(0x2c903c240c9edfbac9efc,53,61),(0x39447b6e0bbe3c4f8d4c0,53,64),(0x3fa3501f51087c3299b42,53,65),(0x15736eb773506596a567c,56,64),(0x3f554112e70beb58ab3e6,57,64),(0x1f0e77eb44189dbb4fb5a,60,60),(0x1c59af129581d8eea37b2,61,62),(0x2fc30c7fd915f0dfe068,62,64),(0xc92d27d8a269ca8f1394,63,63),(0x22f898e47301c73877a8a,64,66),(0x3e64428f2842f52fd6bce,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13090

namespace W113Vega13.C00.N13092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9dabe2f,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x6213f9a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x34518b1,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e013d01340130012e012c020d013202]⟩,⟨2,0x1dac0d3,0x1001210101100,[.raw 2 0x1f7775f 10 0x142020304013a022404]⟩,⟨2,0x499d246,0x1020110101100,[.raw 2 0x1fd775f 19 0x1430142023f013401330130012e020f013a02]⟩,⟨2,0xd6a46b1,0x1001010110002,[.raw 2 0x1f775ff 10 0x14102013e013a013306]⟩,⟨2,0x3df9f71,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x6c2e625,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c06013f020304]⟩,⟨2,0x7f43e89,0x1010010200111,[.raw 2 0x1df7fd5 8 0x13f020004014302]⟩,⟨2,0x1cff5ec,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x141fb2,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x135020143013f0130020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13092.length) := [(0x675b2,0,0),(0xcf31d,0,1),(0xcefee,0,2),(0xce9f8,0,3),(0xced72,0,4),(0xcf048,0,5),(0xcee22,0,6),(0xceea0,0,7),(0xcf280,0,8),(0xcec49,0,9),(0xcf604,0,10),(0xceb98,0,11),(0xcedff,0,12),(0x67993,1,1),(0xcecc1,1,2),(0xceebb,1,3),(0xcf113,1,4),(0xced69,1,5),(0xcf38f,1,6),(0xcedb9,1,7),(0xcec3f,1,8),(0xcf19e,1,9),(0xcf02b,1,10),(0xcee0d,1,11),(0xcedbc,1,12),(0x53e3fc2b,1,51),(0x6768c,2,2),(0xcf2a2,2,3),(0xcf090,2,4),(0xcf0a5,2,5),(0xcf2ac,2,6),(0xcef22,2,7),(0xceeef,2,8),(0xcf4b5,2,9),(0xcebfe,2,10),(0xcf0d6,2,11),(0xcec01,2,12),(0x67847,3,3),(0xceb18,3,4),(0xcf158,3,5),(0xced13,3,6),(0xcf236,3,7),(0xcf2c5,3,8),(0xceec7,3,9),(0xcf0dc,3,10),(0xceef6,3,11),(0xcef0b,3,12),(0x2609cfe9,3,34),(0x1482e29,3,50),(0x34a9e3ef,3,62),(0x582364b2,3,63),(0x677c2,4,4),(0xcef6c,4,5),(0xcede0,4,6),(0xcee74,4,7),(0xcf17a,4,8),(0xceb49,4,9),(0xcf2c0,4,10),(0xced64,4,11),(0xcf18b,4,12),(0x67824,5,5),(0xceda7,5,6),(0xcf139,5,7),(0xceeba,5,8),(0xcefa5,5,9),(0xced0c,5,10),(0xcf0ca,5,11),(0xcf190,5,12),(0x676cb,6,6),(0xcefca,6,7),(0xcf059,6,8),(0xcead5,6,9),(0xcf304,6,10),(0xcee24,6,11),(0xcf267,6,12),(0x67855,7,7),(0xcefc5,7,8),(0xcf2fb,7,9),(0xcedf8,7,10),(0xcf06a,7,11),(0xcecb5,7,12),(0x67700,8,8),(0xcf087,8,9),(0xceb80,8,10),(0xcf28e,8,11),(0xcf16c,8,12),(0x6758d,9,9),(0xcf207,9,10),(0xcee65,9,11),(0xcf372,9,12),(0x67709,10,10),(0xcf0da,10,11),(0xcee49,10,12),(0x677d0,11,11),(0xceefd,11,12),(0x3676e744,11,35),(0x67588,12,12),(0xd2cfef,22,63),(0x31eff20d,29,35),(0x2a5ba5ff,34,35),(0x1bb228d7,34,44),(0xcba8ba9,34,46),(0xb56d61b0,34,55),(0xbd7cbb4,34,56),(0x164ff158,34,57),(0x56c1806c,34,62),(0x819fde68,34,63),(0x3ed4812c,35,46),(0x17734087,35,47),(0xe44d321,35,48),(0xaf7076,35,50),(0x1aa55644,35,62),(0x76233fb4,35,64),(0x8170e130,35,65),(0x3841b3f1,35,66),(0x1c89a7d,36,46),(0x3173c92,39,44),(0x4717734,39,55),(0x36ae04,39,56),(0x20e7d4,39,61),(0x248d6a3,39,63),(0x16a346f6,43,63),(0x11adf13a,44,46),(0x10ee5399,44,47),(0x26a11fa,44,51),(0x1777d1dd,44,53),(0xb4c99ee,45,51),(0xcb57c99,45,53),(0x48bb95c,46,47),(0x1da6b811,46,48),(0x246ee5a2,46,51),(0x2ae4568,46,53),(0x393560fb,46,56),(0x46bee3b,46,57),(0x8df8431,46,62),(0x2335e82f,47,63),(0x202b5f0f,48,51),(0xc212562,48,53),(0x3ac5d2a,49,63),(0x195480d5,50,51),(0x67466a1,50,54),(0x1ddc6499,50,55),(0x3093e28a,50,58),(0x15f45657,50,63),(0x8f4040e,51,55),(0x167151af,51,58),(0x33017212,51,61),(0xd041295,51,63),(0x4a851fe3,53,54),(0x4d767d81,53,55),(0x891b5af,53,56),(0x19c91000,53,57),(0xeef89c5,53,64),(0x6a4da14,57,62),(0xde69eef,58,62),(0x48cd2a32,61,62),(0xed7bbc2,62,63),(0x86101ed,64,64),(0xe196ed8,64,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x125534,![1,4,4,1,0,-2,1,-1,-3,0,-3,4,4]),(0x2db662,![10,40,5,-17,-19,6,-13,15,-28,3,23,-24,-6]),(0x5563d,![40,36,12,6,27,-24,-10,-16,-21,-21,-3,9,23]),(0xa93a4,![40,12,14,16,-4,-32,1,19,-34,-16,-7,11,37]),(0xf78fe,![26,3,-27,-40,21,-17,3,-21,1,-22,37,10,-8]),(10491,![31,-22,-32,21,29,-1,33,-16,-16,40,-35,17,-21]),(0x105fad,![9,40,10,-6,6,-26,22,-14,-17,-7,1,1,13]),(0x31f19,![13,4,-27,-4,40,19,-18,-37,8,-19,11,-25,7]),(0x4cb3272,![4,-3,-4,4,3,-2,3,0,-2,4,-3,0,0]),(0x90a58,![40,37,-7,-11,17,-32,12,-13,-23,-18,16,-12,13]),(0xc31b5,![9,9,22,37,-40,-22,-3,38,-15,-1,14,13,-1]),(19267,![11,-18,-24,40,21,9,14,-1,-28,17,-14,2,13])]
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
theorem conclusion : AffineWireTree.Solves t13092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13092

namespace W113Vega13.C00.N13093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x878b4efdd2ac58ac92,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x16789f54334adc279da,0x110101001211,[.raw 2 0x35ddf75 10 0x1380133013206013d02]⟩,⟨2,0x1bc074bd396cbc4ec9a,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02013a0224020306]⟩,⟨2,0x1d67a133fc05010e15c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x41c54e5d8628cd4d992,0x1001010110002,[.raw 2 0x1f775ff 10 0x1410201380133013206]⟩,⟨2,0x623b85e1bdaa8f5784,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e013d01340130012e012c020d013202]⟩,⟨2,0x364a68dabc3185210e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x2f49b07f2690ab25f4a,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206014102]⟩,⟨2,0x13eb07e8585aba720b0,0x1001010210001,[.raw 2 0x1f77dfd 12 0x14102013e013b013a020308]⟩,⟨2,0xdce595ce71a0fb1ad0,0x111021000011,[.raw 2 0x357dff5 17 0x13202013e013d01340130012e012c020d]⟩,⟨2,0x27a0e7de32a0999c332,0x1020110101100,[.raw 2 0x1fd775f 19 0x142013f013b01340130012e0203020f013a02]⟩,⟨2,0xeb91536006aa15a218,0x1001210100100,[.raw 2 0x1f777df 10 0x14202013a0224020306]⟩,⟨2,0x12e998aee4347c20576,0x2110010000111,[.raw 2 0x35f7fd5 10 0x143020b04013c020304]⟩,⟨2,0x297f01c841c4c8a8b2,0x1010010000211,[.raw 2 0x1df7ff5 10 0x14302012c0209020306]⟩,⟨2,0x1e2ef6ff2912dfd9736,0x1010010001211,[.raw 2 0x1df7f75 10 0x143020304012c020904]⟩,⟨2,0x5b95b87101b7b383c42,0x2010010000111,[.raw 2 0x3df7fd5 10 0x14302013c020b020306]⟩,⟨2,0x28b87cb61e099b9bf98,0x121001010011,[.raw 2 0x377ddf5 19 0x13a020142013f013b01340130012e0203020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13093.length) := [(0x18d97c14692213ffef8,1,39),(0x1896585811b734b52af0,1,46),(0x888f3bd8243052f40b0,3,14),(0x47e0c10acae1834cb34,3,16),(0x4d81e0eb97188d248f0,3,31),(0x9507c1ebf14e1d1a7dc,13,35),(0x26ca021dadb10c3e28,13,67),(0xfc6e1c17f3d93094416,14,50),(0x4d631e1d85dce92c460,14,62),(0xc123ae0eec7236d7244,15,35),(0xb19608383b9b108fca4,16,67),(0x8c39dfacc7c8de20212,18,50),(0xc12ea0add10917bd22e,18,62),(0x4abba55d98983ac6ce,22,55),(0x38c421bc317940f1fd4,22,62),(0x19635ed6282fd383d60,23,34),(0x40b42297a25e901e8bc,24,35),(0x2eb4abfc5ac9ba88b5c,25,35),(0x39303a3340ab8612b9e,25,53),(0x23ea09a0c58f8468420,26,35),(0x12ae840be4bb8be21cc,26,67),(0x1eb74f20cb631873b08,29,29),(0x14803c221ee1b42efca,29,46),(0x3c6aa0f252824ae1dda,29,50),(0x22e74e04fce8eb9f334,29,60),(0xb1d1e7d7002244098e0,30,34),(0x2e4da17f834c15ae0a2,30,47),(0x43a5f3f9a233a651c68,32,34),(0xea9292714a40d19afa,34,40),(0x18604b537c2503e022aa,34,48),(0x51bd77ed418ade47210,34,55),(0x18faa52cf57767864e8,35,41),(0x83ba2a2e132e402126a,35,56),(0x18ec81eb7f9fdee6b8a4,35,64),(0x120ee5a6ac14f49516d8,35,65),(0xba11f85ec2b1431fd8a,35,67),(0x293289b404255509f52,39,44),(0x6bfbb03a94c99a4c90,39,45),(0x100a998d749620afee9,39,48),(0x61f02175d40205fc23,39,50),(0x24f2fb98fbe668d6447,39,54),(0x12158e6e0e0a275a254,39,61),(0x21277540240f1e4262a,39,62),(0x204abb3df6ddf7cd4f,40,50),(0x5e7d5774d59d160d5f,40,62),(0x65177a0ce767e23a3ab,44,60),(0x70e0b7248fb344ac616,45,67),(0x59a34290c14dcff17a8,46,49),(0xddf99a7e5a7e9cd7fc1,46,50),(0x2ed7c7ce204da4c1189a,46,51),(0x12599394ed9d300d0030,46,53),(0x12495962b5dd8133e3e4,46,62),(0xa20bee49c9c684ce158,47,55),(0xd70382fe8e2a99ae683,48,48),(0xf378bdb453d224ba78d,48,59),(0xcb1d857efef22fe66a0,48,63),(0x23dd11068fb8e19a596,49,64),(0xd17ceac6d40065df752,50,51),(0x16ed08beca3550c394f,51,62),(0xd6b8cd9e2662cc13681,51,63),(0x43acfec66f5c987075,53,56),(0x56c39266f2b0abfde5,53,61),(0x1fb43dbffb12ddbe1c04,53,62),(0x39613c6aa6f3df1a4b2,53,63),(0x110a932259953ecc87c6,53,65),(0x10353d90db00d75176c6,54,67),(0x14ba1a867e94e6c45153,55,57),(0x74c077381b0a638ba2,55,67),(0x18b9731bc68b35a93b38,56,58),(0x1646af1ed3877b640432,56,64),(0x1a6f0276c338415baf6f,57,57),(0xbd2693e53800d1f4918,58,58),(0xe5027b12c92896275cb,63,67),(0x4abbd6880baece77edc,64,64),(0xe3abfcf1d5f9bfdb08e,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13093

namespace W113Vega13.C00.N13094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,30755,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x1d938,0x110101002110,[.raw 2 0x35ddfd7 6 0x14102013402]⟩,⟨2,58744,0x110102001110,[.raw 2 0x35dff57 27 0x141020f3d053b0a370f35053105300a2d052c01280a1902173717]⟩,⟨2,76042,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x2b15d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,30270,0x110201001110,[.raw 2 0x35fdf57 12 0x14102013d0132012f022408]⟩,⟨2,10778,0x1001020111001,[.raw 2 0x1f7f57d 12 0x134020141013d0132022408]⟩,⟨2,0x2216f,0x1001010111002,[.raw 2 0x1f7757f 14 0x13402014101400135013201300a]⟩,⟨2,7441,0x1001010110201,[.raw 2 0x1f775fd 27 0x1e405a3d1e3523341e331e311e301e2d01280c1d0a1a7817014102]⟩,⟨2,5203,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402014102]⟩,⟨2,0x1ebbc,0x1010010201110,[.raw 2 0x1df7f57 12 0x13f0203040132012f012c06]⟩,⟨2,0x1e491,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,45891,0x121101011001,[.raw 2 0x375dd7d 23 0x53605340a330532052e061d021c02180a031413013f02]⟩,⟨2,34057,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c06013f020304]⟩,⟨2,13633,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13094.length) := [(21597,0,0),(42096,0,1),(43044,0,2),(42397,0,3),(43173,0,4),(43022,0,5),(43019,0,6),(43856,0,7),(44841,0,8),(43152,0,9),(43900,0,10),(42509,0,11),(42133,0,12),(21443,1,1),(42222,1,2),(42849,1,3),(43721,1,4),(44106,1,5),(44101,1,6),(42854,1,7),(44161,1,8),(44002,1,9),(43408,1,10),(42235,1,11),(41807,1,12),(0x773aa,1,63),(21548,2,2),(43103,2,3),(43115,2,4),(43309,2,5),(42990,2,6),(43982,2,7),(43971,2,8),(43010,2,9),(43720,2,10),(43253,2,11),(42839,2,12),(22241,3,3),(42842,3,4),(44022,3,5),(43681,3,6),(44077,3,7),(42374,3,8),(43479,3,9),(43127,3,10),(43710,3,11),(43464,3,12),(0xfe5ce,3,46),(0x7c444,3,63),(21716,4,4),(43290,4,5),(43729,4,6),(42751,4,7),(43536,4,8),(43723,4,9),(43129,4,10),(42520,4,11),(42674,4,12),(21830,5,5),(43723,5,6),(42870,5,7),(42123,5,8),(43621,5,9),(42765,5,10),(43538,5,11),(43825,5,12),(21773,6,6),(42433,6,7),(42500,6,8),(43434,6,9),(42952,6,10),(43729,6,11),(43788,6,12),(22073,7,7),(42521,7,8),(42450,7,9),(43342,7,10),(44629,7,11),(44601,7,12),(21700,8,8),(42723,8,9),(43163,8,10),(43460,8,11),(44044,8,12),(21699,9,9),(43030,9,10),(43601,9,11),(43679,9,12),(21584,10,10),(43433,10,11),(43693,10,12),(21348,11,11),(42450,11,12),(0x3b068,11,51),(0xbf7d9,11,63),(20943,12,12),(17651,14,65),(0x46303,24,51),(0x295d4,26,63),(0x33573,27,65),(0x2372b,29,53),(59207,29,64),(0xcdfdb,32,34),(0x3b96c,32,46),(0x29163,32,47),(0x19f00,32,64),(0x62251,33,65),(0x116be1,34,36),(0x296036,34,48),(0x21428a,34,52),(0x2c19e4,34,55),(0x32c143,34,57),(0x43b3f,34,63),(35854,35,39),(0x8ee13,35,43),(0x17b6c5,35,46),(0x15ce97,35,47),(0xca7ec,35,50),(0x97bd6,35,63),(0x13e955,36,46),(45432,36,59),(0xc66f5,36,65),(8568,39,48),(0x113f47,44,47),(0x1a890,44,53),(0x4fc5c,44,64),(0x1af01,44,65),(0x25b0c,45,50),(0x3ea2c,46,48),(0x1f17f,46,52),(0x1065ce,46,55),(0x1036a2,46,56),(0xa06eb,47,48),(0xe1dde,47,55),(0x1414d0,47,61),(0x5b487,48,51),(0x72170,48,63),(0x77346,50,50),(0x10d458,50,51),(0x5ce92,50,53),(0x13896b,50,61),(0xcac8a,51,55),(52543,51,61),(66736,51,62),(0x5d1fb,51,64),(34949,53,58),(0x430e7,53,61),(0x103f49,53,64),(47355,56,63),(0x84498,58,63),(45504,58,64),(0x501df,59,62),(0x2a823,59,64),(0x425d2,59,65),(0x1566be,61,62),(0x207cd,61,64),(0x18822,61,65),(0x9ed90,63,63),(0xf43ff,63,65),(1962,64,64),(0xaac2d,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1075,![28,32,16,5,7,-14,-14,-22,-27,-12,-11,26,40]),(6830,![4,-2,2,-4,-1,-4,-3,2,4,-2,2,0,0]),(264,![40,-21,20,-36,-7,-39,-34,16,40,-25,17,-4,-2]),(30460,![1,-2,1,-3,-2,2,3,0,0,0,-4,4,-1]),(417,![6,25,-11,-29,22,-2,7,-40,16,10,-4,-21,-14]),(261,![17,20,31,2,-30,-23,22,19,-18,23,-21,-40,-10])]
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
theorem conclusion : AffineWireTree.Solves t13094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13094

namespace W113Vega13.C00.N13096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3af79,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1c5e9,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,97963,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,96348,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013e013b013a06]⟩,⟨2,61135,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,91243,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,13050,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,7820,0x1000110101120,[.raw 2 0x1fd775f 6 0x13e02013a02]⟩,⟨2,0x420b7,0x2110010001111,[.raw 2 0x35f7f55 10 0x1410140013906013c02]⟩,⟨2,4191,0x1010010201110,[.raw 2 0x1df7f57 14 0x140013f0139060132012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13096.length) := [(968,0,0),(1444,0,1),(529,0,2),(1054,0,3),(1610,0,4),(850,0,5),(1610,0,6),(1072,0,7),(1986,0,8),(241,0,9),(2425,0,10),(1142,0,11),(757,0,12),(165,1,1),(1685,1,2),(436,1,3),(1014,1,4),(928,1,5),(1068,1,6),(2674,1,7),(1396,1,8),(2465,1,9),(717,1,10),(1118,1,11),(1247,1,12),(1178,2,2),(1515,2,3),(721,2,4),(1387,2,5),(1429,2,6),(1479,2,7),(895,2,8),(2296,2,9),(976,2,10),(2015,2,11),(1370,2,12),(1649,3,3),(1636,3,4),(1992,3,5),(1252,3,6),(1108,3,7),(856,3,8),(621,3,9),(1173,3,10),(1322,3,11),(2275,3,12),(0x112201,3,46),(0x842f1,3,59),(0x12d19e,3,63),(829,4,4),(1348,4,5),(1414,4,6),(1376,4,7),(1948,4,8),(547,4,9),(1593,4,10),(582,4,11),(1335,4,12),(1250,5,5),(842,5,6),(1488,5,7),(1881,5,8),(1198,5,9),(857,5,10),(522,5,11),(1253,5,12),(759,6,6),(1556,6,7),(891,6,8),(1612,6,9),(1211,6,10),(1662,6,11),(1809,6,12),(297,7,7),(1326,7,8),(1539,7,9),(1247,7,10),(1522,7,11),(1239,7,12),(586,8,8),(1737,8,9),(375,8,10),(738,8,11),(1941,8,12),(1328,9,9),(816,9,10),(1355,9,11),(758,9,12),(1195,10,10),(2671,10,11),(1398,10,12),(1541,11,11),(717,11,12),(711,12,12),(0x6e59c,24,64),(0x111ea6,29,35),(0xb4120,29,36),(0x385f4,31,64),(0x42e2d,34,36),(0x6492c,34,44),(0x35a047,34,45),(0x782dc,34,46),(0x362dc7,34,48),(0x22b0de,34,55),(0x220947,34,56),(0x1aba94,34,57),(0xb5d4f,34,62),(0x259a7,34,63),(85906,34,65),(48416,35,39),(0x22a124,35,46),(0x367815,35,47),(0x1cebff,35,63),(0x33f2c,36,46),(0x1c2b9c,36,47),(0x7c794,36,56),(0xf1866,36,58),(0x40a5ce,36,64),(29148,39,44),(33214,39,48),(12622,39,65),(0x29c3e,44,47),(0xb110f,44,51),(0x2b2e5,44,53),(0x9e663,44,63),(0x4b8e9,45,51),(0x123d55,45,63),(0x1c252e,46,48),(0x6f387,46,51),(0x1be99c,46,56),(0x28740,46,57),(0x430d2,46,58),(0x88b14,46,65),(0x22e41,48,63),(0x507ff,48,64),(0x1d9c1,49,63),(0x132041,50,51),(0x2a73ad,50,56),(0xdc349,50,58),(0x37cdd6,50,64),(0x55cb2,51,55),(0x6d985,51,61),(0x2040e4,51,62),(0x545a0,51,63),(0x4dd68,51,64),(0x99e43,52,63),(0x10f1f0,53,55),(0x150d44,53,56),(0xab053,53,61),(99682,53,65),(10702,54,59),(13006,54,63),(0x640ad,56,59),(0x1665c1,56,62),(0x237ad,57,63),(59587,58,62),(0xbad04,58,65),(27803,59,64),(0x309929,61,62),(0x1c372f,61,64),(0xe04d5,62,63),(0x47691,64,65),(0x76542,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(421,![7,-40,2,-9,-2,-10,-11,32,10,4,3,-15,-6]),(42,![33,1,-40,-7,29,8,-6,-17,16,-38,13,-26,-1]),(33686,![0,3,0,-4,0,1,-1,0,2,3,-3,-3,-1]),(1593,![3,-29,1,40,0,-9,7,-3,-20,-28,26,27,12]),(236,![33,-9,-5,-16,16,15,-25,0,-40,20,-19,20,24]),(1427,![17,11,-5,-32,-4,-40,16,2,-6,4,23,22,-10]),(1009,![8,40,-14,-13,14,8,0,-29,11,-14,7,-12,-7]),(994,![29,-20,-33,-35,13,5,-40,27,18,21,-11,-38,5]),(2208,![17,-1,2,-24,-7,13,-23,-1,-20,5,25,40,-23])]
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
theorem conclusion : AffineWireTree.Solves t13096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13096

namespace W113Vega13.C00.N13098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa33946,0x1100100121100,[.raw 2 0x17df75f 21 0x139020141013f013d023a01370132013002240211]⟩,⟨2,0x4ea3753,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e013d01340130012e012c020d013202]⟩,⟨2,0x792cfa1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x313b393,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0x7c062d2,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0xaf98355,0x1001010110002,[.raw 2 0x1f775ff 8 0x142020133020104]⟩,⟨2,0x294ae3e,0x1102111000,[.raw 2 0x3f5f57f 10 0x141020131012e012d06]⟩,⟨2,0x68a849f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x59299bb,0x101101210001,[.raw 2 0x375ddfd 14 0x132012f012c060140013f013906]⟩,⟨2,0x41ae8f3,0x1110010200111,[.raw 2 0x15f7fd5 12 0x131012e012d022208014102]⟩,⟨2,0x43bd71,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x135020141013f0239023201300a]⟩,⟨2,0x17cfc50,0x110110201110,[.raw 2 0x35d7f57 14 0x141013f0239023201300a013502]⟩,⟨2,0x41f80c0,0x1010010201110,[.raw 2 0x1df7f57 14 0x140013f0139060132012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13098.length) := [(0x94863,0,0),(0x129eb0,0,1),(0x12a1cb,0,2),(0x129d23,0,3),(0x1297e2,0,4),(0x12a2a4,0,5),(0x129bd2,0,6),(0x129b4a,0,7),(0x12a309,0,8),(0x129742,0,9),(0x129eac,0,10),(0x12980d,0,11),(0x129acf,0,12),(0x94764,1,1),(0x12951f,1,2),(0x129fdb,1,3),(0x12a10c,1,4),(0x129f28,1,5),(0x129dd2,1,6),(0x129c66,1,7),(0x129b4f,1,8),(0x129fca,1,9),(0x129d5e,1,10),(0x129e91,1,11),(0x129a85,1,12),(0x55318c45,1,51),(0x34da5a83,1,63),(0x9476c,2,2),(0x129ce4,2,3),(0x12a4e1,2,4),(0x129d6e,2,5),(0x129fbb,2,6),(0x12978b,2,7),(0x129ee1,2,8),(0x12a0c5,2,9),(0x129d8f,2,10),(0x129a50,2,11),(0x1297a4,2,12),(0x94d7c,3,3),(0x129b17,3,4),(0x129d9a,3,5),(0x1299b5,3,6),(0x129d13,3,7),(0x129dcd,3,8),(0x129b91,3,9),(0x129e13,3,10),(0x129b60,3,11),(0x129ae8,3,12),(0x4d671d67,3,63),(0x94af6,4,4),(0x129e6e,4,5),(0x129a2e,4,6),(0x12a06e,4,7),(0x129b79,4,8),(0x129a72,4,9),(0x129ce4,4,10),(0x129c5d,4,11),(0x129d5d,4,12),(0x949de,5,5),(0x12a0c0,5,6),(0x129de1,5,7),(0x129870,5,8),(0x12a0ac,5,9),(0x12976c,5,10),(0x12a087,5,11),(0x12a106,5,12),(0x94ac7,6,6),(0x129cd4,6,7),(0x129d03,6,8),(0x129668,6,9),(0x12a24a,6,10),(0x129e37,6,11),(0x129c05,6,12),(0x94be3,7,7),(0x12a1a0,7,8),(0x129a9a,7,9),(0x129e54,7,10),(0x1299fd,7,11),(0x129b5f,7,12),(0x94971,8,8),(0x12a065,8,9),(0x129b29,8,10),(0x12a150,8,11),(0x12a031,8,12),(0x949bd,9,9),(0x12a334,9,10),(0x129d43,9,11),(0x129deb,9,12),(0x949ed,10,10),(0x129c0d,10,11),(0x129e17,10,12),(0x94b3a,11,11),(0x129886,11,12),(0x94bd0,12,12),(0x3cc7e857,29,35),(0x22a9ceb,29,63),(0xa60abc4,33,46),(0x2eb413ba,34,48),(0xc5fb56a0,34,55),(0x2afd2d50,34,56),(0xc8a483bc,34,57),(0x75ebea3,34,61),(0x66a71368,34,63),(0x5af932a0,34,65),(0x2bb099d4,35,46),(0x2248e5ca,35,47),(0x287be622,35,49),(0x15d59e23,35,57),(0x18ca35b3,35,61),(0xe372099,35,62),(0x2466d88a,35,66),(0x20a6767,39,44),(0x1af8765,39,48),(0x2a4f3ac,39,55),(0x5007a5,39,56),(0xbdf642,39,63),(0x258e8083,43,64),(0x25e3281,44,46),(0x3eeb0abb,44,47),(0x29850960,45,47),(0x256e6d39,45,51),(0x19861b9e,46,48),(0xd72df9d,46,51),(0x131437c,46,55),(0x50f7c342,46,56),(0x786b82d,46,61),(0x10ddfb2d,46,65),(0x89fc5b8,47,63),(0x142bd88e,47,64),(0x7b4c03,48,51),(0x5aa1a56,48,64),(0x8692266,49,64),(0x2ab0fcb1,50,57),(0x58d11775,50,58),(0x2adb7f5,50,61),(0x1d12e009,50,63),(0x279c6636,51,55),(0xb0b42cc,51,56),(0x13c24cab,51,57),(0xe44ba08,51,58),(0x18d2b788,51,61),(0xaa69ac3,53,54),(0x39080332,53,55),(0x108fe4e1,53,56),(0x5ddde07b,53,57),(0x49bf72b9,53,61),(0xc6df46,53,62),(0x3f15ab4a,54,62),(0xb9145be,55,64),(0x2c52585,56,64),(0xca656ef,57,62),(0x26529168,58,62),(0x33e1d313,61,62),(0x16bd90fc,61,64),(0xef8f846,62,63),(0xe97d055,63,64),(0x1e79c8bf,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9bd57,![25,40,7,8,19,-9,-5,-23,-14,-13,-6,10,16]),(0x3504f,![3,-17,32,12,-14,-11,14,22,-40,10,-15,21,19]),(0x113579,![10,-40,-27,32,30,-30,31,-23,14,1,1,24,3]),(0xb43b0,![29,11,-24,-5,1,-5,16,9,-19,40,-15,-22,-21]),(0xdb524,![18,40,-8,-18,20,-15,-7,-26,10,-19,8,-4,12]),(0x3683c,![21,-37,-40,0,24,26,-31,-6,-8,-9,34,3,-4]),(0x893b7,![40,-5,3,-4,2,-25,-10,18,-16,16,-16,24,7]),(0x1ad99c,![4,-15,-25,17,31,-4,18,-16,18,22,-40,-23,8]),(0xc5783,![30,39,13,4,7,-34,-9,2,-30,-12,6,20,40]),(0xc871f,![13,1,-37,1,22,16,-40,-1,8,-3,19,-16,12]),(0x182154,![18,1,1,40,-15,-15,-10,12,16,5,0,-2,-18]),(0x9aae4,![26,-22,-40,4,27,-23,36,-6,-15,35,-16,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t13098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13098

namespace W113Vega13.C00.N13099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6bf0b9edb4599a4a6,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e013d01340130012e012c020d013202]⟩,⟨2,0x2225e77f2102dc63c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x142013d012f06013202]⟩,⟨2,0x5b542923307fed31e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x2e534dbab5a1e63a,0x1100100121100,[.raw 2 0x17df75f 21 0x139020141013f013d023a01370132013002240211]⟩,⟨2,0x32c9463d3aa31366,0x1100100111200,[.raw 2 0x17df57f 14 0x139020142013d0135013201300a]⟩,⟨2,0x3abc1d87719f94530,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013602]⟩,⟨2,0x3844434268f0ffdda,0x110102001110,[.raw 2 0x35dff57 27 0x142020f3d053b0a370f35053105300a2d052c01280a1902173717]⟩,⟨2,0xfff6a06fd58fa5ca,0x110101001210,[.raw 2 0x35ddf77 10 0x14202013d012f012d06]⟩,⟨2,0x150a7676bf85c0fa8,0x1001020111001,[.raw 2 0x1f7f57d 12 0x134020142013d0132022408]⟩,⟨2,0x898acfc95cfc74e8c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402014202]⟩,⟨2,0x596cb340d37d1cd36,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x15d0a21e0ea0cdd96,0x110012001111,[.raw 2 0x35f7f55 10 0x1400139012d06013c02]⟩,⟨2,0x205d0324897d32554,0x110110201110,[.raw 2 0x35d7f57 10 0x1420222020706013502]⟩,⟨2,0x4c875613af756790e,0x1010010201110,[.raw 2 0x1df7f57 14 0x140013f0139060132012f012c06]⟩,⟨2,0x30a7c1ed07a5c3e72,0x101101210001,[.raw 2 0x375ddfd 14 0x132012f012c060140013f013906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13099.length) := [(0x2616e9eaea435d7e8,13,34),(0x20b41be562e64436c0,14,35),(0x17a0eff1a645a252bc,14,55),(0x384f606de9bea126e4,15,34),(0x50862529329766b68,16,64),(0x1b5757b1b42dde7756,16,66),(0x1df9f49b842d3529c0,24,34),(0x1c30b57313239b2840,24,51),(0x62a21497350506d3e,24,64),(0x673ed088960847458,25,34),(0x19e8b496ebe933158,25,63),(0x1a1a2845ea04b1f7e8,26,34),(0xa0548bd7961297e36,26,47),(0x9fe6b096e3304a1d2,29,53),(0xa80e3243573724ecc,29,63),(0xa1c0a09026ead7182,32,46),(0x3ffaf2ff4ac37ae8c,32,62),(0x50bf7c47eadec3814,33,46),(0x22bad8098f7329b14a,34,48),(0x11fbbaeb10e094f436,34,55),(0x1f27bd123b50cece98,34,56),(0x8523394a3b5db35dc,34,64),(0x826a7192f820f190,35,39),(0x36badcf4ea4cd3510e,35,43),(0x3569a784e758640770,35,46),(0xb124b1cf18c6ee6e8,36,59),(0x4167b5454fa3c044a,36,65),(0x875613bc51eb9cbe,39,48),(0x115e4d0cb60453cea,39,61),(0x269c12efb9be68fa,39,65),(0x1386946712c015465,43,58),(0x1d2fee616b9956e91e,43,61),(0x321d7f050f460924bd,44,47),(0x1a266cc8abb834a97a,45,47),(0x59509aa6fc685d7eab,45,66),(0x1e58db76cc0ee5936f,46,46),(0x253e64529a2b4773c9,46,48),(0x152436dc2195e15e53,46,52),(0x36143a6f2be3882743,46,56),(0xba58ff6f48fa4a851,46,64),(0x939a180817a7b86f2,46,65),(0x1cc7f967a4b6e3ebe4,47,48),(0x3d5d66ee1fefbf21b1,47,55),(0xd486fea31aa125ad5,47,56),(0x8b7d4ea747ae9f19c,47,58),(0x1176f1e09e17cc68ce,47,61),(0x4231577d3d85fe9b,48,48),(0x97d2d8a878684bac9,48,51),(0x11abf15c62b23b587e,48,64),(0xb277b90ab9f84c257,49,53),(0x90a3ad7eb580382ca,49,58),(0x1aa2d575adf4272590,50,51),(0x9bd20ef6b18141ed7,50,55),(0xd49d2609d8d2bad5e,50,61),(0xcec99ff4c02ec898f,51,51),(0x11223500d39f117de0,51,61),(0x15126f46b2975c462c,51,62),(0x64701601e2d6a7a364,53,57),(0x3e49bbf6c42eea29f,53,58),(0xbf8eaa919407d347,53,61),(0x5187808215b828aab,56,56),(0x10f8294eb9d19c156,56,57),(0x376448316d021a9cdd,56,63),(0x1db65832a29a157d3b,56,66),(0x27d84c2c8459cffb60,57,57),(0x36add5d47a7d57d6d7,57,66),(0x63e6b7c502885ff8f,58,58),(0xb81d91902a7695e5f,59,59),(0x35686e2803fa8d3bf,59,65),(0xc22dcf95b88c4f5fc,60,65),(0x645fa77f6dd2a9472a,61,62),(0x96018c260b1eb2471,62,66),(0x6e3b02dbeb321ca66,63,63),(0x2122abb26c1086d8e1,63,64),(0xaf3cdda93f50dfc9d,63,66),(0x25273420201b1e4700,65,65),(0x4d5bb5abca68dd963,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13099

namespace W113Vega13.C00.N13101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1df475fc6e6cc0a444,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x7fe11fbada6ee684da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x49089eb07efab7efe8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x435269c4f9ade4c89e,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x469ab86482743821b2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x2c055a26c2eecd2858,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x344846ce03fe4fd0fa,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3556b34d6801447c3a,0x110101211000,[.raw 2 0x35ddd7f 21 0x53b0f3a0532052e14230220061d02180a11013102]⟩,⟨2,0x2b4f70931fc028c6a0,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x2eee1c3e939f593bb8,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13102053b0f3a0532052e14230220061d02180a11]⟩,⟨2,0x198b7fc9cdd93b752a,0x110002011011,[.raw 2 0x35ffd75 12 0x13b02013a012c012b020908]⟩,⟨2,0x1159e15585c38580f4,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13101.length) := [(0x5832120c3e97c21b26,2,39),(0x18482242b788db7d10,13,34),(0x1a2bb5ebbe9ff376fa,13,59),(0x2b010860bbd90f9270,14,58),(0x108057e921783a49fac,14,59),(0xde4ae3549aca00fd18,15,34),(0x782ba46e9d2a255f52,15,53),(0x2af93b22b2e647ca640,15,58),(0xe4f5b9fdb6349cd1c8,15,59),(0xf234abd5e71f48d37a,16,59),(0x313aff019bc83cdd2e,17,53),(0x12cfedb4281a0e66b0,18,59),(0x11a43b9a82966fc2ec,19,53),(0x35f89d938877173702,19,59),(0x10ea21859ee77c5bf0,21,34),(0x7ea705da351a31b8c0,21,35),(0x44edfc93698f2dccb8,21,53),(0x9a0646653f8dfa9db2,21,58),(0xbf229ca5bdba11b8,22,39),(0x3cedf99be88aee4e44,22,43),(0x28f377e1c25a5b754c,22,50),(0x1cd0b03c60c2018c70,22,53),(0x1c00e16bce4a64eada8,22,58),(0x1167ae48609bc140a2e,22,59),(0xcd0777fa477f4a7c8,24,24),(0x8186954ba29d80a538,24,29),(0x253e23df2fe15f91376,24,58),(0x1fcda3e8884d8b73d4,25,34),(0x63d87d763e6cbe7456,25,47),(0xc0c08089b77f721170,26,29),(0x1520e6f219d7148ebc,26,47),(0xbd3c48b0ea954858f0,26,58),(0xcca498c4ac6bec53b0,26,59),(0x41f509b319bbbdd396,27,58),(0xaa11300eeb0bb75540,28,29),(0x11c0211ac4a24ca4558,29,32),(0xdf6798f238513f2f4,29,39),(0x1cd8bb0ed1061084318,29,44),(0xab6b15022a6bb910cc,29,48),(0xa66599f75aafe65d78,29,51),(0xfc98b863408a4ffb10,29,58),(0x18cb2aeed117252d4,32,32),(0x1a41dca7e96c5ea203c,32,35),(0x30b1cf9eaf370d147a,32,53),(0x42112083b919f0e9880,32,58),(0x1addcab9774d44c0f64,33,34),(0x8daa9caf60b72fecc4,33,53),(0x2bb2d8cd40b80b8718,33,58),(0xa4a99b472ce4684dee,33,59),(0xd3431848a965fa5d30,34,48),(0x3aaf2a16b5f843b3a0,35,38),(0x4cca17dcaabeb9924,35,39),(0x250d72c8f56709024,35,42),(0x9623d001c2be498e16,35,46),(0x1bdfee355d1fd99c07,38,58),(0x22ad45833aa9c6ef39,38,59),(0x69111ef8ba06c5a4,39,39),(0xf4c3b6aa342fe2063,39,45),(0x1b512a61cca935b42,39,48),(0x6e4ebf3a252a51c74,39,51),(0x1200457617d02e28eb,40,59),(0x13aa3cc2c57f44a37f,44,44),(0x5d6f93d0cd5b39bdcc,44,57),(0x29cc69c629fc3d5a602,45,51),(0x5c4e3b5d08088104b8,46,46),(0x3dbea46850a49fb8ef,46,51),(0x6f429369dda8eb6aba,47,48),(0x15667a177f59d2841f8,47,54),(0x5faa7c8da48dd0da68,47,56),(0x38fb7660c4fa914d2a9,49,49),(0x553730cfbb1f9945c3,49,56),(0x2f5f1c2ec3e2a63027,51,51),(0x107e4ce142c9da27521,52,54),(0x3ac3e9a4059fe1cb62,53,53),(0x8bf27dd7e15f53ce9b,53,56),(0x63186b73c4ece0fc7f,53,57),(0x864bd4064bf1aeb8e5,54,55),(0x2d5232c0585233ef6a,56,56),(0x145e682e714259aac47,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13101

namespace W113Vega13.C00.N13103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17410e38063a5740,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xfdd32fde4b732ec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x5be7d721c91ea4,0x1000210101110,[.raw 2 0x1ff7757 10 0x13a020104013c020a04]⟩,⟨2,0xa8d23234a3aa02,0x110201011001,[.raw 2 0x35fdd7d 14 0x13c0130012e022308013b020104]⟩,⟨2,0xf8eb2c9d4726dbc,0x110101011002,[.raw 2 0x35ddd7f 12 0x13c0130012e022308013102]⟩,⟨2,0x167a07fb124baba0,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013c0130012e022308]⟩,⟨2,0x1b288117045386,0x1001210100110,[.raw 2 0x1f777d7 14 0x13b020104013c0130012e022308]⟩,⟨2,0x26ffc4a52f37702,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x49da0d755168f80,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x49afc17d1c4392,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4972a4c5c2d1f9e,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013a02]⟩,⟨2,0x98fbab3e34d406,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13103.length) := [(0x8436e86d0899db8,1,51),(0xa8bf457a37f959c,3,15),(0x45d84d9888107c,3,16),(0xee4b06836aeea484,3,29),(0x91a0a92374da6858,3,34),(0x11fbbfd7fae708cdc,3,46),(0x2a64ed39031a8ea8,3,48),(0x11910080058be066,3,50),(0x9b0841f99892b4d2,3,52),(0x618cafab59eea866,4,60),(0xf4d7c60e28196c6,12,45),(0x58633f4b72f7d60,13,35),(0x361704bfb69d20c,13,60),(0x5d831927437fa20,14,14),(0x63da664c4c7959f4,14,35),(0x350422ffa09c382,14,43),(0x1b8fa57082a961a2,14,45),(0x336f7fad036fab62,14,56),(0x25bc444917267c90,14,58),(0x1c12c5aaf342bad4,15,35),(0x410488a7d9473f2,15,56),(0x41075d615bb37b3c,15,58),(0x919bb430a8bdf1e,15,60),(0x2bb9357b65ddfa04,17,35),(0x77dae8f4abb7f12,19,54),(0x15f9347de76af664,22,35),(0x3f5f17a4c5b8b486,24,56),(0x2f1aa7cb6f25e500,24,60),(0x663595af25b4130,25,35),(0x467850d4b669a8bc,26,35),(0x2739693d74295f2e,26,56),(0xd750823078b1218,29,29),(0x1cb9265524e2e14c,29,32),(0x47172e55f7b50a,29,39),(0x31348a4145117350,29,58),(0x13d2d139be641e00,29,60),(0xe6d7c0599d4e676,30,60),(0x5ed504a8bc502d8,32,34),(0x9afe2d70fe0d8,32,39),(0x294b187d5922ed6e,32,56),(0x5d3b8ec056e44948,32,58),(0x49819e1bdcf06d4,33,46),(0xd16f4f0005e62fe,33,50),(0xa061c8340b74e1e,33,56),(0x5cf0a627bd9622a,33,58),(0xb7dbca6a7f62e6e,35,38),(0x306a14f75cbaaf6,35,40),(0x583eef0f47c262e,35,42),(0x85c4c6e1960126e,35,53),(0x1c214b02300f7f,39,39),(0x2d13c93acb98ff2,39,45),(0x2f901d76753670e,39,48),(0x36cfb71832f725d,39,59),(0x1719ee324e84efe1,44,53),(0x21fce248ba0d0c2e,44,56),(0x399449eb5c8853ec,45,49),(0x224edc05d0dcb469,45,53),(0x322cf2e04abf01c7,45,57),(0x1946ef0c24afe766,46,46),(0xe97d5a7b78acd45,46,48),(0x17a8b28ff937f22a,46,54),(0x357ab141be2c333f,46,55),(0x3d3cefa9a109b8e3,46,57),(0x6b00ae15577b846,47,54),(0xaf675d04409e91df,48,58),(0x865a206d2ee1b67,48,60),(0x6be6581b65aced53,50,51),(0x13d13d6aa52d25afd,50,54),(0x2e85e0844f7f6cf1,52,54),(0x7ef0b6d3cf126af,52,55),(0x3b4522e975b21c7,53,53),(0x1e665e75f22ee5e6,53,56),(0x118d13a43eca3aa7,53,58),(0x81ada604bacf0f32,53,59),(0x45996feac7f97c06,54,56),(0x124ae1211bb230d0e,54,58),(0x457b5cd876bb78a,55,55),(0x1071aa02f1b4f4b8,55,57),(0x23688be0c9cf8d3b,56,57),(0x865a206d2ee1b67,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13103

namespace W113Vega13.C00.N13105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4c659b5401f58e24212,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3d053a0a380537053505300a2d052c14240618040f2317013202]⟩,⟨2,0x1a2aec6bc4fdb52c87a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x4b646269a1009aa130,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1643dfd26d4d9818a0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2d037f0708bcc27f25e,0x1001010121000,[.raw 2 0x1f7777f 23 0x13d02053805350530052d052c0221041d020f020e0f13]⟩,⟨2,0x10344caac52b6ebc0ae,0x1001010112000,[.raw 2 0x1f775ff 10 0x13d0201380133013206]⟩,⟨2,0x3f68c7f15b82e626b20,0x1001010211000,[.raw 2 0x1f77d7f 31 0x13d02373846332d300a2d1e2c052a3c2401f0230421061e221d061301a519]⟩,⟨2,0x13f14aafe753c75464,0x110121000111,[.raw 2 0x35ddfd5 17 0x193a1e2d01290a240a210c1b3c0d013d02]⟩,⟨2,0x288e46d128546e0fd00,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020a3d053a0533052e0a2414230220021e061d0f13]⟩,⟨2,0x1df2ff09f4260773dc0,0x101101210001,[.raw 2 0x375ddfd 10 0x132012f012c06013c02]⟩,⟨2,0x15c25a43509b6485bd6,0x121101010001,[.raw 2 0x375ddfd 19 0xa3d053b05350a33052d081d020f0f0f013c02]⟩,⟨2,0x32cd1a428675e049f2,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3d053a0533052e0a2414230220021e061d0f13013102]⟩,⟨2,0x472c331f8f02ae44e56,0x1020010101110,[.raw 2 0x1ff7757 19 0x13c020a3d053b05350a33052d081d020f0f0f]⟩,⟨2,0x4acde6f4f5875d511a,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0x288075a4c581ad50f2,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x1350201390132013006]⟩,⟨2,0xd587b62e81a7b6ae2e,0x1001010201101,[.raw 2 0x1f77f5d 29 0x13d0133013106013d023c023a01380232012e022c02240423021d0315]⟩,⟨2,0x123097cf232a1616be4,0x110110001112,[.raw 2 0x35d7f57 10 0x1390132013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13105.length) := [(0xb095039c5f989b96dba,13,56),(0x7272534b2a782a0618,14,16),(0xbf6c25fce83c8e1ae4,14,19),(0xccae5b7e17b733d19a,14,49),(0x1773e1905f2b32bd1c8a,14,50),(0x97ffb00923d2a074ff8,14,60),(0xa73708081d480cf504,15,35),(0x37d2353f64b0b4f83d4,15,51),(0xbdd30670e75809520de,15,56),(0xc02de1908cb78f7e34,16,45),(0x5c5d202b1271008f740,16,56),(0x73d780b779703b5dbc6,17,46),(0x3d48ca8272c4564f4d8,17,53),(0x7b01de8c315655cc5be,17,56),(0xf996404df48089635c,17,57),(0x14f62eac100a6f2b284c,18,45),(0x63f49622618eee30f8,18,55),(0x1d041227dce6293ef16,18,56),(0x5e3c3c2a76bce61f048,18,57),(0x50f8b37c1764ba6f72,18,61),(0x4abb058dc5adfa66dee,19,49),(0x1cf9a6818fa491e0d04,19,56),(0x4d131374778b721e0c,21,53),(0x66da042e42aa5477092,21,56),(0x3bff93c64fff7d59c92,22,45),(0x1b459302949ce731c40,22,56),(0x9ab1e8db5560f5f25e0,24,29),(0xbe48292c38d976016aa,24,58),(0x1ec1eb7d40dc3e3072c,25,29),(0x3544b804fef3c708426,25,47),(0x12be2d89bad779307e4,25,53),(0x8ebe42bb05be5d919ee,26,53),(0x25f883166e27d64fe1a,26,57),(0x115ab7a0c70a9a3ba210,26,58),(0x1419c2d17802fbb9766,27,58),(0x4de5d61a9ed2dac4f7c,29,29),(0x7754870f6a857688b24,29,32),(0x8fbb20c615fe7c67be,29,39),(0x65dfa57332fcc6f9110,29,44),(0xef7f41efc3a5125b2e,29,55),(0x29f69dcbe8ab7bc99c,29,59),(0x2d76cf48e60b588f006,30,51),(0x70abb4701a07903b2ac,30,58),(0x5aeab2b6ba093ba3c02,31,51),(0x1d319e0a3cabf9ffce8,31,57),(0x10a03b234eba60993e6e,32,58),(0x40cd515682e95026242,33,46),(0x37995761714a5a6104,33,57),(0x25a4a71230107dc3c26,33,61),(0x38eabfc2662f9183186,35,38),(0x7344945daecb19a4aa,35,41),(0x1016b08ec85cf3c4b66,36,39),(0x100bda909c9c23f88d8,38,51),(0x19dd992f8f3bd42350,38,58),(0x6d62b6d29e32f7dcca,38,61),(0x1783e77e78718fce4ee,39,44),(0x1e9bfe535e561b4942c,39,45),(0xb12d48478cd5b28d03,39,46),(0x1197ef99937e6da2ab5,39,48),(0xbb69208f3bada6a13b,39,53),(0x7a43848d0640c1fc8,39,57),(0x1af63fc3eafd6580090,39,59),(0x83b6875db62a888c77,39,60),(0x29450df265bb695d6d3,39,61),(0xcd2a9fe0b0585f2fd8,40,51),(0x13a642fdbb6cc25a75,40,56),(0x250fa95eb8a6883f8f3,40,61),(0x12a479176966ec31287,41,51),(0x195a7f47a6407fd203d,41,61),(0x5320fc56bcbe84915c,42,61),(0x108000610ee53f223b,44,47),(0x44a61ab207703d267b6,46,56),(0x775613dbc27e8a86d34,56,60),(0x9eadd0689a97813119e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13105

namespace W113Vega13.C00.N13110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x52abf71e08e360,0x1001010110002,[.raw 2 0x1f775ff 10 0x1400201380133013206]⟩,⟨2,0xf226c7f12a8c8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x11cd2863de2978,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x412383939c77dc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x1489aea166edd4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2bf37645d1dc40,0x1001010110200,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0xcb23a9428aba4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x43146c90cb0240,0x1020010101110,[.raw 2 0x1ff7757 25 0x13c020f400a3f053b14330a320a2e02200e1d021c02182815]⟩,⟨2,0x6a90df2d43c18,0x1010010201110,[.raw 2 0x1df7f57 10 0x13c020132012f012c06]⟩,⟨2,0x101113619657a0,0x121101010001,[.raw 2 0x375ddfd 25 0xf400a3f053b14330a320a2e02200e1d021c02182815013c02]⟩,⟨2,0x13cd2688cdf7c8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xc953a57ec1f00,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13110.length) := [(0xa59b9f9bd82e68,3,15),(0xd5fedae2edd1a8,3,24),(0x1f0780c9aef248,3,38),(0x5c3fa7bf4eb94,3,40),(0x1f5fcc1a8dee85c,7,53),(0x5cac8f7b6584c,13,56),(0x1760fbaab18186,13,65),(0xb51be3d5370ebc,14,56),(0x365157cd2805da,14,65),(0x4d55dd43b351c8,15,58),(0x4346380ef1f0de,15,65),(0x788cc5c0181b1e,16,56),(0x1795232bb0f252,18,56),(0x1eca7e9c3483a8,20,58),(0x231cbead05b238,22,60),(0x28f4eb83fbc410,24,29),(0xccc462334039c8,24,35),(0xd77b9f50e705d4,24,58),(0x13c802281e40a0,25,35),(0x3f3c9f77197af2,25,56),(0x21ff6457602304,25,65),(0x996810f768be9c,26,58),(0x5d7c6667358430,26,60),(0x8adb2c10a3411e,26,65),(0x92d761ff1015c0,29,29),(0xe6db83f052d18,29,32),(0x568eed67b5d60c,29,44),(0x756b300decb814,29,48),(0x257d0cdbe517dc0,29,54),(0x9a4f9a39ba77b0,29,55),(0x18dee45dd2e066c,29,63),(0x636c5060daf7fc,30,58),(0x7f8a538a2552a,32,56),(0x163d77a6a97bb4,32,58),(0xd178e600d8c1c,32,60),(0x20fece9a080286,32,65),(0x312176ae621174,33,65),(0x20c132e179989c,35,38),(0xd1dcd1a241d44,35,41),(0x2c863e2601db048,35,46),(0x37414dbc1b0198,35,57),(0xffcbcf01f68820,35,63),(0x58cf4139a705a4c,35,64),(0x1e83c8bf082976,38,58),(0x16184a750d6b8,38,65),(0x144e0487378d2,39,44),(0xbe716d8643d4,39,48),(0x11f46851451bee,39,50),(0xc9bed20b0ea7c,39,63),(0x2448d330e617f,40,56),(0x3ae52680ac3d0,41,58),(0x250e4a11854a060,43,45),(0xfecc2c82b6aa2e,43,55),(0x3ec0f339260b70,44,53),(0x2f8ff77f3cca22,45,46),(0x178ebd64b0e4098,45,51),(0xf171b323e53d25,45,56),(0x1793f3b483b6329,45,65),(0x6565c4ad582df6,46,46),(0x425d05902d1c72,46,51),(0xf93af1dd47a375,46,56),(0x876b6bbd090da,46,61),(0xe67156f0a54b92,47,55),(0x2ac2c13c8528bc,48,62),(0x5014dfbaeddc40,50,51),(0x59428bad30c3f0,51,55),(0x13add05d9abba6,52,53),(0x2ef8b2fd33b54d6,53,54),(0x296109c8f9d8e5e,53,56),(0x86aacaaa914906,53,60),(0x2ac2c13c8528bc,53,64),(0x9fd5f22aec77f4,54,60),(0x151fd3dcda32ccf,55,65),(0x11a95cd253d981d,56,57),(0x11f7e6d0746ab9b,56,60),(0x20d1fcdaabea6d0,58,63),(0x18a067dfb4c67a,60,60),(0x87956e6d2b7700,60,63),(0x47e9d7716b3d96,60,65),(0x155634b43d250f3,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13110

namespace W113Vega13.C00.N13111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x377d1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,64054,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020141020b04]⟩,⟨2,0x24e15,0x110101020011,[.raw 2 0x35ddff5 8 0x141020b04013602]⟩,⟨2,15698,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206014002]⟩,⟨2,15944,0x1001010110002,[.raw 2 0x1f775ff 10 0x1400201380133013206]⟩,⟨2,14930,0x110201010011,[.raw 2 0x35fddf5 10 0x141020b04013a020904]⟩,⟨2,62268,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a0209040141020b04]⟩,⟨2,0x217e6,0x1001010120100,[.raw 2 0x1f777df 10 0x13f020141020b020306]⟩,⟨2,74212,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,3902,0x110101021011,[.raw 2 0x35ddf75 10 0x141020b020306013f02]⟩,⟨2,0x2203d,0x1020010101110,[.raw 2 0x1ff7757 25 0x13c020f400a3f053b14330a320a2e02200e1d021c02182815]⟩,⟨2,13103,0x1010010201110,[.raw 2 0x1df7f57 10 0x13c020132012f012c06]⟩,⟨2,81033,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13111.length) := [(13469,0,0),(26088,0,1),(26207,0,2),(26454,0,3),(26082,0,4),(26196,0,5),(26152,0,6),(27048,0,7),(26201,0,8),(26642,0,9),(26833,0,10),(25849,0,11),(26105,0,12),(14065,1,1),(26587,1,2),(26388,1,3),(26078,1,4),(27036,1,5),(26364,1,6),(26054,1,7),(27041,1,8),(27050,1,9),(25903,1,10),(25793,1,11),(25685,1,12),(65708,1,39),(0x119fb6,1,53),(22613,1,62),(13263,2,2),(26383,2,3),(26089,2,4),(26694,2,5),(26621,2,6),(26505,2,7),(26681,2,8),(26723,2,9),(26192,2,10),(26540,2,11),(25736,2,12),(13196,3,3),(26442,3,4),(26435,3,5),(26442,3,6),(26420,3,7),(26400,3,8),(26420,3,9),(26405,3,10),(26419,3,11),(26415,3,12),(82002,3,40),(2124,3,41),(0x25ead9,3,46),(0x21908,3,57),(0xcb100,3,61),(0xcd740,3,64),(0xe17ce,3,65),(13818,4,4),(26137,4,5),(26082,4,6),(26068,4,7),(26128,4,8),(26038,4,9),(26577,4,10),(26355,4,11),(27699,4,12),(13371,5,5),(26651,5,6),(26076,5,7),(26752,5,8),(26419,5,9),(26071,5,10),(26629,5,11),(26080,5,12),(13401,6,6),(26346,6,7),(26652,6,8),(26472,6,9),(26175,6,10),(26957,6,11),(25901,6,12),(13457,7,7),(26063,7,8),(26620,7,9),(26447,7,10),(26309,7,11),(26547,7,12),(13375,8,8),(26430,8,9),(26078,8,10),(26630,8,11),(26083,8,12),(13680,9,9),(25537,9,10),(26305,9,11),(26327,9,12),(13650,10,10),(26238,10,11),(26900,10,12),(13705,11,11),(25980,11,12),(0x2f60b,11,51),(0x1ec38e,11,54),(0x1bef2a,11,60),(13655,12,12),(0x28299,14,35),(39322,14,56),(0x37e45,14,58),(0x259bb,17,35),(0x73d99,17,58),(0xc4bc9,21,35),(0x2d379,21,58),(0x83031,22,58),(0x8e53f,24,58),(0x41aa6,29,44),(0x60922,32,58),(0x88e8e,33,35),(18004,33,58),(0x6ad21,34,44),(0xabd02,34,52),(0x56629,34,54),(0x6465b,34,55),(7348,35,41),(21510,35,42),(0xe26f1,35,45),(0x52100,35,46),(0xdbe03,35,55),(0x19d1ca,35,56),(0x3f74a5,35,57),(0xfb61b,35,65),(5025,39,44),(30975,39,45),(14127,39,50),(17083,39,65),(0x7af53,44,46),(79343,44,53),(0x18513f,44,58),(0x49d00,45,51),(0x8af60,45,62),(0x3f34a,46,51),(0x2ce4e,46,53),(0xd73c4,46,56),(0x2fce5,46,57),(10890,46,65),(0x8e511,49,60),(0xccff7,50,51),(0x21ef7c,50,54),(0x6439b,50,63),(0x176d08,53,54),(0x51e5f,53,55),(0x2584c,53,56),(0x266d4,53,63),(0x28eb82,54,58),(0x1c8f9,55,56),(0x8615a,55,60),(0x580b4,55,62),(41946,55,64),(0x89dbe,56,57),(0xd0ee8,56,62),(0x7bf8d,57,58),(0x75557,57,60),(0x369aa,57,65),(0x3bea5,58,58),(0x7a759,58,60),(0x9c96d,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(817,![32,20,27,0,-17,-13,7,-18,-13,-20,-18,18,40]),(2469,![5,17,-3,0,-13,10,-4,-15,10,-40,35,-14,-14]),(16,![5,-40,-18,0,32,-20,-14,6,-20,-22,28,-5,38]),(68,![19,24,-6,0,0,-7,-20,11,-7,18,1,-40,9]),(216,![35,-31,6,0,-40,-13,6,32,-13,2,12,4,-24])]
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
theorem conclusion : AffineWireTree.Solves t13111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13111

namespace W113Vega13.C00.N13112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x55fdab544bfad301a,0x1000120111100,[.raw 2 0x1fdf55f 21 0x13f013a013801340130012e012c02070311013202]⟩,⟨2,0x44392e7133e241330,0x1002100111100,[.raw 2 0x1fdf55f 10 0x140013f012f06013202]⟩,⟨2,0x36366cc4deebffb32,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x4e0a74a3d8e781c4c,0x110102001110,[.raw 2 0x35dff57 28 0x140022d3f053a0537323505320530282d052c022814190e17018c17]⟩,⟨2,0x269b4d9bf96d31318,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x19015564e034e8d816,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x43694a2d7b7cd9066,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x7a2dd9751249e513e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x12570c19874fc2dee,0x110101200110,[.raw 2 0x35ddfd7 25 0xa40053d053c053b0a3a0a2c052b1e23081d02101415013402]⟩,⟨2,0x4ec1fd1659d1aa46a,0x1001010110201,[.raw 2 0x1f775fd 10 0x13f012f012d06014002]⟩,⟨2,0x3a6b81e7fe27e601a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402014002]⟩,⟨2,0x75f48aae4f9d8425e,0x1001012110001,[.raw 2 0x1f775fd 28 0x2d3f053a0537323505320530282d052c022814190e17018c17014002]⟩,⟨2,0x48977b66c0582a2ba,0x1021010110001,[.raw 2 0x1f775fd 16 0x13f013501320130012e02220c014002]⟩,⟨2,0x3de04b2367c37aeb8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x79f404b0a2d433a96,0x120101001110,[.raw 2 0x37ddf57 16 0x14002013f013501320130012e02220c]⟩,⟨2,0x165a37527b3ef4a00,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013a02]⟩,⟨2,0x4f60a07ef31489108,0x111021000011,[.raw 2 0x357dff5 21 0x13202013f013a013801340130012e012c02070311]⟩,⟨2,0x35394328f1f4722ba,0x1020010101110,[.raw 2 0x1ff7757 25 0x13c02143f0f3a05350a3414330f320a2e0a220220121d2315]⟩,⟨2,0x2c31c24bdc73dd5b8,0x1001200111100,[.raw 2 0x1f7f55f 12 0x140013f012f060132022404]⟩,⟨2,0x4d1f3dc147c25529c,0x1010010201110,[.raw 2 0x1df7f57 10 0x13c020132012f012c06]⟩,⟨2,0x4c65f1ca94359a60a,0x121101010001,[.raw 2 0x375ddfd 25 0x143f0f3a05350a3414330f320a2e0a220220121d2315013c02]⟩,⟨2,0x869e2117baccfb728,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩,⟨2,0x170baad46feb0f344,0x11211000011,[.raw 2 0x3d75ff5 23 0x140013f043a013701320130012b0423021d0213013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13112.length) := [(0x2dd4391026dff342f0,13,35),(0x12a0ffe7d76ad2e27c,13,53),(0x578139e3848cadfd2,13,55),(0xe2da7679c4119474,13,57),(0x55310e8ff8c9ef6ec,14,14),(0x7301b61a4587264a0,14,45),(0x13b4af8adccb80e49a,14,50),(0x76803c36bddaea93c,14,55),(0x1d835af14b0cafb416,14,57),(0x9bdc27672378ffdb4,15,35),(0x2ab328326dbe1a21ba,15,58),(0xd3df50d6ee9581088,16,55),(0x26a8b92ee800828e4,16,57),(0x154061ed4fb8b76de2,18,55),(0x3d6f53578ecaa0f22,18,63),(0x5fcbf37456ca439a4,19,63),(0x2dca67fe980dd38c,20,35),(0x4a9e3101c775fd6f8,22,52),(0x9ac1231a975710c6a,22,55),(0x46645f22e8a6c0010,24,34),(0x19ae8555a4b34c3aba,24,53),(0x511878f7bd2751306,25,46),(0x757dc96a624f8b92e,25,53),(0x232aa61033a8fdba8,25,62),(0x3cc6adc297ae082adc,26,34),(0x1e165b0c39cd84b0a0,26,35),(0x2f73e1e9ae2e75d5a,26,46),(0x54942989df9d9714e,26,47),(0x2db9fdc2c9480bf9a,26,53),(0x1186abe0d03391e718,26,57),(0x2d3c4bf9f5ae234710,26,62),(0xb9dbcb310a9ab1868,28,29),(0x1c2425284d12bcef28,29,29),(0x1033cea3b42148eddc,29,32),(0x1a9dbb979f5bc6ac40,29,51),(0x1916baa37b54598834,29,59),(0x34b6c4f05e6a15b288,29,63),(0x4cbce4e8123a3c910,31,34),(0x8cd2327a8bd2aab44,31,62),(0xf3d34f9b0643064c,32,32),(0x5a735671325b4e0a2,32,46),(0x1c95cc6ffe888ee340,32,64),(0x7e5a8102acd59c5db8,33,34),(0x5ef4938774d385438,33,35),(0x3178c2ef3a658a0722,33,46),(0xd9457628fd07a876,33,51),(0x9175d7439e9ffa1a4,34,38),(0x5b8627cfbd44f762c,35,38),(0x18c36f468c239db8e,35,39),(0x11959aa8342bcbb4ea,35,41),(0x7e211c84bf99ddb04,38,58),(0xf110a1215945e151,39,44),(0xfe066e788037123b,39,45),(0x2eb6d5ebb23f35466,39,63),(0x4dc2458befa4a9939,40,52),(0x117b0a66f242cafa1,40,55),(0x3145b4ec44a540657,41,58),(0xc5147bee96a79e42,41,63),(0x314d52754b40fcfd8,42,58),(0x12b33fad1acb1a4805,44,64),(0x51e10290b35cc88d6,45,46),(0x26adf352074de92c76,45,62),(0x4a936257ad5742bd4,47,54),(0x72d79804c1173c0a04,47,63),(0x38c39cbb6e552f343e,48,51),(0x2a61a36c37b3517170,48,59),(0x26a17036eae3f19bf3,53,56),(0x3d5f222d2a24638122,57,57),(0x338b88055e64f89477,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13112

namespace W113Vega13.C00.N13113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc7db96f7780cc6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013902]⟩,⟨2,0x20b2d9b6b7241a4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x101f639ad86e846,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x70480b42ad100c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x25a5cccd620853e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x29ec64bd24d1250,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0xa90c784ed1f142,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xfd75ca4c032306,0x110101000211,[.raw 2 0x35ddff5 6 0x13d02013602]⟩,⟨2,0x970ec3a68dd152,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0x10378c633c2c47c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0xbe9c7436ea4b8c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1711b537b06da74,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0136012c06]⟩,⟨2,0x1dd49ac2fae31d6,0x110201011011,[.raw 2 0x35fdd75 8 0x13f020404013b02]⟩,⟨2,0x90f7e597248654,0x110101001012,[.raw 2 0x35ddf77 10 0x13f02013e0134012c06]⟩,⟨2,0xb7a6fb35bf0674,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13e02013f0136012c06]⟩,⟨2,0xc593f205dc3c7e,0x1010010201110,[.raw 2 0x1df7f57 10 0x13c020132012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13113.length) := [(0x328df484b5038ec,3,29),(0xea96544fe2a59f8,13,35),(0x112871f957bc04c,13,56),(0x2feb35c0480240a,14,45),(0x5ed060be460aa2,14,49),(0x2076f3fa25b0dc4,14,53),(0xe318d4ebd2f700,14,62),(0x4658e930084faf4,15,35),(0xd5fb6c7f71560c,15,63),(0x78907cea0e4765c,16,35),(0x27c17529b6c0b14,17,35),(0x3e733cb6013906c,17,50),(0x177a3e565ffd1d0,20,58),(0x44248fc7311f914,22,35),(0x49e434b06baa0e4,24,29),(0x299ef71e2f974ca,25,53),(0x6d33569d706144,25,54),(0x5ce2ffa836a9d4,29,29),(0x9ea704a75a38360,29,32),(0x2d48fb9e7766a58,29,44),(0xd9c9d10bca06fe,29,55),(0x33b33532c126b5a,29,63),(0x30771bc456f3a74,32,34),(0x1726891fc8e2cef4,32,35),(0x1c8f2a71ab15e3e6,32,58),(0x3ee2c44112c506,32,63),(0x17db31389e638db4,33,35),(0x17c33faaac4e3d8,33,46),(0xa555dac4eee0a36,33,63),(0xa0497ed664262f2,34,48),(0xdefe1a1a3f9c652,34,52),(0x1a2ac68459359574,34,55),(0xe9775c48f5900f0,34,56),(0x2917c4eeb256a8,35,38),(0x1eebfd86a75208,35,40),(0x82540309b30416,35,41),(0x33ac34c31c9f364,35,46),(0xed122d28bf3e96,38,58),(0x329fff6e06fce9,39,49),(0x5698804e051f73,39,54),(0x23d043ec274943,39,56),(0xcfbe6a5b399ac,39,58),(0xc3426fdb76d5ee,41,63),(0x7de1ae96976a5b3,44,51),(0x13fe7330dc2516a,44,53),(0x83643c51cbb919f,44,59),(0x72d7c8d621f92b7,44,63),(0x7658a820d6129e4,45,53),(0x935c7f2ea576f6e,45,57),(0x9001bc971b34b01,45,59),(0x12e5b54c3b8e236e,45,62),(0x21261be032189640,45,63),(0x88138aa485c5d5a,46,48),(0x19c459c2f6a5b5e,46,51),(0x101b216aa5946a4a,46,55),(0x4f1405e4447b7b4,46,56),(0xc7693f7b50efc8b,46,57),(0x8cc636e271a5d24,48,58),(0x2c9c492a504623f,48,63),(0x354fac214dd5c56,49,49),(0xae49681e3ae78de,52,52),(0x48e07f157e3e76f,52,54),(0x5b0741c58b5d12,52,56),(0x680d69cb76fa3f9,53,53),(0x122d12017cc7839f,53,56),(0x61ac718456c7d53,53,57),(0x1186ee7452d04272,56,57),(0x3d1d2a39a869c6a,56,60),(0x1e1a599e2206124,56,62),(0xbaa01adc49b48b1,57,57),(0x2cff970eceff90b,58,58),(0x46631c8f2cf3567,58,60),(0x789730cd6205562,58,62),(0x3773c304618f40c,60,60),(0x26b7d59adac4670,60,63),(0x99efd96fe2c151a,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t13113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13113

namespace W113Vega13.C00.N13114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1ea441cd1ba78,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xc242fe89bba0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013202]⟩,⟨2,0x409c2cbfff9e,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x644d5a63e90,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02013402]⟩,⟨2,0xcfe1d31a0416,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xebda4bef45c0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013d02]⟩,⟨2,0x1faf420065704,0x110101211000,[.raw 2 0x35ddd7f 25 0xa3e053c053a05340532052e052b0a220620041d1415013102]⟩,⟨2,0x7071a7c2608e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013d02]⟩,⟨2,0x7f06f5a65884,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x1ab1bb8c25fc,0x101101210001,[.raw 2 0x375ddfd 36 0x18c3e553b1e35018c345533553201873101a52c01283c22641d0a1c161202e81b013c02]⟩,⟨2,0x5e2101ae294e,0x111021010011,[.raw 2 0x357ddf5 27 0xa3e053c143605340f3205300f2d0c1d0219020f040d2317013a02]⟩,⟨2,0x738e4b7d847c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013e02]⟩,⟨2,0xf444cebd23a6,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53c053b05350531052d041d0416020f0f11013e02]⟩,⟨2,0xb2c8554b4b30,0x1010010201110,[.raw 2 0x1df7f57 36 0x13c02018c3e553b1e35018c345533553201873101a52c01283c22641d0a1c161202e81b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13114.length) := [(0x682cf8a421098,3,13),(0x68f74f1e2b430,3,15),(0x141d9743d7d14,3,45),(0x315061b581446,13,56),(0x17d31eead813c,15,62),(0x3949c3d5ea490,16,35),(0xc6de7b878766,19,55),(0x8d2074a61662,21,58),(0x2169d24e0667a,24,58),(0x4e7f2c7cd70c,24,62),(0x1a93d0cc12ca0,25,56),(0x3fdc388ac1654,26,34),(0x1f71981fd604a,26,49),(0x68c66812b604,26,56),(0x995fa7efbc9e,26,58),(0x3785bfad9db6e,28,62),(0xa3302f6e958,29,29),(0x19c48cbe2b274,29,32),(0x11d66770c2aa0,29,48),(0x6d1b1b86d8246,29,51),(0x1849b35946c6c,29,53),(0xaa1d53b2046,29,54),(0x345b70b442676,29,56),(0x72beb2b689c66,29,62),(0x83fa5ea0ac3a,32,46),(0xa5ce62f8170,32,51),(0x57fd4417dc20c,32,58),(0x15698e2480490,32,60),(0x3fcf7e217ffe,32,62),(0x1946767415546,33,62),(0x2cd8bbb3c2366,34,48),(0x3815aad5e9d90,34,51),(0xcdc57cc63baa2,35,46),(0x50ffd4a7dd582,36,51),(0x5680731b2ab6,38,62),(0x1ccd5bef1835,39,44),(0x3e6fe7f3b53e,39,48),(0x23e0f25e568b,39,54),(0x2b2cacf4c5e1f,43,45),(0xba578d6f72f33,43,54),(0x1f7bcbee0492,44,51),(0x9607977fa34f3,44,58),(0x4d2278f2b57ef,45,46),(0x3a03751024ded,45,50),(0xb94200b863c9a,45,51),(0x301c6054ffd51,45,58),(0x4614943b4626a,45,60),(0x2504679d1b782,46,46),(0x4025118cc1be9,46,51),(0x58a8f0627e5ff,46,60),(0xd98c7585c7b21,47,48),(0x28ed99a35d559,47,52),(0x7fe13874de9e1,47,54),(0x874c5beb9d0b,47,62),(0x49d848adfd53a,48,58),(0x751beb438b35c,48,60),(0x66bbe70ebb7c,49,55),(0x283c5cc900624,49,56),(0x4834dc0937c46,50,55),(0x3fd72605aeb4a,51,58),(0x971e9a942b62b,51,60),(0x5cce518b2f96,52,52),(0x11a2df0d8290b,52,55),(0x46f1ea20dbd10,53,53),(0x74908c7b2802,53,55),(0x1ddab04e22749,53,58),(0x4007ff5a8ad99,53,62),(0xcd620c38a2d09,54,62),(0x1bfdd5a1e67e0,55,55),(0xd511efdfc8e8b,55,57),(0x46feb9c0dcca7,56,56),(0x34279a79cb06a,56,57),(0x553c2c34a2d9f,56,59),(0x9d532a4b53cd0,57,57),(0x195244acb598a,57,60),(0x52a9391853398,57,62),(0x26c8ad723366c,58,58),(0x461117a79753e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13114

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13114 : AffineWireTree.Solves t13114 goal := N13114.conclusion
theorem solve13113 : AffineWireTree.Solves t13113 goal := N13113.conclusion
theorem solve13112 : AffineWireTree.Solves t13112 goal := N13112.conclusion
theorem solve13111 : AffineWireTree.Solves t13111 goal := N13111.conclusion
theorem solve13110 : AffineWireTree.Solves t13110 goal := N13110.conclusion
theorem solve13109 : AffineWireTree.Solves t13109 goal := AffineWireTree.combine t13109 l13109 goal solve13110 solve13111
theorem solve13108 : AffineWireTree.Solves t13108 goal := AffineWireTree.combine t13108 l13108 goal solve13109 solve13112
theorem solve13107 : AffineWireTree.Solves t13107 goal := AffineWireTree.combine t13107 l13107 goal solve13108 solve13113
theorem solve13106 : AffineWireTree.Solves t13106 goal := AffineWireTree.combine t13106 l13106 goal solve13107 solve13114
theorem solve13105 : AffineWireTree.Solves t13105 goal := N13105.conclusion
theorem solve13104 : AffineWireTree.Solves t13104 goal := AffineWireTree.combine t13104 l13104 goal solve13105 solve13106
theorem solve13103 : AffineWireTree.Solves t13103 goal := N13103.conclusion
theorem solve13102 : AffineWireTree.Solves t13102 goal := AffineWireTree.combine t13102 l13102 goal solve13103 solve13104
theorem solve13101 : AffineWireTree.Solves t13101 goal := N13101.conclusion
theorem solve13100 : AffineWireTree.Solves t13100 goal := AffineWireTree.combine t13100 l13100 goal solve13101 solve13102
theorem solve13099 : AffineWireTree.Solves t13099 goal := N13099.conclusion
theorem solve13098 : AffineWireTree.Solves t13098 goal := N13098.conclusion
theorem solve13097 : AffineWireTree.Solves t13097 goal := AffineWireTree.combine t13097 l13097 goal solve13098 solve13099
theorem solve13096 : AffineWireTree.Solves t13096 goal := N13096.conclusion
theorem solve13095 : AffineWireTree.Solves t13095 goal := AffineWireTree.combine t13095 l13095 goal solve13096 solve13097
theorem solve13094 : AffineWireTree.Solves t13094 goal := N13094.conclusion
theorem solve13093 : AffineWireTree.Solves t13093 goal := N13093.conclusion
theorem solve13092 : AffineWireTree.Solves t13092 goal := N13092.conclusion
theorem solve13091 : AffineWireTree.Solves t13091 goal := AffineWireTree.combine t13091 l13091 goal solve13092 solve13093
theorem solve13090 : AffineWireTree.Solves t13090 goal := N13090.conclusion
theorem solve13089 : AffineWireTree.Solves t13089 goal := AffineWireTree.combine t13089 l13089 goal solve13090 solve13091
theorem solve13088 : AffineWireTree.Solves t13088 goal := AffineWireTree.combine t13088 l13088 goal solve13089 solve13094
theorem solve13087 : AffineWireTree.Solves t13087 goal := AffineWireTree.combine t13087 l13087 goal solve13088 solve13095
theorem solve13086 : AffineWireTree.Solves t13086 goal := N13086.conclusion
theorem solve13085 : AffineWireTree.Solves t13085 goal := N13085.conclusion
theorem solve13084 : AffineWireTree.Solves t13084 goal := N13084.conclusion
theorem solve13083 : AffineWireTree.Solves t13083 goal := N13083.conclusion
theorem solve13082 : AffineWireTree.Solves t13082 goal := AffineWireTree.combine t13082 l13082 goal solve13083 solve13084
theorem solve13081 : AffineWireTree.Solves t13081 goal := N13081.conclusion
theorem solve13080 : AffineWireTree.Solves t13080 goal := N13080.conclusion
theorem solve13079 : AffineWireTree.Solves t13079 goal := AffineWireTree.combine t13079 l13079 goal solve13080 solve13081
theorem solve13078 : AffineWireTree.Solves t13078 goal := AffineWireTree.combine t13078 l13078 goal solve13079 solve13082
theorem solve13077 : AffineWireTree.Solves t13077 goal := N13077.conclusion
theorem solve13076 : AffineWireTree.Solves t13076 goal := AffineWireTree.combine t13076 l13076 goal solve13077 solve13078
theorem solve13075 : AffineWireTree.Solves t13075 goal := N13075.conclusion
theorem solve13074 : AffineWireTree.Solves t13074 goal := AffineWireTree.combine t13074 l13074 goal solve13075 solve13076
theorem solve13073 : AffineWireTree.Solves t13073 goal := AffineWireTree.combine t13073 l13073 goal solve13074 solve13085
theorem solve13072 : AffineWireTree.Solves t13072 goal := AffineWireTree.combine t13072 l13072 goal solve13073 solve13086
theorem solve13071 : AffineWireTree.Solves t13071 goal := N13071.conclusion
theorem solve13070 : AffineWireTree.Solves t13070 goal := AffineWireTree.combine t13070 l13070 goal solve13071 solve13072
theorem solve13069 : AffineWireTree.Solves t13069 goal := AffineWireTree.combine t13069 l13069 goal solve13070 solve13087
theorem solve13068 : AffineWireTree.Solves t13068 goal := N13068.conclusion
theorem solve13067 : AffineWireTree.Solves t13067 goal := N13067.conclusion
theorem solve13066 : AffineWireTree.Solves t13066 goal := N13066.conclusion
theorem solve13065 : AffineWireTree.Solves t13065 goal := N13065.conclusion
theorem solve13064 : AffineWireTree.Solves t13064 goal := AffineWireTree.combine t13064 l13064 goal solve13065 solve13066
theorem solve13063 : AffineWireTree.Solves t13063 goal := N13063.conclusion
theorem solve13062 : AffineWireTree.Solves t13062 goal := AffineWireTree.combine t13062 l13062 goal solve13063 solve13064
theorem solve13061 : AffineWireTree.Solves t13061 goal := N13061.conclusion
theorem solve13060 : AffineWireTree.Solves t13060 goal := N13060.conclusion
theorem solve13059 : AffineWireTree.Solves t13059 goal := AffineWireTree.combine t13059 l13059 goal solve13060 solve13061
theorem solve13058 : AffineWireTree.Solves t13058 goal := AffineWireTree.combine t13058 l13058 goal solve13059 solve13062
theorem solve13057 : AffineWireTree.Solves t13057 goal := AffineWireTree.combine t13057 l13057 goal solve13058 solve13067
theorem solve13056 : AffineWireTree.Solves t13056 goal := N13056.conclusion
theorem solve13055 : AffineWireTree.Solves t13055 goal := N13055.conclusion
theorem solve13054 : AffineWireTree.Solves t13054 goal := N13054.conclusion
theorem solve13053 : AffineWireTree.Solves t13053 goal := AffineWireTree.combine t13053 l13053 goal solve13054 solve13055
theorem solve13052 : AffineWireTree.Solves t13052 goal := N13052.conclusion
theorem solve13051 : AffineWireTree.Solves t13051 goal := AffineWireTree.combine t13051 l13051 goal solve13052 solve13053
theorem solve13050 : AffineWireTree.Solves t13050 goal := AffineWireTree.combine t13050 l13050 goal solve13051 solve13056
theorem solve13049 : AffineWireTree.Solves t13049 goal := N13049.conclusion
theorem solve13048 : AffineWireTree.Solves t13048 goal := N13048.conclusion
theorem solve13047 : AffineWireTree.Solves t13047 goal := N13047.conclusion
theorem solve13046 : AffineWireTree.Solves t13046 goal := AffineWireTree.combine t13046 l13046 goal solve13047 solve13048
theorem solve13045 : AffineWireTree.Solves t13045 goal := AffineWireTree.combine t13045 l13045 goal solve13046 solve13049
theorem solve13044 : AffineWireTree.Solves t13044 goal := AffineWireTree.combine t13044 l13044 goal solve13045 solve13050
theorem solve13043 : AffineWireTree.Solves t13043 goal := AffineWireTree.combine t13043 l13043 goal solve13044 solve13057
theorem solve13042 : AffineWireTree.Solves t13042 goal := AffineWireTree.combine t13042 l13042 goal solve13043 solve13068
theorem solve13041 : AffineWireTree.Solves t13041 goal := AffineWireTree.combine t13041 l13041 goal solve13042 solve13069
theorem solve13040 : AffineWireTree.Solves t13040 goal := N13040.conclusion
theorem solve13039 : AffineWireTree.Solves t13039 goal := AffineWireTree.combine t13039 l13039 goal solve13040 solve13041
theorem solve13038 : AffineWireTree.Solves t13038 goal := N13038.conclusion
theorem solve13037 : AffineWireTree.Solves t13037 goal := N13037.conclusion
theorem solve13036 : AffineWireTree.Solves t13036 goal := N13036.conclusion
theorem solve13035 : AffineWireTree.Solves t13035 goal := N13035.conclusion
theorem solve13034 : AffineWireTree.Solves t13034 goal := AffineWireTree.combine t13034 l13034 goal solve13035 solve13036
theorem solve13033 : AffineWireTree.Solves t13033 goal := AffineWireTree.combine t13033 l13033 goal solve13034 solve13037
theorem solve13032 : AffineWireTree.Solves t13032 goal := AffineWireTree.combine t13032 l13032 goal solve13033 solve13038
theorem solve13031 : AffineWireTree.Solves t13031 goal := N13031.conclusion
theorem solve13030 : AffineWireTree.Solves t13030 goal := AffineWireTree.combine t13030 l13030 goal solve13031 solve13032
theorem solve13029 : AffineWireTree.Solves t13029 goal := AffineWireTree.combine t13029 l13029 goal solve13030 solve13039
theorem solve13028 : AffineWireTree.Solves t13028 goal := N13028.conclusion
theorem solve13027 : AffineWireTree.Solves t13027 goal := N13027.conclusion
theorem solve13026 : AffineWireTree.Solves t13026 goal := N13026.conclusion
theorem solve13025 : AffineWireTree.Solves t13025 goal := AffineWireTree.combine t13025 l13025 goal solve13026 solve13027
theorem solve13024 : AffineWireTree.Solves t13024 goal := AffineWireTree.combine t13024 l13024 goal solve13025 solve13028
theorem solve13023 : AffineWireTree.Solves t13023 goal := N13023.conclusion
theorem solve13022 : AffineWireTree.Solves t13022 goal := AffineWireTree.combine t13022 l13022 goal solve13023 solve13024
theorem solve13021 : AffineWireTree.Solves t13021 goal := N13021.conclusion
theorem solve13020 : AffineWireTree.Solves t13020 goal := N13020.conclusion
theorem solve13019 : AffineWireTree.Solves t13019 goal := N13019.conclusion
theorem solve13018 : AffineWireTree.Solves t13018 goal := AffineWireTree.combine t13018 l13018 goal solve13019 solve13020
theorem solve13017 : AffineWireTree.Solves t13017 goal := N13017.conclusion
theorem solve13016 : AffineWireTree.Solves t13016 goal := AffineWireTree.combine t13016 l13016 goal solve13017 solve13018
theorem solve13015 : AffineWireTree.Solves t13015 goal := AffineWireTree.combine t13015 l13015 goal solve13016 solve13021
theorem solve13014 : AffineWireTree.Solves t13014 goal := AffineWireTree.combine t13014 l13014 goal solve13015 solve13022
theorem solve13013 : AffineWireTree.Solves t13013 goal := N13013.conclusion
theorem solve13012 : AffineWireTree.Solves t13012 goal := AffineWireTree.combine t13012 l13012 goal solve13013 solve13014
theorem solve13011 : AffineWireTree.Solves t13011 goal := AffineWireTree.combine t13011 l13011 goal solve13012 solve13029
theorem solve13010 : AffineWireTree.Solves t13010 goal := AffineWireTree.combine t13010 l13010 goal solve13011 solve13100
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
    have v13009 : Valid t13009 x := by
      refine push_valid 38 t13008 ⟨l13008, false⟩ x v13008 ?_
      change 0 ≤ evalLinear l13008 x
      rw [e13008]
      exact hpos 4414 (by decide)
    have e13009 : evalLinear l13009 x = signedMass w 6460 := eval_mask w 6460 l13009 (by decide +kernel)
    have v13010 : Valid t13010 x := by
      refine push_valid 38 t13009 ⟨l13009, false⟩ x v13009 ?_
      change 0 ≤ evalLinear l13009 x
      rw [e13009]
      exact hpos 6460 (by decide)
    exact solve13010 x (fun j => hw.nonneg _) (weights_mass w hw) v13010
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
