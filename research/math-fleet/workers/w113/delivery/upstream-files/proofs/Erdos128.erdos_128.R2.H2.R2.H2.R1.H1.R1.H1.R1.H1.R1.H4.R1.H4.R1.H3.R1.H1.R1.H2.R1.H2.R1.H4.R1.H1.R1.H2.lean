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
def t13115 := AffineClosure.negative t13009 l13009
def l13115 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13116 := AffineClosure.positive t13115 l13115
def l13116 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13117 := AffineClosure.positive t13116 l13116
def t13118 := AffineClosure.negative t13116 l13116
def l13118 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t13119 := AffineClosure.positive t13118 l13118
def t13120 := AffineClosure.negative t13118 l13118
def l13120 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13121 := AffineClosure.positive t13120 l13120
def l13121 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13122 := AffineClosure.positive t13121 l13121
def l13122 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13123 := AffineClosure.positive t13122 l13122
def t13124 := AffineClosure.negative t13122 l13122
def t13125 := AffineClosure.negative t13121 l13121
def t13126 := AffineClosure.negative t13120 l13120
def l13126 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13127 := AffineClosure.positive t13126 l13126
def l13127 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13128 := AffineClosure.positive t13127 l13127
def t13129 := AffineClosure.negative t13127 l13127
def l13129 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t13130 := AffineClosure.positive t13129 l13129
def t13131 := AffineClosure.negative t13129 l13129
def t13132 := AffineClosure.negative t13126 l13126
def t13133 := AffineClosure.negative t13115 l13115
def l13133 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t13134 := AffineClosure.positive t13133 l13133
def l13134 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1,1]
def t13135 := AffineClosure.positive t13134 l13134
def l13135 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13136 := AffineClosure.positive t13135 l13135
def t13137 := AffineClosure.negative t13135 l13135
def t13138 := AffineClosure.negative t13134 l13134
def l13138 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13139 := AffineClosure.positive t13138 l13138
def l13139 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13140 := AffineClosure.positive t13139 l13139
def t13141 := AffineClosure.negative t13139 l13139
def l13141 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t13142 := AffineClosure.positive t13141 l13141
def t13143 := AffineClosure.negative t13141 l13141
def l13143 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13144 := AffineClosure.positive t13143 l13143
def l13144 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13145 := AffineClosure.positive t13144 l13144
def t13146 := AffineClosure.negative t13144 l13144
def t13147 := AffineClosure.negative t13143 l13143
def t13148 := AffineClosure.negative t13138 l13138
def l13148 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13149 := AffineClosure.positive t13148 l13148
def t13150 := AffineClosure.negative t13148 l13148
def t13151 := AffineClosure.negative t13133 l13133
def l13151 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13152 := AffineClosure.positive t13151 l13151
def l13152 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13153 := AffineClosure.positive t13152 l13152
def l13153 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t13154 := AffineClosure.positive t13153 l13153
def l13154 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13155 := AffineClosure.positive t13154 l13154
def t13156 := AffineClosure.negative t13154 l13154
def l13156 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t13157 := AffineClosure.positive t13156 l13156
def l13157 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13158 := AffineClosure.positive t13157 l13157
def t13159 := AffineClosure.negative t13157 l13157
def t13160 := AffineClosure.negative t13156 l13156
def t13161 := AffineClosure.negative t13153 l13153
def l13161 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t13162 := AffineClosure.positive t13161 l13161
def l13162 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t13163 := AffineClosure.positive t13162 l13162
def t13164 := AffineClosure.negative t13162 l13162
def l13164 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13165 := AffineClosure.positive t13164 l13164
def l13165 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t13166 := AffineClosure.positive t13165 l13165
def t13167 := AffineClosure.negative t13165 l13165
def l13167 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13168 := AffineClosure.positive t13167 l13167
def t13169 := AffineClosure.negative t13167 l13167
def t13170 := AffineClosure.negative t13164 l13164
def t13171 := AffineClosure.negative t13161 l13161
def t13172 := AffineClosure.negative t13152 l13152
def l13172 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13173 := AffineClosure.positive t13172 l13172
def l13173 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t13174 := AffineClosure.positive t13173 l13173
def l13174 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13175 := AffineClosure.positive t13174 l13174
def t13176 := AffineClosure.negative t13174 l13174
def t13177 := AffineClosure.negative t13173 l13173
def t13178 := AffineClosure.negative t13172 l13172
def t13179 := AffineClosure.negative t13151 l13151
def l13179 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13180 := AffineClosure.positive t13179 l13179
def t13181 := AffineClosure.negative t13179 l13179
end W113Vega13.C00

namespace W113Vega13.C00.N13117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xed9e5dcb80eb0fd8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1cce591a9b8c17b6,0x1100100111102,[.raw 2 0x17df55f 12 0x13a012f012c020b08013902]⟩,⟨2,0x20d3dd1cb343df04,0x1100102111100,[.raw 2 0x17df55f 29 0x193a0a380a370f2e052d282c0a23021e021908120c1106104119013902]⟩,⟨2,0x3f76739ecdce1eb0,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x240e7dbd1d7eeef2,0x21011000011,[.raw 2 0x3f75ff5 23 0x139020a3a0a2e052c1e220220021d02180211020e0f13]⟩,⟨2,0x6fbcf224c6db6010,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x6481ea0109555c94,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902193a0a380a370f2e052d282c0a23021e021908120c1106104119]⟩,⟨2,0x3915afa7f4076ece,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013b0139012f012e012c0a]⟩,⟨2,0x4cbde28bb7e2d26,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x3df610e977f8092e,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020132012f012c06]⟩,⟨2,0x3c0bb0f306d70318,0x110101210001,[.raw 2 0x35dddfd 29 0xa391e35053405330a2e1e2d0a2c01283c2450220a200c1d4119013b02]⟩,⟨2,0x1a09210d46f9a144,0x10110201110,[.raw 2 0x3dd7f57 18 0x13b01390130012e012c02220c0135020b04]⟩,⟨2,0x387a1ecc06d27dc6,0x110110201110,[.raw 2 0x35d7f57 16 0x13b01320130012e012c02220c013502]⟩,⟨2,0xe5cd501a43dce93a,0x1001010201110,[.raw 2 0x1f77f57 29 0x13b020a391e35053405330a2e1e2d0a2c01283c2450220a200c1d4119]⟩,⟨2,0x52669675ea73b50,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13117.length) := [(0x2de31f8e5f3c86894,3,14),(0x56d73ca80f6a834a0,3,24),(0x8039b1fe7a916d8,3,38),(0x24a19e5e349026be2,3,53),(0x12df988195297c1e4,11,14),(0x42b85423b8d7aba38,11,29),(0xa81c529af0a602f0,12,56),(0x160e8b42bf69dc94,14,36),(0x404c045d457853a6,14,56),(0x4faee7174f0bcc22,14,59),(0x6cededeeb66a3f2c,16,44),(0x342f9ec2fcf0bdb52,16,58),(0x13f594e369f3f1674,18,44),(0x770c4305eb1c8df8,18,53),(0xd98d912496d10368,18,58),(0x162cfb8e7b2266a7a,19,44),(0x2ea81da0ae4154fe0,22,36),(0x1db35ded556ba22ec,22,44),(0x890f842712263e4,23,34),(0x2ba489fddbbd89b0c,24,34),(0x7acbd31760c5971d8,24,36),(0x820fc2307a4bf74a,24,56),(0x2de8ef49e11070bc,25,34),(0x23e73c55237008cf2,25,58),(0x4dfee3a48f7d7918,26,58),(0xab94335d7be59e9a8,29,36),(0x2361345537899ab4,29,52),(0xe5de1b0c3439ac5e,29,55),(0x304f57eabb6a3ce1e,29,59),(0x3b45cedbc018c144,31,34),(0x651678ed18fa0cf4,31,44),(0x21a147d67e0f8c942,31,58),(0x57d1ad9fd5e0fe88,32,35),(0x820ae8ff5ec46267c,32,36),(0x15626a0abc1eb5a06,32,46),(0x27f033da6ed47a1c,32,52),(0x6d1dcb448f478f0a4,33,34),(0x2865ddcbd1c00ec30,33,46),(0x5f95a1816e098f7c,33,53),(0xab99f910612b4926,34,40),(0x17d5c19d16e9bb110,34,55),(0x6151bc1bdcebb352,35,38),(0x6e3c2354c4d2fca,35,39),(0x2882f127c19403e6,35,42),(0x3898c70e6f527f432,35,51),(0x42706b037653117de,35,58),(0x2cc23c976433ba036,36,51),(0x30b4bd07209f747c0,36,53),(0x8ebca40fe8d7b8e42,36,54),(0x130b16d8bcf0fb62,40,51),(0xa2403a6973eba15,40,57),(0x2d65c61eb0a73f8f2,44,48),(0x6c44d341f96b2aa5,44,56),(0x67e7b785992ae36c,44,59),(0x160a847f9d36811c6,45,51),(0xc7788310bfec3b5d,45,58),(0x927b7aebc0b0ad8,46,46),(0x1230938d91a7e89b7,46,47),(0x104516dfecbdf54b5,46,52),(0x18b9eeee6980ace56,46,53),(0x370e4c3e807a61ec0,46,55),(0x10177ad8e6de0fa60,49,56),(0x6490174786eb8dac,50,51),(0x3aef14df9349222c2,51,51),(0x1c8c6926b3e33d435,51,55),(0x1f2c80b1eec0996e7,51,57),(0x3dc45abecbf261be6,52,52),(0x23b30556792ebe206,53,53),(0xed828725a8e8b406,53,55),(0x18df52d6d29c5fecf,53,56),(0x3d43caedc2472ee3a,53,57),(0x33f6138e00691a7e,55,57),(0xdc61990590e4cc1d,56,58),(0x1c1d08b3ff73a18d9,56,59),(0x521d9c863d4ea9817,57,57),(0x241bf62133fa85dc4,58,58),(0x2784181d7f7bbdb8d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13117

namespace W113Vega13.C00.N13119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x19bceade0357ba390a3ca4dce,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2854a81c785ac21e81944924,0x11021000011,[.raw 2 0x3d7dff5 21 0x139020a3c053a0538052c06180212020f140b0f11]⟩,⟨2,0xa406ccd48665f3fc2768072c,0x110012000011,[.raw 2 0x35f7ff5 25 0x13c020a390a381e350533052b01270a2102200e1806112d15]⟩,⟨2,0xe2a78a079fa6a6b69b746b06,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020136020104]⟩,⟨2,0x15d7b19d5c62cc4792a31dac,0x21011000011,[.raw 2 0x3f75ff5 23 0x139020a3a0a2e052c1e220220021d02180211020e0f13]⟩,⟨2,0x1af7441a1751fb4304ecee9e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb08e4a885bdaaccb2cff976c,0x1001010121100,[.raw 2 0x1f7775f 17 0x136021e3c1e3b1e3801290a210c1d550d]⟩,⟨2,0x970bc62ec6da738783c4f56a,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0xba5e5c03897efccb93ec974e,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x32e5eb63bf2bd1e53c780b0e,0x1020010001111,[.raw 2 0x1ff7f55 14 0x13a020139012e012c022202090a]⟩,⟨2,0x3293391394d2059b5ced5762,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3c0a3a0a380537053505340a2c142402200e180210020f2819013202]⟩,⟨2,0x116deb8370b18bd7e1885518,0x1100100111102,[.raw 2 0x17df55f 12 0x13a012f012c020b08013902]⟩,⟨2,0x3c7e0fa7f12e329d87bece34,0x1100100111120,[.raw 2 0x17df55f 8 0x138020b04013902]⟩,⟨2,0x4404925f745d41e001134e38,0x110011000021,[.raw 2 0x35f5ffd 8 0x13c020138020904]⟩,⟨2,0x15c944cb3b0760b0a34291fa,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x319bb6fdfc628bf8c6dd4060,0x101101110200,[.raw 2 0x375d5ff 8 0x12c020904013a02]⟩,⟨2,0x536af4c64d53ecb9466d3290,0x110101211000,[.raw 2 0x35ddd7f 14 0x139012e012c022202030a013102]⟩,⟨2,0x25a5a288b3238147acd8706a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xd2c5657f0dc22a36302cf82,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13119.length) := [(0x48964199da680ae347e9b22c,13,18),(0x233c55fe80148f60f9fcc826,13,51),(0xd0aae60d82ec6ac4a688eb7c,14,18),(0x19244e8ddb197ce6cf2eea3e,14,39),(0xa65b7484a05ee8a730d5e2a,14,49),(0x57419eb1f238f714422a7008,14,51),(0x2952461c3c84346ef3126ada,14,56),(0x3a3d8de4cfbe9c49eb46b1220,14,60),(0xf2788a6bba2ad60d8affc5ee,15,47),(0x5770dcb7987685d3f68ba98c,15,56),(0x9e670c02999ccd04a94d2eb4,15,58),(0x9a3565fa642249342caac84,16,22),(0x6f53ad8dc5f94618c3035a68,16,26),(0x62f93f713497b2e1b666359a,16,56),(0x830aadaf3542a3ced1d620bc,17,35),(0x17702878062c26a6e4f5e059a,17,53),(0x36e07997a916f5d97edd5f7a8,18,35),(0x4ddd1fb5fee2d0522df0c5c6,18,44),(0x269885a79f1d4e0604527c0ee,18,46),(0x4d33513ef26ce850e823e8b2,18,56),(0x78c93da43c30f00fc13af258,19,29),(0x93a71d8a9308ee5de1eac052,19,56),(0x112a4c23dbdeedd597ddd8fb0,20,24),(0x3770c513a480ed79bf67a1a2,21,51),(0xba5d8d651006b95f088a1d34,21,58),(0xee5f0a424b23776b34982a04,22,44),(0x2746bebb9dda5678298df498,23,53),(0x125e9352ff083d4eb696e4494,24,24),(0x3045d13588495c3f5f6a1a6,24,40),(0x4d6efcb09f9e62e0f6cd896c,26,35),(0x331d6b68bd572cdc0b7f6a050,26,49),(0x2a30ad853c24d7d58ddbae77c,26,56),(0xbf5a97aaf19c0a7cadb455a4,26,58),(0x165e08b9697e2f78670c816bc,26,60),(0x20b87609ea9ddf6c9847642,27,60),(0x29d1fa65553fbd26e3b49c38,29,29),(0x4c8886f67a47ebaed6ee3d8,29,30),(0x146920714623e2480b45522e,29,39),(0x229c644ef868518b13541a68,29,41),(0x242469a3960142d9f09923a,29,42),(0x1228f8a4f97a1e08d5b4ad5dc,29,44),(0x5f7a4791a176c5c7bb8ce524,30,34),(0x5d6cdd56139e21658f5a16fc4,31,34),(0xc8fb8b38ddb1f4e97cfc092c,31,35),(0x21ada7789286b8034e10ae502,31,46),(0x16d4ea476c392f72e05d560c,31,53),(0x19581bd4b4f70d9a0cf4aa29c,31,58),(0x88a1ea44f3170c5bc3adc584,32,32),(0x849b19b54ad168e53f2b044,32,39),(0x1b26477820894e7536865c8f2,33,46),(0x10628866b21e01bee7b2f302,33,53),(0x2bf469f680e0400cd036b98e,33,56),(0x1397677bd44751c98e4359e52,33,60),(0x5ff18b1a8b25ae86fc32bb60,34,38),(0xccc03109fd3cf68027e8d44c,34,40),(0x2de6a207d94e0fd01c72fa92,34,42),(0x37131c443e4b968e9a36b82c,35,42),(0x11c4c595f8aaf71363a141bb,38,47),(0x264ad6583c5f72fd7c34702f,38,56),(0x885a93f0f81d8512abbfc78,38,57),(0x5e227275cb59add336ea9328,38,60),(0x14f0e556497e17dfb630664,39,39),(0x545ad9c12699fc59642b56cd,39,44),(0x22a20722f224a5158dbbe921,39,51),(0x80daa1af825fe60a0a31487,40,46),(0x584b310130744d19dc12ea5,40,56),(0x59cecc83516fa4daabbb34b0,40,57),(0x34042de1f211925aa4124747,40,58),(0x15375c468bcc7b252d63e42,40,59),(0x421be37e9a2e6e7ade15ce60,42,56),(0x3e04bfa7c24ace058357b346,42,57),(0x39fde3de52d581deacf00373,42,58),(0x195f1588ed5cca250ebdaaec6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13119

namespace W113Vega13.C00.N13123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,42579,0x1001010121110,[.raw 2 0x1f77757 10 0x1380136013206013b02]⟩,⟨2,3407,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013e02]⟩,⟨2,0x20edc,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,12594,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013e022404]⟩,⟨2,0x41ddd,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,13024,0x1100102111100,[.raw 2 0x17df55f 29 0x193a0a380a370f2e052d282c0a23021e021908120c1106104119013902]⟩,⟨2,84912,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,1901,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020b04013902]⟩,⟨2,7542,0x12011000011,[.raw 2 0x3df5ff5 8 0x13902013c020b04]⟩,⟨2,92314,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902193a0a380a370f2e052d282c0a23021e021908120c1106104119]⟩,⟨2,60197,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,19555,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,33580,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x13d020f3905320a2e052c1e220220021d0218041114030f15]⟩,⟨2,0x2146a,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13d02013c0132012c020308]⟩,⟨2,31980,0x1010010000112,[.raw 2 0x1df7fd7 12 0x13d020132012f012c020308]⟩,⟨2,55452,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13123.length) := [(1843,0,0),(3739,0,1),(3116,0,2),(3570,0,3),(3651,0,4),(2644,0,5),(3674,0,6),(3365,0,7),(3517,0,8),(3577,0,9),(2890,0,10),(3711,0,11),(3656,0,12),(1876,1,1),(3157,1,2),(3956,1,3),(3754,1,4),(2401,1,5),(3435,1,6),(3288,1,7),(3826,1,8),(3590,1,9),(3043,1,10),(3758,1,11),(3387,1,12),(75444,1,39),(0xf642f,1,49),(0xca08b,1,53),(0x126883,1,60),(0x1aa5ff,1,62),(2161,2,2),(3797,2,3),(2377,2,4),(3365,2,5),(2430,2,6),(3789,2,7),(3804,2,8),(3291,2,9),(3972,2,10),(3137,2,11),(2288,2,12),(2040,3,3),(3347,3,4),(2268,3,5),(3380,3,6),(0x89112,3,7),(3781,3,8),(3707,3,9),(3029,3,10),(0x40132,3,11),(3157,3,12),(0x13e389,3,16),(0x9cffe,3,45),(0x27b338,3,50),(0x2a6dc,3,61),(1954,4,4),(2723,4,5),(4123,4,6),(3488,4,7),(3466,4,8),(3806,4,9),(2381,4,10),(3712,4,11),(4621,4,12),(2564,5,5),(3036,5,6),(3454,5,7),(2621,5,8),(2870,5,9),(3898,5,10),(2431,5,11),(3365,5,12),(1860,6,6),(2995,6,7),(3418,6,8),(3396,6,9),(3108,6,10),(3435,6,11),(3814,6,12),(1313,7,7),(3231,7,8),(2836,7,9),(4291,7,10),(3302,7,11),(2111,7,12),(0x235fd,7,39),(93212,7,51),(1730,8,8),(3490,8,9),(3211,8,10),(3804,8,11),(3052,8,12),(1613,9,9),(3581,9,10),(3610,9,11),(2917,9,12),(1430,10,10),(3075,10,11),(3788,10,12),(1872,11,11),(3403,11,12),(0x242d6c,11,49),(0x38c0fd,11,62),(1639,12,12),(0xf8c72,16,34),(0x18a7d,16,58),(0x65d35,17,56),(0x9dcf6,18,54),(0x2b8b4,18,57),(0x25d8f,18,63),(0x43323,19,46),(0xa9156,24,34),(975,24,39),(0x2550b,25,61),(0x765ad,29,35),(0xdaa34,29,36),(0x69a5b,31,61),(0x1d35c1,34,36),(0x30f953,34,44),(0x153068,34,46),(0xe66ce,34,55),(0x1b9cab,34,63),(0x6a94f,35,46),(0x6053e,35,55),(0x2aca5d,35,57),(0xb6064,35,61),(0x315803,35,63),(6446,36,46),(0xf16ed,36,47),(0x16c1e9,36,58),(0x201d7,36,60),(0x186a89,36,62),(0x7233a,37,57),(79116,39,44),(13732,39,48),(6719,39,50),(17690,39,54),(6475,39,57),(3116,39,63),(0x57807,44,46),(20198,44,51),(27567,44,58),(42664,44,61),(0x18be85,46,51),(24959,46,53),(0x67624,47,50),(0x1ac66,49,50),(0xbf516,49,61),(0x7314c,50,51),(0x15da74,50,60),(0xb1ad9,51,54),(0x56c95,53,56),(0x14eee8,54,56),(0x28b8c,55,56),(0x1ba9b,55,61),(0x1dc42,56,56),(90506,56,62),(0xbf80b,57,57),(0x98fda,57,63),(0x3db80,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1070,![9,0,-6,4,26,-1,-4,-40,-4,-21,36,0,-39]),(1007,![1,11,40,27,-24,-25,-20,14,19,6,6,11,-31]),(197,![9,-21,-40,17,-4,-1,-26,15,38,2,13,-21,2]),(621,![18,22,-18,20,28,-40,17,-10,13,11,-18,22,13])]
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
theorem conclusion : AffineWireTree.Solves t13123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13123

namespace W113Vega13.C00.N13124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x1c1add4736d1196ca51578fc,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,0x535cc377e9f5242aa5caa9fe,0x120101010001,[.raw 2 0x37dddfd 32 0x13b02053f373e053d0a3c3c3a143905384136052e032764232822241401af1b]⟩,⟨2,0x59a7012e4b9b2ba99a48ae0,0x110101000112,[.raw 2 0x35ddfd7 27 0x143f143d0539143305320a310f2c0a240a22061d04132d17013402]⟩,⟨2,0x1771d0a89f32b071ec21c34c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,0x2c450571c4d9d95d3575b424,0x10211000011,[.raw 2 0x3df5ff5 10 0x139022404013c020b04]⟩,⟨2,0x201018e94b884ebc0cc3466,0x110101011002,[.raw 2 0x35ddd7f 10 0x13f013b013406013102]⟩,⟨2,0x35250b2282673e10545e696,0x110101010002,[.raw 2 0x35dddff 10 0x13b02013f0134013106]⟩,⟨2,0x1c0ad663d42114b2c47c3e4a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013f02]⟩,⟨2,0x127f88f2934ccf95d0ace748,0x1001010111002,[.raw 2 0x1f7757f 27 0x13402143f143d0539143305320a310f2c0a240a22061d04132d17]⟩,⟨2,0x19fd57ee3988347e69fce6c2,0x1001010111200,[.raw 2 0x1f7757f 27 0x13602143f143d0539143305320a310f2c0a240a22061d04132d17]⟩,⟨2,0x6b7191a1a919c97db7bc58a,0x1001010101112,[.raw 2 0x1f77757 10 0x13f0134013106013b02]⟩,⟨2,0xe94a08e3bf5117503e1ff64,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202013c02]⟩,⟨2,0x14ab7db34c1ba0c457713de6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x8f08fb81f0f3321c659657a,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0xd4e11aee987312d452a35ac,0x111012000011,[.raw 2 0x3577ff5 31 0x132023c3f053d1e3a1e3823375035052e232c01275a241e230a201618731b]⟩,⟨2,0x171136eafcac3f9a5e0bd850,0x21011000011,[.raw 2 0x3f75ff5 29 0x139020f3e193d0a3c0533052f142e3c22022106200a110410080f3c19]⟩,⟨2,0x13f2c315919e5f26aa59c02e,0x110101001210,[.raw 2 0x35ddf77 10 0x13f02013b0136013106]⟩,⟨2,0x3665599245f0bf51b588ecb0,0x110102001110,[.raw 2 0x35dff57 27 0x13f02053d0539053705360f3505310a2d0a2c0128081904182d17]⟩,⟨2,0x6dabaa5fd0d9b61bc31f1f4,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x180ede08171385d2ce75bc6a,0x10110201110,[.raw 2 0x3dd7f57 16 0x13f01390136022402220a0135020b04]⟩,⟨2,0xd32335c3666bb6bdf5caedc,0x10112001110,[.raw 2 0x3dd7f57 14 0x13f013901360224080135020b04]⟩,⟨2,0x2009fcc57bda989aeef61da0,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013e02]⟩,⟨2,0x20b6fe32b50946b92e555e20,0x1010010000211,[.raw 2 0x1df7ff5 14 0x13d02013f01360132012f012c0a]⟩,⟨2,0x753bcd21646e8c33728940a,0x1010010000112,[.raw 2 0x1df7fd7 14 0x13d02013f01340132012f012c0a]⟩,⟨2,0x2615ada67864ed3a059b57fa,0x1110010000112,[.raw 2 0x15f7fd7 16 0x13d020b04013f01390134012f012c0a]⟩,⟨2,0x77668304b55b126a8f339a,0x10011000211,[.raw 2 0x3df5ff5 12 0x13a0139012c06013c020b04]⟩,⟨2,0xd3bf1cb67c352f99935f3ec,0x1001010110201,[.raw 2 0x1f775fd 10 0x13b0136013106013f02]⟩,⟨2,0x1c4787d5cd3ecdca7f4d5366,0x1001012110001,[.raw 2 0x1f775fd 27 0x53d0539053705360f3505310a2d0a2c0128081904182d17013f02]⟩,⟨2,0x261e84ec1b6e717c6af3d80,0x1101010111200,[.raw 2 0x177757f 16 0x136020b04013f013d0139012f012c0a]⟩,⟨2,0x122d1a189c74a8596018f792,0x1020010001111,[.raw 2 0x1ff7f55 16 0x13a02013c01390132012e012c02220c]⟩,⟨2,0x2445ef5540621fc7aaba6642,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502013f0222020706]⟩,⟨2,0x1056058ffd54ae2d2af73502,0x1100100111120,[.raw 2 0x17df55f 8 0x138020b04013902]⟩,⟨2,0xcbcaae36d336d8e88da4216,0x1101001110002,[.raw 2 0x177d5ff 8 0x135020b04013002]⟩,⟨2,0x9f4ae2f54a4bbf368a7d522,0x1021010101110,[.raw 2 0x1f77757 32 0x53f373e053d0a3c3c3a143905384136052e032764232822241401af1b013b02]⟩,⟨2,0x1173b9673deb741ed35d702a,0x111001020011,[.raw 2 0x357dff5 8 0x13e020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13124.length) := [(0x6c89a17e08fc6f4ea15279f0,11,26),(0x87d8d42746c82cec5a75560,13,19),(0xb50789e4f4172092471073a,13,50),(0x2a04f3473dccf01135f3200,14,55),(0x4616ee59ff50339409c448a0,14,61),(0x99224af99ecc1f28f549a02c,15,34),(0x12d83dd6242c5fb193f7c224,16,26),(0xacd40fea1c589313cfb35b26,18,46),(0x14b101d2b656da51a64d8eaaa,18,54),(0x81ad47e170ffcd33ea273e9a,19,53),(0x6424ca76ef73805bcd6b0608,19,62),(0x370d821c64eb1e2bad6b2c98,21,61),(0x53a44ccf83c71df3a6eb9fbc,24,24),(0x3d7b54b38b5e9a0136431e6,24,39),(0x42510ee9d527f1bdded75e08,24,53),(0x37b037393e79133eb397128c,25,29),(0x9846ce1273c50e5c1143cf3c,25,53),(0x3fe5de7f7a80c1eadf431a92,25,61),(0x4877b8be282932558ee2381e,25,62),(0xd63a76185bdcc286cb631374,26,35),(0xe77d80580c496c041031d666,26,61),(0x1b577ca6eec17234d36ee2c0,29,29),(0xa6a258dc5c736b08cd2463ca,29,44),(0x17f29820dea6d6225433eb0a,29,57),(0x93eb558653e294afb054ef58,30,34),(0xc5ea6e900e9180cedca4b908,31,34),(0x1a2798320c14e57825e66d24,31,35),(0x378882c963e983c982b6a1e2,31,46),(0x129e79b4fa33397fb54a9630,31,58),(0xe701bacf9870b0b2c0144ff6,31,61),(0x6b4f987e7015051cf1bfc88a,31,62),(0x3ed40bb80a7915f8dbf50674,32,46),(0xb8fa9918e12c66dcd785d93a,32,63),(0x6497964efa7121897651464,33,35),(0x8a1a6818e7ee57c58e982cfc,33,46),(0x3b776cdc124c0da517497018,34,38),(0x1a501e62a27ea8e9c1522c26,34,41),(0x17d87322833c3bd2d05c1718,35,41),(0x24e7063041a80fa9362e12f4,36,38),(0x13e4dd353e46b0a45c98bebc,38,63),(0x3dab57917688ee997d9346,39,39),(0x152ad0b886d31ae32164c6a6,39,44),(0x1b4c512a0925fec0f7781a63,39,49),(0xb938715bf434ec1986ecca1,39,54),(0x1d67605ac51718e54f5f4b0f,39,57),(0x15341b2723cf133da4860628,39,63),(0x1504dc00339b6d0663e17481,40,52),(0x214ffbb7c8d8e0f742dc9723,40,57),(0x51c01f3d8884000773161ac,42,46),(0x87b1208c1627f6d72b69b19,42,55),(0x4518786ea6c9be28e8dd20a,42,61),(0x8a1450576fee1644637b9820,44,47),(0x824456f28cec3613f94a3b8a,46,51),(0x24037e0e79eedea339313da5,50,50),(0xe73090854a3d24a8a1ca4b16,57,57),(0x11959eb3b5152efaf1d9c905,58,58),(0x3ff959bb861ad0cbf05d9ca2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13124

namespace W113Vega13.C00.N13125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2f8668dc9a574b2af70f78,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0xbaf85a2d4af223ce250e8,0x1000210101110,[.raw 2 0x1ff7757 12 0x13e0138013206013b020904]⟩,⟨2,0x29ad748ef28efcd24acefc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,0xd49ca61620fb8eff69f18,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,0x104deaf29cde224960512c,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0138013206013602]⟩,⟨2,0x1dab6768300ba16d522e74,0x120101010001,[.raw 2 0x37dddfd 32 0x13b02053d0f3c4b3a1e390a384b36052e042764233c2202201a1d0a1401871b]⟩,⟨2,0x2c0f044ab5233212a61d2c,0x1001010121100,[.raw 2 0x1f7775f 10 0x13602013b0138013206]⟩,⟨2,0x2f3da144f22cc6d0ad4b8,0x1101010121100,[.raw 2 0x177775f 12 0x136020b04013b0139013806]⟩,⟨2,0x74d38135bf532fb237674,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0xbfd89820cb49e5492c610,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x108fd3ead639b405d6f5d8,0x10211000011,[.raw 2 0x3df5ff5 10 0x139022404013c020b04]⟩,⟨2,0x9dc47ef8bca813529994,0x10201010011,[.raw 2 0x3dfddf5 14 0x13b0139013806013e020b020906]⟩,⟨2,0x58a9908c55e8c44d1b78c,0x110201010001,[.raw 2 0x35fddfd 12 0x13b02013e01380132020908]⟩,⟨2,0x13b7c52666a12f251d200,0x1100100111120,[.raw 2 0x17df55f 8 0x138020b04013902]⟩,⟨2,0x8d0f1315ea8431d1afde8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x966e575ca6cef8d0337a0,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x13c1950c541f34e1b27b68,0x111012000011,[.raw 2 0x3577ff5 31 0x132022d3e0f3d19392d3819372d350f2e192c01270c210c20021806115f1b]⟩,⟨2,0x1a8dba4006e6f0416bcf8,0x1020100110100,[.raw 2 0x1fdf5df 18 0x13d013c0139012e012c02220c0132020304]⟩,⟨2,0x54ed3783260a33a9020bc,0x1010010000112,[.raw 2 0x1df7fd7 12 0x13d020132012f012c020308]⟩,⟨2,0xd27f0c9f4d99300fed9bc,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x685b2daa563750f63c01c,0x1110010000112,[.raw 2 0x15f7fd7 14 0x13d020b040139012f012c020308]⟩,⟨2,0x11526a53cb4f1ea0b7b0ec,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a020b04013c0139012c06]⟩,⟨2,0x2bda264feaed1866bc4f1c,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x317af9689ab8c5816d328,0x11201010001,[.raw 2 0x3d7ddfd 16 0x13c013b013906013e01380132020b08]⟩,⟨2,0x6ad3a6b2bc96e6e95c38,0x1101001110002,[.raw 2 0x177d5ff 8 0x135020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13125.length) := [(0xaca9787ba3a29eb6f0240,2,39),(0x16be147a3b44e68791a090,3,38),(0x2b37b191c19435296bd28,3,40),(0x11182b19b44c99129bbb70,3,41),(0x1d47336b4e7c130d17c328,14,14),(0x553afba8783a4838c7f8,14,25),(0x10a3251489762b0e43b0d60,14,35),(0x258c7bb2e05dfeedb9b0e,14,39),(0x11dbaefa7c4e5277c20940,14,45),(0x1ae63dcfea25a21e999ce0,14,49),(0x8e027599d05155a3f0c5c,14,53),(0x13bbde92e367b5ffa92aa4,14,55),(0x46c1b5574a10cdf092db7c,14,56),(0x480a2b5be5b7e745346a54,14,62),(0x58296bedb2929f230deb10,15,34),(0x31c974857c14ecaa5b078,17,25),(0x4a39dea556a0380c3a3638,17,56),(0x73a978627f447f8de6b0e0,18,46),(0x119b9c20834e23828d6f54,19,61),(0x2692b9f33a20e1edf9587c,20,44),(0xa1664c96390359659369cc,20,62),(0xa2275f8f529e670ac0880,21,62),(0x312e463d0918879c862860,22,35),(0x1c7be963f68d7d7f02e9e4,22,62),(0x1db87dc08b4376c1bb470,24,24),(0x7ffaa6385b89493d9c224,24,62),(0x2b8b0168fcf2aee6f924f0,25,26),(0x38197dcf29b7976223aedc,25,54),(0x26d6b6f1bc184f8568f9e4,25,58),(0xd2535ccb05d17e231086c,25,60),(0xd057939f8944506bc34d0,25,61),(0xce8be14471111591a2d7e0,26,35),(0xb0366b8636d5386370d160,26,62),(0x10030c8e995b929ecdd3a8,28,46),(0x47e097e631cd96b87890e8,29,29),(0x2c55cba43829639b2e3950,29,32),(0x4bd7a1aaf17d08aeda312,29,39),(0x1375e8e5290696e0524fc,29,40),(0x63f39b5d3d0ca0353c5414,29,57),(0x151e42a83b2d504c676e20,31,35),(0x816597806f2ed13bcdbcf8,31,58),(0x2ea96cd0e4c8b8e5ef4f28,31,61),(0x1791d3094bd378ecd9cb140,33,35),(0x73a978627f447f8de6b0e0,33,46),(0x4ea54b872262fec1403678,33,56),(0x60f1ddb45accc48291933c,33,62),(0x3535472d2c6dd4a1f3b6c,34,38),(0xabbf326dd29311b0c1420,35,38),(0x1e1997dc9f1ea9fd54496,35,39),(0x1ddded105421b37ad66cfc,35,40),(0x2b5d220727dbc578b589b4,35,42),(0x348effda8cc554123d1b6,38,50),(0x295d9091388fefc5546a3e,38,62),(0x1a074bfb79ba9168eb55,39,39),(0xa9a69e382a27f7c9e39ce,39,44),(0x1dc84558e32a3f86632d9,39,49),(0x79e30b582f96539a67281,39,56),(0xf7b7456114ad705170d12,39,57),(0x5e580eb10aabc95904cf,39,60),(0x4df7ed533674df15d329a,40,50),(0x85e16f770790de0c69e30,40,57),(0xa62694a9ce9cc652cb81a,41,57),(0x38056cc56821d0b6faf02,42,44),(0x641acd6017445fd81173e,42,56),(0x1ca40b92a0bb3c8e11fa0,42,62),(0x3673b65bc46da95253d8ee,44,60),(0x8c73d73159958d9950f388,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13125

namespace W113Vega13.C00.N13128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x6154d2e1aff04650ef84,0x1100100111102,[.raw 2 0x17df55f 12 0x13a012f012c020b08013902]⟩,⟨2,0x49acaeff50aab74f7818,0x1100100111120,[.raw 2 0x17df55f 8 0x138020b04013902]⟩,⟨2,0xa8cfceb5fa7178e046b6,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x1565cecf9eea3b0f0e9e,0x1120100111100,[.raw 2 0x17df55f 27 0x53e0a3c053a053805330f2e052c28220220040f040e1e17013902]⟩,⟨2,0x1fb70b539f83a6e32e34e,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902193a0a380a370f2e052d282c0a23021e021908120c1106104119]⟩,⟨2,0x234f3f8c8a5f9ae9f834,0x111012000011,[.raw 2 0x3577ff5 34 0x13202783f4b3a05393c38413701a5350f2e502c022701b4243c2312202e1801eb1b]⟩,⟨2,0xeb05d2e2259ec7aa1cdc,0x21011000011,[.raw 2 0x3f75ff5 27 0x13902053e0a3c053a053805330f2e052c28220220040f040e1e17]⟩,⟨2,0x56817838670f4fb6dffe,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x62b444def4f4a8fd022e,0x110101000211,[.raw 2 0x35ddff5 10 0x13f013b013106013602]⟩,⟨2,0x1d35f13025a7929216bb4,0x120101010001,[.raw 2 0x37dddfd 29 0x13b021e3e0a3c283a143905382336052e052c0227282328220e145a19]⟩,⟨2,0x18d25734313a51262b1e0,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,0xd157ae0bbd0cce72119a,0x110101010002,[.raw 2 0x35dddff 10 0x13b02013f0134013106]⟩,⟨2,0x89e8f80168592f4969b6,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013b013106013402]⟩,⟨2,0x212e743f3ae8c493c0e76,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xc0d7a108e8dae23f7f4e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013f02]⟩,⟨2,0x16dfc4d040f8c1d9d673a,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013f013b013106]⟩,⟨2,0x89768b99a3870df03010,0x111001020011,[.raw 2 0x357dff5 8 0x13e020136022404]⟩,⟨2,0x6c2b62584ff02d529464,0x1001012110001,[.raw 2 0x1f775fd 29 0x53b0a390a3723351934192d0a2c0f250a240a190818020f4b19013f02]⟩,⟨2,0x1909e6056eee9f0085d8a,0x10012000111,[.raw 2 0x3df7fd5 33 0x13a0139012c06193d053805370a360a35052f142e01270218061304121e0b4119]⟩,⟨2,0x38095327b74de2eed8c4,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013c02]⟩,⟨2,0x808367204e7308298e3a,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x86b97af0357a2df3c13a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13a02013d02]⟩,⟨2,0x1363232c7605de88e3cc4,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020132012f012c06]⟩,⟨2,0x22098f10bda2fdb97ff8,0x1101102111000,[.raw 2 0x175f57f 33 0x193d053805370a360a35052f142e01270218061304121e0b4119013a0139012c06]⟩,⟨2,0xf6ac936c6486b351465c,0x110102001110,[.raw 2 0x35dff57 29 0x13f02053b0a390a3723351934192d0a2c0f250a240a190818020f4b19]⟩,⟨2,0x4cd5ce2c38865ab782d0,0x110110201110,[.raw 2 0x35d7f57 10 0x13f0222020706013502]⟩,⟨2,0x513c9ea238094d349ec6,0x110112001110,[.raw 2 0x35d7f57 8 0x13f020704013502]⟩,⟨2,0x40350ca14836231e910a,0x101102111000,[.raw 2 0x375f57f 10 0x13d02013a012c012b06]⟩,⟨2,0xf3621721c7372ecc96c4,0x10110201110,[.raw 2 0x3dd7f57 16 0x13f01390136022402220a0135020b04]⟩,⟨2,0x5f4a6450dd8f9f9ab1a6,0x1021010110001,[.raw 2 0x1f775fd 27 0xa3b053a0f3905360a35052e28220418020f020e020d1417013f02]⟩,⟨2,0x13636997a3ce7672d732,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13128.length) := [(0xa3e81970493ddaaab7bc,11,13),(0x14bc36fd626224fc5650,11,14),(0x6d4b9299bfeb5a1036470,11,19),(0xbdb073521cb6c4596d298,11,26),(0xf9bbcae87685457f67a0,13,35),(0x603975b1f38b2c957c36a,13,58),(0x53b5e86b60b785c15497c,14,49),(0x75af95ac113d307e0650e,14,63),(0x54df04e0c37d41d5ad5e0,15,34),(0x48b076bb24074667eeea4,16,35),(0xd330b2c4e32e0bc87998,16,56),(0x7f0eb4ba5aac3c8808d54,18,35),(0xbd6f255af4a99dddb92be,18,46),(0x8ac401c2a00c64f52ca8c,18,54),(0x3068a6fb478bdab1c686e,19,62),(0xa3d3ebb1f85a2297ed914,23,34),(0x79cdc1a20e0043de0ddc,24,24),(0x159141cad5cae7f3b957c,25,29),(0x2b6ce03827eb0d5ae71a0,25,34),(0x8bf89783edf367d90e232,25,53),(0x1bdb88445ba072f102142,25,58),(0x32ef07058c31801f316b0,26,34),(0x1942bc937e1965b408fb8,28,46),(0xeca737f87180a536e107c,29,36),(0x8b14906b98391c8e59886,29,44),(0x706575f8fc9aa051e5dd0,30,34),(0x6c067b62cbdef181e02d6,30,58),(0x320dad58250d37ef321b0,31,34),(0x21de4c1810e4a4539c1a2,31,58),(0x8a8a7ada00713ddd46978,32,36),(0x2b77d5a03fcf4c72d3be4,32,58),(0x53db0bfff31677bdeb9b4,32,63),(0x794989ea36406fae604e8,33,34),(0x4c38e7e777f8341dd4a42,33,46),(0x1415ec7fc796342010374,34,38),(0x176042f54132f8d35902,34,40),(0x3d376ed41bdd8a50e492,34,41),(0x76a4210e81a03ef888c0,35,40),(0x73cea8b54dcef3440e24,35,41),(0x21b87772e9e7b154c6750,36,38),(0x7ab79a7a573ae6724ed1,38,63),(0x11e5c3a7bbd7dba6d4d,39,39),(0xd0e55bb28eba6e653417,39,44),(0x7f0ef8d06cd1af91e33b,39,54),(0x3daa1cdaf45f25d105d,39,55),(0xeffaf40f7a55e32c09f4,39,57),(0x189ad6a617af2d496d1e,39,63),(0x806e12979f17a0bfc69e,40,57),(0x3b893d9a703788b7012,42,53),(0x99775fd158aca8783a35,44,47),(0x3989695ffad8ded4ab4bf,44,56),(0xae0bf3c160db829b078ae,45,58),(0x263e9c4f85bfd909aed3,46,51),(0x7a3082aaf8bfd5810d6a,46,58),(0x8b9748a6133e3a692c540,50,50),(0x1999df6d608ce63fddd52,50,62),(0x2efbbeefc9bbfc7b745e6,52,52),(0xa80fa33ce46f74a42287b,56,56),(0x3e8b467ea96ef99b4237e,57,57),(0x7add3dd1b5f698cf86f6b,58,58),(0x4caadd99cf4e05e6470d6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13128

namespace W113Vega13.C00.N13130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1facbec,0x12011000011,[.raw 2 0x3df5ff5 8 0x13902013c020b04]⟩,⟨2,0xa50f794,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x56f846b,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902193a0a380a370f2e052d282c0a23021e021908120c1106104119]⟩,⟨2,0x3e5c75f,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,0x4c6a87e,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x11faf83,0x1001010121110,[.raw 2 0x1f77757 10 0x1380136013206013b02]⟩,⟨2,0x83c4a28,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0x51d21ea,0x1001010121100,[.raw 2 0x1f7775f 10 0x13602013b0138013206]⟩,⟨2,0x225b72,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013e02]⟩,⟨2,0x3a733db,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13a02013d02]⟩,⟨2,0x25372a1,0x101101110002,[.raw 2 0x375d5ff 10 0x13d013b013106013a02]⟩,⟨2,0x123ed84,0x101101112000,[.raw 2 0x375d5ff 6 0x13d02013a02]⟩,⟨2,0x3f6ab81,0x101102111000,[.raw 2 0x375f57f 10 0x13d02013a012c012b06]⟩,⟨2,0x23d1434,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0x545477d,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13130.length) := [(0x278f9,0,0),(0x4f37c,0,1),(0x4f2ff,0,2),(0x4f73c,0,3),(0x4f1e3,0,4),(0x4f70c,0,5),(0x4f3d3,0,6),(0x4f64c,0,7),(0x4f671,0,8),(0x4f39e,0,9),(0x4f824,0,10),(0x4f1d8,0,11),(0x4f342,0,12),(0x27ad7,1,1),(0x4f51f,1,2),(0x4f5f0,1,3),(0x4f0e5,1,4),(0x4f58a,1,5),(0x4f313,1,6),(0x4f864,1,7),(0x4f51d,1,8),(0x4f622,1,9),(0x4f56c,1,10),(0x4f488,1,11),(0x4f440,1,12),(0x2e9f345,1,39),(0x2c156cb0,1,64),(0x279b9,2,2),(0x4f753,2,3),(0x4f106,2,4),(0x4f4db,2,5),(0x4f316,2,6),(0x4f847,2,7),(0x4f70b,2,8),(0x4f56e,2,9),(0x4f651,2,10),(0x4f5dd,2,11),(0x4f501,2,12),(0x2790a,3,3),(0x4f501,3,4),(0x4f2c8,3,5),(0x4f57d,3,6),(0x4f4e4,3,7),(0x4f230,3,8),(0x4f461,3,9),(0x4f2bc,3,10),(0x4f624,3,11),(0x4f6ca,3,12),(0x701e471,3,46),(0x27c2a,4,4),(0x4f7d9,4,5),(0x4f6e0,4,6),(0x4f0b3,4,7),(0x4f606,4,8),(0x4f335,4,9),(0x4f597,4,10),(0x4f233,4,11),(0x4f4b3,4,12),(0x27a09,5,5),(0x4f515,5,6),(0x4f296,5,7),(0x4f25e,5,8),(0x4f56b,5,9),(0x4f2fc,5,10),(0x4f4a8,5,11),(0x4f5cc,5,12),(0x27ace,6,6),(0x4f2d1,6,7),(0x4f568,6,8),(0x4f4cb,6,9),(0x4f475,6,10),(0x4f475,6,11),(0x4f52b,6,12),(0x27c86,7,7),(0x4f248,7,8),(0x4f6db,7,9),(0x4f412,7,10),(0x4f5f4,7,11),(0x4f526,7,12),(0x148da30,7,39),(0x595e3133,7,58),(0x27ce8,8,8),(0x4f23d,8,9),(0x4f365,8,10),(0x4fa71,8,11),(0x4f09a,8,12),(0x27bef,9,9),(0x4f2d8,9,10),(0x4f582,9,11),(0x4f6d1,9,12),(0x27a3d,10,10),(0x4f440,10,11),(0x4f498,10,12),(0x27c81,11,11),(0x4f0be,11,12),(0x3d06d856,11,29),(0x8ba19a08,11,34),(0x45bddedb,11,47),(0x11ef866,11,58),(0x3007c62,11,60),(0x27b55,12,12),(0xce4ca19,12,57),(0x16a2367b,14,56),(0x24fa8ad,14,57),(0x23ebd852,16,58),(0xb647585,18,44),(0x36fd6ed,18,46),(0x10a53c9f,18,54),(0x53cc125,18,63),(0x1ef7b462,24,35),(0x194bcf0,24,61),(0x456222c4,29,35),(0x495e6961,29,36),(0x5add9a2,30,58),(0xf3970a8,31,58),(0x16745eb78,34,35),(0x29f08f370,34,36),(0x45138f7d,34,44),(0x2d3f6dce,34,46),(0x83a5081e,34,54),(0x68d22e08,34,55),(0x1834443b,34,56),(0x34b1d2be,34,63),(0x3ee484,35,39),(0x9dae06e,35,46),(0x11f8431,35,60),(0x781b86b,35,63),(0x37bba8e5,35,64),(0x26b4537,36,39),(0x50e2c3e5,36,46),(0x2938df1,36,51),(0x44804fc7,36,60),(0xb29a957d,36,64),(0x49b3ccc,39,44),(0x2b7869,39,45),(0x2ccf743,39,50),(0xa032e7,39,55),(0xf86801,39,57),(0x192b145,39,63),(0xbb215f5,44,51),(0x2490dc9a,44,58),(0x9dcf895,45,58),(0x454eacd9,46,51),(0x1e6b6ba9,46,56),(0x1419212d,46,57),(0x28f00ab9,46,61),(0x3cb420da,50,58),(0x3d75e635,50,60),(0x29db79a7,50,64),(0x532585e,51,56),(0x16e6b0c1,51,58),(0x9176fd95,53,57),(0xe97d7b6,54,56),(0x14648f1d,55,58),(0x61373c76,56,60),(0x1472a4b3,57,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1491a0,![24,14,-17,-13,40,-15,8,-29,-31,-4,-3,15,38]),(0x25b78,![2,-11,-22,-28,-2,25,0,8,-7,-11,6,-40,10]),(0xa4a03,![5,11,29,11,-4,-13,-7,-5,14,6,-3,11,-40]),(56150,![7,14,32,-33,23,4,20,-30,-40,-2,-20,-2,3]),(0x2e9e4,![1,10,-1,36,-8,-18,-22,6,38,12,11,16,-40]),(0xdba3a,![3,19,9,12,-38,2,-19,40,-27,13,12,-22,12]),(0x623f2,![6,1,-1,8,-10,-1,-16,-2,35,-23,25,-1,-40]),(0x49c3a,![29,-18,9,4,6,-40,11,-1,-1,-33,5,-6,21]),(0x8f1b6,![3,-13,-25,-11,32,20,12,-27,-39,-14,9,-40,33]),(0x2d22d,![1,7,3,13,14,-27,19,-40,13,-30,37,5,-28]),(0x495ed,![40,4,23,-27,24,-36,10,-10,-13,0,-34,24,14])]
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
theorem conclusion : AffineWireTree.Solves t13130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13130

namespace W113Vega13.C00.N13131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8e25198b9cb00998513f5c,0x1001010121100,[.raw 2 0x1f7775f 10 0x13602013b0138013206]⟩,⟨2,0x93e8a51826227ae051936c,0x120101010001,[.raw 2 0x37dddfd 29 0x13b021e3e0a3c283a143905382336052e052c0227282328220e145a19]⟩,⟨2,0x1d70d63f75ba8b339f05d4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x125c24e489c43c75d98444,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0x2cf625292d1e35d2c301b8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,0x12839377c903a0f2cbb6be,0x1100100111102,[.raw 2 0x17df55f 12 0x13a012f012c020b08013902]⟩,⟨2,0x18f9c3feb73ee0f4a3fd82,0x110101010002,[.raw 2 0x35dddff 8 0x13b020131020304]⟩,⟨2,0x3fbfe316fb289de0f8eb8e,0x110201010001,[.raw 2 0x35fddfd 12 0x13b02014001390138020908]⟩,⟨2,0x4773ac8bc4e8fb606b6b60,0x1001010110002,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0x347be846e117b87289076c,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013e02]⟩,⟨2,0x57a3a460d4e86e9f528886,0x1020110101100,[.raw 2 0x1fd775f 18 0x140013c013a0239012e012c02220e013e02]⟩,⟨2,0x1629c5b5dc3ca610f3be94,0x11021000011,[.raw 2 0x3d7dff5 8 0x139020140020404]⟩,⟨2,0x8791cd0191dab2c46dbfa4,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020540053a0538052e052d052c02200219021204111415]⟩,⟨2,0x2d3e161c7e08c25ae275c6,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020140013d013c023901380135012e020f]⟩,⟨2,0x345d0732b741839d1c0e48,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x7e1c4f0b37f66694dbab2,0x1100210101100,[.raw 2 0x17f775f 21 0x140020539053805350530052b0220061d02180f11]⟩,⟨2,0x4b146e8aa5387cc2bffa3e,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0xfeae3bd37c95292ed33be,0x101102111000,[.raw 2 0x375f57f 10 0x13d02013a012c012b06]⟩,⟨2,0x231469d739559a27dff1be,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13a012c012b06013d02]⟩,⟨2,0x44ae5e12b2ef05df9167c6,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013f02]⟩,⟨2,0xd6f1c7c08796264d945f6,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013f0138013206]⟩,⟨2,0xc77b9fdffc20e3008b404,0x121001010011,[.raw 2 0x377ddf5 18 0x13e020140013c013a0239012e012c02220e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13131.length) := [(0x47151fb7c11f9b5006a98c,13,58),(0x287889be10581a8ad6ac18,14,14),(0x5bcbc86c6f2bfc433f5642,14,45),(0xa4287bd5576a9127e66f2a,14,50),(0x19975b585ae014037ab636,14,58),(0x7801133f327a8ccc50d418,14,64),(0x2ae3baa33c2107baa21a6c,15,51),(0x8081dcad15130627582ee2,15,56),(0x420d1932f91c0064a7764,15,64),(0xd367fc16b9ec800f43c78,16,33),(0x9cf8f994ca938ee29b7b18,16,51),(0xf370e2dc4002d7e62c8f6,16,56),(0x1831c88f0be2b5b1379664e,17,56),(0x38717774cdaf62437380e4,17,64),(0x1fe3c09cc85579f38a8ff68,18,46),(0x432e7776afa773afaac59c,18,54),(0xddd8492457eda973c037e0,19,62),(0x14084fb841b44912663cb0,20,44),(0x786000939aa87c7dbac026,20,56),(0x122e3b24a5972a4a56c8440,20,57),(0xc5b31785af97871fbde4d6,21,58),(0x114f619128c9065a587aa0,22,44),(0x32f81bad8832f9e02f4f3e,22,55),(0x1adbac0278b25a3d833184,22,56),(0x1fbb08ffb6c3c3e9bdf32aa,22,64),(0x374a8a01d028039ec94a80,23,34),(0xe03f326c31c0ef7467b604,23,35),(0x44bf997792c5cd429752c,24,53),(0x67e1909f648d15eb6374c0,24,61),(0xddeeba2b3be4e7b918898a,25,49),(0x86554ffb05b1801ddce6c0,25,53),(0x12603e032aed35018a3af2,25,58),(0xe044d766182405d48de720,25,62),(0x10360e035db815ed597bec,25,63),(0x278ca1a0cc43518782db7ac,26,35),(0xc061fb66230c52bea81668,26,58),(0x1f248a7f1f5c0bbdbee2626,26,64),(0x27b8f415d3c0c0ecaf7360,28,46),(0x1bc14b86ebaa9310ca5b0,29,30),(0x258961458d5984f8d31c416,29,61),(0xc1b7492188feddc82e419c,30,34),(0x7b169e359347974a6a05c8,31,34),(0xbfe8782b1679e8dcaf85a6,32,51),(0xc8c5e5fd5147a1e872b858,32,56),(0xd7fc04662ef2a7be570e9c,33,46),(0x128d5a414af8464577b2972,33,58),(0xdbdea44bea82b2a07f608,34,40),(0x133e5114ec2673c1fdb446,34,41),(0x2fa7a2040843923b7f6060,35,38),(0x47a9bf95c1054c39d3bb6a,35,40),(0x4126d79e864d0caf3a0c66,35,42),(0x11614d255f4a49c6bec045,38,56),(0x4916e39cd22bf65270d238,38,57),(0x6c39e037732fbc03239fad,38,64),(0x155817e2a963a68261a5d,39,39),(0x2cc1eea6801aaa0f75fea9,39,44),(0xab25fdc7836295b28443a,39,48),(0x1390dac7702ca75a41c852,39,49),(0x3363ac39fc398a509fcb2,39,54),(0xe3c02e891318d237a9d02,39,57),(0x121e3b689e765bd1c931ee,39,58),(0x159891ee1c6c0640f51642,39,60),(0x21d524a7113f232b659ecb,40,57),(0x1a12858f87057d66e5a645,42,56),(0xa88142a2f480606a3982,42,64),(0x2961b4ca5f9a49070dc063c,44,60),(0x36eb74c5516cd1b89d0e,46,47),(0x83f39d13fef7eca61f542a,49,54),(0x549b42056e4d2fef47b762,53,54),(0x10923ca9d88259775c0058,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13131

namespace W113Vega13.C00.N13132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2d902a54fd98c84d6d90fc,0x1001010121100,[.raw 2 0x1f7775f 10 0x13602013b0138013206]⟩,⟨2,0x4af6ef6f95c0d44f9c81e,0x1101010121100,[.raw 2 0x177775f 12 0x136020b04013b0139013806]⟩,⟨2,0x6bc350604377f54ba0864,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380136013206]⟩,⟨2,0x875379816086e3d4d0878,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0138013206013602]⟩,⟨2,0x148327924a6f49b3d84c00,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x183b71e0c62f039d64480c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02013202]⟩,⟨2,0x28fa86777b83d117d6278,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0x2a9ecddbe1a63dd092de60,0x120101010001,[.raw 2 0x37dddfd 29 0x13b020a3c283a143905382336052e052c0227282328220c1d02143c19]⟩,⟨2,0x4a6a539d1a0102b9a334e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13b020304013102]⟩,⟨2,0x445cdd1e0dd80be4ba4142,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x22e7ae08f1c3e56dac4f4,0x1000210101110,[.raw 2 0x1ff7757 12 0x13e0138013206013b020904]⟩,⟨2,0x7f69c2bdc3ed85e8af1c,0x10201010011,[.raw 2 0x3dfddf5 14 0x13b0139013806013e020b020906]⟩,⟨2,0x2600ae51e0622c8a0842c,0x1100100111102,[.raw 2 0x17df55f 12 0x13a012f012c020b08013902]⟩,⟨2,0x183fa900fe8c0b00a612ae,0x11012000011,[.raw 2 0x3d77ff5 31 0x139020a3e0f3a0a38192e0f2d1e2c0a23021e041a021908120c110210411b]⟩,⟨2,0x434fcc94f6409691c4d8a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x7c5256206175b98232bc8,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x5cde1a23da3fb864ff166,0x10211000011,[.raw 2 0x3df5ff5 10 0x139022404013c020b04]⟩,⟨2,0x19df10362c284adc381cd8,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x9d2af3c69af5d858ed13e,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a020b04013c0139012c06]⟩,⟨2,0x14226a94877a710b406e46,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x2590487f9c2adff6c3c280,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x2749c4eb817dc72347ac2,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13c0139012c06013a020b04]⟩,⟨2,0x7015c2cc135477b99e59c,0x101101110200,[.raw 2 0x375d5ff 8 0x12c020904013a02]⟩,⟨2,0x7218f52362f309007e580,0x101102111000,[.raw 2 0x375f57f 10 0x13d02013a012c012b06]⟩,⟨2,0x860b406caa9213b8b6d6,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13a012c012b022208013d02]⟩,⟨2,0x63f5430e97475d7503684,0x11201010001,[.raw 2 0x3d7ddfd 16 0x13c013b013906013e01380132020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13132.length) := [(0x178afe9c4269073ef370a4,13,55),(0x26961843cc1ea40e01b778,13,61),(0x314f0f08d18eb97c226b44,14,14),(0x911acb6e7f4dc119fe15a4,14,35),(0xd4b57db22466e4372a1be,14,45),(0x21b2f750dc073260aebe,14,49),(0x15467e1babb71fda59a770,15,58),(0x55122e79e50718fa6fe0,16,33),(0x18da8714449e16c98177c4,16,48),(0xf8c12fe03f8f7e55296a4,16,51),(0x1eb50beab9ae6ee7754436,16,58),(0x1730e62659cc8db2f7d6d0,17,44),(0x317805a4d412f6ff88f852,17,45),(0x63d8283b0c551939768600,17,56),(0x5187ecea45140dc7ad168a,18,46),(0x1a77d4eddd73e90cf7332,20,57),(0x3574570103ba2e0817066a,20,62),(0x2895d0e2c7e8e2825f2800,22,44),(0x1058458ced17d25f6d5d5a,22,45),(0xa7f1d49345a1c97bf5cf0,25,26),(0x33b907ae2f9ab845e1d808,25,54),(0x18796b7b33e24f5ba61786,25,58),(0x2f24df71ab887fc7894624,25,60),(0x9b03b9b4d359bb7bf0924,26,26),(0x156bf2444cdf56372689ebc,26,35),(0x5ea5cb6accf2e959c1420,26,44),(0xbdcd0071ed7de110018510,26,62),(0x1c437223ea944e6139befc,27,35),(0xd8b7c1ef9f5c3e0c65c06,27,44),(0x44618f74855e4ff87af6e0,27,62),(0x35393498a45ba808f23fd0,29,29),(0x54029b20c2458c62e1306c,29,32),(0x602bc4a8cf5bfe25894ed0,29,57),(0xc812ceef04ab225d13be2e,29,61),(0xa8c4bc7f075eabf3fc4,30,34),(0xefef78a8d662726e15836,30,58),(0x37127519109b8e3ea1b134,31,35),(0x54c9ca152fda417cf7a772,31,58),(0xc5ed9a5fd65443e9fe730,32,56),(0x1328c9f3210edf2ae37d7c4,33,35),(0x2df3ce05970f46572b6ae,33,44),(0x81f41162b694ae226e287c,33,46),(0x41010ff45584aa2d652672,33,56),(0x6a8a6c36414c8ce5b95086,33,62),(0x9fafd744bcbaa49948f64,34,38),(0x10b90da5eef1d0bb25db1a,35,38),(0x6e2164f44f9013fbd4d36,35,39),(0x24a208f697eaedea94715a,35,40),(0x249bbe9742891c288ea25a,35,42),(0x3843d286a96a15666f9c1,38,57),(0x122f463067ee9ddabdc0b8,38,61),(0x3522bf2ecf018a0307777e,38,62),(0x3c7035c8d239b263cbc5,39,39),(0x971aca6a8a95e11bc2746,39,44),(0x44a6fc32831b6c9307009,39,49),(0x1a0e165b86e8a6811325f,39,51),(0x58fe98e7c96093dab0bd1,39,57),(0x4877cdcf06d75cb277eda,40,50),(0x2806517be4aac05257d96,40,57),(0xa47bae32bde342fa2ae92,40,58),(0x29738f48a8efe51a773f1,41,61),(0xdbbf1493a69ba91c1caed,42,56),(0x90a730a5d149515268afe,42,57),(0x103acb4d0151ad8c7dcac7,46,51),(0x2562db75268bdfa2712f48,55,55),(0x2de51e373700d99300986e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13132

namespace W113Vega13.C00.N13136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,64024,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,77086,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x41f70,0x11012000011,[.raw 2 0x3d77ff5 23 0x13902053c05370533052e0a2c0a23021a041104101413]⟩,⟨2,14029,0x111001020011,[.raw 2 0x357dff5 8 0x13d020136022404]⟩,⟨2,0x31161,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,76399,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,93541,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x2de68,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,15664,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13136.length) := [(2056,0,0),(2970,0,1),(4358,0,2),(3976,0,3),(3495,0,4),(2983,0,5),(4175,0,6),(3309,0,7),(2872,0,8),(3884,0,9),(2875,0,10),(3916,0,11),(3469,0,12),(2100,1,1),(2790,1,2),(3068,1,3),(3731,1,4),(3730,1,5),(3369,1,6),(3323,1,7),(3225,1,8),(3168,1,9),(4011,1,10),(4036,1,11),(3807,1,12),(2297,2,2),(4228,2,3),(3575,2,4),(2653,2,5),(4807,2,6),(2975,2,7),(2354,2,8),(4382,2,9),(2493,2,10),(4534,2,11),(3355,2,12),(2045,3,3),(3210,3,4),(2984,3,5),(3983,3,6),(3387,3,7),(3239,3,8),(3478,3,9),(3437,3,10),(3732,3,11),(3341,3,12),(0x5cfc9,3,14),(0x226890,3,54),(1783,4,4),(3742,4,5),(3214,4,6),(3598,4,7),(3500,4,8),(3112,4,9),(3442,4,10),(3105,4,11),(3744,4,12),(1979,5,5),(2986,5,6),(3690,5,7),(4050,5,8),(3592,5,9),(3557,5,10),(3047,5,11),(3496,5,12),(2272,6,6),(3002,6,7),(2450,6,8),(3560,6,9),(2948,6,10),(4019,6,11),(3560,6,12),(1925,7,7),(3945,7,8),(3719,7,9),(3498,7,10),(3125,7,11),(3484,7,12),(2545,8,8),(3702,8,9),(3910,8,10),(2547,8,11),(2871,8,12),(2002,9,9),(2503,9,10),(2599,9,11),(3357,9,12),(0x409a6,9,35),(0x4d8e4,9,59),(2547,10,10),(3907,10,11),(3504,10,12),(58848,10,60),(2125,11,11),(3827,11,12),(0x19de6e,11,56),(0x2d5c39,11,61),(1996,12,12),(0x28edc,14,57),(3545,14,60),(0x4c19f,20,35),(0xab220,20,60),(0x1d3e68,22,35),(0x4b0d3,22,36),(0x1ed98,22,48),(22651,22,60),(51278,24,55),(54948,27,57),(0x270a3f,29,35),(0xa6e98,29,36),(22777,29,45),(0x19e58,29,51),(35257,29,57),(0x33d10,29,59),(53365,31,46),(1895,32,39),(10726,33,57),(0x156a0c,34,36),(0x1b252a,34,44),(0x1aa1a2,34,45),(0x322bf1,34,46),(0x6609d3,34,48),(0xcb3da,34,54),(0xf0d5e,34,55),(88199,34,59),(0xa9d2e,35,46),(0xa5605,35,53),(0x7b165,35,56),(0x1995a3,36,46),(0x3b9d7,36,47),(92463,36,56),(0x2acd60,36,61),(15621,39,44),(4843,39,48),(7209,39,51),(2860,39,61),(0x66aad,43,48),(0x4f977,44,46),(0x28060,44,47),(0x4b0b2,44,51),(0x47ac3,44,57),(0xec819,45,51),(0x5f643,45,57),(0x6e087,46,48),(0x1c5aff,46,51),(0xd1104,46,57),(38865,46,58),(0xdf2a8,46,60),(93148,47,59),(0x14f02a,48,57),(0x3d17b,51,51),(0x210d13,51,56),(0x10df1d,51,57),(0x359a3,51,59),(0x7082b,51,60),(0xfaf51,51,61),(75190,53,59),(0xb843f,54,60),(0xca243,56,60),(0x10578c,57,57),(0x74a0a,57,59),(0x81cbc,57,60),(0x8e4ed,59,61),(0x2156fd,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39481,![4,-4,2,-1,-1,0,-1,2,0,1,-3,-2,1]),(0x1ce21,![2,-2,-2,-3,1,3,2,-4,-1,1,-1,1,-1]),(1673,![18,-20,25,4,-2,-5,8,4,2,30,-40,-14,-9]),(980,![11,15,34,-8,-23,10,-20,15,6,-34,2,-40,12]),(870,![2,-8,28,17,-25,-40,12,4,30,-13,20,27,-20]),(618,![38,-19,8,18,8,-23,-36,40,-14,-25,11,-18,31]),(392,![7,-37,0,23,3,10,21,-4,-4,26,-25,-40,-5]),(86,![21,-3,40,21,-7,-27,39,-18,-40,-3,-6,38,5]),(450,![2,22,-8,-26,24,22,-1,-4,-40,4,-28,-8,31])]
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
theorem conclusion : AffineWireTree.Solves t13136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13136

namespace W113Vega13.C00.N13137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a23a,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3d0f3c053b05390f3605340a300a2c0a2202200218060f2819013202]⟩,⟨2,58181,0x1100102111100,[.raw 2 0x17df55f 29 0xa3d053c05380f2e0f2d0a2c0a230220041a0412081102102819013902]⟩,⟨2,38278,0x1100120111100,[.raw 2 0x17df55f 25 0xa3d053c053b053405300a2c021a0218060f280b1e15013902]⟩,⟨2,39752,0x11012000011,[.raw 2 0x3d77ff5 29 0x139020a3d053c05380f2e0f2d0a2c0a230220041a0412081102102819]⟩,⟨2,28851,0x111021010011,[.raw 2 0x357ddf5 29 0xa3b053a0f3905360a34142d0a2202200a1d021a040f020d2319013d02]⟩,⟨2,0x2230b,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x1c4b3,0x111021000011,[.raw 2 0x357dff5 29 0x132020f3d0f3c053b05390f3605340a300a2c0a2202200218060f2819]⟩,⟨2,0x4adef,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013a0130012e022308]⟩,⟨2,14486,0x1001010110012,[.raw 2 0x1f775f7 12 0x13c01360132022208013302]⟩,⟨2,35788,0x101101210000,[.raw 2 0x375ddff 31 0x13a020a3d193c05380a34053314300f2e192d46230a2216160410040f4b1b]⟩,⟨2,49456,0x1010010201111,[.raw 2 0x1df7f55 31 0xa3d193c05380a34053314300f2e192d46230a2216160410040f4b1b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13137.length) := [(3137,0,0),(7366,0,1),(7964,0,2),(7428,0,3),(7790,0,4),(8033,0,5),(7913,0,6),(7887,0,7),(7341,0,8),(7543,0,9),(7759,0,10),(7548,0,11),(7642,0,12),(3189,1,1),(6488,1,2),(8398,1,3),(8208,1,4),(7197,1,5),(7069,1,6),(7983,1,7),(8497,1,8),(6929,1,9),(8573,1,10),(7252,1,11),(7912,1,12),(3241,2,2),(7839,2,3),(8706,2,4),(7828,2,5),(7788,2,6),(7023,2,7),(8259,2,8),(8817,2,9),(7041,2,10),(7586,2,11),(6814,2,12),(3234,3,3),(8232,3,4),(7662,3,5),(7544,3,6),(7230,3,7),(7295,3,8),(7154,3,9),(7821,3,10),(8480,3,11),(8171,3,12),(0xebc51,3,14),(0x3b7eb,3,24),(0x25da80,3,29),(0x1c4ce5,3,46),(0x188b4,3,53),(0x552deb,3,54),(0x112587,3,57),(2974,4,4),(7405,4,5),(7652,4,6),(8213,4,7),(7800,4,8),(6405,4,9),(8223,4,10),(6738,4,11),(8078,4,12),(4010,5,5),(8037,5,6),(7341,5,7),(7702,5,8),(8435,5,9),(7066,5,10),(7301,5,11),(6842,5,12),(4096,6,6),(7075,6,7),(7927,6,8),(8521,6,9),(6840,6,10),(7293,6,11),(6690,6,12),(3947,7,7),(7586,7,8),(7604,7,9),(7882,7,10),(8393,7,11),(8019,7,12),(4018,8,8),(8360,8,9),(6114,8,10),(7949,8,11),(7441,8,12),(4296,9,9),(6352,9,10),(6545,9,11),(5849,9,12),(0x1c2385,9,35),(0x39eb9,9,59),(4832,10,10),(8783,10,11),(9535,10,12),(3460,11,11),(8018,11,12),(0x34b43,11,56),(4665,12,12),(0x176650,14,35),(0x36b41,14,48),(9902,14,56),(0x89f23,14,60),(0x28e27,24,34),(0x58b4d,24,35),(0x146966,26,34),(0x27c49,29,35),(0x440ee,29,59),(0xa48a1,29,60),(0x23053,29,61),(77499,32,46),(0x86bb4,32,61),(0x3343a,33,46),(0x31381,33,61),(0x1d35d5,34,44),(68113,34,49),(0x24770f,34,51),(0x54af0,34,53),(0x2bf467,34,54),(0x1038f6,34,55),(0x86d9e,34,57),(0xe78c2,34,60),(0x14570f,34,61),(0x29374f,35,46),(0xc626b,35,47),(0x2996f,35,51),(0x3ee97,35,53),(67315,35,57),(10360,39,48),(0x11cc3a,44,46),(6882,44,47),(0x46fea,46,54),(60431,46,55),(0x150a81,46,61),(0x51eb2,47,57),(0x12be32,47,60),(0x4f357,48,49),(0x61fa0,48,60),(0x97058,48,61),(0xeed6c,49,57),(0xcbabe,49,59),(0xaf878,49,60),(48873,51,56),(0xb6ff3,51,59),(0x6973b,51,60),(0x6c4b4,52,57),(31496,52,58),(0x7b40f,53,59),(0x4ef4a,54,58),(0x98dfa,54,59),(0x27d70d,54,60),(0x230ceb,54,61),(16258,55,58),(0x3d37a,55,59),(0x32435,56,56),(0x755ba,56,61),(7426,57,59),(0x2a29e,57,61),(9698,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(936,![12,21,-17,13,0,-24,-30,23,-10,-34,38,17,40]),(122,![40,-6,-3,-3,-38,6,-3,16,-15,7,18,-34,-17]),(908,![40,39,19,12,-16,-21,-19,13,-18,-7,-2,25,26]),(1121,![26,-17,-40,31,13,-11,-13,4,7,17,6,-1,-1]),(772,![0,16,-13,-28,40,3,0,-18,-7,27,-25,36,-1]),(903,![1,9,-1,-3,14,-15,-6,-11,40,-24,-16,-12,15]),(3771,![20,40,15,-2,-31,-1,0,9,-15,-1,-2,-1,7]),(610,![5,6,0,-11,0,0,-3,11,22,30,-40,6,-22]),(553,![40,-7,-13,-20,-6,-11,-12,-10,28,-19,11,-10,-6]),(0x44f92,![0,0,0,0,0,4,-4,0,0,0,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t13137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13137

namespace W113Vega13.C00.N13140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x19c0f7bf1c5e45fade8248924,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13e02013c0131012e022408]⟩,⟨2,0x11056d97f048c3660b360e0a,0x102001010011,[.raw 2 0x37fddf5 21 0x13e02053d053c05350533052b0418041402100f11]⟩,⟨2,0xbfce6c05ae306bbee68b50e8,0x101001010012,[.raw 2 0x377ddf7 16 0x13e02013c013501310130012e02240c]⟩,⟨2,0x4cc1f3f8af3cb44b01f9555a,0x110101020011,[.raw 2 0x35ddff5 21 0x53e0f3d053905380221021d021904101411013602]⟩,⟨2,0x730a760da1eddddc93e97bc,0x110101020001,[.raw 2 0x35ddffd 23 0x13d020a3e05390a381436021e021a02140210020d1913]⟩,⟨2,0x5d35fdd63df30af884910b0c,0x110201010001,[.raw 2 0x35fddfd 27 0x13d02143e0a3805340f3114300a2f02270a2402190a1802103217]⟩,⟨2,0x311df89698b36ef32d47aac2,0x12011000011,[.raw 2 0x3df5ff5 30 0x139023c3e053c1438053528330a312d2e052c01270182221e180c0e4119]⟩,⟨2,0x528ec7cbcd8deac3e379c78e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x1c05def3e77a45bd7ba39006,0x11012000011,[.raw 2 0x3d77ff5 31 0x13902053e143819370f350f330f2e0a2d232c0a23021a02120a111010461b]⟩,⟨2,0x5f133cc89c57cc63652acf14,0x1101001010012,[.raw 2 0x177ddf7 16 0x13e0131012e06013c01350130022408]⟩,⟨2,0x2fd18b13c516ae620609f08c,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d020304013102]⟩,⟨2,0x63dbc01afced514d60fd072e,0x1100100111102,[.raw 2 0x17df55f 18 0x13e013601330131012e022402220e013902]⟩,⟨2,0xa269ca30e797fb26b87e7816,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x13e0136012b022408013c022404]⟩,⟨2,0x99d28904cf7c00f80dbfd1a4,0x110101211000,[.raw 2 0x35ddd7f 27 0x53e0a3a0f390534142e14240a231e220820021e14032317013102]⟩,⟨2,0x18b521612bff5d10652827da,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x7b439a60dc4ad652567c718e,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x4092df9f028df412f2caa89c,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x2908f3dadb309d07c11cbb60,0x1001010121100,[.raw 2 0x1f7775f 21 0x13602053e0f3d053905380221021d021904101411]⟩,⟨2,0x6d8cc295c735e3ecb97b9e2,0x100101210001,[.raw 2 0x37dddfd 16 0x13e013c0135042408013c0138012b06]⟩,⟨2,0xbdecf9b279c18a07f50933e,0x1120101011000,[.raw 2 0x17ddd7f 14 0x12e02013d013c0139013801310a]⟩,⟨2,0x14eace726b22a118c9242808,0x110101021010,[.raw 2 0x35ddf77 20 0x13e013c01390138012e02240c013d0136013106]⟩,⟨2,0x5b0ea95b9261127a8d4f5a70,0x110100121100,[.raw 2 0x35df75f 16 0x13d013c013806013e0136012b022408]⟩,⟨2,0xba924f86057e9ad706a18a,0x1012110101100,[.raw 2 0x1dd775f 21 0x53d053c05350533052b0418041402100f11013e02]⟩,⟨2,0x2c66c5b649b7cb267d1ddb3c,0x110101200011,[.raw 2 0x35ddff5 33 0x733e5a3d0187392d3846355a33052701fa246e2301fa220813201001b419013602]⟩,⟨2,0x7a752a851955448c7dae31e6,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x135020a3e053c0a301422081e021d02180610020f2313]⟩,⟨2,0x11fe603fc10fa1e0735495fe,0x1001002110001,[.raw 2 0x1f7f5fd 25 0x13502053e053c0f3b053923300f2e0a2d142c0127021e2d15]⟩,⟨2,0x1b3597865cda04a8cbf9b0e6,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x731765e4e2cc932bb812123a,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x1ff0898d6524bfd5cd8f034,0x110110201110,[.raw 2 0x35d7f57 23 0xa3e053c0a301422081e021d02180610020f2313013502]⟩,⟨2,0x6c75a701a122a930c711ae32,0x110112001110,[.raw 2 0x35d7f57 25 0x53e053c0f3b053923300f2e0a2d142c0127021e2d15013502]⟩,⟨2,0xf76b47a83cf085fbf3fe542,0x10110101102,[.raw 2 0x3dd775f 16 0x13c01350130022408013e0131012e06]⟩,⟨2,0x23f9191c07d41fac8612eee2,0x10110101120,[.raw 2 0x3dd775f 16 0x13c01390138022408013e0131012e06]⟩,⟨2,0x49f918f7960d54720bf33a4,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0x8c3003dd8bc1c1dd492be5c,0x1011010201110,[.raw 2 0x1d77f57 16 0x13c0138012b06013e013c0135042408]⟩,⟨2,0xcbc04173c90bb872f70673c,0x21010100111,[.raw 2 0x3f777d5 14 0x13d013c0139013801310a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13140.length) := [(0x17c35266caf0fed03c4630916,13,55),(0x4ec1603301c375a944a2e2f4,14,31),(0x360f5720f73f73c59c909538,15,15),(0x7ccdda719ebb37ed19369118,15,16),(0x2b6776db5be27bbf87803e0ec,16,16),(0x15ed6bf593db5357985c0358e,16,51),(0x9362f8e7396ed83483bfeadc,17,32),(0x1461c3a631df3bade39c83d56,18,56),(0x1a346208c30cd292d79938298,19,62),(0x2e526a4a3c702d75cb4536fc,21,22),(0x994dec31cc6e3c86f45bdb8,22,22),(0x896f0ca7788a997641a0810,22,25),(0x9639a10579703d4a5b1c,22,49),(0x96ea336612df1b8bd2da9ff4,22,55),(0x15033b4af9a52b2e5a1fea960,23,60),(0x110dab00f0e6a4edc8feb4b30,24,24),(0x1d2e0d19c27143c107bfee68,24,25),(0x70525cb0365d5905aca7d7bc,24,32),(0x405908dde939674edcbe9530,26,52),(0x8f377c5d1aacea4c88a27d0e,26,53),(0xa92fd925910aff84d6d66de2,26,55),(0x29cd5adce2c8ba8e7c81efd6,29,39),(0xfd3e7b8f06e24cf611675b22,29,55),(0x1f99f52af1877944dd0fbc7ee,31,60),(0x1d142f28aa11ce1d493f528,32,39),(0x6b955551172b4c092b6871a70,33,51),(0xb7983ea1a18a3c77062fafe2,33,62),(0x5764f61b4274f77a37ef0f0,34,38),(0x311d0664a2e421dd92788c88,35,40),(0x2cf930fd0520f6f5a2c4a460,35,42),(0x80a9f63cb98641347670c392,36,38),(0xa9bbec2d5d4897aa2754f5e,38,47),(0x2d6a5c10a744403e3377781e,38,51),(0x2a75ca09fe0b984f1c31b56,38,56),(0x2ef1e2ef93255e628596761a,38,62),(0x56043029d76e41efd0868f2,39,46),(0x73b4e099654868495c12067,39,51),(0xd6321cc9fb5067edae657ea,39,53),(0x33c00850bcc59b208c0a2e9c,39,56),(0xabe399bf0832174baf4f046d,39,57),(0x3151c76d4eec1911ee3227fe,39,58),(0x2f95710605a491d3adad6ba2,39,61),(0x2583914d10f859856901d0b9,40,46),(0x34651a9a69e5f335062285ea,40,48),(0x3f6c121063b42cb328852dfa,40,54),(0x48943f22b63bd4a06c746451,40,56),(0x6e3487edb5bb4343f1b2606d,40,61),(0x804c4cd44c77e1027b0d631,41,46),(0x9af2f5840153f6c276340fcb,41,51),(0x7d57951a51fe269c2ee9e484,41,53),(0x2f221d289b71bdc8a7f0a65,41,55),(0x570d060fcab409acdfe6caab,41,57),(0x478c73a13f67f76a46008524,41,61),(0x533fcede837a48d8cdf07a4e,41,62),(0x2fff567b9ae33c9d62fa512,42,48),(0x6648f69ccc7c186a1485cc6d,42,56),(0x1875f35d59694a477147a820,42,57)]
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
theorem conclusion : AffineWireTree.Solves t13140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13140

namespace W113Vega13.C00.N13142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x332e7b9e0dea25bbd29900c,0x1001010121100,[.raw 2 0x1f7775f 19 0x13602013f0138012e022d04240223021d050f]⟩,⟨2,0x8b79e3082c7af64e97f036,0x1100120111100,[.raw 2 0x17df55f 27 0x143f0a3d053b05380f2c0221021f0e180810040e320b2d17013902]⟩,⟨2,0xbd435c718d10db402535e2,0x1100102111100,[.raw 2 0x17df55f 30 0x2933f7d381933642e01e12c022a08273c210a126411320e03f417013902]⟩,⟨2,0x46adb6674e0ae61b1b129a,0x1120100111100,[.raw 2 0x17df55f 25 0xf3d0f3c1938053505330f2e1e220218020f060e1e15013902]⟩,⟨2,0x355bc42f4bc5c274678e49e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e3f0a3e19380f2e232d0a2c2824021e02192218020f6917013202]⟩,⟨2,0x3a774a122b87df41137efe0,0x120101010001,[.raw 2 0x37dddfd 10 0x13d02013c0138012b06]⟩,⟨2,0x1c5e0abe64821192ede672,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x353e91d99f573b144c38512,0x11012000011,[.raw 2 0x3d77ff5 30 0x1390202933f7d381933642e01e12c022a08273c210a126411320e03f417]⟩,⟨2,0x19913dcd6e8aef250a4fc82,0x11021000011,[.raw 2 0x3d7dff5 27 0x13902143f0a3d053b05380f2c0221021f0e180810040e320b2d17]⟩,⟨2,0x2702e7c2fc27c0e3897308e,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0x2450f7254b44b4184a949a,0x1021010101110,[.raw 2 0x1f77757 10 0x13c0138012b06013d02]⟩,⟨2,0x60b56df59d7f8940ff1df8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3b29a4ea086e6cc129d18fc,0x101101210000,[.raw 2 0x375ddff 27 0x13a02193f0a3d0a3919380a33052e142d0a231216041508104117]⟩,⟨2,0x413adf9e9e73c948913ad6,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x7e81cd0a19883e9caa512e,0x110110201100,[.raw 2 0x35d7f5f 12 0x13c02240401380135013206]⟩,⟨2,0x10c4c4a811b59f8f583f5ca,0x1010010201111,[.raw 2 0x1df7f55 27 0x193f0a3d0a3919380a33052e142d0a231216041508104117013a02]⟩,⟨2,0x70de901248dd128ccfbd20,0x1010210001111,[.raw 2 0x1df7f55 8 0x130020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13142.length) := [(0x150617af7199a7aef8dd81a,2,39),(0x2ad95e8079cd4e2dece70d0,11,14),(0x1a3633046850ae677f0ac0,13,51),(0x293c288067d45c0be07ff16,13,63),(0x7496e854600b547b078732,14,39),(0x695e6d5515d5e78fddee3a2,14,49),(0xb55bceac55c45c451528de,14,50),(0x437f98066007033aa523b3a,14,51),(0x3198ffbdb8d448b17ce32c,15,34),(0x2b5bcefde07ad70fdc75752,15,63),(0x5cdfb399114656e7fd484dc,16,34),(0x3132f0a258cfdd427fd0b92,16,46),(0x1ff09da0a915a8971260c34,16,48),(0x16a2fe181f4cb69febb8ff6,16,60),(0x47e2791cd51004d3285b2a2,16,61),(0x3ba9c59a04d0ac237333b0,17,44),(0x6a3863ff1d3abd9911eefd2,17,56),(0x82090a5f540514486c1d4e,17,59),(0x1ef7035c90ba99708f81bfa,18,53),(0x19d1931b2bc49ce961ca758,18,56),(0x618b496ba83b3ab4285a860,19,46),(0x21c2d17d0b733e97ae903fe,19,59),(0xc1fb53d3aaffcee8c4ad6cc,20,56),(0x48890f478dd06b8922dd840,20,57),(0xb118041eb58b42cfafbeca,22,49),(0x17da779d87d5815543b48cf4,22,63),(0x218e1d808c6a32ad542c560,23,56),(0x614013b05eeeac387e499e,24,39),(0x1534f1f7b5f27f2ef698c94,24,44),(0x16353770320573546f5fada,24,48),(0x56a135bb2cd8ac8695e97ee,24,58),(0x22102549c2f7faf9747ebc0,24,60),(0x109a789a785fe7609391c55a,24,63),(0x767580bd304e6059b7bbbc4,26,49),(0x512f9855ab3c151995e5de8,29,36),(0x273b9620ae1dfb84fb30d8e,29,46),(0x2565e52ece74f7b70df2456,29,61),(0xa86a9182a12e453ade339f0,29,63),(0x448b5b076ef0e87fdd4ba00,32,51),(0x3cf73bbe76eeab8b0b90206,33,46),(0x7c99acf302b7b531b3e1054,33,56),(0x6e035b9ce791164fe131ac2,33,63),(0x4c88689e96e7088dc7d644,35,42),(0x3b53e9a0efb53ded3b62168,35,47),(0x14f522d91b2cb922e0c02dc6,35,51),(0x20c0bdc9938be5c1b032d59a,36,60),(0x5b147fecd52eac770903a4,38,63),(0xdfee3e133bb5fb4f68e1db,39,51),(0x92a8bc4c953fbe8549fbc1,39,53),(0xaf24cfd23380a0255b4173,39,54),(0x3aefe5eb92c2fbbc21da38,39,56),(0xf93052715cb06fd2189005,39,57),(0x1696d8bb7bd455f50714a16,39,60),(0xbb90491b9f5e96b0eb5f2,40,57),(0x1d2c1c39a711812a811ec9f,42,56),(0x1048e235260336a0bc27a69,42,57),(0x3a8b3ffb52bcba3304c935,42,60),(0x13f99e7a2702451ba50a053c,44,47),(0x265e055ca512cfba2d12764,44,59),(0x7da4c5300e9d1ac91e410c6,45,47),(0xb83a30bd9e082217210728d,46,63),(0xa6aab2c9e7ac63ed6861307,47,57),(0x102e9654814ba1dd8f94494,48,60),(0x9c02b7de2718473f8bc53e7,48,62),(0x21f77b10567f936c1d626fa,49,49),(0xe71459d2f7f4739910d1ab0,49,60),(0x9e2df5b4c919a566d1b1643,51,54),(0x5604997008e8dfa557470c7,53,53),(0x907d50c61f55a4e2489fd3a,54,63),(0x8e8f97692cd615fce812814,56,56),(0xb2d2b77ee4d4664bd03f46f,56,62),(0x108d07cefad4a0421cdb6b03,57,57),(0xe4a8a6ae0ecbb31aa884fa2,58,58),(0x32b7704c74fbeb352e6a0ed,58,59),(0x18286d71373b618d7c92b5b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13142

namespace W113Vega13.C00.N13145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xc4a753f92dfd5ecca496244,0x12011000011,[.raw 2 0x3df5ff5 31 0x1390250410f3f1e3c053a14383233142e052c7822021d241806110610691b]⟩,⟨2,0x193c189079e388f5cd4a8e8e,0x11012000011,[.raw 2 0x3d77ff5 32 0x139020a413c384137193523331e2e1e2d552c282308121a112210020f01b41b]⟩,⟨2,0x1efb333cf8c690dbd7064c2,0x11011000021,[.raw 2 0x3d75ffd 8 0x139020138020b04]⟩,⟨2,0x105636859a17bd4ea585090,0x2101001010011,[.raw 2 0x377ddf5 6 0x14102013e02]⟩,⟨2,0xcd00a583491d53754ec2904,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x14102013c022404]⟩,⟨2,0x5da6fc7b4288faae90594be,0x1101002010011,[.raw 2 0x177fdf5 12 0x14102013e0139012c020308]⟩,⟨2,0x1b71cc3a01b8ec9737288fc6,0x1101001010012,[.raw 2 0x177ddf7 19 0x14102013e0139013401330130012c0222020f]⟩,⟨2,0x19d09e4b161ae162edfd175a,0x120101010001,[.raw 2 0x37dddfd 10 0x13d02013c0138012b06]⟩,⟨2,0x78e6d95b2d8b835aba4b56,0x110101020001,[.raw 2 0x35ddffd 27 0x13d02053f053c0a3b0f3914381436052c0a22061a0210020d2817]⟩,⟨2,0x78151f56c41c25f27758a16,0x10110121100,[.raw 2 0x3dd775f 16 0x13d013c01390138013602240c014102]⟩,⟨2,0x949353305d1671dd7bca302,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,0xc1627f738ae120255d6312a,0x121001010011,[.raw 2 0x377ddf5 6 0x14002013e02]⟩,⟨2,0x61533b0b6b3d47f9a12e53c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x77cf77d58667985d3e8d6ba,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x866af051b7845eb7e5635f4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x12dbec18e447cd586e1b3ec,0x1120100111100,[.raw 2 0x17df55f 27 0x53f0f3d0a3c19380a3605350a33142e3222040f060e2817013902]⟩,⟨2,0x178726b35404582e8dab01a,0x110101211000,[.raw 2 0x35ddd7f 25 0x13d013b033a0439042e062404230822022008030915013102]⟩,⟨2,0xcd17cd990bd6272e875be22,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013f0224022306]⟩,⟨2,0x504c410ad0ee89753e0f232,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020140022404]⟩,⟨2,0x421fdadd01d3c042a95c530,0x110101200110,[.raw 2 0x35ddfd7 10 0x13f0224022306013402]⟩,⟨2,0x64868184f19eb176bf1aed2,0x1002010111001,[.raw 2 0x1ff757d 6 0x13402013f02]⟩,⟨2,0x72a196060f77b3ed937b0cc,0x110101001102,[.raw 2 0x35ddf5f 14 0x13302014101390136022402220a]⟩,⟨2,0x438b14bc0fcac6e706ba814,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13502053c053b0a30052c1422041e021d04101911]⟩,⟨2,0x1f43e15fa1a5e36b121add2,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩,⟨2,0x5a5c209115b70accf223dd0,0x110110201110,[.raw 2 0x35d7f57 21 0x53c053b0a30052c1422041e021d04101911013502]⟩,⟨2,0x344cfb65de05be6aab077c0,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102013d013b033a0439042e062404230822022008030915]⟩,⟨2,0x740e3f7e5d90460a355eff2,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0x7f8e7d03e58e56b6733e0ca,0x1001010121110,[.raw 2 0x1f77757 27 0x53f053c0a3b0f3914381436052c0a22061a0210020d2817013d02]⟩,⟨2,0x2966cd5712658ee3ef31dd8,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13145.length) := [(0x442c1e68eac071c9310ddb4e,13,51),(0x9975c08623e59e516fb1da,13,65),(0xb57f2902e74b3914adc88be,14,48),(0x2d165eea46204de65e982a44,14,49),(0xf72e445c960cc3390122896,14,65),(0x352b405a98662098d804570,15,34),(0x157217c10d85859f38fe6884,16,16),(0x35bd9c81657ba7da062187be,16,60),(0x217e45fc8ac860214295b2c8,17,44),(0x395b3d5c3f3626a6f3787526,18,56),(0x1edce1adf61cf340d85f30c0,19,65),(0x1b10f8fd53bc2bd9901f5190,22,36),(0x14bfbc8025d9e39a5495e286,22,53),(0xe8bd0135dd94cc86e59aa78,22,55),(0xd42d83914e3ba23f3f4d5a0,24,24),(0x192065f7e6fbc683a284d10c,24,53),(0x3f9158772b6df7a4d7bab8f2,25,60),(0x1c587375ddaa8bc940f46ee4,26,45),(0x1cbf4778f3f0f2c22ce0da32,26,49),(0x2adea91807f2a4dff75d9f26,26,53),(0xd942a14aaed4fb902bed6d2,26,55),(0x49e1aa3c346468b994cd36e,28,44),(0x1d51e1684224b050788ba1da,28,55),(0x1677fcdf7998558be12f5e24,29,36),(0x37fd10e9f62d06fcbf5a8a82,29,44),(0x33dd5f3e137358449454bb52,29,55),(0x180ea5f8033a1d05f0a46392,29,65),(0xe28c400ef00125931080a70,30,51),(0x7076371e68cd250f6a833112,31,60),(0x955e553fde810075f769d4c,32,44),(0x415fb1295d7e8dc443c9c8c6,32,51),(0x96f32ad4ade41184d52f3230,33,36),(0xd79a7d97e376b8df70ccac0,33,51),(0xfa1ddc6de483db205673ad8,33,65),(0xd302c0181190cc8a326634e,34,38),(0x64fd217afae8598afc563de,34,42),(0xc0be4ceeb4af7cf8d8c734,35,40),(0x76aaea2a751946707441664,36,38),(0x476e6b106928de071d7c4f5,38,51),(0x27f2f6a1f092783d2755ecf,38,53),(0x28a706fc126346eb3d57ae1,38,57),(0xeedc6fade8610d78eae693,39,44),(0x1160e855b917706cee7eddc,39,51),(0xcd947eaf5e56dd944f44db6,39,56),(0xe5030a955ad8abff10d3339,39,57),(0x1924c9bd661ed692f0ffce1,39,58),(0x31c06d670a81187c535c087,39,63),(0x9b0eccf4d490eebfd9bcad,40,46),(0x33dcfe94bd019fe59ecbd91,40,57),(0x143a08e62346b54cb963625,40,61),(0x18c2a67a02d64cdd62ba250,41,51),(0xb3a293e46b8fb1fe32dac3,41,57),(0x4c4fed4457e356060b3bd65,41,61),(0x936645207424f05ed449d42,42,56),(0xbbf2a342ec4ee479089ed2d,42,57),(0x5db6a864005185b8487bb8d7,44,60),(0x1d20ef2e81a74228ae6e4cd4,46,47),(0x4c6b35b895a8ffc72ccaeba3,51,56),(0x377903231655e6b6e4e9bb8b,52,52),(0x17e5e92a1a927bf038f4f71f,53,53),(0x4f71ae81c22f28b9313fd595,57,57),(0x72c6046835d9dc3dda53d5cd,58,58),(0x17221c4c228aaee2ef2e0e0d,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13145

namespace W113Vega13.C00.N13146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd488dae,0x110101020001,[.raw 2 0x35ddffd 27 0x13d02053f053c0a3b0f3914381436052c0a22061a0210020d2817]⟩,⟨2,0x53cab80,0x120101010001,[.raw 2 0x37dddfd 10 0x13d02013c0138012b06]⟩,⟨2,0x1b97160,0x1100102111100,[.raw 2 0x17df55f 25 0xa380a370533052e0f2c0a23021202110410020e1915013902]⟩,⟨2,0xa20c8d3,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14102013801350132020b08]⟩,⟨2,0x21008ea,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020140022404]⟩,⟨2,0x4907514,0x101101210000,[.raw 2 0x375ddff 10 0x13a0201300223020c06]⟩,⟨2,0x2572694,0x21011000011,[.raw 2 0x3f75ff5 27 0x13902053f0f3d0a3c19380a3605350a33142e3222040f060e2817]⟩,⟨2,0x4193457,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x4d3a23a,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a380a370533052e0f2c0a23021202110410020e1915]⟩,⟨2,0x52e468b,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2676d99,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013f0224022306]⟩,⟨2,0x2013400,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩,⟨2,0xfd2f7b,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0xc2c3de,0x1001002110001,[.raw 2 0x1f7f5fd 23 0x1350214410f3f143b0538052e0a2d0a24081f021e2d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13146.length) := [(0x9db30,0,0),(0x13b5de,0,1),(0x13b0e2,0,2),(0x13b9af,0,3),(0x13b844,0,4),(0x13bc59,0,5),(0x13bcee,0,6),(0x13b8ab,0,7),(0x13bde7,0,8),(0x13b99c,0,9),(0x13c01a,0,10),(0x13b27a,0,11),(0x13b5a5,0,12),(0x9df8c,1,1),(0x13bcf8,1,2),(0x13b939,1,3),(0x13b38e,1,4),(0x13b8d5,1,5),(0x13b972,1,6),(0x13be0f,1,7),(0x13b92b,1,8),(0x13bbcc,1,9),(0x13bca0,1,10),(0x13ba72,1,11),(0x13b791,1,12),(0x370f18da,1,55),(0x9dc79,2,2),(0x13b97b,2,3),(0x13b37e,2,4),(0x13bd25,2,5),(0x13b914,2,6),(0x13bb77,2,7),(0x13bc99,2,8),(0x13ba16,2,9),(0x13c038,2,10),(0x13b8fa,2,11),(0x13b4b3,2,12),(0x9dd65,3,3),(0x13bd2d,3,4),(0x13b8c7,3,5),(0x13b8f3,3,6),(0x13b95e,3,7),(0x13bb13,3,8),(0x13b963,3,9),(0x13b875,3,10),(0x13bacb,3,11),(0x13bbfc,3,12),(0x9de10,4,4),(0x13bdaf,4,5),(0x13bb88,4,6),(0x13b5c5,4,7),(0x13bf3f,4,8),(0x13b9fc,4,9),(0x13ba06,4,10),(0x13b2fa,4,11),(0x13ba01,4,12),(0x9dd2b,5,5),(0x13b8c4,5,6),(0x13b7dc,5,7),(0x13b838,5,8),(0x13b896,5,9),(0x13b6bf,5,10),(0x13bf61,5,11),(0x13bcf8,5,12),(0x9de7b,6,6),(0x13b80f,6,7),(0x13b936,6,8),(0x13bbe4,6,9),(0x13b75e,6,10),(0x13b962,6,11),(0x13b9ab,6,12),(0x9df80,7,7),(0x13b81a,7,8),(0x13b97b,7,9),(0x13bda7,7,10),(0x13ba11,7,11),(0x13b864,7,12),(0x9dc94,8,8),(0x13ba1e,8,9),(0x13b3d7,8,10),(0x13bd05,8,11),(0x13be24,8,12),(0x9de4a,9,9),(0x13b81a,9,10),(0x13ba20,9,11),(0x13b929,9,12),(0x9dc1b,10,10),(0x13bf0a,10,11),(0x13bd1d,10,12),(0x9db3c,11,11),(0x13b599,11,12),(0xaa9dbeb6,11,35),(0x9b0c4b,11,55),(0x39e71d38,11,59),(0x9dbf1,12,12),(0x73e22e7,14,35),(0x165af1c,14,45),(0xa1bb54b,14,51),(0x7b5c86,14,57),(0x10076b43,18,56),(0x1c6211f,19,55),(0x11089587,24,35),(0x13c0d30,26,59),(0x51b536f,29,35),(0xec0fabb,34,35),(0x264d4475,34,51),(0x26f8a48f,34,55),(0xe323482,34,59),(0x565b8d92,35,47),(0x1b98ed95,35,48),(0x37e7cbc7,35,49),(0x6066a7d6,35,51),(0x3dd0815c,35,54),(0xf29a2a6,35,56),(0x228103dc,35,63),(0x881dcce3,36,46),(0x147195d,36,54),(0xf58e1af3,36,56),(0xc259c806,36,60),(0x35672674,36,63),(0xaf64cd70,36,64),(0xa8860d,39,56),(0x7852aeb,44,46),(0x22349010,44,47),(0x46970a6,44,53),(0x936c04e,44,56),(0x1138107d,44,63),(0x1438b35,44,64),(0x1072f3d5,45,57),(0x129c0bb5,46,48),(0xb2592c,46,49),(0x661c35e2,46,51),(0x17b919ca,46,57),(0x2b8cfe4,46,65),(0xaccd50f,47,59),(0x9af0c0f,49,53),(0x2113c174,49,55),(0x1ee01b99,49,56),(0xb384261,50,55),(0x87f0b40,51,53),(0x498b1ece,51,54),(0x15b3ac92,51,56),(0x2e9dc0e1,51,57),(0x9acf785,51,61),(0x9a1d043,51,63),(0x1b101cc7,51,64),(0x757e6ae,53,56),(0x1fd5a4c,53,57),(0x8cd3271,53,58),(0x40c9d887,53,59),(0x1b9024db,54,59),(0x26dfde6,55,63),(0x8079241,56,56),(0x209bc519,56,59),(0x1cac1139,58,59),(0x10584bd7,59,59),(0x18dcad5d,59,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x40a0d,![40,19,10,8,31,-6,-21,-1,-23,-18,-13,23,0]),(0x262c8c,![1,-1,-1,-2,0,0,-2,1,-1,-3,4,0,2]),(0x137adb,![1,-40,-17,20,33,27,-7,-33,23,-12,-16,-11,17]),(0x77bf2,![40,10,39,-10,20,-26,-5,7,-30,0,-34,39,30]),(0xdb580,![38,-20,-22,7,7,-10,-24,30,-19,-40,35,-22,10]),(0x15c6a7,![22,-15,-25,-40,14,-1,36,-24,-13,1,8,10,-19]),(0x8796d,![26,14,22,-18,-17,26,-7,-17,-5,2,-7,-40,1]),(0x3ba07b5,![0,0,2,0,2,0,1,0,-1,2,-4,2,-2]),(0x39327c3,![4,3,1,0,0,-2,0,1,-2,-1,0,-1,0]),(0xa1a11,![1,-5,20,40,-15,14,-23,11,8,0,-15,-25,19]),(0x50cde,![18,-16,-38,14,28,-24,26,-10,17,21,-22,-40,6])]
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
theorem conclusion : AffineWireTree.Solves t13146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13146

namespace W113Vega13.C00.N13147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5087a52366422ef86babce66,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0xdc477df0a0141bc49709a7f6,0x120101010001,[.raw 2 0x37dddfd 10 0x13d02013c0138012b06]⟩,⟨2,0x7969b3f489bff2a3113a5776,0x1001010121100,[.raw 2 0x1f7775f 10 0x13602013d0138013206]⟩,⟨2,0x8de980c9287f87f77ae80842,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14400f3d053b0a380f360a30052c04190218040f2815013202]⟩,⟨2,0x21e08b01411c434b95c4b67e,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,0x6778641c0bdbff3cd5fd560,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d020304013102]⟩,⟨2,0x3c6b3c97583a54edd11c508,0x1100120111100,[.raw 2 0x17df55f 23 0xa40053d053b052c0a24041a0218040f1e0b1913013902]⟩,⟨2,0x21c5103e170f39a4e010a7a,0x1100102111100,[.raw 2 0x17df55f 32 0x2340053b23380f35322e3c2d232c0a2306200a1a10121611061001871b013902]⟩,⟨2,0xe69e202c5f3c3e77f822b18,0x110201010001,[.raw 2 0x35fddfd 31 0x13d0264400a3f0f3c143b053a0f39193819310a300f2f0327201d181a731b]⟩,⟨2,0xe5068beb447a2df7cc368648,0x1000210101100,[.raw 2 0x1ff775f 22 0x14002012a01290128012701261421461d141a01af11]⟩,⟨2,0x460f6eeba7a90d2af11edda,0x1000102111100,[.raw 2 0x1fdf55f 34 0x18240193f23390182384b3769351e2e322c0f2b0127142128200c0e01e61b013202]⟩,⟨2,0x20cbe7cba60b67a6b21bd75c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x14002053d053c053b0539052d041d021a0219020f0f13]⟩,⟨2,0x10b768df527a719d5bbeca58,0x1001102111000,[.raw 2 0x1f5f57f 31 0x19400a3f323a37392d3805373735142f2d2e01270a1802116e03731b012d02]⟩,⟨2,0xcb5fc6eadd6a9ee5ae8a77b4,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0x16e22427061c4d33cb150f10,0x10110201100,[.raw 2 0x3dd7f5f 20 0x140013d013c013901380a013801350132020b08]⟩,⟨2,0x178fc009a471c8f6e1d9638c,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13402013f0224022306]⟩,⟨2,0x60f37c2850b8789ef700bd7e,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0xa3d9340fa3bb968b7fd59dc4,0x11012000011,[.raw 2 0x3d77ff5 32 0x139022340053b23380f35322e3c2d232c0a2306200a1a10121611061001871b]⟩,⟨2,0x23069f4ee5707d1cd11988c2,0x110101200110,[.raw 2 0x35ddfd7 10 0x13f0224022306013402]⟩,⟨2,0xe43524eae0e28fa5aed5850,0x1100120101100,[.raw 2 0x17df75f 10 0x140020b040139020404]⟩,⟨2,0x3b40b40982094c082fe5b508,0x110101210000,[.raw 2 0x35dddff 14 0x139012e012c0222080131020304]⟩,⟨2,0x153ca7010f470aed7c6127e6,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0x8cd49b4797ad6652c05c096,0x110110201100,[.raw 2 0x35d7f5f 29 0x19401e3d233c053b053a0f30052c1422041e06103c1501380135013206]⟩,⟨2,0xa2e6b10936473626a9690dc,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13147.length) := [(0x14195b3775c000fd9e58d12a,13,51),(0xacb1cf880d4cef468527e40,13,59),(0x471a7e0a52bf2693ccd76ba8,14,14),(0x2cf85e74a2f38ba208a80b0c8,14,35),(0x779ec29eca3637ac9fbf966,14,39),(0xe3c2e7f74c2077abf6b8450e,14,45),(0x338eb6b7cadbd1fb0e5d19d6,14,50),(0x161585d07caf2009c8c8322e,15,64),(0x1e6d99a8c596fe7235c115c,16,22),(0x101fba636b5e3a3d9cde26b6,16,56),(0xc7474202325ed18d9d4bc004,17,44),(0x4c88109e8a44b418377e65f2,17,45),(0x528073df52a021489c1a6be2,17,56),(0x9863ea79dab1ed3b9af9fae6,17,59),(0x225149cc4f3a6cfb152458354,18,35),(0x958b0db419354298ca5ff222,18,46),(0xa57b71c4a760527321967648,19,53),(0x25bc10c9a15a12559a3bcf414,19,54),(0x37121028f26b825fb57ce404,19,56),(0x432f8503f38957d443521b64,19,63),(0x5237b0ba47738a4141c31bd2,20,57),(0x1661e1b506d7d8c8eed0d2462,20,64),(0x4bb68264173d6b6e80c58208,22,22),(0x1c0c2cf2f0cd3778319cd5c04,22,35),(0x3419ee7f0863d1b5e9216598c,24,35),(0x11abff6eeb9e8751daddf5126,25,54),(0x48d68597c3a2991268efeb36,25,63),(0x42460865ae5faef2008c063c,26,26),(0xb049c869dc56854d1b3b9960,26,35),(0xc87388e238e64bb3f33abd80,26,45),(0x89a0ee527caf721947da4c6e,26,59),(0x3a9b67e82faf4271e48306858,26,64),(0x57d7e860aa19ce3584f162a,27,57),(0x3c99bc536f6420b7b13ab6b2,28,46),(0xe833c05bee718dd7fee23662,29,46),(0x63cf0a79baca5c0dc3edade6,29,53),(0x3c2985bea8d97220f6a4f15a4,29,58),(0x11f575d7f5bc2e7f3a5dbc6a,30,51),(0x82687a4a5b5315dc7c875bb4,30,63),(0x3aa1f827020a4590fdf9e5b2,31,54),(0x7c8ae522f11df37dbbc771e4,31,60),(0x1535ec65d87da02bddb70f114,33,46),(0x1d726979e24be62b95f808660,33,56),(0x386c4a80d6523232c29aa8d4,33,59),(0x227df084cd538b599ea0ce36,34,38),(0x6deb2343a9e809e1882cf838,35,38),(0x4a872bc6ba803ed258db044,35,40),(0x734ca03a203f825e70d34996,35,42),(0x14480c14c355a864e9387d9,38,57),(0x3f0535b89aa7b34097d2239,38,59),(0xb56cc43563b49dddd13683de,38,64),(0xbc19e2f190d006790977053,39,45),(0x8381a24e3cdccaae09aa9cc,39,57),(0x2632e8a4514089d02ab5ab31,39,63),(0x2b3b6aadc96a085f4ffd5f7,40,46),(0x161cc02326f9ca60486326a1,40,57),(0x19041a5cfb08dde4a8d09079,40,59),(0x2009a5c7ad87cd89756c803e,41,51),(0xb4b0ec13c6ef479d6701eba,41,60),(0x3d0782790bd1032f2a4e07f4,42,56),(0x44df371d401665ef0157b2b,42,63),(0x213843bc9c63dcb14b2b65e5,42,64),(0x1e413d19be0f0e08f9284866e,46,46),(0xfd571d8d6cce3dc4de0c36dd,56,56),(0x14f83657dab1e0a83e23cd61f,57,57),(0x574778c9a601026954e62029,58,58),(0x82b115a0350a0fc3bb862a6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13147

namespace W113Vega13.C00.N13149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20e2915654d0d29f88d8,0x1001010121000,[.raw 2 0x1f7777f 23 0x13e02053805350530052d052c0221041d020f020e0f13]⟩,⟨2,0xb61544b44ca39943eef2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13e023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa13bd972a10bbe36abce,0x1001010211000,[.raw 2 0x1f77d7f 33 0x13e022d39373846330a2d1e2c052a3c240196235a221621061e101d061301a51b]⟩,⟨2,0x67e38d3518f2b4ce14fc,0x1001010112000,[.raw 2 0x1f775ff 10 0x13e0201380133013206]⟩,⟨2,0x44377dbf16ef2ec440b6,0x1001102111000,[.raw 2 0x1f5f57f 41 0x1e13e02de3a02de3903db3801823701ff3501ff3301a02f01dc2e0e270a2426180a1705f81b012d02]⟩,⟨2,0xc9a2e7d4afc7168c9c76,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1c83bc445344412c2e0e,0x110101210001,[.raw 2 0x35dddfd 29 0x53e05391e350533052e1e2d052c01283c2446220a200c1d3c19013d02]⟩,⟨2,0x1ed81dea609bd00695ec,0x1100102111100,[.raw 2 0x17df55f 25 0x53b053805370a350a33052e0f2c021a021106101915013902]⟩,⟨2,0x8df4c1c923b24c965e4c,0x110101211000,[.raw 2 0x35ddd7f 29 0xa3e053a053905330a2e142414230a220420021e041d0a031919013102]⟩,⟨2,0x785b9733bc944f7c7b84,0x1001010201110,[.raw 2 0x1f77f57 29 0x13d02053e05391e350533052e1e2d052c01283c2446220a200c1d3c19]⟩,⟨2,0x67db4c8697e6f9bafc8a,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x2255ff5158702396f044,0x21011000011,[.raw 2 0x3f75ff5 10 0x13902012e0222020206]⟩,⟨2,0x6d171ee12edb06ffe076,0x11021000011,[.raw 2 0x3d7dff5 27 0x139020f3e0a380537053305310a2d052c1e240618040f3c0b2317]⟩,⟨2,0x300b54c911b4cb9555aa,0x11011000021,[.raw 2 0x3d75ffd 8 0x139020138020b04]⟩,⟨2,0x8e460fd2921816e2d3b2,0x110110201100,[.raw 2 0x35d7f5f 12 0x13c02240401380135013206]⟩,⟨2,0x348652306cc1ae23fb8a,0x1110012000111,[.raw 2 0x15f7fd5 18 0x131012e012d06013e013a0139013801330a]⟩,⟨2,0x17915bad9632ba0076fc,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0x649b2a18c6c1145639a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6c80edb2569f50074ce,0x10110201110,[.raw 2 0x3dd7f57 14 0x13c013901380224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13149.length) := [(0x1e1a12ec4aa90e989efda,13,46),(0x1f2c5f8aec3d900e7a5a0,13,61),(0x722b5180e25534536830,14,14),(0x12fc27587413feb01c00,14,16),(0x1711b4aba44ff83aa82,14,39),(0x121acd17b1f2992a228ac,14,61),(0x2b1e6b2f299742fac3f28,15,34),(0x14a1c0be21f3972f5ff62,15,46),(0x295f766efdf9ec3ab8506,15,51),(0x3777a2286af28765776aa,15,61),(0x3f0117f9048db492bd9c,16,29),(0x110c38fce784d8106426,16,46),(0x1c1003a6deaf8155372e0,16,48),(0x3dc57ce4dbadfb87181c,17,36),(0x6cf1ad791689aac6226a,17,53),(0x18e69e0c08ff1b21a6ca,18,56),(0x5a108f138570d10b1a10,19,56),(0x5aafa5a9b6322c5abe50,20,36),(0x3f6dd3f51065a6ee8ab2,21,53),(0x7de424a0fefe4c2d070,21,57),(0x58960b968f38fb53139a0,22,36),(0x18329bcd3419237ff8c3e,22,57),(0x184037ca9a51706b9544e,23,53),(0xdac3f87318f15bf457ca,23,56),(0x1474a5e75174e0cc5eea,23,57),(0x73707dc7722aac23d30,24,34),(0x345014df322d9b365a18c,24,36),(0x1344892dd4526a787a8,24,39),(0x1e9479017cf529cf062f0,24,53),(0x4b7220f5f77a3df8d742,24,58),(0x49ed6c740b2d4a20b5a8,24,61),(0x1f7411ef5bd5ba7af798,25,29),(0x103d09f743f07bf2a30c0,25,51),(0x495244d4c4a060a4a5fe,25,53),(0x281f18222f2fc43119f2,25,57),(0x41e823c6f1cee65a22964,26,34),(0xe808982461e3417876dc,26,53),(0x285c2c6837f6c54c37bf0,26,56),(0xb6b855ea1345ccd904c0,27,34),(0x13b5198ea10ef736d129c,28,36),(0x1384f4a83cc27b7a09e0,29,34),(0x349c78e74f8a172ee8c,29,41),(0x2e80a52b749ad058f90c6,29,44),(0x57171de32d8cf7d2fd7c,29,49),(0x12a21f4df2562a4adbd24,29,53),(0x25be45ec93f774b8c12e,30,46),(0x16cf390d04f126d1d7e1e,31,51),(0x116e889ae27380cfc413c,32,36),(0x20aad951b0f4ede980cd2,32,46),(0x15b85ccee55a9936d9d42,32,51),(0x28329eb495eab438c7374,33,34),(0x23c0cca8463361aec22a8,33,36),(0x23d087da0bc2a56f04a5e,33,46),(0xc96fcbe9f8c1e6943bfe,33,47),(0x10e90e8173c1b81bc5052,33,53),(0x8cf4760af79071929a92,34,38),(0x7d21f680aed7a59e3dbc,34,40),(0xf25a850780467f4c7eb,38,53),(0x57a8316e5c6df4bb1a30,39,44),(0x21858758e0e649c9b0f9,39,56),(0x3f7ef4c57c8b0081054e,39,57),(0x31a45095c089445dca92,40,46),(0x1f940fdb7c1cf4c5fd06,41,51),(0xd03af0dbfc4fdec2e36,41,62),(0x194d9cff607ba587baa,42,56),(0x1f77f90923cc7617e431,44,58),(0x27872294cd3f9ced04392,45,47),(0x456549c77725af34005d7,45,51),(0xbb1c34796e2063f52144,46,59),(0xdf335d1c66e46e61431,53,53),(0x7c2c4267268777c558e2,55,57),(0x2dcd0a02614f3a41148dd,56,56),(0x29286f96d245bff2f0c36,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13149

namespace W113Vega13.C00.N13150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1096926a0e92f5e,0x110101000211,[.raw 2 0x35ddff5 6 0x13e02013602]⟩,⟨2,0x800ae0af4fff62,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,0x3fded3616afe936,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013e02]⟩,⟨2,0x32d3aa84792c772,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x3f228cea136caf2,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013e02]⟩,⟨2,0x13a8b450689318c,0x1100102111100,[.raw 2 0x17df55f 25 0x53b053805370a350a33052e0f2c021a021106101915013902]⟩,⟨2,0x2590584f0b65882,0x110101210001,[.raw 2 0x35dddfd 29 0xa391e35053405330a2e1e2d0a2c01283c2450220a200c1d4119013d02]⟩,⟨2,0x2b4f133dfebf010,0x1001010201110,[.raw 2 0x1f77f57 29 0x13d020a391e35053405330a2e1e2d0a2c01283c2450220a200c1d4119]⟩,⟨2,0x340c047da92e526,0x21011000011,[.raw 2 0x3f75ff5 10 0x13902012e0222020206]⟩,⟨2,0x2eca58c09781314,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x5d1a4796c60f2c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x18eeb76abfe929c,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x303f8e5d10bb1f2,0x110110201100,[.raw 2 0x35d7f5f 12 0x13c02240401380135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13150.length) := [(0x401c221c69bcff8,11,14),(0x3dd43738c74f45e,13,61),(0x2656e43a13b7940,14,45),(0x130fa1fd4545aea,14,49),(0x207df0dc998b1974,15,34),(0xbab39bec0429068,15,46),(0x4db2cbaa7522be6,15,51),(0x17a44b90d72d2c,15,61),(0xfe6b27b4d6650,17,34),(0x2ab7c8e2f278412,20,53),(0x57d20e4144d8a46,21,53),(0x12659dc0bb3857c,22,35),(0x1f97990758128694,22,36),(0x1697e9fb7654c04,22,46),(0x144920fc2362ef6,23,53),(0xa71a3bbccb28d54,24,34),(0x11286bc3e4f2bbcc,24,36),(0x316d0911fc5d39e,24,53),(0x9148f51244f3ae,24,57),(0x3974f183813849c,24,58),(0x62d4ea4863da728,25,46),(0xc6bac4a48fd87a,25,51),(0x97c8cdf70dbc916,25,53),(0xdd6c1e62be71a8c,26,34),(0x5d0f23780c75864,26,35),(0x9066a971139091e,26,46),(0x111e82b2af0a8318,29,36),(0x3dd13f8d12a7b78,29,44),(0xb1edbc99453551c,29,53),(0x26aef4ffe0940c0,29,55),(0x43dd4977121db20,29,61),(0x15eeb501df5aee30,31,34),(0x28f2ccb689f3bb0,31,46),(0x5655fb76c0c3e54,32,34),(0xa7a9f0828025996,32,46),(0x8a611f1abea021a,32,53),(0x306caa2fd51d15e,33,46),(0x6b65627f0937da0,33,52),(0xc66706dee38bfa,33,53),(0x31b55657cf3630a8,34,54),(0x793a4fa1c168284,34,59),(0xd3ab0e522ef1276,34,60),(0x148335de8d392de2,35,47),(0x116aaf3267069aa4,35,51),(0x23e1e85b58a6f832,35,52),(0x4db1eb58bbb632a4,36,51),(0x7845f0e57229a3a4,36,56),(0x4a66a3b962f9e1c2,36,57),(0x4953da4b45eae504,36,60),(0x1f7a70fa15c3cc,39,57),(0x766a6388e84eb0,40,46),(0x1670914816acc3,41,53),(0x889ef3982c00200,44,47),(0xf58bf07a0636a9f,44,51),(0x27cb2c2a997b0ec,44,56),(0xcbd2e39de6cd594,44,61),(0xec117a5deb2db01,45,46),(0x29bdb4c351e23df2,45,51),(0xef0f408db3f3db5,45,61),(0x157799e15562b823,46,51),(0x5ebb182be05e8a6,46,55),(0xeeed501abce366c,47,54),(0x11241f247609400e,47,55),(0x111ba08f73879257,48,53),(0x1313e106ed5929ea,49,62),(0x27127bad874b6e7,51,52),(0xc18d228ec607fcd,51,54),(0x3ded85740632200,51,57),(0xa8501a4570a2bed,52,52),(0x2598994719c6739,53,56),(0x4c8210e0acc921cb,54,61),(0x193cd4bbdc0bff5,55,56),(0xde1f9533b3e6ff8,56,56),(0xf4a9102d8f19b75,56,59),(0xb565a48b5ecd8c6,56,61),(0xf0668cd19d1bf78,57,57),(0x165c895be2ced73d,57,60),(0x2ceed13a2e41ee9d,57,61),(0xab49e76db84616f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13150

namespace W113Vega13.C00.N13155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x288478bdc9766a76d78f34498,0x1102111000,[.raw 2 0x3f5f57f 16 0x13f013a0139013801330a012d020c04]⟩,⟨2,0x3739c4bb5176dfc09379759fc,0x1020110101100,[.raw 2 0x1fd775f 37 0x1be3f02c53b3738018737283001af2e01962d372b0627101e46180a15561003bd1b013d02]⟩,⟨2,0x2d70766e67e75e36f44b51594,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3f053b0a380a370a2d052c142406180210020f1e15013202]⟩,⟨2,0x2599e3622b7e847937f9a450,0x1100120111100,[.raw 2 0x17df55f 25 0x143e0538053305300a2c1e24021a0218020f040e1915013902]⟩,⟨2,0x17483cee41345f13b1b918c8,0x1001010101102,[.raw 2 0x1f7775f 12 0x13f0133013106013d022404]⟩,⟨2,0x4620ebcb0ae6571d2aadba44,0x1100100111102,[.raw 2 0x17df55f 12 0x13c01380133020b08013902]⟩,⟨2,0xfadd73c3e1efd912c376163c,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x6e52d87cc9cc91bc77d5286c,0x1001010121000,[.raw 2 0x1f7777f 17 0x13f02053b0538052c0421021b040d0f0d]⟩,⟨2,0x43c32ee7356b775bc5fb3d84,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0xdf70abf3ea467a61e8301fac,0x1001010112000,[.raw 2 0x1f775ff 10 0x13f0201380133013206]⟩,⟨2,0x5955a6bcb8e334683a66355c,0x101102110000,[.raw 2 0x375f5ff 14 0x13a02013f01380133012d012b0a]⟩,⟨2,0x356b4d64eb8dc838bf937be38,0x1001010211000,[.raw 2 0x1f77d7f 24 0x13f0201af3b322d082a022701fa236421321e461303a911]⟩,⟨2,0xa112ad9dd57689d9f20f6bc,0x1000100112110,[.raw 2 0x1fdf5d7 10 0x13802013f0133013206]⟩,⟨2,0x13f417884e6b2d949f784d54,0x1100100111120,[.raw 2 0x17df55f 8 0x138020b04013902]⟩,⟨2,0xafcee77ef06a543ed3a9b270,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013f013d0133022408]⟩,⟨2,0x818f84408ac0cc187deab1d0,0x1001010200111,[.raw 2 0x1f77fd5 27 0x131020a3f053b053a0a2e0a2414230220021f021e041d0a031417]⟩,⟨2,0x14710d6129e2be22d564c5e34,0x101101210000,[.raw 2 0x375ddff 10 0x13a0201300223020c06]⟩,⟨2,0x1b916c6a3571fcf55058fb20,0x110101200111,[.raw 2 0x35ddfd5 24 0x1af3b322d082a022701fa236421321e461303a911013f02]⟩,⟨2,0x33ce55413421d2a3f3b0ab14,0x1001012110010,[.raw 2 0x1f775f7 25 0xf3f053a0f390f380532052e0a2c04190210040e1415013302]⟩,⟨2,0xad0b92d990f6dea8679a4304,0x1110010201101,[.raw 2 0x15f7f5d 23 0x23e013b01330130012d0223040c020f013a0139013806]⟩,⟨2,0xdfa6931997d9c7b91fc7e44,0x11021000011,[.raw 2 0x3d7dff5 25 0x13902143e0538053305300a2c1e24021a0218020f040e1915]⟩,⟨2,0xba5ed3f12de8ce200f680eb4,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902053e1e3819370f350f330f2e142d232c0a2304120c110e105019]⟩,⟨2,0xd67efe36867616f1a5de2af8,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d02233f143b463a3c395a3837371e351933232f282e03270220041101911b]⟩,⟨2,0x168db9210415c628d8e39fe0,0x110101010012,[.raw 2 0x35dddf7 12 0x13d022404013f0133013106]⟩,⟨2,0x8fb71f4100b24ec93a6d3d8,0x110101011002,[.raw 2 0x35ddd7f 12 0x13f013d0133022408013102]⟩,⟨2,0x6e85c4125c67a6e765d7af0,0x1100100211110,[.raw 2 0x17dfd57 40 0x138020b0401e13f02f73b05d5394b36643501af3464336432642d02932c0e280b2702de2306b91b]⟩,⟨2,0x60ad6c0b5d15580e17de10f0,0x1100100112110,[.raw 2 0x17df5d7 12 0x138020b04013f0139013306]⟩,⟨2,0x362f9642efb8415cead461dc,0x1110010200111,[.raw 2 0x15f7fd5 18 0x12d0222020c06013f013a0139013801330a]⟩,⟨2,0x185de690b27404af532d8ac08,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0xb71712320d4915d735c57f48,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x41fe9ba8e1bfdadc3635fe44,0x121001010011,[.raw 2 0x377ddf5 37 0x13d0201be3f02c53b3738018737283001af2e01962d372b0627101e46180a15561003bd1b]⟩,⟨2,0x528548e6a6f9773703f2f608,0x1101001110002,[.raw 2 0x177d5ff 8 0x135020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13155.length) := [(0x4c1a5d01cd0bc37737c9c3058,14,14),(0x1a303ed50fbbf11a6883a8450,14,16),(0x222a9392330566919085fa074,14,50),(0x6e22afdef0f6f226c5ac35a74,15,51),(0x8873fcb3082d74920e47effcc,15,56),(0x128d364c766259917ec4dd8a0,16,16),(0x206d26ba1f35a6e0f1f4bc760,16,22),(0xc69cf67b77971325d6925ec,16,46),(0x3eb89bd41587dc29b246238cc,17,44),(0x257525176a0eeef1712f0951c,17,56),(0x116424213a6e315204a258ca4,18,56),(0x2117018d695950a6a4ab2eeac,19,56),(0x6f9cf79ce20347510e0830c84,20,56),(0x46046e537ae73d08951905b38,21,63),(0x4e1331c2d1af5429893561d88,23,56),(0x1b6fb5be4d8d2c1fe5981c57c,23,59),(0x1515e5425cae26d25e7fb1a7e0,24,35),(0x15da2c09c3068519b58141c0,24,39),(0x3cafc420b1efdf02bf31934,24,56),(0x191aec1aff9840f247a575628,24,59),(0x184847e9bdc64381a2ba10710,25,47),(0x3005db4ccee1773c5b53abfc0,25,49),(0x1093d202ee32b4ba666314a3c,26,56),(0x196422cefe0d5fc0388b684c6,27,59),(0xaaa911877e289205c251eec2,28,59),(0x2b70616249e8edfd38eed800,29,30),(0x43cbc7ae7bdebfe1e70df700,29,32),(0x165904f0cb77a27ab7761ca4,29,39),(0x5fdbebc9e132f4dc501d7da5c,29,44),(0xf86a344f07154aea7f219af0,29,45),(0x6a5f235740d076effa366008,29,57),(0x351979ba78eaf5fae27525b78,29,61),(0x1317b51a74e96360723206e12,30,59),(0x2f59cdec7f6f2db9d71718d4,31,39),(0x59362f5ef1673f982c729e74,31,46),(0x94d3029b40ecd2b635e39aef4,31,51),(0x75cafe32d7ae92914575acb6c,32,47),(0x29d5403f1194f12cce75c0400,33,46),(0x1a00a8a0ff2fc9d3208a39c76,33,59),(0x421c4b57cdd36129751afb38,35,40),(0x51784809257cc18792557ce0,35,41),(0x925e7aff5b5a1413d2de81c,36,39),(0x4cdde68432996d9cc65e9b83,38,59),(0xcea7d9976afeb651d47d2c,38,62),(0x8400f05cfda5259dd13bfe,39,39),(0x1ca909978ae7bb0fc05226f00,39,44),(0x54f0b0f3c8569b5479c588ee,39,45),(0x3138ce4b6ff71380768ed06a,39,46),(0x10a265a85577cb490e7cf1ac2,39,57),(0xc7369aaeaa1d99a28e7c2c1e,39,63),(0x1c81e4c5f302355e1293f5f10,40,63),(0x1087e2ceb2d7a2717575ad660,41,51),(0x239415aec5b3bad6f8e8e002,41,56),(0x30750c7ac9d6479a0ffe9305,41,59),(0x618e902501f127f34d0db42e,41,61),(0x5b345545d46f63ba9149e09e,42,49),(0xf2b255a98084ae4e03d753d0,42,59),(0x1b648429a400e0926c3987d30,42,63),(0x6b4508a6b80a2a9c5a595b3fa,57,57),(0x1a385abd35325ed3d39705e32,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13155

namespace W113Vega13.C00.N13158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x72c7f0b7fb35c9ede29ccb8,0x1100120111100,[.raw 2 0x17df55f 27 0x144105400f3e0537142c1424021f081804130210040f2d17013902]⟩,⟨2,0x75ed20c1c2ccdc60a52e2e0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013f02]⟩,⟨2,0x1349de994143cc07b0e72810,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013f02]⟩,⟨2,0x88c3e46bbc0e99fd8f2a2e8,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0xbcece3a15e6186b675dea60,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x1175149859473de635f2e5a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x8f82691241d23e73cb236a0,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13a0135013006014102]⟩,⟨2,0x2d4330a4b9fc5b0cd7e2cf8,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13a02014102]⟩,⟨2,0xdef6295104a2bde2722c108,0x1210010001111,[.raw 2 0x1df7f55 6 0x14102013a02]⟩,⟨2,0x10beb107568f7145cdbfe280,0x1110010001112,[.raw 2 0x15f7f57 10 0x14102013a0135013006]⟩,⟨2,0x612be23b73bb50225093f8,0x1110010001121,[.raw 2 0x15f7f5d 10 0x14102013a0139013806]⟩,⟨2,0xa0fe9588273a290d7b6ce30,0x110101000211,[.raw 2 0x35ddff5 6 0x13f02013602]⟩,⟨2,0x3695f3bf631950eee70d190,0x110101000112,[.raw 2 0x35ddfd7 6 0x13f02013402]⟩,⟨2,0x78337833d552b14878ead8,0x11021000011,[.raw 2 0x3d7dff5 27 0x13902144105400f3e0537142c1424021f081804130210040f2d17]⟩,⟨2,0x10010b2fb17da1160702788,0x11012000011,[.raw 2 0x3d77ff5 27 0x139020f410f380f370f3505330a2e1e2c041e0212081106103717]⟩,⟨2,0x212b0d4fc46f6d7298ac478,0x110101020101,[.raw 2 0x35ddfdd 31 0xf41193b0f370a360f2e0f2d192c02210c1d0418020e2817013e0139013806]⟩,⟨2,0x166bf6db4f133bf66a95c530,0x11011000021,[.raw 2 0x3d75ffd 8 0x139020138020b04]⟩,⟨2,0xa6357414deed94b0e2b69b8,0x1020110101100,[.raw 2 0x1fd775f 29 0xa411440053e053c193b0538053705360f2e0f2b012702102319013d02]⟩,⟨2,0x687e5f94587bc8f011bb140,0x101101210000,[.raw 2 0x375ddff 31 0x13a0223410540193b05390f380a3705300f2e1e23061e0a190c160210411b]⟩,⟨2,0x53636f74e58b28cf36bd090,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13502013f013e013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13158.length) := [(0x738f821d7cfd3eb86438d290,3,15),(0x2ea475df0ee857cca16f060,3,41),(0x1535f77075d04e1063f4ea38,13,51),(0xbdef79dff762dc083b156e0,13,57),(0xfa85666db04c3354b06a728,14,49),(0x15fd4793a8c5f03c7bb0e9d8,14,51),(0x10fe5967b84503dde2bc2320,14,57),(0x2834bb4296c62ce86627538e,14,65),(0xb3cc1bc1307a27f4d872f68,15,51),(0x13fde60304690a0ea6485d10,15,56),(0xcaf8c0a1368d6ceff99c398,16,51),(0x154a08c294dd1b3343c970b0,18,44),(0x140a72b78a92dae622b5efc0,18,46),(0xf5e9b74268c7140bc20d818,18,60),(0x94f115b5e2d7ea8e124f6b8,22,45),(0x23a5b06c20c3ae55ed8cfb20,22,56),(0x2be97ebf03cccbf2439230e0,22,57),(0x18db7be0dd1dd5c2b629a7f8,23,46),(0xd7f74c1b33bd735a03c5640,23,59),(0x5add2335511a3992a5e1b0,24,35),(0x20f13ff59fa1a712e970b10,24,39),(0xbec432750a586e2a1b38298,24,53),(0x5c30de8fe471099af783f80,25,47),(0x2a1e4d72f83a16878711dec8,25,53),(0x1a65dc9b6e5cdfa4781f378,25,59),(0xb6a24213fad8f3b3c3b5660,25,65),(0x355ae7f976380a18e450a4e8,26,56),(0x4c34b3ff0c7bc7ff76a1fc30,26,62),(0xa70b69aefc5c0ac032b9de0,27,35),(0x2187a2e718982bbdc390c8e8,28,62),(0x4bf4f391e62298758e92b330,29,35),(0x5e0db2107676d21206e3f4f8,29,44),(0x2bb0b1cdad4a85114ab07f78,29,57),(0x31935fcb2016fcc0dc99f870,29,58),(0x63a615722843c9992d95848,29,61),(0x16aca3c67161fd16298f8c60,30,59),(0x7fc2708c5cc68d3eb752b80,30,61),(0xbf4236270693a0f69dd340e,30,65),(0x180399742e4e9a9c5cdc1750,31,46),(0x758bb5ee7100749dbcf0e98,31,59),(0xa807e5a6bb6b7a6c3295a48,32,59),(0x4b3f9731692516e7bdfc6a78,33,46),(0xaeedd9094205c0c4588e360,33,56),(0x36dc9a792bb83db6de9fe38,35,41),(0xb347df9a7744edb18de8bd0,38,56),(0x4d770cdfb8f83200e8bbb90,38,59),(0xc6ac30253170211e999adf0,38,62),(0x264e0cd1ce761fcc0d57f0,39,39),(0xc05540f3646b8073dcf68a7,39,44),(0x51b8e748998528757555bb5,39,45),(0xd7e25f4d60c657279cbe60,39,54),(0x5256ada10540117773248f4,39,55),(0x5c9e2277c60b610bff6604b,39,57),(0xd471290410718a4a0dac7c,39,64),(0x1ce79a79de30d7e780ce1f4,40,56),(0xaa7aa250691286fbd704fe8,40,57),(0x2eeea1254107f22b653e488,40,59),(0x378e4336f4daf37d60dacc8,40,62),(0xd7b80978bbb71460af182d8,41,56),(0x5def0d464897fb5e5448330,41,57),(0x7a877e86ddc39721056cf24,41,59),(0x6a1d33e269d67ca59513f54,41,62),(0x59dc0e8124e9180453af6c,42,59),(0x434c1d0b16bd49db34f8ed84,44,47),(0x1bf6b02cfb283b8a62e163ac,44,59),(0x2aa1f88f83cb39c54fafeaf5,45,65),(0xc38501643c76139b8b3174,46,48),(0xabe328be6428ba54926fdc0,46,55),(0x17333696403bfb3462648280,56,56),(0x117c7c02a814f73ecf8754dc,58,58),(0x6fe700a02e32aae026780424,59,64),(0x12c85021f6cd3d2b27d9a184,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13158

namespace W113Vega13.C00.N13159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11f913a79e707ddf2fe984,0x1001102111000,[.raw 2 0x1f5f57f 25 0x2841143814370535052f142e0127061606120a034115012d02]⟩,⟨2,0x144411653ec455d3347bf8,0x1102111000,[.raw 2 0x3f5f57f 10 0x141020304012d020c04]⟩,⟨2,0x4a96a496271f1f6c5bfc4,0x1100102111100,[.raw 2 0x17df55f 29 0x53e1e3819370f350f330f2e142d232c0a2304120c110e105019013902]⟩,⟨2,0x56607998dac25c1b8b296,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x10178f6286f56572befe96,0x110101000211,[.raw 2 0x35ddff5 6 0x13f02013602]⟩,⟨2,0x16540a2608f4ef562fcdba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1d48ab1f1f941cf6fa9a0a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013f02]⟩,⟨2,0x14643bc1e7b8e50aceafda,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x187a245ce8a10385d2646e,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x1b28cd30f89215323ce7b4,0x1102110000,[.raw 2 0x3f5f5ff 14 0x14102013e01380133012d012b0a]⟩,⟨2,0xbb621176d32eabc324784,0x1101210000,[.raw 2 0x3f5ddff 23 0x14102013e0138013301320130012d02230222040c0213]⟩,⟨2,0x6ebacff609c7d1a9207b6,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902053e1e3819370f350f330f2e142d232c0a2304120c110e105019]⟩,⟨2,0xa8979dd546621b354436,0x21011000011,[.raw 2 0x3f75ff5 29 0x139021e3e193d2d3b19380a361e2e06210216081108100a0f060e4b19]⟩,⟨2,0x108a2721d53d3e6c0cb754,0x11011000021,[.raw 2 0x3d75ffd 10 0x13902013f013e013806]⟩,⟨2,0x2a3c6dc23a997efe4ef0c,0x1110210001111,[.raw 2 0x15f7f55 12 0x13f013e0130020c08014102]⟩,⟨2,0x591427ca28fe9375f275c,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013c02]⟩,⟨2,0x672016ecea4852089b7b2,0x1110010201111,[.raw 2 0x15f7f55 23 0x13e0138013301320130012d02230222040c0213014102]⟩,⟨2,0x74e4bea630be133f22080,0x1110012001111,[.raw 2 0x15f7f55 14 0x13e01380133012d012b0a014102]⟩,⟨2,0x9df2ccb85be4764491f0a,0x110110001112,[.raw 2 0x35d7f57 10 0x13f013e013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13159.length) := [(0x1cdce3ed8cf7db801199ae,13,51),(0x2e3d07fef576f4574f6224,13,57),(0x253cbcf38a45fe8a556054,14,14),(0xab041ddec3f436a9dbc6,14,46),(0x24a069e413a0d0c0ecb3fc,15,56),(0x17651a21f181136764c2b0,16,48),(0xd04913157e39a4c29c444,16,51),(0x436e7cd03a639b0004ae2e,18,46),(0x2534d362834aec57b5bb56,19,46),(0x3a894f216cb8739bc0c660,19,61),(0x3bfb24476a23f594ae4970,20,35),(0x4397131eb4bee7ef924670,20,46),(0x18d99239ab58837a04bae,21,57),(0xcc55cb89c184d65a7ca6c,22,35),(0x16b45cfed4708e0c8c26b0,22,56),(0x2a17a841a835b2d3393f2,22,57),(0x42f13a7b538e364d3dfa0,22,62),(0x1d929d8d8debe28694238a,23,46),(0x16916f7c576ecd1ad6a72c,23,59),(0x1a5ef0f62e060254414818,24,35),(0x9203ca3733ceda98552aa,24,46),(0x1cb6a84e81fa223dee4508,24,59),(0xb9ee7e00a341eb12302a,25,62),(0x3382d556c45cdb36b4da6,26,53),(0x5e96cc8ddf893eae3ba614,26,56),(0x83cefb930e95502288c438,26,62),(0x2aa0c0d88ba9d17390ed20,28,56),(0x32edf9a676ce902b5a6c7c,28,59),(0x68d3a8c60f8da789be7aa2,28,62),(0x8a43fe10afddfda5b74dc,29,33),(0x17d96bd0addb54a08c72b40,29,35),(0x2deb9d2a75b70073ad24c0,29,36),(0x7272a951cdd06598320754,29,45),(0x1d40eb91eea8d9a5f7444a,29,46),(0x14ebad091e6000726fa7b4,30,59),(0x268a7faf40624e79eb6b36,31,46),(0x26fdd8646984cd1b71e142,31,48),(0x1e2bac0f84967efe357c42,31,59),(0x1297e170068009f85343f8,32,56),(0x6a0586e145f3e9078e2f04,33,46),(0x1b59f08b61f851f712d3c6,33,59),(0xbb87b7773bd19ef8ac39d0,35,47),(0x92a3138c87ed56e4293048,35,49),(0x878090b29f9c0a387415ac,36,51),(0x684c5f65804a1ac380fed,38,56),(0x438d94ad7919ca616c508,38,59),(0xeb2dac3965a5fc7cf94a9,38,62),(0x5f495978541f469df83,39,39),(0x62661425ef6722040c711,39,44),(0x9446d546496de65e243c4,39,45),(0x3f9c903d618a4bd6e2ac,39,62),(0x53eabf9de3b9c25f8e8e5,39,64),(0x3965655c08e19b00195d0,39,65),(0x6e4eaa9c9cf50c1aa8575,40,56),(0xd62d53c62375229889dbd,40,57),(0x297e5c2a6238ff32ccada,40,59),(0x7643002f27b0d1a700f02,40,62),(0xcde73fd55f56e69c4c765,41,56),(0x64319c5104165ad1a058c,41,57),(0x9abaea474b91322d0e97d,41,59),(0x7816047da2eb9c2afd0d4,41,62),(0x3dec4e93560d09528f3d9,42,62),(0x80c9e2ae895ea55e4266df,44,47),(0x3b5c12a034a8f0072f788e,45,47),(0x56f4cdeef8e0ef55f0b212,45,51),(0x5b0acb4441aa09857a79e9,46,46),(0x124d6535d89a222f3e4199,48,63),(0x87568399045b8a2c6beae8,51,64),(0x1b4e2e64207528e7cc81ec,53,53),(0x199d965f1c010a7088c3c4,53,60),(0x2fbb8b70d431c069667238,56,56),(0xe7a5f437974b9ead984f2,59,64),(0xc596568bca621d9ffe2f6d,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13159

namespace W113Vega13.C00.N13160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x16920d930f0d5601c7234b9cc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013f02]⟩,⟨2,0x43bcebc3b78e2f04d64542bea,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x12ed0b981eb74f8e485b7f512,0x1100120111100,[.raw 2 0x17df55f 25 0x143e0538053305300a2c1e24021a0218020f040e1915013902]⟩,⟨2,0x767330ffe46a80479890dba92,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c02013f020304]⟩,⟨2,0x17dc8cf95e02a248cf31edf28,0x1001102111000,[.raw 2 0x1f5f57f 29 0xa400a3e193b233a14392838233705350f2e012702181e033219012d02]⟩,⟨2,0x1394d8743da9d487f736a36e,0x1100100111102,[.raw 2 0x17df55f 14 0x13f013e013c013801330a013902]⟩,⟨2,0x1f9a58dd2bbf26174a78a69c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x10bcacb9f0c66831324d40962,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x422e42094d1a267e29200b3e,0x1001010112010,[.raw 2 0x1f775f7 10 0x13e0139013806013302]⟩,⟨2,0xcab454e27806b8914b0972be,0x1001010211010,[.raw 2 0x1f77d77 37 0x13e01390138064b40079d3b643306a02d01962c202a0328642302a220141e02b6120ea117]⟩,⟨2,0x26a50e82c6d4b41e93b32989e,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013d02]⟩,⟨2,0x34604dbd06f2850278634f3e8,0x110101000211,[.raw 2 0x35ddff5 6 0x13f02013602]⟩,⟨2,0xd5da0ff7d22c84e871235d1c,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d020a400a3e193b233a14392838233705350f2e012702181e033219]⟩,⟨2,0xab72ffb2656b46eccee7662c,0x11012000011,[.raw 2 0x3d77ff5 29 0x13902053e1e3819370f350f330f2e142d232c0a2304120c110e105019]⟩,⟨2,0x27e841fe86577ec945258927a,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d02143e053a143905380a2f052e1e24081802142313]⟩,⟨2,0x710364c986729a48bbcd5b6a,0x21011000011,[.raw 2 0x3f75ff5 21 0x139020a40053e053b0538022102200218040f0f11]⟩,⟨2,0x18a5cb883f0b6ea3b8ab8f8ae,0x11011000021,[.raw 2 0x3d75ffd 10 0x13902013f013e013806]⟩,⟨2,0xb1ce28e153d12e44cd3c30ee,0x110101001112,[.raw 2 0x35ddf57 8 0x13f020304013c02]⟩,⟨2,0x292326ee18505e9ae26d52b4e,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102053e0a3a0f390f2e1e24142314220820021d1e032315]⟩,⟨2,0x18ee3baee2255e84694de8b6,0x1001012110010,[.raw 2 0x1f775f7 14 0x13e01390138012c012b0a013302]⟩,⟨2,0x7c233cd583081207d0989730,0x1012010001111,[.raw 2 0x1df7f55 10 0x1400136013006013a02]⟩,⟨2,0xbe1402f85dccd87cf6463cb6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13160.length) := [(0x165abe961874902234dbe771a,3,41),(0x59cef9a0fa251d1ef896b23c4,13,35),(0x37761cd71492227bb4ece16ae,13,51),(0xa524a1285e6ecff42df1bde54,13,64),(0x1454afa05cc28615a94df296c,14,16),(0x16b159a294d50ad3e3db2d868,14,31),(0x95c1462a288b3a5291ec042e,14,39),(0x181b0ca4fd6e837561ea38906,14,51),(0x212f85a8b3fa67e9e0a2ab1a6,15,51),(0xc150044c09a554a89b23efd4,15,56),(0x836498c73325a7a03f1d6c4e,15,59),(0x36c4f1dfad414e6bd8c2bb38,16,16),(0x242ffa6ff5a74aa1a68670ac,16,26),(0x352dbc7f44e33931ea0d31f0,16,33),(0xc150044c09a554a89b23efd4,16,45),(0x253a2b4fcfd061c2dd4c3a796,17,46),(0xaa3c231944f961cfece06134,17,58),(0x53cd4b03c62a65711a5b7658c,17,62),(0x33b761b7f64c08f49e66e6bec,18,46),(0x33bf4a7034a773d105cca5c76,22,56),(0x530cc76695bfe047f2468dc22,23,59),(0x8c6c82759dc26a3a9f4440e8,24,39),(0x192e96864421520635f40f2e8,24,58),(0x5612742da68259868feb0f54e,25,53),(0x1e9eab134a71304fcae2cbd54,25,59),(0xa26763a2a82a17be5dbb745dc,25,64),(0xa0b7d95a96ce8a04404c203e8,26,56),(0x1127ca17201aee350942257f1a,26,62),(0x561e9272b4bbcb83fb7841bc4,26,64),(0xe21a675220c4ddf1c5d6fac,27,31),(0x675eeee94f7b74d7686cf660,28,44),(0x41889520d183c3917481620dc,28,46),(0x8706e7b7d092f257956861188,29,44),(0x293aaeca1fcdf26109d132f84,29,58),(0x91d659d5f3fe6117e9f932aa,30,64),(0x4cd5e6f30ad03630c0a2e6f36,31,45),(0x50d78564486df41d15d7f44f4,31,48),(0x1fa20760a04d6343e9e5fb648,32,46),(0x575063955cc6e4d65a132a958,32,56),(0xd3fef76649007045c58b7d484,33,46),(0x13e3f893c9f3096a8d10a5328a,33,64),(0x185dcf2f3627c47b6195365f2,35,41),(0x3a0334422f6dd19cd9f65d158,36,38),(0x30be440b37016497a3847f72,38,44),(0x18c98c69d71b285f78d6745f8,38,56),(0x79dc0d53fa284b056510f150,38,58),(0x20d852f3d4af597e797fe689f,38,59),(0x268a93e9dcc67fec2f4c5b545,38,62),(0x9724896b8d0ac2d01f6b7150,38,64),(0xd4feb16282daf4315831d4,39,39),(0xdd8983cdc2255ed06ed178d6,39,44),(0xf641b5797d4322ad3c80a7a3,39,46),(0x302f915afb73fd2ae6523be4,39,55),(0x1a710990bef80ef533d86125f,39,57),(0x5da287503c174ff1964b061,39,58),(0x3fca9073f240445a3b8221be,40,46),(0xf4181fbcab9b6cbbb5bbec3,40,55),(0x1b0f25cd373280a32061913df,40,57),(0x11504b9b05cf576f0a71aeba5,40,62),(0x187edb63bd0776e3b17f849b,41,55),(0x239f06d0548d1d386be453ff4,41,56),(0x19597a6d96ec46fd05cc0d810,41,57),(0x18bebc65d2b6719440d101294,41,59),(0x16f76c34912d9946951c6d8cc,41,62),(0x145f6ebc12580a78ca19bc713,41,64),(0x108daf6ba8f0f1a70390d6cca,42,45),(0x228121ba9ff98aef01f45d96,42,57),(0x5e5d606dff535f3938869a4,42,59),(0x16594fd7eaedc629b89c2aa2b,42,62),(0x6173f76eec20bba5648736859,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13160

namespace W113Vega13.C00.N13163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x14ec62f083943042804,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0xc5709b654e3a741b8e,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0xad64bab110395c4ff0,0x110101000211,[.raw 2 0x35ddff5 8 0x13e020b04013602]⟩,⟨2,0x3d970828b10bd67662,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a380a370533052e0f2c0a23021202110410020e1915]⟩,⟨2,0xc962b2f6b9b98919a,0x111012000011,[.raw 2 0x3577ff5 27 0x132020540053e143b2338283705360f2e1e2c01271423020e3217]⟩,⟨2,0x6afb72bee63b2d4224,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x4a8d8c45b200e0b134,0x10101000211,[.raw 2 0x3dddff5 8 0x13e020136020b04]⟩,⟨2,0x13a1696189cf16c948,0x10101020011,[.raw 2 0x3dddff5 10 0x13f0224040136020b04]⟩,⟨2,0x3c23c792295747e7c6,0x11001020011,[.raw 2 0x3d7dff5 10 0x13f0201360224020b06]⟩,⟨2,0x22d8b29b3b68cc353a4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x3b8dee906e5feaff7c,0x21011000011,[.raw 2 0x3f75ff5 25 0x139020a3d0f3b0a380a360f2e021602110210040f1e0b1e15]⟩,⟨2,0x32d7c9c4ccae0ce5b6,0x1000102111100,[.raw 2 0x1fdf55f 27 0x540053e143b2338283705360f2e1e2c01271423020e3217013202]⟩,⟨2,0x298936f67dc87e56ba,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e020b04013402]⟩,⟨2,0x6f521e9aecbd02c412,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013e020b04]⟩,⟨2,0x161c11b3e44a211c10,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0xc77c8d384c4b4cf488,0x1001010210001,[.raw 2 0x1f77dfd 34 0x13c0241400f3b0a3a0a38372c0a2701b423018222482102200a1e0413021202891b]⟩,⟨2,0x5f1482bf87bb0e6368,0x110012000111,[.raw 2 0x35f7fd5 30 0x12d023c40143f373a23380f3737352834282e0327021918180a11019b19]⟩,⟨2,0x20f5559a14f96477c0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013c02]⟩,⟨2,0x45f4a59a378b90c5ea,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a0130012e022308013102]⟩,⟨2,0x75ad352af569888ac6,0x101102110000,[.raw 2 0x375f5ff 14 0x13a02014001360131012e012d0a]⟩,⟨2,0x8a131ac7b387192bb8,0x101101210000,[.raw 2 0x375ddff 27 0x13a020540053c053b0a3805370534052e0f2d0a23061604101917]⟩,⟨2,0x2e0e1ab285d407c790,0x1010012001111,[.raw 2 0x1df7f55 14 0x14001360131012e012d0a013a02]⟩,⟨2,0x28684635a1dd3f4692,0x10012001111,[.raw 2 0x3df7f55 14 0x1400136012d06013a0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13163.length) := [(0x4822b63175bd622799c,11,13),(0xe71e88474ba1e4e75c,11,14),(0x2717554d7acafab2ba8,13,35),(0x75bfc0dcb709752716,13,56),(0x49cbe8d29522344a36e,13,64),(0xc765357521e5af3984,14,14),(0x3340d16ec73c0a697fa,14,45),(0x9cb763c9840692a34a,14,64),(0x88e72ba5874c623c308,15,34),(0x242661cba7706205388,15,46),(0x265a3bf37a9e56b254c,15,56),(0x22a9a05e75ce074606c,16,45),(0x3868a4b8e61b18b574e,16,54),(0x27fdecf520355c18c22,16,63),(0x96268c896db9a4476,17,46),(0x17a776d0b68b441d43e,17,56),(0x594604ece0d74e10030,19,35),(0x168710a2a55c52f35e4,19,46),(0xf604e245c4b890cf04,21,64),(0x373e423a7d2067be360,22,35),(0x740429b6bc9e311fe2,22,64),(0x53fd1a11da0e4ba43c,23,46),(0x830e2c43e9485bea34,24,24),(0x16898c8a2b0bdc1742a,24,44),(0x10598f3a89f9b3452d0,24,59),(0x2aa290e04a2dc966998,25,34),(0x54db716530a2e4b36a,25,46),(0x216f2e45ee3d2e263a,25,53),(0xfcc32c24bcf029f996,25,61),(0xebef1827ddf13512a,25,63),(0x20646a50b0d6be232dc,26,34),(0xb28bfc0cc4d5595a6a,26,56),(0xdfb9151cbb31e105f2,27,64),(0x38c5a28e0aad6120ce,28,60),(0x3d34798003218e86858,29,35),(0x5adac92086bce4af914,29,44),(0x91d16d8511b4eaf832,29,45),(0x1798272ea95996983fc,29,56),(0x16e0bbe04fc9aa0d8de,29,64),(0x12f83d4db760cae077c,30,59),(0x37c0b30304cb599b848,30,64),(0x54bbe53af1bcd8fd194,31,34),(0xa00f40017bda20ff70,32,34),(0x10f1c6fcbf21cd6d7bc,32,46),(0x3a85aca20a1ef30426,32,64),(0x3e69e89c3ccf5a2650a,33,46),(0x114ef7fe359e26543bc,33,64),(0x36fed7040b005e10a2,35,41),(0x107369b0c052029c17ee,36,59),(0x3f6c18985d501af6bc,38,64),(0x1d6b0ad1a7368d94b,39,39),(0x729a49d6cdc89c9fc3,39,44),(0x2b181a87e9b2307303,39,57),(0x4a00fbe7517ca4ea56,41,46),(0xaa3a7b4e63b9ca591f,44,58),(0x2e49d846c7e324ecd63,44,59),(0x7823842a26602ca78d,46,46),(0x25375eb10626d9fbd20,47,55),(0x17dff0eed2f5e82ca5f,47,56),(0x53bc1a33d43965f02,48,59),(0x2e97dd40bd94c35d7c9,49,61),(0x3d5376923f0b445ca2b,49,63),(0x33f5996f2bc3b2d8d0,53,53),(0x8b3ae1386d68380a2ba,53,63),(0x1292d885cff5f7319e6,55,59),(0x33f82cf5f95c55958ae,56,56),(0x2375bfa115aec84e977,58,58),(0x2372e3f14be60eb7317,60,60),(0x717c46218c267de9e37,63,64)]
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
theorem conclusion : AffineWireTree.Solves t13163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13163

namespace W113Vega13.C00.N13166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xc418f1a67949c5ec7aa72fa8,0x110021000011,[.raw 2 0x35fdff5 22 0x14202012a01290128012701261421141a461801af11]⟩,⟨2,0x727efe25adead9b9d22c1db4,0x110101000211,[.raw 2 0x35ddff5 8 0x13e020b04013602]⟩,⟨2,0x18217e300dd76ba21ff36b0c0,0x110101020011,[.raw 2 0x35ddff5 25 0x3242143c0a3b1e38142e0a2c012914241221181d7315013602]⟩,⟨2,0xadd7d5e83ebeb4ba04a86a94,0x110021001011,[.raw 2 0x35fdf75 28 0x142020304194219417d40643e193b1938042901270a1d641801fa15]⟩,⟨2,0x73badfe226cf22ba53955150,0x1021100111100,[.raw 2 0x1f5f55f 29 0x540053f0f3d0f3b0538142e0220021d0a180816041404112319014202]⟩,⟨2,0x10651c84859026f50b6021988,0x1001120110100,[.raw 2 0x1f5f5df 28 0x194219417d40643e193b1938042901270a1d641801fa150142020304]⟩,⟨2,0x1a890107f21b73ead568db6ec,0x121001010011,[.raw 2 0x377ddf5 31 0x13d0223420f4101823b2839193841374136412e0227061e1418301001aa19]⟩,⟨2,0x6b41057af500368df18b9a04,0x111001020011,[.raw 2 0x357dff5 21 0x13d020a42053b0a380a37052c06180210020f1411]⟩,⟨2,0x7e18b151c62ba7f76761ab30,0x11001020011,[.raw 2 0x3d7dff5 21 0x13f020f4205400a38053306180212020f0a0b0f11]⟩,⟨2,0x79eeb085e1081ca27393ce68,0x10121001011,[.raw 2 0x3dddf75 10 0x1390224020306014002]⟩,⟨2,0x799dc0ac6568b256133ace7c,0x101102110000,[.raw 2 0x375f5ff 31 0x13a020182423c3e193b6e38643746362333322e1e2d02271e160e0e01a019]⟩,⟨2,0x7456bbc18a6d3e8d1566baf8,0x101101210000,[.raw 2 0x375ddff 29 0x13a021e420a3b19380f370a350533052d0220021a10160610040f3219]⟩,⟨2,0x1a1571ab4a3d160f23fe75670,0x120011000011,[.raw 2 0x37f5ff5 29 0x142020540053f0f3d0f3b0538142e0220021d0a180816041404112319]⟩,⟨2,0x70bfd83c342255e3f3d2ffc,0x110101001201,[.raw 2 0x35ddf7d 10 0x1330201400139013806]⟩,⟨2,0x85b7240d3c1f3cb82c9a0838,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa42053b0a380a37052c06180210020f1411013202]⟩,⟨2,0x902cef074b3c83cfd1b3a39c,0x10012000111,[.raw 2 0x3df7fd5 31 0x142013e0136060540053d143a0a38053705340f2e0127021a0a120a033217]⟩,⟨2,0xa07e51da1416aa3bd1519944,0x10012001111,[.raw 2 0x3df7f55 16 0x142013e0136020308013a0131012e06]⟩,⟨2,0x7350a7f871769382f6c12778,0x1010012001111,[.raw 2 0x1df7f55 31 0x182423c3e193b6e38643746362333322e1e2d02271e160e0e01a019013a02]⟩,⟨2,0x6132d675f5b1c3f46ce9f8d4,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c020133020104]⟩,⟨2,0xd9c05ac4b9ced5decddd6ddc,0x1020110101100,[.raw 2 0x1fd775f 31 0x23420f4101823b2839193841374136412e0227061e1418301001aa19013d02]⟩,⟨2,0xbadef5477caa119d8ed42aa8,0x1010010200111,[.raw 2 0x1df7fd5 33 0x28420a410f40053c193b2338052e052b0a1604150210020f020e321b013a020304]⟩,⟨2,0xa1f06914debfd0723be1ec74,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1454cf2e758031d713c9a523c,0x110101210000,[.raw 2 0x35dddff 41 0x2de42194001af3f01af3c01af3b02c53a01963801c82e02270326502014183c1003f41b0131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13166.length) := [(0x103d7a670ba254e074ea60fc8,14,14),(0x29677db6473f107b977cf68c,14,63),(0x5ba52f2caff7473a0d4c079d4,14,66),(0x29bd0e1ff96de0b2e92be3b38,15,56),(0x17d637429722b174dfbbd270,16,16),(0x64180fb5e58fd15b082007d0,16,31),(0x7e1c3561b4078854c8514acc,16,51),(0x1d7279a3af92ae6c7805d24ec,16,66),(0x31ba0c8d60e90a1eb5018330,17,17),(0x1cff8eb3d4cd2689cb5ce71e8,17,46),(0x10995610d31817e5189d19984,17,56),(0x73cc489dbff621ca9994a5a4,17,58),(0x2f3fc8b7e7f0c8738c2d2acac,18,46),(0x652bc7091b930f851cb4a01c,18,56),(0x362660e399669f2de9fe62088,18,64),(0xd9ba8b3084f7ffe10325310c,19,53),(0x2ef56f8728514111c35b2938c,19,61),(0x67d398e266103730f2bbd1e0,22,26),(0xa15cf9e10ef5c01b92225870,22,48),(0x1269f77b5a81a56e20905ac8c,22,49),(0x52cefb6c8e7e20f72ef9ed18,23,34),(0x16de09087884a89eae0caddcc,23,63),(0x26e418f78eb401211ddf671f0,24,24),(0x2fff7fc7fca096cb96735f5d4,24,59),(0x46cea97e46e37d9cbe45635a8,25,47),(0xe198d5a5aa465a18c93f92b0,25,63),(0x219d1f45d7cfa4dcac9844368,27,63),(0xad3c5a6d8e797d03ea3475b8,27,66),(0x1abdfb46f170535c0d7e11250,29,32),(0x1204d07331e1e813d7c56b59c,29,53),(0x66c4383fdc88dc9155257830c,29,63),(0x2b68d46f090bb17a20c4c5894,30,59),(0x2b3f7e761c0d61a3fbdc7a768,31,59),(0xe475ca1600af55d49d84017c,32,46),(0x251fc7c4a2979c950396ec71c,32,51),(0x31be59f8f5d56367736dbfd9c,32,56),(0x3c5632d5b28d56dab385cb98,33,33),(0x34849aefd79116a4c48443c00,33,46),(0x47e535b0fa4792ef520750ec,33,56),(0x544d38f97d8504021f3a4e9b8,33,66),(0xca111a42d75e2ce8d2ad8f4,34,40),(0x2b8b7039a04c19d4d2ec0eb6,38,47),(0x44e906f78cef04e9c2782a8,38,56),(0x27acc31d8aacd065a1006432,38,59),(0x92b6aa8d69483a9650b3eec8,38,66),(0x4633e2709332fa6cb1184da,39,39),(0x1322d676fbe06353f9d699d6,39,44),(0x3cc01bd62445b3be10ed9ffd,39,46),(0x5388723033db12d3466ccf7b,39,51),(0x18ed37f4d5016a3e33154ead,39,53),(0x36e36eb3190dd214c1f7ae3f,39,57),(0x2031868246f8aa5978611f53,39,58),(0x784657f6dc9b905ae05445c,39,59),(0x2a4411ce5e5d8596985e2ef,39,62),(0x44599bdafaad3ed80e1d3e6f,39,63),(0x1b977065cda0d23a597bb3bc,39,65),(0x3b8a703bb966e4e7634cf875,39,66),(0x43c8e6c8bdc93f955266721c,40,46),(0x7b9fcc4e56f525b2c5b82d7e,40,59),(0x64d6460182f7464a27881d04,40,66),(0x5f83e01a6ba5f3974f15e3c,41,47),(0x21bfd9d2cd1c2bf93974c3fc,41,59),(0x482301514f61e0125f6749a6,41,66),(0x2f7c14243e9866054c7e21b4,42,46),(0x1544b3bf71f0e51e6111aca52,42,56),(0x797e14a4046292196b1bb688,42,59),(0x51c89992dde79c5e59d1a90e,42,63),(0x8d5398e6294f49d07de6b4b4,42,66),(0x894a2b52e6abe0a7da8d2d1b6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13166

namespace W113Vega13.C00.N13168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x46ae1d0b367762045a966a5e,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020142020b04]⟩,⟨2,0xcba09301331b9e2c14811fa4,0x112011000011,[.raw 2 0x35f5ff5 6 0x13202014202]⟩,⟨2,0x4b3c6ea5b98ab9f2201d91b6c,0x1101001010012,[.raw 2 0x177ddf7 23 0x143020f3b05390f3405330530021f041e0218020f1913]⟩,⟨2,0x1ec5862d85c3903c651120e0e,0x11012000011,[.raw 2 0x3d77ff5 31 0x1390205431e3823370f351433142e0f2d322c1423021a04120e111410641b]⟩,⟨2,0x12155b8782a0502dc8e84fa80,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x57a7f1688f6fd66dfc8987bb0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x6f9ec03c7f97959ce4ff1834,0x21001010011,[.raw 2 0x3f7ddf5 27 0x13f0206410440063b023a03340a330732072e0a2304180a101717]⟩,⟨2,0x137a36898a32af28ad303292c,0x11011000021,[.raw 2 0x3d75ffd 8 0x139020138020b04]⟩,⟨2,0x7c46080e5b1daa602049a546,0x1100102111100,[.raw 2 0x17df55f 31 0x5431e3823370f351433142e0f2d322c1423021a04120e111410641b013902]⟩,⟨2,0x66ca2352c68ba21a3ac246c,0x1100120110100,[.raw 2 0x17df5df 10 0x1400224040139020304]⟩,⟨2,0xa4d0086ca90309c06c12ef62,0x1101200111100,[.raw 2 0x177f55f 10 0x142020b040139022404]⟩,⟨2,0x61cebfc008c633ef92f3bcc8,0x10110121100,[.raw 2 0x3dd775f 16 0x13901360130012e012c02220c014302]⟩,⟨2,0x20a991da032660963baf7972,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1fff49aaaae14ca29bd9f08e2,0x110101000211,[.raw 2 0x35ddff5 8 0x13e020b04013602]⟩,⟨2,0x1cf304dc70216316d61109e8e,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02014202]⟩,⟨2,0x4f2fba92335861ef86910416,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2c13591093ed21c192f016,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013a0130012e022308]⟩,⟨2,0xfe0f0e7e826e49246ea7884a,0x1100110120100,[.raw 2 0x17d77df 10 0x140022404013f020304]⟩,⟨2,0x10686e0c8158d6334ce77fa7c,0x1120110101100,[.raw 2 0x17d775f 27 0x6410440063b023a03340a330732072e0a2304180a101717013f02]⟩,⟨2,0x1ab0600a1970df1301b7a20e,0x1001010201111,[.raw 2 0x1f77f55 14 0x1310203040139012e012c022208]⟩,⟨2,0x6d52d92cb37ab2e3cd5c033c,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x7bbada566000838ca9b94aca,0x1010010200111,[.raw 2 0x1df7fd5 29 0x2430341013f033b0139013801360130012d042302100417013a020304]⟩,⟨2,0xaace32c3ab87efb0496db39c,0x110101210000,[.raw 2 0x35dddff 14 0x139012e012c0222080131020304]⟩,⟨2,0x7544e500bdd942234248917c,0x10110101102,[.raw 2 0x3dd775f 23 0xf3b05390f3405330530021f041e0218020f1913014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13168.length) := [(0x6a988719aa0bb72138b97920,3,38),(0x1107e8076661c30486c0e9120,3,41),(0x2942c356eed8e20dc9eecc29a,13,59),(0x983d5b2375c857959b85e700,15,16),(0x9bae8ad34c1047fdbcf276706,15,59),(0x1292224a40ea1c0a4c2cec80c,16,16),(0xb0649b7afb31a70747774970,16,22),(0x9079dbe95858ba1bbea96c48,17,32),(0x1d3b471eaed5c1660e4ebbf0,17,44),(0x15fe949f9c2254d2d5189756a,17,56),(0x2cd805b8ecfdbbd398a8b544,17,58),(0x442d03ce6e20766d8fc4eba78,18,56),(0x9c7a0b822a1d5e4e155f46f2,18,63),(0x211ac4888f155e365bd60610,18,64),(0x1c01293ecbaa3441bcc96eb44,19,63),(0x1045558e7007833b3c4086f1c,22,25),(0x4037a16b82ef47fe87b05fc92,22,45),(0x26de8bed4cdd5f5bdcee6c88e,22,48),(0x8f725413ccf5cd2ccc129aa6a,22,56),(0x4a3b5feceb2fc378233226588,22,65),(0x6f2ab1f64d99f795d8813c620,23,34),(0x1213d7bd253362b9da2a3823c,23,63),(0x1bc25c52aab10aad5c199c0f0,24,24),(0x47befec5a6edeeffcac308ea,24,39),(0x329a4731d5e0b625ee07da200,24,47),(0x140d5c5cbf8728c49ac91dd5e,24,58),(0x50731902b1ac0dd14b000587c,24,59),(0x3d66f0111a6c811b130213d5c,25,34),(0x701321b37cfb930a671c04d48,25,59),(0x756c7da3f0ba502aeeaed4a0,26,34),(0x352112801a780a4c99aeda68c,26,52),(0x8d39abe0fe26ba701dab44ea,28,65),(0x2ec86fa50905d72de410b1ee0,29,55),(0x758d56b96755bc7f47ff2076c,29,62),(0x419c503b965f0958c23aff542,30,51),(0xb897878806972e729e413ad94,31,50),(0x5bdca9f0eebaa7ad192a90910,31,59),(0x60b3f9af019b47e8bd31f644,32,58),(0x4da12d4746ec1552ec1ef984,32,67),(0x75d840b4eadec2f82d8379fd0,33,46),(0x7bc864c4098d28c9b77ba25ac,33,51),(0x7b1155f874d7bd2ab54bc5fc,33,59),(0x35e9f7b7e05e5164a29ec2f74,33,67),(0xcb7c17445c429ecf41722050,34,38),(0x10e5207d585d8d6039aecff0,34,41),(0x2796b2f150ebb1b2ed57f4be,35,40),(0x20381f00a3dff320e0ab3feac,35,41),(0x14d1712fefaa08febdf4e468,38,46),(0x8ced2ceb5803c6915549ad16,38,56),(0x4953b791de1a5cab6e5a210c,38,59),(0x1cefe10bfa92eb8aa8fb62,39,39),(0x50abda0f20f1093de559ea0b,39,44),(0x6fae2b2a034b2715a6017353,39,48),(0x79919f484effd1e35e0209fb,39,54),(0x2318c8a1e622766b3604093,39,55),(0xbc5209c4bbc9a25166b6f8e0,39,56),(0xee6ad02e4cde34a9973a5052,39,57),(0x3f4ce47ddec023e254b5d29a,39,65),(0x84829371352c1fd46d7ca5ad,40,46),(0x1220f7060b33f4b6bf2915f3,40,48),(0x871d31b2993ab50ab7df82ef,40,54),(0xdc9b039ba3cfc0b44e306b00,40,57),(0x63c5b2bf52f31970b885e676,41,46),(0x59770dd0abf79ba134ae2fde,41,57),(0x290450045d8867ab79799d96,41,59),(0x7e95e9c0f1477e55ad58b484,42,57),(0x256c4b24cd9fbf21631b6deb,42,59),(0xd5dace2cdbfa9e0820957b578,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13168

namespace W113Vega13.C00.N13169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x289a3fd,0x110101000211,[.raw 2 0x35ddff5 8 0x13e020b04013602]⟩,⟨2,0x2061ed5,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e020b04013402]⟩,⟨2,0x2f38de4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x4743a2b,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013e020b04]⟩,⟨2,0x11b462c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14202013202]⟩,⟨2,0x37bf99f,0x1102100111100,[.raw 2 0x17df55f 8 0x142020b04013902]⟩,⟨2,0x85f685d,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,0x1b1ea5b,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x22df72e,0x20110101100,[.raw 2 0x3fd775f 10 0x14302013d0131012e06]⟩,⟨2,0xad3629,0x11021000011,[.raw 2 0x3d7dff5 17 0x1390201430140013801370224040b020d]⟩,⟨2,0x839249d,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a380a370533052e0f2c0a23021202110410020e1915]⟩,⟨2,0xbf44a0,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1430140013801370224020b013202]⟩,⟨2,0x2d55d1c,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13801350132060143020b04]⟩,⟨2,0x274f1a0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14302013801350132020b08]⟩,⟨2,0xbe8b610,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x3669bf,0x1001100111200,[.raw 2 0x1f5f57f 6 0x14202012d02]⟩,⟨2,0x2d72995,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0xe67dea,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d0131012e06014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13169.length) := [(0x7256b,0,0),(0xe4ba9,0,1),(0xe4b44,0,2),(0xe47ed,0,3),(0xe4cc4,0,4),(0xe4a94,0,5),(0xe4e9e,0,6),(0xe4817,0,7),(0xe4c76,0,8),(0xe4c17,0,9),(0xe48cc,0,10),(0xe4e18,0,11),(0xe48d2,0,12),(0x7258a,1,1),(0xe4af5,1,2),(0xe459c,1,3),(0xe4ec3,1,4),(0xe4a0e,1,5),(0xe5045,1,6),(0xe465e,1,7),(0xe4c0e,1,8),(0xe4c30,1,9),(0xe47a1,1,10),(0xe4ebb,1,11),(0xe4977,1,12),(0x979e791,1,59),(0x72726,2,2),(0xe4a05,2,3),(0xe4910,2,4),(0xe4994,2,5),(0xe4b7c,2,6),(0xe4a55,2,7),(0xe4d9e,2,8),(0xe49cd,2,9),(0xe4c10,2,10),(0xe4ca2,2,11),(0xe490e,2,12),(0x72469,3,3),(0xe4d5f,3,4),(0xe500b,3,5),(0xe4ccf,3,6),(0xe49ec,3,7),(0xe4b47,3,8),(0xe4e48,3,9),(0xe45cb,3,10),(0xe4a1f,3,11),(0xe4af3,3,12),(0x65f25932,3,34),(0x1b96ee96,3,64),(0x72666,4,4),(0xe48fd,4,5),(0xe4bc6,4,6),(0xe4be7,4,7),(0xe473f,4,8),(0xe4bb3,4,9),(0xe4c5c,4,10),(0xe49a0,4,11),(0xe4e02,4,12),(0x726ff,5,5),(0xe4564,5,6),(0xe5035,5,7),(0xe4936,5,8),(0xe4a84,5,9),(0xe4dc5,5,10),(0xe4705,5,11),(0xe4e00,5,12),(0x7269c,6,6),(0xe4ab5,6,7),(0xe4832,6,8),(0xe4a2d,6,9),(0xe4e2e,6,10),(0xe4aca,6,11),(0xe4d88,6,12),(0x72587,7,7),(0xe4c87,7,8),(0xe4d54,7,9),(0xe4739,7,10),(0xe4acb,7,11),(0xe49f7,7,12),(0x7267f,8,8),(0xe473c,8,9),(0xe5029,8,10),(0xe4ba3,8,11),(0xe4afc,8,12),(0x725bb,9,9),(0xe4c85,9,10),(0xe47a1,9,11),(0xe4f2b,9,12),(0x7231c,10,10),(0xe4fa0,10,11),(0xe45ea,10,12),(0x72667,11,11),(0xe4b72,11,12),(0x6956e21,11,44),(0x361a2a0d,11,56),(0x753be9b0,11,65),(0x724e4,12,12),(0x62bf25b,16,35),(0x61fca58,18,46),(0x11835889,22,56),(0x1339320d,24,35),(0x381d075,24,59),(0x49c4d0a2,29,35),(0xbfa49ee,29,46),(0xf5770,30,46),(0x68a43d3,31,46),(0x78da5516,34,35),(0x650e19be,34,36),(0x284fd0b1,34,51),(0x23ac0eba,34,55),(0x23fd6a59,35,47),(0x117df964,35,50),(0x141c12a,35,56),(0x75628f1,35,57),(0x1422b36,36,39),(0x46060226,36,61),(0x67567768,36,63),(0x101fa44,39,44),(0xd6642f,39,45),(0x1375bf,39,46),(0x1b9e40f,39,56),(0x21923ca,39,65),(0x1b6a022,43,63),(0xf9e9836,44,47),(0x29169800,45,47),(0xc922b30,45,57),(0xccfe0a7,46,46),(0x3d7bb2bf,46,48),(0x39417516,46,51),(0x28ffaa1a,46,56),(0x417352f,46,57),(0x6245ef87,46,58),(0x75de39e,46,62),(0x197e37c8,46,63),(0x2995447e,47,56),(0x6d69766,47,63),(0x328bef6c,47,65),(0x928785b,48,53),(0x18c89dca,48,59),(0x2d2c4a2c,49,63),(0x1cc22d6b,50,63),(0x16719211,51,54),(0x3d49f9f,51,56),(0xa5fd6fe,51,63),(0xa8f7297,51,64),(0x3f9491a,52,59),(0x88d59ba,53,54),(0x3656b4,53,56),(0x157ce7b8,53,63),(0x628e4ae,54,59),(0xd7dcf1a,55,59),(0x24f98400,56,59),(0xbe9ddb8,56,66),(0x3dda92b2,57,57),(0x145d92f8,57,59),(0x922364,59,65),(0x3c1b050,61,65),(0xb60d03e,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x48e1f,![13,24,-36,2,1,10,-40,23,-12,-26,38,0,18]),(0x14001e,![16,7,-1,0,-11,-8,-24,16,-18,-29,40,-18,33]),(0x47d5a,![29,-26,-11,11,40,-6,2,-4,-27,23,-34,-27,39]),(0x10b528,![20,37,-5,40,-15,-24,-26,27,-17,-15,40,-13,15]),(0x232cf7,![19,30,20,-30,-6,-40,21,-25,20,-23,19,37,-21]),(0x1b0a61,![14,26,-23,5,40,-22,36,-15,-36,24,-20,-5,20])]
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
theorem conclusion : AffineWireTree.Solves t13169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13169

namespace W113Vega13.C00.N13170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19fcb,0x110101000211,[.raw 2 0x35ddff5 8 0x13e020b04013602]⟩,⟨2,36401,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,93138,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013c02]⟩,⟨2,45730,0x1100102111100,[.raw 2 0x17df55f 25 0xa380a370533052e0f2c0a23021202110410020e1915013902]⟩,⟨2,45476,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x20e46,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a380a370533052e0f2c0a23021202110410020e1915]⟩,⟨2,43479,0x21011000011,[.raw 2 0x3f75ff5 31 0x139021e412d400a3d1e3b14380535052f3c2e08210c16041202110e0f691b]⟩,⟨2,0x23bfc,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402013e020b04]⟩,⟨2,92071,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,49488,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,93876,0x110110201110,[.raw 2 0x35d7f57 8 0x141020704013502]⟩,⟨2,0x19f55,0x101101210000,[.raw 2 0x375ddff 10 0x13a0201300223020c06]⟩,⟨2,6418,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13170.length) := [(5538,0,0),(8166,0,1),(10372,0,2),(10125,0,3),(9422,0,4),(8607,0,5),(9396,0,6),(9837,0,7),(10580,0,8),(9490,0,9),(8923,0,10),(9234,0,11),(9507,0,12),(5474,1,1),(8850,1,2),(9869,1,3),(8582,1,4),(10330,1,5),(9918,1,6),(9231,1,7),(9505,1,8),(9490,1,9),(11049,1,10),(9226,1,11),(8547,1,12),(5398,2,2),(10937,2,3),(8872,2,4),(8532,2,5),(8694,2,6),(10845,2,7),(10299,2,8),(9226,2,9),(9359,2,10),(10480,2,11),(9473,2,12),(5340,3,3),(9397,3,4),(9271,3,5),(9449,3,6),(8858,3,7),(10741,3,8),(9518,3,9),(8518,3,10),(10797,3,11),(8480,3,12),(0x5bc5a,3,16),(0x1d495,3,48),(0x75668,3,49),(0x2bdba,3,60),(5065,4,4),(10147,4,5),(9320,4,6),(10169,4,7),(9269,4,8),(9785,4,9),(9249,4,10),(8816,4,11),(10337,4,12),(5402,5,5),(9553,5,6),(9111,5,7),(8882,5,8),(9760,5,9),(9885,5,10),(9146,5,11),(9731,5,12),(4634,6,6),(10197,6,7),(8796,6,8),(9372,6,9),(11091,6,10),(8568,6,11),(10269,6,12),(4628,7,7),(9868,7,8),(9877,7,9),(7814,7,10),(11273,7,11),(9620,7,12),(0xa1ab0,7,65),(5064,8,8),(9227,8,9),(9650,8,10),(9805,8,11),(9464,8,12),(4802,9,9),(9815,9,10),(9252,9,11),(10085,9,12),(5026,10,10),(9571,10,11),(8336,10,12),(5533,11,11),(9657,11,12),(0x808a4,11,44),(0xdfc57,11,46),(0x9a3c7,11,57),(0x56b8c,11,59),(0xb99ca,11,65),(4991,12,12),(0x7c387,12,44),(43901,12,55),(24245,14,36),(23037,14,56),(1294,15,46),(0x58843,15,65),(56891,16,35),(9877,16,55),(84306,16,59),(0x1d641,17,46),(0x38697,18,46),(0x395ad,22,56),(0x2ece4,23,46),(0x2eecb,24,46),(0x26d8d,26,65),(0x39afa,29,35),(0x21acf,29,51),(0x5620c,31,46),(55817,32,46),(0x3fb27,33,46),(0x39482,33,65),(0x257bab,34,55),(0x71afe,34,56),(0xad542,35,43),(0x1b6037,35,47),(0x315c6,35,57),(0x4dbb9,35,60),(75127,36,54),(0x226f61,36,59),(0x28d4fd,36,63),(0xf37e8,36,64),(6681,39,56),(24269,39,59),(5879,39,63),(0xd6d0a,43,45),(0x2209a,44,46),(0xc2746,44,47),(0x92d65,44,65),(0x3890d,45,47),(0x36eaf,45,57),(0xb681d,45,65),(0x2dce2,46,46),(0x10fff5,46,56),(0x34dca,47,51),(0x775dd,47,54),(0x2d4ff,47,55),(0x5e60f,47,56),(0x3040e,47,59),(0x1a8ef,48,49),(3026,48,51),(0x31ffd,48,53),(0xc02ad,48,65),(0x8f15e,49,54),(0x2f2b2,49,63),(0x37265,50,57),(0x736cd,53,63),(0x1caca,56,59),(0x54133,56,64),(0x51421,56,65),(0xf116c,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48116,![3,2,-2,1,3,0,-4,1,-3,-3,3,1,1]),(1134,![11,33,18,-38,18,-11,24,-40,-11,1,-12,33,-1]),(456,![40,-29,35,20,1,-25,-16,9,22,-6,-28,29,-3]),(449,![17,-40,-16,-37,30,-4,9,10,-16,10,-21,-24,36]),(1170,![9,14,-11,16,-2,-8,-35,27,-24,-15,40,-11,31]),(42,![6,-38,27,40,-4,-11,-26,38,24,1,-34,15,7]),(1800,![24,7,24,-11,-20,-40,15,1,5,-7,14,10,-5]),(853,![22,-9,-9,19,-4,-1,-2,-16,19,-1,7,-40,-13])]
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
theorem conclusion : AffineWireTree.Solves t13170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13170

namespace W113Vega13.C00.N13171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x232d7,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013d022404]⟩,⟨2,0x3e3f6,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013602]⟩,⟨2,4041,0x1100120111100,[.raw 2 0x17df55f 8 0x13f020404013902]⟩,⟨2,0x2dce2,0x1100102111100,[.raw 2 0x17df55f 23 0xa3f05380535052e052d02210220021904111413013902]⟩,⟨2,2451,0x110101001112,[.raw 2 0x35ddf57 10 0x1380133013206013c02]⟩,⟨2,96907,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x1c9b7,0x11021000011,[.raw 2 0x3d7dff5 8 0x13902013f020404]⟩,⟨2,0x20542,0x101101210000,[.raw 2 0x375ddff 10 0x13a0201300223020c06]⟩,⟨2,60337,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13171.length) := [(2842,0,0),(6091,0,1),(6035,0,2),(5992,0,3),(5435,0,4),(5877,0,5),(6006,0,6),(6348,0,7),(5894,0,8),(5603,0,9),(6262,0,10),(5794,0,11),(6276,0,12),(2926,1,1),(5916,1,2),(5945,1,3),(6196,1,4),(5992,1,5),(5869,1,6),(5735,1,7),(5981,1,8),(6088,1,9),(5737,1,10),(6067,1,11),(5795,1,12),(2489,2,2),(6047,2,3),(6260,2,4),(6278,2,5),(5297,2,6),(6201,2,7),(5873,2,8),(6040,2,9),(6299,2,10),(5461,2,11),(6045,2,12),(2916,3,3),(6013,3,4),(5898,3,5),(6047,3,6),(5786,3,7),(5914,3,8),(5991,3,9),(5824,3,10),(5972,3,11),(5878,3,12),(0x7928b,3,34),(0x3c21d0,3,45),(0x120e96,3,46),(0x36141d,3,54),(0x2ba960,3,56),(0xe25e2,3,60),(0x3b6db,3,63),(2516,4,4),(5776,4,5),(6145,4,6),(6577,4,7),(5839,4,8),(5458,4,9),(6431,4,10),(5713,4,11),(6415,4,12),(2906,5,5),(6125,5,6),(5869,5,7),(5949,5,8),(5884,5,9),(5861,5,10),(6061,5,11),(5922,5,12),(2768,6,6),(6088,6,7),(5920,6,8),(6017,6,9),(6144,6,10),(5668,6,11),(5952,6,12),(2637,7,7),(6012,7,8),(6279,7,9),(5316,7,10),(6320,7,11),(5472,7,12),(2950,8,8),(5923,8,9),(6006,8,10),(5836,8,11),(6009,8,12),(2860,9,9),(6213,9,10),(5783,9,11),(6215,9,12),(2663,10,10),(6386,10,11),(5500,10,12),(2758,11,11),(6266,11,12),(2779,12,12),(0x4d2bc7,12,35),(0x1fa68d,12,56),(0x2d54a,16,46),(0x4e08d,16,59),(3824,17,35),(77943,18,46),(0x1e2b2,19,35),(0x303ab,19,46),(1978,20,35),(0x210c9,22,56),(1555,22,59),(0x2ac37,28,46),(0x124ed0,29,35),(0x3c15d,29,46),(0x22b73,32,63),(0x67e5d,33,46),(0x1f77e6,34,35),(0x2399d6,34,36),(0xc7f66,34,44),(0x18ea71,34,48),(0xf42b8,34,55),(0x98d68,34,56),(0x190cb0,34,57),(11633,35,38),(0x7920e,35,47),(0x202ba,35,53),(0x1842cb,35,56),(0x112ef2,35,59),(0x11cde8,35,61),(96190,36,39),(0x9bfb7,36,46),(0x39e4a,36,61),(25069,39,44),(13692,39,45),(13413,39,55),(10877,39,63),(59481,43,59),(0x749a2,44,47),(0x31eec,44,53),(16220,44,61),(0x50865,45,59),(0x80087,46,47),(0x29ac9,46,48),(0x7d172,46,57),(0x1db51,46,59),(0x1ccd8,46,62),(0x235d4,47,48),(14718,47,56),(0x37a67,47,57),(0x386c1,48,53),(0x1aecd,48,63),(0x23374,50,57),(79298,51,63),(0x231972,53,54),(0x6e01d,53,55),(0x374e6,53,57),(0x23b72,54,59),(0x3fd136,54,63),(0x87235,55,59),(91261,56,56),(0xbacee,56,59),(0xc8898,56,61),(0xc7d45,57,57),(72361,57,59),(88226,57,60),(0x109094,57,61),(0x8759a,58,58),(0x67b68,59,59),(0x1c408,59,60),(0x37d01,59,63),(0xa8db9,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1105,![40,27,0,-3,2,-3,-19,-8,-17,-24,11,33,25]),(1190,![10,-5,-40,4,23,14,-25,2,0,10,7,-13,-3]),(402,![25,-14,13,-8,39,-3,9,-40,5,21,-38,26,-30]),(479,![5,15,-9,-40,14,-7,30,-22,-12,0,5,-36,21])]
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
theorem conclusion : AffineWireTree.Solves t13171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13171

namespace W113Vega13.C00.N13175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x560a0baee17f93175aa2f0,0x1002010101110,[.raw 2 0x1ff7757 31 0x14002643f7d3b193a6437193464333232322e0228032601961d0a18039019]⟩,⟨2,0x30f8121affba81beeec64,0x1001010201110,[.raw 2 0x1f77f57 32 0x140024b3c01c83b4b2e4b2d01c82c0429102803c22405bc234621781d05a317]⟩,⟨2,0x12b80cbd089a38e99d19cc,0x1001010101210,[.raw 2 0x1f77777 31 0x14002233f193e373b2d370f330530232e1e2d322c0a241021141d040f731b]⟩,⟨2,0x19bbc577a56d5fddd65dbe,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x3d58589ad4f5ce4583f56,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x5c9a9561ebdc7c72d25a3c,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x13c020140013a0130012e012d0a]⟩,⟨2,0x10def673c6eb1066eb4204,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13c020a40053a0a390a380f33052e052c1423021e041d04101417]⟩,⟨2,0x24bc1c70541b0005aea844,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13d020132020404]⟩,⟨2,0x9182d42ac31238d0aa50cc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3f00beb6b3046855321cd2,0x110121010001,[.raw 2 0x35dddfd 14 0x13c013a0130012e012d0a014002]⟩,⟨2,0x133db0c6e37d4df1793336,0x112101010001,[.raw 2 0x35dddfd 31 0x643f7d3b193a6437193464333232322e0228032601961d0a18039019014002]⟩,⟨2,0x5effbefd17ef4193fa5e,0x1100120101100,[.raw 2 0x17df75f 10 0x13d020b040139020404]⟩,⟨2,0xab97d9f651a1f00f3b4a0,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x4f5d1c4c14c5569f2b220,0x1101010110002,[.raw 2 0x17775ff 12 0x13c020b0401390138013306]⟩,⟨2,0x51c62afbde1dfab84875e,0x110101201100,[.raw 2 0x35ddf5f 29 0x1e40143b143a19330532192e052d14230420061e3215013c0138013206]⟩,⟨2,0x147513ea44330963df9e66,0x1101010110200,[.raw 2 0x17775ff 10 0x13f0201390138013306]⟩,⟨2,0x1574b8b42414ab921751e8,0x11021000011,[.raw 2 0x3d7dff5 23 0x13902013f013d013801340130012e012c040b02070313]⟩,⟨2,0x10e2fa1953852b16654804,0x110012000111,[.raw 2 0x35f7fd5 37 0x12d0255404b3d01913a01d7390187383c374635053301872f01962e02271a201c1102d91b]⟩,⟨2,0x103900881f2cd331ca6b16,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x839fc3253a7d230356bf0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13e02013a020304]⟩,⟨2,0xac8fa6d37535079e1c28,0x11012000011,[.raw 2 0x3d77ff5 32 0x13902233d23380535372e3c2d232c142304200a1a021910121811041001871b]⟩,⟨2,0x37a0d7f0a41debb377c02,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013a0130012e022308]⟩,⟨2,0x1c19b21d2d4f60adf25d16,0x1020100101100,[.raw 2 0x1fdf75f 12 0x140013b012e060132020404]⟩,⟨2,0xb556376440378a988bf0a,0x101102111000,[.raw 2 0x375f57f 21 0x13a020304013e013d013901380135012e022d020f]⟩,⟨2,0x2218e0b05ec0fd23838ae,0x110101200100,[.raw 2 0x35ddfdf 18 0x140013b013a012e012d0a01380134013206]⟩,⟨2,0x4f5d1c4c14c5569f2b220,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013e02]⟩,⟨2,0x7da608e450439d556800,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x135020140013a0130012e012d02220c]⟩,⟨2,0x57525af81c4e1bd5d0dba,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x25958efe74f756d8f6cc80,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ff5836fbb4c9f23d1a7e,0x11021010011,[.raw 2 0x3d7ddf5 10 0x139020404013d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13175.length) := [(0x75ccf0383fe171a2f60fe,11,38),(0x12cd680b4ea2fe847fc462,11,40),(0x45da972491c1efc367a984,13,14),(0x250fc036d221ffefe5d1c,14,26),(0x6f10d75240d43c23ac468,14,31),(0x69409e2bd5437225581f3c,14,33),(0x121eb8bb552b0c744a7248,15,16),(0xea01feb6c642107c7ecfc,16,33),(0x627c582ab74629155fa260,17,56),(0x319565caf937ff168c4018,18,32),(0x8ac6816c9210dd513a06e,18,63),(0x7cf30b319dfcb14a265a0,19,32),(0x7bd1b7a159b52004b27bf2,19,46),(0x657218e04c068eba40e554,19,54),(0x3d9a400d53762216aca3ba,19,63),(0x30a9ef765b7c93ee9b90de,20,61),(0x19e691119ec9c927f026e2,22,55),(0x3ca8c338db128533f7e4c8,24,59),(0x4c46c3aab10caacd7aec20,25,53),(0x4f5815109a61f5c6f0d518,26,26),(0x33ccf4381f1f479c48b558,26,53),(0x6001b8694757ae1baa7f8,27,57),(0x76e40561cbcf85c5bfd44,28,29),(0x88bef6cc4a89fc25d3bde,28,46),(0x1dd36c082e176b338e3b9c,29,29),(0x76d86e9e1eb4a6b5249808,29,32),(0x1cc29954b6dfdaf1d6500,29,39),(0x3a9d6bf9712630d663fd40,29,57),(0x2a18c0a9460f65b78ca502c,29,58),(0x7e7ed25f7d12902b73c52e,30,51),(0x2d9051ab74d0228f32493c,30,59),(0x26ccc07fc81257648bbedc,31,51),(0xd2cc01233571489423504,32,32),(0x142bd7a4c4f852bb0c93b0,32,33),(0x5d18194bd53cf5760136,33,40),(0x7ce2e68164bb5d87b8d568,33,46),(0x7337463eceefd4e07f1306,33,59),(0x664a0670d70afcee84c20,34,38),(0x7ad3a11d10a9f4702469dc,35,38),(0x4affa34333a0d22e2d86,35,41),(0x121b500e4e4135efbd1dd,38,56),(0x352f01037be54572569ce,38,58),(0x3f27f6b76b4d7806813d3b,38,61),(0x4d8f7cacd9cf5491d337,39,46),(0x1cdacffaff7330ff4eaf0b,39,57),(0x154742318a1d0b86a31d9f,39,61),(0x6edb31c7576bc1ab0a762,39,64),(0x42ace6e85a30e5251389,40,44),(0x637ddbad395fd3dc1b2d4,40,45),(0x7fdde61d13365b9e7f694,40,46),(0x11d600b54673fa16a4084a,40,55),(0x2a711cb56add9be3a1cf9,40,60),(0x1ec3d471cb7fd40ceb574,41,46),(0x1a85da9d5652c9a0ad342,41,51),(0x53d664be76ba026e1bd52,41,55),(0x217a8ba230825e90487bf3,41,59),(0xe991ac4ad34c6512ac51c,42,45),(0xc95ef7f3b04bf95807c08,42,46),(0xaab303fe2052400fd38c,42,54),(0x3201395a4a958d5c5246e,42,55),(0x1b405b7b8cc9ebddf06f8e,42,64)]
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
theorem conclusion : AffineWireTree.Solves t13175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13175

namespace W113Vega13.C00.N13176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x48f9b692892ca6b234c86,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304014002]⟩,⟨2,0x3bcfd1413fab59564960e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x151d81d4ce7d1732ea288,0x110101020001,[.raw 2 0x35ddffd 10 0x1400201380136013206]⟩,⟨2,0x2692bb7f1b7f81b8cd618,0x110101020011,[.raw 2 0x35ddff5 10 0x1400138013206013602]⟩,⟨2,0x2439a9a535c2aa856b262,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360201400138013206]⟩,⟨2,0x19be4a1e0fcfbb235deb0,0x110101011002,[.raw 2 0x35ddd7f 8 0x140020304013102]⟩,⟨2,0x2d17f1c91fb47dbd39ada,0x110101010002,[.raw 2 0x35dddff 8 0x140020131020304]⟩,⟨2,0x4c563ae72bc00f877568,0x10101020011,[.raw 2 0x3dddff5 12 0x1400139013806013f020304]⟩,⟨2,0x20c877ab340f896f14426,0x1000102111100,[.raw 2 0x1fdf55f 29 0xf3d0a3919380a370a350533052e0a2c052b06200211020e2319013202]⟩,⟨2,0x65c134d6ffcbe33bcf9fc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2577e6ffbd4d89a38671a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x1261683e302188aef67e8,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013c0138013206]⟩,⟨2,0xff31f49c92a2565d360,0x110201010001,[.raw 2 0x35fddfd 12 0x14002013d01380132020908]⟩,⟨2,0x11c942b72dfa132183dd8,0x110201010011,[.raw 2 0x35fddf5 12 0x1400138013206013d020904]⟩,⟨2,0x2d9b31e68316ed90f90e,0x1000210101110,[.raw 2 0x1ff7757 35 0x13d0138013206643f7d3b193a6437193464333232322e0228032601961d0a18039019]⟩,⟨2,0x520a95c3ca73f86a15a6,0x10101001211,[.raw 2 0x3dddf75 10 0x1390138013306013f02]⟩,⟨2,0x18a54bb1d223f1f0fe62,0x110101001201,[.raw 2 0x35ddf7d 10 0x13302013f0139013806]⟩,⟨2,0x13e5f5a1daae8675ad52e,0x1001010100112,[.raw 2 0x1f777d7 8 0x131020140020304]⟩,⟨2,0xf5b312df25b371d71e5e,0x1101010120100,[.raw 2 0x17777df 12 0x13f02014001390138020308]⟩,⟨2,0xa852292cf9cb94a86df4,0x1100120110100,[.raw 2 0x17df5df 10 0x13f0224040139020304]⟩,⟨2,0x6cb45b8bfea76e0896a6,0x1101010110002,[.raw 2 0x17775ff 12 0x13c020b0401390138013306]⟩,⟨2,0x1effb8c8e820cce3d9bcc,0x11012000011,[.raw 2 0x3d77ff5 32 0x13902233d23380535372e3c2d232c142304200a1a021910121811041001871b]⟩,⟨2,0x16c7c98fc58324c0def80,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c02013e020304]⟩,⟨2,0x1a62af80e3aab4212e91c,0x101102110000,[.raw 2 0x375f5ff 27 0x13a02013e013d0139023801370133012e022d012b022302030317]⟩,⟨2,0xf12409ec34cf87bebc0,0x101102111000,[.raw 2 0x375f57f 21 0x13a020304013e013d013901380135012e022d020f]⟩,⟨2,0x48b419049b6822690fba,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x18876002953872c80e21c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x6c23686e15e2eb79612c,0x1001102111000,[.raw 2 0x1f5f57f 21 0x13d013a013901380135012e020902030211012d02]⟩,⟨2,0x68916424be3e8e1dbe62,0x110012000111,[.raw 2 0x35f7fd5 21 0x12d02013d013a013901380135012e020902030211]⟩,⟨2,0x9096bd0c5f152a0dc4aa,0x1010012000111,[.raw 2 0x1df7fd5 21 0x13e013d013901380135012e022d020f013a020304]⟩,⟨2,0x27b2e5cfa6b53289b756c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13e02013a020304]⟩,⟨2,0x12aa691661fcd69859b2,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0x5bcdccc345959bb881f0,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x7555977b254d42be104e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩,⟨2,0x149ee303d148d8fecd6b8,0x1011010001211,[.raw 2 0x1d77f75 8 0x13e020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13176.length) := [(0xaa22e07a24218ddfb1e8,3,38),(0x6398a77fd94864925be8,11,38),(0x43e38cd630fe7dffddc3c,14,14),(0xab81dd939af268d30c414,14,35),(0x5aa3ef72cf1fad2456f9c,14,45),(0x72cf2b199c3aeabf9544,14,56),(0x165dc4183f034b6eb60d4,15,61),(0x3ce3a203b96eacf7bc6e4,16,33),(0x31123802e93877fd4d480,16,51),(0x62fb99052719543081436,16,59),(0x457b5e63706e19bbc4316,17,56),(0x5f1b782bbee20c686c9c4,18,35),(0x9982700aedacb3674e5a6,18,46),(0x1d489512dc60f3daa9448,19,35),(0x3bd5be65bf13c480e64b8,19,46),(0xfa8d18ccc731513ba786c,19,54),(0xa4e4310d16f2a6368be18,24,35),(0x73667c2c0c7c16f777c4,24,57),(0x147987226e7a8c1346b76,24,61),(0x4cc7f5e5bbc81393397d6,25,53),(0xb5db236200c687192f2a,25,63),(0x2a859aa0661c8b585b214,26,26),(0x24b827d9b52f1d2daf30b8,26,35),(0x140850b5119425934a04b8,26,61),(0x3cb9cb3b8b0e66c13a638,27,61),(0x43551b1e6956b1a6da09a,28,46),(0x356ba5d1919f9737f8a76,28,57),(0x24e2c6e663f17c46ea880,29,32),(0x66e49d73ffd36856c0d0c,29,46),(0xce36dfaa9965784f0f630,29,57),(0x1d4567629905c90bdfb4a8,29,58),(0x5cda8a77ccca44da0c9dc,29,59),(0xca4c2df642446e236574,31,51),(0x8ab5129e604201051d896,32,56),(0xd8d56ac1617e7aaff1114,33,46),(0x1a3525403f470997c03f6,34,40),(0x37040a6296b73a4203646,35,38),(0x15c82b5b1aa97cfc54cec,35,40),(0x2f258f521650229f71c82,35,42),(0x25f5a146e020a27d92d,38,50),(0x72b91766d441c3864bdea,38,61),(0x9cbf2b73c3943f95a05,39,44),(0x10953d805100d2d7a2698,39,45),(0x4b854e32a933e8c8f8ee,39,54),(0x1c63b6e123c3a423daa82,39,57),(0x8abd05460dcfd0372ac2,39,63),(0x11e08e474a5fbd7bae6f3,40,57),(0x13a0321bee3139170a23,41,61),(0x20c5cdef6ec8c841ab083,42,56),(0x376e4bf6c22e7d684296,42,57),(0xa5837fc740167547f0b62,45,62),(0x2b96bafbc83e1989e3e00,52,52),(0x200ecbf513fc7a6256757,55,55),(0x10062bd6bcd21f1f0c181e,56,56),(0x179d9e7eae39dcaa62fdb3,57,59),(0x113751bc56c58437728e5d,58,58),(0x697298c8272ee46a9ef7a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13176

namespace W113Vega13.C00.N13177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4518c27e4cf7ee7023a9fa,0x11021000011,[.raw 2 0x3d7dff5 10 0x13902013d020b020406]⟩,⟨2,0x46c2c729010e56fed05f03c,0x11012000011,[.raw 2 0x3d77ff5 32 0x13902233d23380535372e3c2d232c142304200a1a021910121811041001871b]⟩,⟨2,0x73ae454b3929430b5eec424,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d020404013202]⟩,⟨2,0x218aee9567158419bb34c10,0x11021010011,[.raw 2 0x3d7ddf5 10 0x139020404013d020b04]⟩,⟨2,0x78ddb17f099b4d81ade7eaa,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x132606835246e2cca82ccde,0x1000102111100,[.raw 2 0x1fdf55f 39 0x1e13f02ac3d3239048d3802933702ac354b2e02932c022703260196202818780e06d21b013202]⟩,⟨2,0x1c2a0f05f3b87934d68d742,0x11201010001,[.raw 2 0x3d7ddfd 33 0x53f053e0f3b053a0a390a370a360a2e052c081d02181917013d01380132020b08]⟩,⟨2,0x323c099d2688984056fe216,0x1002010111100,[.raw 2 0x1ff755f 12 0x13602013f013e013a020b08]⟩,⟨2,0x399a5a5877194c9238d114a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0x68229231c2c2c21bed1f8,0x1001010210001,[.raw 2 0x1f77dfd 34 0x13c02413f0f3b0a3a0a38372c0a2701b423018222482102200a1e0413021202891b]⟩,⟨2,0x204503b00a760f3630f2312,0x10101001112,[.raw 2 0x3dddf57 10 0x13f020204013c020b04]⟩,⟨2,0x1ded411d36219320be9b426,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x2d4b67268806b454cf90d16,0x110101002011,[.raw 2 0x35ddff5 8 0x13f020b04013602]⟩,⟨2,0x1ba61b9fdaafa1c3bd2f352,0x112101000011,[.raw 2 0x35ddff5 12 0x13f013e013a020b08013602]⟩,⟨2,0xf141a19b125626414f980c,0x10101001012,[.raw 2 0x3dddf77 29 0x13f020a3e233c053b0a360a33142c021d081a0218020f060e5a0b3219]⟩,⟨2,0x314424c972204e834a9ad58,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a0130012e022308013102]⟩,⟨2,0x13de746d989b25940a7c9b6,0x101102110000,[.raw 2 0x375f5ff 27 0x13a02143f0a3d0f380a370f3605350f2e232d052b0616040e2817]⟩,⟨2,0xd158faaba390f1f254de74,0x1012010001111,[.raw 2 0x1df7f55 8 0x13e020304013a02]⟩,⟨2,0x5922dee97bb640655a8fbe,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013a0130012e022308]⟩,⟨2,0x66d5e4f6db400f998df52c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13e02012c020304]⟩,⟨2,0xe5c78e918bbe1f66177ab4,0x1111010000211,[.raw 2 0x1577ff5 12 0x13e020b04013f0136012c06]⟩,⟨2,0x2ae0ef626c6683c331b1160,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13e02013a020304]⟩,⟨2,0x529d01802f16006d7fa04a,0x1121010000111,[.raw 2 0x1777fd5 18 0x13e020b04013f01390136012e012c02220c]⟩,⟨2,0x11bfba8b6c314ef2b15fc88,0x1021010001111,[.raw 2 0x1f77f55 14 0x13e0203040139012e012c022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13177.length) := [(0x3e4e3b99cce0ecd1cfe9a,11,39),(0x6ff7b6f1b9cc8da584f7640,13,35),(0x64890d714fecd3b47d2ff5e,13,51),(0xda3777c4c12079d4b4568a,13,53),(0x3107b21a09297eb9a3de220,14,14),(0x3eb887528d7cf87be9e57a2,14,45),(0x5f4390c03a5e4daae1bd914,15,34),(0x3a2981f86c7997468555588,15,46),(0x17e23f31fe16c6f5026bf38,15,56),(0x56259d8d9e2a82586992514,16,45),(0x1540cb0b3fae995028ef048,16,61),(0x1772e59f6ff3bbccd1dcfe2,17,46),(0xbd087f63f31de4c86e0384c,17,56),(0x44a4d8132fc3c7a5b4ad36a,18,46),(0xafe393963d915fd1c00388,18,54),(0x5398995d56895771d48aa38,20,61),(0x32fadf5a563236d1343274,21,35),(0x2ff329114eff74090bbe6e8,21,56),(0xa5fdceebcd3053bdad53f4,22,26),(0x1fed450ee9b149dddc84f8,22,56),(0x70d0fec224238c660e7b9bc,24,58),(0x7b0a6f90f87fc38ed6e7d5c,24,61),(0x31b6736b1ff364d4ea43d02,25,46),(0x64562bef4bebda018f5ccd8,25,53),(0x133eb272ef1ed8ed356e124,25,62),(0xcf51d2f75caa6a1ee56318,26,26),(0xa5b6501e043efa0d053b28,26,35),(0x65ce2898ff9693a5ccc4a90,26,56),(0xcbbf8d3004f81cedaac6a48,27,63),(0x62c0af97cbced60b615a26a,29,44),(0x1f131e8962afd644b5a709e2,29,58),(0x5d99c8e3ed0a61d3c582366,29,63),(0x3e11dd122e683300ceb82cc,30,34),(0x4e768c259648c1cea2cf7f0,31,34),(0x64bcd5de89b5fb85dea349c,32,46),(0x3f6a071f8cf24f11555b720,32,56),(0x1db39ec2d4b0f2e84ce4e5a,32,63),(0xa51576a6680d6ba106edc0,33,33),(0x1df8ea8ea923a9d0d7ba6b6c,33,35),(0x17b3d4216d94257ec516bba2,33,46),(0x10293c4653cbaeee0c2ffb0,33,56),(0x5773f7f1ad59900bc345838,33,59),(0x8917eddf77e0457249c1936,33,63),(0x6ce290d0c294dd022f47e2,34,38),(0x159dea4e0239c5e4cb4de02,34,40),(0x16b7c104f2129a888bb5396,35,38),(0x10f773b7ff5e43af877f062,35,40),(0x5a3d61c266dea0cf5d3c1ba,35,41),(0x3e8d18ee77df8b69b8e45c,38,46),(0x3ad1c2256dba4419c626a0f,38,61),(0x1d4a1179a5c73b32e64d745,38,63),(0x7b98887347525bad498579,39,44),(0x280c4a68a00f6f3a32b712f,39,45),(0x747213958216fec74ecead,39,54),(0xd78106261d77b7f376d06,39,61),(0xa4a6becbe6cf074d90e250,41,61),(0x1b8ded8a6a67b8096d968ab,41,63),(0x114dfe39534152b412b302d8,44,59),(0x2c903c3356259f431d5418,45,51),(0xf833e92a761293d155ebed7,45,59),(0x12f35d7899d6a7f7e484382c,48,59),(0x185e882ffa027a0ee505d5b3,48,63),(0x49e88326c1340dce508dce5,52,52),(0x55b8bce80e8e304aca5b690,53,53),(0x14f54b54994059d913516039,56,56),(0x89d2896a8f436e1b7903059,56,59),(0x119f5e8f9f5cf324f4ffd78,57,63),(0x109ab5ea0b9f0c3bcdd02d5b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13177

namespace W113Vega13.C00.N13178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1dc089c90c66229a1622,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53e0a3d0a3c0a3805360a300a2e0a2d052c02190618020f2319013202]⟩,⟨2,0x257791013a917c7de,0x1100102111100,[.raw 2 0x17df55f 23 0x53e053d0a380535052e0f2d02120611020f1913013902]⟩,⟨2,0x5f387a247af2e9747d0,0x1001102111000,[.raw 2 0x1f5f57f 21 0x13d013a013901380135012e020902030211012d02]⟩,⟨2,0xc0fc08c6b9b418125a6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x8cf098ef9c077747604,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0201380133013206]⟩,⟨2,0xc4c07fa1553f77a192a,0x110101211000,[.raw 2 0x35ddd7f 24 0x693e3739372e01293c2220200a1d14160a0f01a013013102]⟩,⟨2,0x7902be64f6e4750cadc,0x1001010200111,[.raw 2 0x1f77fd5 24 0x13102693e3739372e01293c2220200a1d14160a0f01a013]⟩,⟨2,0x2cb15eb02cdb7092a80,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x7a78beb97a7545dc26a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x53b0a31022002160214040d0f0d013e02]⟩,⟨2,0x3318dfc0ffc2abd4ee,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,0x6637c58a50c5990a68a,0x11012000011,[.raw 2 0x3d77ff5 23 0x13902053e053d0a380535052e0f2d02120611020f1913]⟩,⟨2,0x2e3aff384312915c7b6,0x1011012000111,[.raw 2 0x1d77fd5 23 0x53b0f390a380537052e0221041804150a0e1e13013e02]⟩,⟨2,0x8735868596d0702011c,0x111021010011,[.raw 2 0x357ddf5 23 0x53e053905360532052d041d021a020f020d0f13013d02]⟩,⟨2,0x5b51800cfc5cd9ffb1e,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,0x30b63076eb07e406576,0x110101210000,[.raw 2 0x35dddff 14 0x139012e012c0222080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13178.length) := [(0x1e71aa24569a8a1f8130,3,13),(0x593010ede3f7821b7930,3,16),(0x783c694ff1353dfeb60,11,33),(0x3a5fe8bdce3fc4ad02c4,13,35),(0x21978b86530d476479a,14,46),(0x13bc0cd86c174d3718c6,15,46),(0xf893fa6374a060a1526,15,56),(0xb8352ea177f38d137de,15,59),(0xdd096d8dd9c1b02ecce,15,61),(0x16676b69ec66d33c4cbc,16,35),(0xaa5ba8d097f8f6b59c6,16,48),(0x29829653e95b5983296,16,54),(0x101590da6a3aaa53afea,16,59),(0x5e1f63b679b855de8fe,17,56),(0xf69caeb834ed9178bb4,17,57),(0x6811d239f3171785168,17,62),(0x34eb94d00382e842b3c,18,56),(0x14d43f4d8a42834ba094,19,54),(0x231f0a3e52c9e2535708,19,56),(0x19621595ec1f615d8f70,22,57),(0x50fed7f5d2aad19d4d8,24,34),(0x3f6ea0536c0c59ad8e14,24,56),(0x1ea6623436189641c9be,24,57),(0x1b82f620d1a9e9513fa0,24,59),(0x2e997ae0286f73d322f4,24,62),(0x2df07581ebe2e6333c4,26,29),(0xcf55140eaeb62411046,26,46),(0x26138a143c5209c31cba,26,47),(0x13c63a9fd6911edbcea2,26,56),(0x425459375cfcd424e,28,56),(0x103b97ef70b13c0c41a4,28,62),(0x8520ce64510afdfbc8,29,29),(0x37375d6366523e16b88,29,33),(0x24059f8d9d052fdde80c,29,51),(0x3ae00e1721c9ea1762c,29,53),(0xa764431afb0f4e6ed9e,29,55),(0x13e881c44cba849c93d4,29,56),(0x10c5d0a941c6101bb710,29,57),(0xc3c054e5dbda16a3012,29,59),(0x537439d2f36de406814a,29,62),(0x578dfd88ff125482b82,30,59),(0x23ec5dadf2cf117a33fe,32,46),(0x2f5825f23754ce5d896,32,59),(0xbcab01c4b4f812065e8,32,61),(0x823854e168ad328eba,32,62),(0x797b690ed1d4bf6a3ba,33,46),(0x121a6ab4cf1eb21a46e0,33,56),(0xa1a3c10d4a4d41405a,34,40),(0xb1a506d51d033b8964,35,39),(0xd4bd84d2836086cf32,35,41),(0x3bbd297014616139adbe,35,46),(0x56d9b9288f7fe5c8a1c,38,62),(0x1e1831b7b5dea49e27f,39,45),(0x1ad6b50d7f50e5aee4d,39,54),(0x14e3fad288d5ab0ea8b,39,57),(0x8fb83e78c25057b8bf,41,59),(0x101fa7afef3eadb0f1,42,56),(0x7abb1e249b511186c9c,43,54),(0xe2d47579d52b5749b02,45,51),(0x20cc7ed160a006dd3e2c,46,46),(0x189dcdbf6027ef2c0c8a,46,51),(0x1706718f386f4adbb51d,46,53),(0x60671c15e9d2a01d564,47,48),(0x11cffbc446cba0569bfa,47,54),(0xadacdc71c2611dca84d,47,60),(0x2051a3669366e71a98f4,48,48),(0x32deda79ba43ba5ad589,48,61),(0x654895b2002e518dec1,49,57),(0x3fbd6ae85602ddae8626,52,52),(0x787d65338eb9c9d439f6,54,61),(0x2a4278cc4cb2132fa1a7,56,59),(0x46afd121d60649b99a8d,57,59),(0x2eb0c0df5acea8a711c8,58,62),(0x1ddd864abd29a675a99b,59,59),(0xfddc1a0e694a5ad4dad,59,61),(0x333a873d9c1946051cfb,59,62)]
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
theorem conclusion : AffineWireTree.Solves t13178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13178

namespace W113Vega13.C00.N13180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20a06,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,64169,0x1100102111100,[.raw 2 0x17df55f 25 0xa380a370533052e0f2c0a23021202110410020e1915013902]⟩,⟨2,59578,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013902]⟩,⟨2,79889,0x110101000211,[.raw 2 0x35ddff5 17 0x13d013c013b0131012e012d020d013602]⟩,⟨2,0x216e3,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013402]⟩,⟨2,3923,0x110101000112,[.raw 2 0x35ddfd7 17 0x13d013c013b0131012e012d020d013402]⟩,⟨2,0x1926b,0x1001010111002,[.raw 2 0x1f7757f 17 0x13402013d013c013b0131012e012d020d]⟩,⟨2,71557,0x101101210000,[.raw 2 0x375ddff 12 0x13a0201310130012e022308]⟩,⟨2,39832,0x120101001110,[.raw 2 0x37ddf57 25 0x13c020a3b0a39053605350534052e14220218020f060d1415]⟩,⟨2,28296,0x21011000011,[.raw 2 0x3f75ff5 31 0x13902053c143b0f3819362d2e5a2206210220021d0411060f0a0e140b461b]⟩,⟨2,0x1c03a,0x11012000011,[.raw 2 0x3d77ff5 25 0x139020a380a370533052e0f2c0a23021202110410020e1915]⟩,⟨2,47765,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,33371,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,83286,0x110110201110,[.raw 2 0x35d7f57 10 0x13c0222020706013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13180.length) := [(3955,0,0),(8260,0,1),(7440,0,2),(7875,0,3),(7984,0,4),(8308,0,5),(7032,0,6),(7573,0,7),(7745,0,8),(7594,0,9),(7890,0,10),(8594,0,11),(7726,0,12),(3800,1,1),(7466,1,2),(7459,1,3),(7390,1,4),(7062,1,5),(8554,1,6),(7955,1,7),(7453,1,8),(7842,1,9),(8142,1,10),(7280,1,11),(7640,1,12),(4210,2,2),(7937,2,3),(7942,2,4),(7746,2,5),(7508,2,6),(7671,2,7),(8122,2,8),(7919,2,9),(7128,2,10),(7870,2,11),(7968,2,12),(3881,3,3),(7413,3,4),(7111,3,5),(8157,3,6),(8156,3,7),(7638,3,8),(7781,3,9),(7971,3,10),(7051,3,11),(7899,3,12),(0x286d7c,3,46),(0x292e9,3,48),(0x80406,3,59),(3896,4,4),(7332,4,5),(8350,4,6),(7541,4,7),(7858,4,8),(8031,4,9),(7370,4,10),(7694,4,11),(7622,4,12),(3311,5,5),(9298,5,6),(7813,5,7),(7607,5,8),(8176,5,9),(7726,5,10),(6933,5,11),(7494,5,12),(3170,6,6),(7329,6,7),(7937,6,8),(7370,6,9),(7622,6,10),(8761,6,11),(7686,6,12),(4109,7,7),(7573,7,8),(7440,7,9),(8303,7,10),(7407,7,11),(8004,7,12),(3993,8,8),(7924,8,9),(7289,8,10),(7799,8,11),(7759,8,12),(3885,9,9),(7412,9,10),(8194,9,11),(7698,9,12),(4381,10,10),(7334,10,11),(7858,10,12),(3936,11,11),(7494,11,12),(0x44c111,11,34),(0x172116,11,46),(0x23ee09,11,57),(3966,12,12),(0x7bd73,12,33),(0x2a0ca1,12,35),(95753,14,36),(0x22a36,14,56),(0x541d0,14,60),(0x21210,15,46),(0x30a1e,16,35),(0x54163,16,54),(0x32285,16,59),(51160,16,60),(0x2fe1b,18,46),(27974,18,59),(0x33b94,19,60),(36008,22,56),(1409,23,59),(0x52f26,24,60),(62203,25,59),(55868,28,46),(0x14fcd1,29,36),(20338,29,46),(0x1efbe,29,53),(87526,31,46),(0x1c1f9,31,60),(22476,32,47),(0xa4870,33,34),(0x19859,33,46),(0x4a322,33,60),(0x219a61,34,44),(0xee962,34,45),(0x1b8301,34,48),(0x257b1f,34,51),(0x141682,34,52),(0x46b3f6,34,54),(0x221481,34,56),(0x1c06a9,35,43),(0x68df8,35,56),(0x1c9040,35,61),(0xeccda,36,46),(0x1db6b3,36,54),(0x2a7636,36,59),(2612,39,58),(14206,39,59),(5149,40,59),(0xb7403,44,46),(0xed6bf,44,47),(0xdc707,44,60),(0xeca45,45,60),(0x57407,46,52),(0x130829,46,56),(0x19622,47,48),(0x15e5a4,47,54),(0xa8e19,47,55),(0x1bd93,47,58),(0x733ad,47,59),(11933,49,60),(83622,51,57),(69394,52,59),(0x5a9e4,53,59),(0x40c1a,53,61),(0x21950,54,56),(0x27872,55,59),(0x3b7a3,56,56),(0x3f291,56,57),(0x4c319,57,59),(30675,58,58),(0x67966,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65535,![1,-2,-2,3,-1,0,0,2,2,1,-1,0,-4]),(1271,![40,0,18,10,-3,-29,-26,12,3,-3,6,27,20]),(2257,![0,14,-22,12,-15,-2,-6,25,-18,-16,40,-22,6]),(356,![34,20,-40,-26,4,8,15,-21,-12,2,13,33,-24]),(1379,![18,-20,4,-15,-13,-36,40,5,-4,11,0,-23,-3])]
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
theorem conclusion : AffineWireTree.Solves t13180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13180

namespace W113Vega13.C00.N13181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2dc8ebb655ac1a50fa2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1e2987387c44e826b14,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13d013a013006013801350132020b08]⟩,⟨2,0x6a4dc583d851402600,0x110110201100,[.raw 2 0x35d7f5f 16 0x13d013a0130020b0801380135013206]⟩,⟨2,0x867d923ce176e13036,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013402]⟩,⟨2,0xb43237d82584050816,0x110102001110,[.raw 2 0x35dff57 30 0x13c02143d413b143a4b3723361434412c04284a1904181a0e040d028419]⟩,⟨2,0x15646f0b786094cb0ee,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013c02]⟩,⟨2,0x11ea6cfd02576135236,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x120b15d7bbc7bd7e564,0x1001012110001,[.raw 2 0x1f775fd 30 0x143d413b143a4b3723361434412c04284a1904181a0e040d028419013c02]⟩,⟨2,0xd9e9aa5e6995181eba,0x121101010001,[.raw 2 0x375ddfd 33 0x143d2d3b0f3a32370533052e052d01262c1d0618020e640b6419013d0138013206]⟩,⟨2,0x7b1a1c0d534a942330,0x1001102111000,[.raw 2 0x1f5f57f 36 0x503d5f3c053b01cd3a783901a5380182375f35018c2f502e05270e18061702e81b012d02]⟩,⟨2,0x3e493e9331300848e,0x21011000011,[.raw 2 0x3f75ff5 29 0x13902053d053b053805360a2e14220221021d0211020f020e0a0b1419]⟩,⟨2,0x44a2264411735e1d14,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201360224020b06]⟩,⟨2,0x12dd53b27e5d16e3066,0x11012000011,[.raw 2 0x3d77ff5 23 0x13902053d0a380537052e0a2d0a2c0412041102101913]⟩,⟨2,0x2054e24ae9277a4baa,0x1010010201111,[.raw 2 0x1df7f55 21 0x13d0238013401330132012d012b02220211013a02]⟩,⟨2,0xe609a552eb40a7f30,0x1101210001,[.raw 2 0x3f5ddfd 31 0x143b193a0a390a380f37021f021d021a021902121e15013d01380132020b08]⟩,⟨2,0x1418474c83cb0d8e9e,0x10210001111,[.raw 2 0x3df7f55 10 0x13002013a0131012e06]⟩,⟨2,0x3ab54605d756bb9386,0x110012000111,[.raw 2 0x35f7fd5 36 0x12d02503d5f3c053b01cd3a783901a5380182375f35018c2f502e05270e18061702e81b]⟩,⟨2,0x1a9aeb6b9647d34cb2,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x340c24f408cbf0d8c4,0x1020010101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x369ad549908f8afdfa,0x1020010101110,[.raw 2 0x1ff7757 33 0x13d0138013206143d2d3b0f3a32370533052e052d01262c1d0618020e640b6419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13181.length) := [(0x85055532c3c1242581c,11,14),(0x51f28a7320834ff4274,11,18),(0x58a45b5c5981381c7d8,11,26),(0x3896ad5455315a1f412,13,52),(0x13c30b1ec431388aefc,14,35),(0xdb0832942e3407260c,14,49),(0xa47fa5fba9b834db40,14,55),(0x211a611eff2d330bfd4,15,34),(0x25e78a992dbacee909c,15,47),(0xf2ad6c54e719f161ea,15,59),(0xb7dc5efaa260e705d38,16,35),(0x91e4f8c8501ba1d116,16,59),(0x689d35cb98633e940c,16,61),(0x21f2daffd8935d7813c,17,56),(0x3becbd3dc1d6559f554,22,55),(0x10ed247f8a18e713194,24,29),(0x73a8f8715b5c14958ec,24,34),(0x2e61fb004e8dc923ce0,24,47),(0x52e3f1c92cf1af0d92,24,54),(0x246c66b9a71321a35e8,24,59),(0x1dd561aa0b4ff0b292c,24,60),(0x418a30fedde7bb8ac9c,24,61),(0x2a9bf959980f1b36b6a,25,53),(0x1d9070361ff88307ea0,26,49),(0x3f97de0c3410669aefe,27,60),(0x41ec4112d05e5f33fa8,29,36),(0xe57f1962ad4429a66c,29,44),(0x39785aa3f114c773c8,29,47),(0x3a3976109a905f67988,29,48),(0x377072d70b391d4b67e,29,51),(0x1ff92fd11c6a6d12328,29,52),(0x1789eee68c39a7e0ba8,29,55),(0x414353bada362a497fa,29,56),(0x14556b5ab899e2a4e02,29,59),(0x39895aa851c81d346,30,60),(0x15a246e9004fb7c7800,30,61),(0x6d3e6ef4aa0d966196,31,59),(0x1ac35dab0ab88788370,31,60),(0x1d2c5c65682cebb0c26,31,61),(0x3706a394b891571379c,32,46),(0x108abb4ec72e803d868,32,56),(0x4f882e548e4ab7525b8,33,34),(0x13fab411445e5e3de3a,33,46),(0x27c24375dda5a611982,33,47),(0x2a771598b94f276edaa,33,60),(0x3893b0ba360bf589bc,35,39),(0x8b8f5e977276c5efd02,35,43),(0xcc694e016c82819f7,38,56),(0x24fcb602d9bcd40599,38,59),(0x2bd9c901b0de3518d2,38,61),(0x975c8404cc71a3dd5,39,55),(0x4339c6109f5f797bd,39,56),(0x67f3ffaa2de0a31dd,39,57),(0x110259ad7dd787654c,39,61),(0x8138ffd09525352d2,40,59),(0x15d4fb25a446ba1e3,41,59),(0x3f4799d7fa79ef0da5,41,61),(0xcf0bc124815a3175837,44,47),(0x57ed71fdfb06a4c69c5,44,60),(0x28f3aa24b8da99c1292,45,49),(0x41c884023dce947197c,46,46),(0x57ccfbb87f86ceb861b,46,56),(0x98bc26e2ff241548a93,47,52),(0x66d44ac0cbdfb336d58,47,54),(0x5db6abbd0eb83d968fd,47,55),(0x133a2660cddb9007eaf,48,59),(0x105a15f78349d8a84f2c,48,61),(0x33f09dd6565255c01de,49,53),(0x9b16ef4f910a7a1dce8,56,56),(0x54fa50e490ba10aafc0,56,58),(0x7990e810bf29f7b1b4b,57,58),(0x8c8fa0346b90e6a26a6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13181

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13181 : AffineWireTree.Solves t13181 goal := N13181.conclusion
theorem solve13180 : AffineWireTree.Solves t13180 goal := N13180.conclusion
theorem solve13179 : AffineWireTree.Solves t13179 goal := AffineWireTree.combine t13179 l13179 goal solve13180 solve13181
theorem solve13178 : AffineWireTree.Solves t13178 goal := N13178.conclusion
theorem solve13177 : AffineWireTree.Solves t13177 goal := N13177.conclusion
theorem solve13176 : AffineWireTree.Solves t13176 goal := N13176.conclusion
theorem solve13175 : AffineWireTree.Solves t13175 goal := N13175.conclusion
theorem solve13174 : AffineWireTree.Solves t13174 goal := AffineWireTree.combine t13174 l13174 goal solve13175 solve13176
theorem solve13173 : AffineWireTree.Solves t13173 goal := AffineWireTree.combine t13173 l13173 goal solve13174 solve13177
theorem solve13172 : AffineWireTree.Solves t13172 goal := AffineWireTree.combine t13172 l13172 goal solve13173 solve13178
theorem solve13171 : AffineWireTree.Solves t13171 goal := N13171.conclusion
theorem solve13170 : AffineWireTree.Solves t13170 goal := N13170.conclusion
theorem solve13169 : AffineWireTree.Solves t13169 goal := N13169.conclusion
theorem solve13168 : AffineWireTree.Solves t13168 goal := N13168.conclusion
theorem solve13167 : AffineWireTree.Solves t13167 goal := AffineWireTree.combine t13167 l13167 goal solve13168 solve13169
theorem solve13166 : AffineWireTree.Solves t13166 goal := N13166.conclusion
theorem solve13165 : AffineWireTree.Solves t13165 goal := AffineWireTree.combine t13165 l13165 goal solve13166 solve13167
theorem solve13164 : AffineWireTree.Solves t13164 goal := AffineWireTree.combine t13164 l13164 goal solve13165 solve13170
theorem solve13163 : AffineWireTree.Solves t13163 goal := N13163.conclusion
theorem solve13162 : AffineWireTree.Solves t13162 goal := AffineWireTree.combine t13162 l13162 goal solve13163 solve13164
theorem solve13161 : AffineWireTree.Solves t13161 goal := AffineWireTree.combine t13161 l13161 goal solve13162 solve13171
theorem solve13160 : AffineWireTree.Solves t13160 goal := N13160.conclusion
theorem solve13159 : AffineWireTree.Solves t13159 goal := N13159.conclusion
theorem solve13158 : AffineWireTree.Solves t13158 goal := N13158.conclusion
theorem solve13157 : AffineWireTree.Solves t13157 goal := AffineWireTree.combine t13157 l13157 goal solve13158 solve13159
theorem solve13156 : AffineWireTree.Solves t13156 goal := AffineWireTree.combine t13156 l13156 goal solve13157 solve13160
theorem solve13155 : AffineWireTree.Solves t13155 goal := N13155.conclusion
theorem solve13154 : AffineWireTree.Solves t13154 goal := AffineWireTree.combine t13154 l13154 goal solve13155 solve13156
theorem solve13153 : AffineWireTree.Solves t13153 goal := AffineWireTree.combine t13153 l13153 goal solve13154 solve13161
theorem solve13152 : AffineWireTree.Solves t13152 goal := AffineWireTree.combine t13152 l13152 goal solve13153 solve13172
theorem solve13151 : AffineWireTree.Solves t13151 goal := AffineWireTree.combine t13151 l13151 goal solve13152 solve13179
theorem solve13150 : AffineWireTree.Solves t13150 goal := N13150.conclusion
theorem solve13149 : AffineWireTree.Solves t13149 goal := N13149.conclusion
theorem solve13148 : AffineWireTree.Solves t13148 goal := AffineWireTree.combine t13148 l13148 goal solve13149 solve13150
theorem solve13147 : AffineWireTree.Solves t13147 goal := N13147.conclusion
theorem solve13146 : AffineWireTree.Solves t13146 goal := N13146.conclusion
theorem solve13145 : AffineWireTree.Solves t13145 goal := N13145.conclusion
theorem solve13144 : AffineWireTree.Solves t13144 goal := AffineWireTree.combine t13144 l13144 goal solve13145 solve13146
theorem solve13143 : AffineWireTree.Solves t13143 goal := AffineWireTree.combine t13143 l13143 goal solve13144 solve13147
theorem solve13142 : AffineWireTree.Solves t13142 goal := N13142.conclusion
theorem solve13141 : AffineWireTree.Solves t13141 goal := AffineWireTree.combine t13141 l13141 goal solve13142 solve13143
theorem solve13140 : AffineWireTree.Solves t13140 goal := N13140.conclusion
theorem solve13139 : AffineWireTree.Solves t13139 goal := AffineWireTree.combine t13139 l13139 goal solve13140 solve13141
theorem solve13138 : AffineWireTree.Solves t13138 goal := AffineWireTree.combine t13138 l13138 goal solve13139 solve13148
theorem solve13137 : AffineWireTree.Solves t13137 goal := N13137.conclusion
theorem solve13136 : AffineWireTree.Solves t13136 goal := N13136.conclusion
theorem solve13135 : AffineWireTree.Solves t13135 goal := AffineWireTree.combine t13135 l13135 goal solve13136 solve13137
theorem solve13134 : AffineWireTree.Solves t13134 goal := AffineWireTree.combine t13134 l13134 goal solve13135 solve13138
theorem solve13133 : AffineWireTree.Solves t13133 goal := AffineWireTree.combine t13133 l13133 goal solve13134 solve13151
theorem solve13132 : AffineWireTree.Solves t13132 goal := N13132.conclusion
theorem solve13131 : AffineWireTree.Solves t13131 goal := N13131.conclusion
theorem solve13130 : AffineWireTree.Solves t13130 goal := N13130.conclusion
theorem solve13129 : AffineWireTree.Solves t13129 goal := AffineWireTree.combine t13129 l13129 goal solve13130 solve13131
theorem solve13128 : AffineWireTree.Solves t13128 goal := N13128.conclusion
theorem solve13127 : AffineWireTree.Solves t13127 goal := AffineWireTree.combine t13127 l13127 goal solve13128 solve13129
theorem solve13126 : AffineWireTree.Solves t13126 goal := AffineWireTree.combine t13126 l13126 goal solve13127 solve13132
theorem solve13125 : AffineWireTree.Solves t13125 goal := N13125.conclusion
theorem solve13124 : AffineWireTree.Solves t13124 goal := N13124.conclusion
theorem solve13123 : AffineWireTree.Solves t13123 goal := N13123.conclusion
theorem solve13122 : AffineWireTree.Solves t13122 goal := AffineWireTree.combine t13122 l13122 goal solve13123 solve13124
theorem solve13121 : AffineWireTree.Solves t13121 goal := AffineWireTree.combine t13121 l13121 goal solve13122 solve13125
theorem solve13120 : AffineWireTree.Solves t13120 goal := AffineWireTree.combine t13120 l13120 goal solve13121 solve13126
theorem solve13119 : AffineWireTree.Solves t13119 goal := N13119.conclusion
theorem solve13118 : AffineWireTree.Solves t13118 goal := AffineWireTree.combine t13118 l13118 goal solve13119 solve13120
theorem solve13117 : AffineWireTree.Solves t13117 goal := N13117.conclusion
theorem solve13116 : AffineWireTree.Solves t13116 goal := AffineWireTree.combine t13116 l13116 goal solve13117 solve13118
theorem solve13115 : AffineWireTree.Solves t13115 goal := AffineWireTree.combine t13115 l13115 goal solve13116 solve13133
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
    have v13115 : Valid t13115 x := by
      refine push_valid 38 t13009 ⟨negLinear l13009, true⟩ x v13009 ?_
      change 0 < evalLinear (negLinear l13009) x
      rw [evalLinear_neg, e13009]
      exact neg_pos.mpr (hneg 6460 (by decide))
    exact solve13115 x (fun j => hw.nonneg _) (weights_mass w hw) v13115
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
