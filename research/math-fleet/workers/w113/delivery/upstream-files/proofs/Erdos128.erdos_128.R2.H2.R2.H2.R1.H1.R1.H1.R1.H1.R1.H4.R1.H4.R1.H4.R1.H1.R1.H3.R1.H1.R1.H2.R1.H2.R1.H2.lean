import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16283 := AffineClosure.positive t16282 l16282
def l16283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16284 := AffineClosure.positive t16283 l16283
def l16284 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16285 := AffineClosure.positive t16284 l16284
def l16285 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16305 := AffineClosure.negative t16285 l16285
def l16305 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t16306 := AffineClosure.positive t16305 l16305
def l16306 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16307 := AffineClosure.positive t16306 l16306
def l16307 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16395 := AffineClosure.negative t16307 l16307
def l16395 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t16396 := AffineClosure.positive t16395 l16395
def l16396 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16406 := AffineClosure.negative t16396 l16396
def l16406 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16407 := AffineClosure.positive t16406 l16406
def l16407 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t16408 := AffineClosure.positive t16407 l16407
def l16408 : Linear 13 := ![1,1,1,1,1,-1,1,-1,-1,1,-1,1,1]
def t16409 := AffineClosure.positive t16408 l16408
def l16409 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t16410 := AffineClosure.positive t16409 l16409
def l16410 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t16411 := AffineClosure.positive t16410 l16410
def l16411 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16412 := AffineClosure.positive t16411 l16411
def t16413 := AffineClosure.negative t16411 l16411
def t16414 := AffineClosure.negative t16410 l16410
def l16414 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16415 := AffineClosure.positive t16414 l16414
def l16415 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16416 := AffineClosure.positive t16415 l16415
def t16417 := AffineClosure.negative t16415 l16415
def l16417 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16418 := AffineClosure.positive t16417 l16417
def l16418 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16419 := AffineClosure.positive t16418 l16418
def t16420 := AffineClosure.negative t16418 l16418
def t16421 := AffineClosure.negative t16417 l16417
def t16422 := AffineClosure.negative t16414 l16414
def t16423 := AffineClosure.negative t16409 l16409
def l16423 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16424 := AffineClosure.positive t16423 l16423
def t16425 := AffineClosure.negative t16423 l16423
def l16425 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16426 := AffineClosure.positive t16425 l16425
def l16426 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16427 := AffineClosure.positive t16426 l16426
def t16428 := AffineClosure.negative t16426 l16426
def l16428 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16429 := AffineClosure.positive t16428 l16428
def l16429 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16430 := AffineClosure.positive t16429 l16429
def t16431 := AffineClosure.negative t16429 l16429
def t16432 := AffineClosure.negative t16428 l16428
def t16433 := AffineClosure.negative t16425 l16425
def l16433 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t16434 := AffineClosure.positive t16433 l16433
def t16435 := AffineClosure.negative t16433 l16433
def l16435 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16436 := AffineClosure.positive t16435 l16435
def l16436 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16437 := AffineClosure.positive t16436 l16436
def t16438 := AffineClosure.negative t16436 l16436
def t16439 := AffineClosure.negative t16435 l16435
def t16440 := AffineClosure.negative t16408 l16408
def l16440 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,-1,-1]
def t16441 := AffineClosure.positive t16440 l16440
def l16441 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16442 := AffineClosure.positive t16441 l16441
def l16442 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t16443 := AffineClosure.positive t16442 l16442
def t16444 := AffineClosure.negative t16442 l16442
def l16444 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t16445 := AffineClosure.positive t16444 l16444
def t16446 := AffineClosure.negative t16444 l16444
def l16446 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16447 := AffineClosure.positive t16446 l16446
def t16448 := AffineClosure.negative t16446 l16446
def t16449 := AffineClosure.negative t16441 l16441
def t16450 := AffineClosure.negative t16440 l16440
def l16450 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16451 := AffineClosure.positive t16450 l16450
def t16452 := AffineClosure.negative t16450 l16450
def t16453 := AffineClosure.negative t16407 l16407
def l16453 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t16454 := AffineClosure.positive t16453 l16453
def l16454 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t16455 := AffineClosure.positive t16454 l16454
def l16455 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t16456 := AffineClosure.positive t16455 l16455
def l16456 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16457 := AffineClosure.positive t16456 l16456
def t16458 := AffineClosure.negative t16456 l16456
def l16458 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16459 := AffineClosure.positive t16458 l16458
def t16460 := AffineClosure.negative t16458 l16458
def l16460 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16461 := AffineClosure.positive t16460 l16460
def t16462 := AffineClosure.negative t16460 l16460
def l16462 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16463 := AffineClosure.positive t16462 l16462
def t16464 := AffineClosure.negative t16462 l16462
def t16465 := AffineClosure.negative t16455 l16455
def l16465 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16466 := AffineClosure.positive t16465 l16465
def t16467 := AffineClosure.negative t16465 l16465
def l16467 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t16468 := AffineClosure.positive t16467 l16467
def t16469 := AffineClosure.negative t16467 l16467
def t16470 := AffineClosure.negative t16454 l16454
def t16471 := AffineClosure.negative t16453 l16453
def l16471 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16472 := AffineClosure.positive t16471 l16471
def t16473 := AffineClosure.negative t16471 l16471
def l16473 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16474 := AffineClosure.positive t16473 l16473
def t16475 := AffineClosure.negative t16473 l16473
def l16475 : Linear 13 := ![1,1,1,1,1,-1,-1,1,-1,-1,1,1,-1]
def t16476 := AffineClosure.positive t16475 l16475
def l16476 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16477 := AffineClosure.positive t16476 l16476
def t16478 := AffineClosure.negative t16476 l16476
def l16478 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t16479 := AffineClosure.positive t16478 l16478
def l16479 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t16480 := AffineClosure.positive t16479 l16479
def t16481 := AffineClosure.negative t16479 l16479
def t16482 := AffineClosure.negative t16478 l16478
def t16483 := AffineClosure.negative t16475 l16475
def t16484 := AffineClosure.negative t16406 l16406
def l16484 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16485 := AffineClosure.positive t16484 l16484
def l16485 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16486 := AffineClosure.positive t16485 l16485
def t16487 := AffineClosure.negative t16485 l16485
def l16487 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16488 := AffineClosure.positive t16487 l16487
def l16488 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t16489 := AffineClosure.positive t16488 l16488
def t16490 := AffineClosure.negative t16488 l16488
def t16491 := AffineClosure.negative t16487 l16487
def t16492 := AffineClosure.negative t16484 l16484
def l16492 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16493 := AffineClosure.positive t16492 l16492
def t16494 := AffineClosure.negative t16492 l16492
def l16494 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16495 := AffineClosure.positive t16494 l16494
def t16496 := AffineClosure.negative t16494 l16494
def l16496 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16497 := AffineClosure.positive t16496 l16496
def t16498 := AffineClosure.negative t16496 l16496
def l16498 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16499 := AffineClosure.positive t16498 l16498
def l16499 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16500 := AffineClosure.positive t16499 l16499
def t16501 := AffineClosure.negative t16499 l16499
def t16502 := AffineClosure.negative t16498 l16498
def l16502 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t16503 := AffineClosure.positive t16502 l16502
def l16503 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t16504 := AffineClosure.positive t16503 l16503
def l16504 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t16505 := AffineClosure.positive t16504 l16504
def l16505 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16506 := AffineClosure.positive t16505 l16505
def t16507 := AffineClosure.negative t16505 l16505
def t16508 := AffineClosure.negative t16504 l16504
def t16509 := AffineClosure.negative t16503 l16503
def t16510 := AffineClosure.negative t16502 l16502
def l16510 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16511 := AffineClosure.positive t16510 l16510
def t16512 := AffineClosure.negative t16510 l16510
end W113Vega13.C00

namespace W113Vega13.C00.N16412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x22a8718c85fc8b115fe1bda22,0x12011000011,[.raw 2 0x3df5ff5 31 0x13702019b4001cd38019b35012a0a210a1d0a1b141a0a165c11140f039a17]⟩,⟨2,0x545ae8f72d5c68c83ecb2d54,0x1120100111100,[.raw 2 0x17df55f 31 0x19400a3e053d3c3c193a50381e350a320f2f14230c200216100f5a1b013702]⟩,⟨2,0x1038a9f1c7276e4ed35416fe0,0x120100111100,[.raw 2 0x37df55f 29 0xf40053f053e053a0f380a350a330532052f14220e20060f3719012b02]⟩,⟨2,0xd4dd3d1eb6eaad67a4dd0212,0x110010001211,[.raw 2 0x35f7f75 39 0x1400204d83e03903c02ac3b0af8354b3203902c072a182704260a1d01a0195a1502e8110fd01b]⟩,⟨2,0x74e3fba09d52f4c85d966f96,0x110010001112,[.raw 2 0x35f7f57 21 0x14002053e053c053705360a350219021306121411]⟩,⟨2,0x852e2f670c5c835e00fad39e,0x1110010001112,[.raw 2 0x15f7f57 29 0x140013c013806143e0a3705360a350a310f2e052c0219021306122315]⟩,⟨2,0x419fc4ed46f7d8804131b00,0x110020001111,[.raw 2 0x35fff55 34 0x14002643e7d3801c8364b3502f73432317d2c07280b27022664243c191e1803f41b]⟩,⟨2,0x111b5d07dca8b149939381de6,0x120010001111,[.raw 2 0x37f7f55 29 0x14002143e0a3c4638193637351932142f5a2b01271e20101906106419]⟩,⟨2,0x1b4f1d656f1ff6648386e0cc,0x1001101110002,[.raw 2 0x1f5d5ff 21 0x53e053c053705360a350219021306121411014002]⟩,⟨2,0x75e159359e373afb7ad54394,0x1021101110000,[.raw 2 0x1f5d5ff 29 0x143e0a3c4638193637351932142f5a2b01271e20101906106419014002]⟩,⟨2,0x31faede20b4d7a3b2d6e140,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x240354462c5e98a6e88edd1a,0x1102101111000,[.raw 2 0x17dd57f 27 0x540143e323823340f2c0227142306200c120411020d5517013302]⟩,⟨2,0x51a600beaf5d04041e7baa32,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,0x4222a24c607f17f0d8e0494e,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020308]⟩,⟨2,0x4279a9d15938e3caf97f9ebe,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x19984e1f1df000ab18aed34a,0x1101021010011,[.raw 2 0x177ddf5 12 0x1380134012d060136020304]⟩,⟨2,0xae96c7b058caf5ad5c69b96e,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0xa1a7c168756b963e9eacb202,0x121001010011,[.raw 2 0x377ddf5 16 0x1380132012d06013c01380136020308]⟩,⟨2,0x9de60b56fe3ac3f45d6e8140,0x1121001010011,[.raw 2 0x177ddf5 14 0x13c02380132012d080136020304]⟩,⟨2,0x7802dee2287bb5de54cc0f4a,0x110100121100,[.raw 2 0x35df75f 29 0xf40053f053e053a0f380a350a330532052f14220e20060f3719013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16412.length) := [(0x79f15f946cfc19bacd482334,3,38),(0x39517ba54e39f9e359bafc24,13,56),(0x1bc918c268a5b27e4bce84954,13,61),(0x257d9f6b6e10297142b2606c4,14,50),(0x23d28d890b56f7fa57eacc30a,14,61),(0x340040d2de968f70ec27f2668,15,36),(0x1126c3f80481e3482a051f2fa,15,63),(0x1320e4d68839d83dd3c5610b6,16,46),(0x15df5104a97e881c5877f77e2,16,64),(0x1e34203d905ccca5bd534f7e,17,39),(0x2f6a92183b63744fdfc54cc60,17,56),(0x4ae0bdf79831d51e65a198972,17,63),(0x763acb29b1a9149184874d0,18,50),(0x9c1736acc1da2a6c46f728d4,18,56),(0x3929cd04040fa1ebc0619530,19,19),(0xdd309d53d6e2ed103a6157ec,19,44),(0x1dddc872d12a5045c4b5e8372,19,56),(0x12cf06edd678a5a062b7ee68,20,44),(0xf04ba0408f0a898b13886ca4,20,54),(0x1505bf46d401e11ea9175e3d8,20,64),(0x53436ceb2c882eb523b4800d4,22,36),(0x137b6a606944c69d4e3c1d9fc,22,54),(0x179d15f01ec0146584d632334,22,59),(0xace0b4a777d117ac369d70e2,22,64),(0x5ddc6b90d2908248906d58a4,23,35),(0x3b8ec3bb36ee476e09f3fc0c,24,24),(0x8b0c8a07049bd7477cc3fc8,24,63),(0x24bb404a49e253106fbcdab0,25,25),(0x122fc551871e1101335d5c17c,25,26),(0x6f6bec12acbf76386a7a3e7e,25,46),(0x44229664c88c01d6656600014,25,53),(0x2b7b382fa728f12492aca0694,25,56),(0x146e3b3f6842e2c7c62cb4470,26,56),(0x1ab7a7fcb7c78c47da66a4a0a,28,59),(0x4211b14dc494ff4bd19caa04,29,47),(0x15417589cb3c8c1748375f0c,29,50),(0x134adb60e6939472c6ecd4958,29,59),(0x1862a148824631f3f9064d8a8,30,46),(0xab65ae62446ae2a40d3cef50,30,53),(0x25d4220099a9e9a29e8b6030e,30,62),(0x17ca1d9ab722783d4aa7156a6,31,50),(0x2fd5f3247496fece59987bd6c,31,58),(0xa9479e8f94cf6cfa02151bba,32,62),(0x6812023e1a9951ebf8336d2e,33,44),(0x30333beafb0a2828273999bc,35,39),(0x1c4ab9609b05bb8604dd7008,36,40),(0x13c4c08757588f491a7728f90,36,41),(0x4750687bd927a72cb2d9dd8e,36,42),(0x123ad785fca3e59200862b3d,38,57),(0x25ecc2c40d73211be96b289e,38,62),(0x6ff7b444e12ae369cc21701,38,63),(0x21b2757843f94ebf1bf725d,39,39),(0x7ab91206596dfb535c101a62,39,53),(0x56627b71f9c0f0ba891588a5,39,55),(0x5bfb64fc2bdc222a5a0a264c,39,60),(0xcb963193bcfcbe1f15763ec,39,62),(0xa27a035bc71547277ca884,40,50),(0x1499285b1443b6a8535105f2,40,62),(0x4ee16d6470f4ead09c71f588,41,46),(0x7a959da9bbf5e0e2920f044f,41,50),(0xc6b74151da91606dec83092,41,56),(0x2b3a5118a047677a10c4fc9e,41,62),(0x1efcb651f6908bd46460cf7b,42,50),(0x211e9a91f2426df9bedf61c7,42,58),(0x9f71c01cc54393d8cc7a358,42,60),(0x50ffd0632f58008cfc48762,42,63),(0x10dc970588202c35da1b32751,44,53),(0x7896eff9150cb2edb49c74b1,44,58),(0x5b5b9d9bdbaaff796f5bf1b43,44,63),(0x38ab7d63e1db60d490a7d4365,49,50),(0x73f459cdb67da386814af98d,54,54),(0xdbe80de96d3e2357f19d837e,54,62)]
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
theorem conclusion : AffineWireTree.Solves t16412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16412

namespace W113Vega13.C00.N16413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,39935,0x1100102111100,[.raw 2 0x17df55f 12 0x13c0138012c020308013702]⟩,⟨2,64260,0x1001102111000,[.raw 2 0x1f5f57f 8 0x140020304012d02]⟩,⟨2,0x2ebf2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x14002012d020304]⟩,⟨2,31897,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013c0138012c020308]⟩,⟨2,0x28fbc,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,1957,0x1101001211011,[.raw 2 0x177dd75 14 0x13d01380137022402230a013602]⟩,⟨2,32067,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020140020304]⟩,⟨2,28005,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x26e03,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020308]⟩,⟨2,0x3a689,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013c02380132012d08]⟩,⟨2,31443,0x1001010101112,[.raw 2 0x1f77757 12 0x13c0138012e020308012f02]⟩,⟨2,12616,0x110210001111,[.raw 2 0x35f7f55 14 0x1380133012d022402030a014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16413.length) := [(1225,0,0),(2272,0,1),(2370,0,2),(2518,0,3),(2456,0,4),(2346,0,5),(2107,0,6),(2764,0,7),(2439,0,8),(2379,0,9),(2509,0,10),(2626,0,11),(2255,0,12),(1224,1,1),(2468,1,2),(2368,1,3),(2370,1,4),(2584,1,5),(2663,1,6),(2066,1,7),(2511,1,8),(2481,1,9),(2315,1,10),(2190,1,11),(2527,1,12),(948,2,2),(2367,2,3),(2120,2,4),(2213,2,5),(2293,2,6),(2748,2,7),(2612,2,8),(2503,2,9),(2775,2,10),(2994,2,11),(1665,2,12),(1189,3,3),(2425,3,4),(2220,3,5),(2281,3,6),(2639,3,7),(2439,3,8),(2441,3,9),(2544,3,10),(2639,3,11),(2228,3,12),(0x57461,3,15),(0x741a34,3,35),(0x9e810,3,51),(0x74d08,3,54),(0x19fa3c,3,56),(0x131c38,3,62),(1094,4,4),(2075,4,5),(1977,4,6),(3078,4,7),(2546,4,8),(2411,4,9),(2799,4,10),(3184,4,11),(1687,4,12),(1061,5,5),(2731,5,6),(2271,5,7),(2583,5,8),(2610,5,9),(2643,5,10),(3002,5,11),(1934,5,12),(1387,6,6),(2007,6,7),(2609,6,8),(2531,6,9),(2506,6,10),(2139,6,11),(2308,6,12),(1393,7,7),(2177,7,8),(2228,7,9),(2217,7,10),(2414,7,11),(2885,7,12),(1147,8,8),(2377,8,9),(2286,8,10),(2043,8,11),(2802,8,12),(1201,9,9),(2368,9,10),(2099,9,11),(2627,9,12),(1010,10,10),(1851,10,11),(3114,10,12),(506,11,11),(3695,11,12),(522,12,12),(0x8ca9e,12,56),(0x29c88,14,63),(0x1f613,15,36),(0x23ead,15,46),(0x1f1c1,16,60),(22050,17,63),(0x3b304,18,62),(0x37496,18,63),(0x129033,24,35),(0x3e638,24,63),(0x98d46,31,63),(0x23327,32,36),(96655,32,46),(21598,32,59),(0x4edc14,35,36),(47213,35,39),(0x2cf50b,35,46),(0x42e14,35,48),(0x13333f,35,53),(0x19856d,35,56),(0x8e127,35,57),(0xe2300,35,60),(0xd2e9a,35,64),(0xf954d,36,50),(0x683f1,36,51),(0x257908,36,53),(0x124482,36,54),(0x303315,36,62),(0x1adcd0,36,63),(7845,39,47),(37857,39,62),(21072,39,63),(36,40,63),(0x56d2a,44,46),(12714,44,47),(50011,44,50),(0x649e1,44,56),(0xa32b1,44,58),(0x1dfb2,44,62),(0xb3430,45,45),(0xb9d9e,45,51),(7323,45,58),(0x10df00,45,62),(0xa29ab,46,54),(0x9b9bd,46,56),(0x28db3,47,55),(0xa609e,47,59),(0x51857,50,60),(0x166bf7,51,57),(0x37b51,51,60),(0x27365,52,63),(0xbe982,53,56),(0x2139b,53,59),(0x5c608,54,60),(30688,55,60),(0x2a70e,55,62),(0x352f2,56,57),(0x18d65b,56,60),(0x14c53c,56,63),(68918,57,62),(63015,58,59),(0x481cf,58,62),(0x772ff,59,60),(0x7948e,59,61),(0xcda9f,59,63),(25599,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(229,![18,-19,5,13,26,-14,-36,40,-9,-11,-1,13,4]),(413,![7,-22,38,-15,13,-40,24,-22,14,14,-23,40,15]),(449,![6,-4,21,4,22,15,1,-12,-12,-7,-18,-39,40]),(3147,![0,29,40,-7,-26,-10,-5,14,-16,-9,13,-1,3]),(72819,![2,1,-2,2,1,-1,-3,4,-1,-1,0,2,0]),(395,![7,8,6,-5,3,-22,17,-24,-15,8,21,40,-10]),(977,![10,2,13,29,34,-9,27,-6,-19,5,-36,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t16413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16413

namespace W113Vega13.C00.N16416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9cfe77fa3049c35579055929e,0x12011000011,[.raw 2 0x3df5ff5 31 0x13702019b4101cd38019b35012a0a210a1d0a1b141a0a165c11140f039a17]⟩,⟨2,0x290ae5a2ecb294b5a6242b9ec,0x21011000011,[.raw 2 0x3f75ff5 31 0x1370219410a3e053d193a14381e350a320f2f14230c200216100f780c5a1b]⟩,⟨2,0x14b750fa26f1c1e80518306aa,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12b022d410a3e0a3a1938053619350f32052c28221820041d02180a0f641b]⟩,⟨2,0x90a9ffb927d465e8ade280ec,0x1120100111100,[.raw 2 0x17df55f 31 0x19410a3e053d193a14381e350a320f2f14230c200216100f780c5a1b013702]⟩,⟨2,0x1aee49ec670ca3baad34b872,0x110010001112,[.raw 2 0x35f7f57 35 0x1410201963f04d83e643c7d3604f135642e192c0c2a032701c8196e13028e120ac619]⟩,⟨2,0x126adf292197dbe37e6f8dd2e,0x1110010001112,[.raw 2 0x15f7f57 36 0x141020c04323f04a63e193601af3502de3103902e192c042a01273c191e13461205ee19]⟩,⟨2,0x814e2265110c35157676a90c8,0x120010001111,[.raw 2 0x37f7f55 38 0x1410203a93f02ac3e02933804bf3503a932642f0829112701b42001a01901a010320c06eb19]⟩,⟨2,0x40e9be1751ec126d78a7822ac,0x110010001211,[.raw 2 0x35f7f75 39 0x1410204d83e03903c02ac3b0af8354b3203902c072a182704260a1d01a0195a1502e8110fd01b]⟩,⟨2,0x3862e28336738a27bbfd8fa0a,0x120100111100,[.raw 2 0x37df55f 31 0x2d410a3e0a3a1938053619350f32052c28221820041d02180a0f641b012b02]⟩,⟨2,0x1480322614a8626791f9bbdb0,0x1001010210001,[.raw 2 0x1f77dfd 46 0x141013f013b01380135022402230e5f3e323c01fa3a0a3919320f2e692c0d2701be233821101f1c191a12039f1b]⟩,⟨2,0x6cacce44d5e92ee82efd1a69c,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020140013a012b06]⟩,⟨2,0x220633d15e1d297c467c16060,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,0x4714a5759a7a0f1d7c16c8038,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x131020c04014102]⟩,⟨2,0x3a91c47da88f9d09aad007c52,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x24b407afea6e3d2c6d2014b42,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x112edecc6900b8b96569dc24,0x1102101111000,[.raw 2 0x17dd57f 28 0x541053f143e053d50383c34142c0327142310201412018217013302]⟩,⟨2,0xce2f9597ab9137b12b0f46ce,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x1391560ae3df8301154e8e570,0x110101201100,[.raw 2 0x35ddf5f 14 0x13f013a012c0203080134022204]⟩,⟨2,0x1054442796ea81e8435b2f044,0x110101201110,[.raw 2 0x35ddf57 46 0x5f3e323c01fa3a0a3919320f2e692c0d2701be233821101f1c191a12039f1b0141013f013b01380135022402230e]⟩,⟨2,0x2e06621a294ba0c5005c066fc,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c020b060136020304]⟩,⟨2,0x109f2b1fd6b9208a04dc29692,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224020b06014002]⟩,⟨2,0x2001320ce3ddab8530d839b42,0x110100121100,[.raw 2 0x35df75f 31 0x2d410a3e0a3a1938053619350f32052c28221820041d02180a0f641b013402]⟩,⟨2,0x290efe3c0bf263cdd2a8a0f42,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x258adc7fce1b8e42a561c670,0x1110100121100,[.raw 2 0x15df75f 31 0x19410a3e053d193a14381e350a320f2f14230c200216100f780c5a1b013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16416.length) := [(0x11f6b7fd4320c052e77c048efc,13,61),(0x4e93de536ca596899b90504a2,14,52),(0x2b3a287da20ea7d1dfe252dbc,14,61),(0x21f53107d1cce7f1a058b043c8,15,36),(0xbc1a513809fa667705cd0327c,16,46),(0xe442515138033448e9cbc020,17,39),(0xbb45d98d20b14eccf7e9da516,17,44),(0x21e17f99ce3a8ee46af1febec0,17,56),(0x4e2f67efa58f2c5978ad25b10,18,25),(0x928e57391aa515dc4f141ca4,19,19),(0x70f10611837ea6f0cf08af39e,19,44),(0x20d561e6d4ec637a89db8cd78,19,50),(0x180317b165f3f98fd6390e6b0,19,56),(0x3f6da2a05bfbc293eed602658,20,44),(0x1e28cab5e5dd34fc12f85848ac,22,36),(0x1c0b9c95169845980ca8873da,22,59),(0x752ab02abb1bd7950fa18072c,22,63),(0x483eb762f8f7c711ae36c13dc,23,35),(0xb3932c70e66ff41b8a97bcffe,24,46),(0xab2368d1df0f2eacbbefdbfa,24,64),(0x27aaed324123b79ffb74c3faa,24,65),(0xa13931faea08f4770fbe3780,25,25),(0x12b313d7f2bf5e4601599d8a70,25,46),(0x1aa07af75b8ac713f70e5f701e,25,53),(0x876f28c4fab846d6857ec0068,25,56),(0x54455c51de736e2d337843aae,26,56),(0xddbf03964d8246982f39d818c,28,59),(0xa7d91a927629f7f1a1698440a,29,50),(0x80df39ed6e5038b5038807926,29,59),(0x24f2495fa30caace8acf68af4,30,58),(0x155fb58868532ea6966237e628,31,50),(0x17b9238fec264580879f52a8ae,31,58),(0x103582652ef5cec69c8ada634,32,36),(0x56c6ea014745c28172d2f4a,32,56),(0x135af4c9aa6f64600e2a70a7e,32,62),(0x18323946aed4c7ae1e17863348,33,44),(0x3eefa056afe4e68f4758af3a,35,42),(0xebe6b2f39e299bd3e9413d6e,36,40),(0x4a51661d246576683656d8c7a,36,41),(0xbea17abc0864188258991a37,38,46),(0x4a5e3e2178cbc5f5f71a54c3,38,58),(0xcf8ba856593d12064c89ce1b,38,59),(0x2e67a031f9dc037b8ec486131,38,62),(0x16d3343e7241fa4daaa5f444a,38,65),(0x267f52ca6bedab03ff474163,39,39),(0x155e35c7f5673d1fd177992a,39,44),(0x147c4fa63eee2b2cb77437feb,39,46),(0xc3fb28c15b9ab561ade2c1ec,39,50),(0x31a9f0ca07b48549a8c68abd9,39,53),(0x1ed77cc084d1da90bddbfa319,39,60),(0x1cb9a8fc6067aee73412baab6,39,62),(0x674fb7ad29f722a061ae2ead,39,63),(0xe6a04684458052f1db6d9e43,40,58),(0x42a1e86da9d9283c29ad9143,40,62),(0xdf55907edf0a3b344d873297,41,50),(0x79a5eea60fdcc281842b566a,41,63),(0x1c036964de41d1ace471576e3,42,50),(0xad08f961cc6824abdde98bf5,42,56),(0x14b34deaaec9369088a14b55a,42,58),(0x17ad982315f3a73d1c61e8f3,42,60),(0x163cba4920dc567d138c09715,42,65),(0x76c048fe4bb9fddeb0a3d1899,43,63),(0x12fc397b4d3c4b8f24e235f078,44,53),(0xd1efd34c0b99c0497bea5468b,44,58),(0x53a8ab12c881fe340258b84de,49,50),(0x959bf682d04c7ac74b7852c6,55,55),(0x938185fff6a26c0ea63b3bac5,55,63),(0x5ef9a98f82cf7e5e0a7a37231,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16416

namespace W113Vega13.C00.N16419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23d86,0x21011000011,[.raw 2 0x3f75ff5 14 0x137020140013c013a0138012f0a]⟩,⟨2,50811,0x11012000011,[.raw 2 0x3d77ff5 14 0x137020142013c013a0138012c0a]⟩,⟨2,27331,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x19fde,0x1001010210001,[.raw 2 0x1f77dfd 34 0x14302693e0a3d283c01fa3a19320f2e692c0d2701be233421141f20191612039f1b]⟩,⟨2,0x1d19c,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020140013a013406]⟩,⟨2,6166,0x1001010121100,[.raw 2 0x1f7775f 10 0x14002013a0134012f06]⟩,⟨2,58555,0x1001010121110,[.raw 2 0x1f77757 10 0x140013a013406012f02]⟩,⟨2,0x31fa4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x141020142013a012d06]⟩,⟨2,27355,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1420141013a06012d02]⟩,⟨2,28719,0x1001010101112,[.raw 2 0x1f77757 14 0x142013c013a0138012e0a012f02]⟩,⟨2,6868,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d020142013a013506]⟩,⟨2,322,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201420141013a06]⟩,⟨2,92312,0x20110101100,[.raw 2 0x3fd775f 16 0x142013a013606013c01380132020b08]⟩,⟨2,21308,0x10120101100,[.raw 2 0x3ddf75f 12 0x142013a0136060134020b04]⟩,⟨2,51915,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,51149,0x110101201110,[.raw 2 0x35ddf57 34 0x693e0a3d283c01fa3a19320f2e692c0d2701be233421141f20191612039f1b014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16419.length) := [(4316,0,0),(7398,0,1),(6873,0,2),(6684,0,3),(8112,0,4),(7998,0,5),(7082,0,6),(7190,0,7),(8728,0,8),(7792,0,9),(8282,0,10),(7800,0,11),(7064,0,12),(3740,1,1),(7845,1,2),(8492,1,3),(7048,1,4),(7722,1,5),(7486,1,6),(8942,1,7),(7206,1,8),(8362,1,9),(8016,1,10),(7942,1,11),(7824,1,12),(3978,2,2),(8495,2,3),(6897,2,4),(8187,2,5),(6867,2,6),(9451,2,7),(7477,2,8),(9263,2,9),(6969,2,10),(7599,2,11),(7607,2,12),(3301,3,3),(7354,3,4),(8270,3,5),(8724,3,6),(7534,3,7),(7908,3,8),(8084,3,9),(7560,3,10),(7778,3,11),(9022,3,12),(0x9a37f,3,44),(0x43745,3,64),(3951,4,4),(7270,4,5),(8910,4,6),(6850,4,7),(8030,4,8),(7272,4,9),(9494,4,10),(8236,4,11),(7292,4,12),(4111,5,5),(6628,5,6),(8942,5,7),(7501,5,8),(8065,5,9),(7464,5,10),(7252,5,11),(7932,5,12),(5385,6,6),(6028,6,7),(8012,6,8),(7506,6,9),(8752,6,10),(8502,6,11),(6848,6,12),(4961,7,7),(7104,7,8),(8804,7,9),(5860,7,10),(7942,7,11),(9154,7,12),(4048,8,8),(6989,8,9),(8730,8,10),(7296,8,11),(7528,8,12),(3820,9,9),(7150,9,10),(7824,9,11),(8916,9,12),(4010,10,10),(7986,10,11),(7526,10,12),(4857,11,11),(7690,11,12),(0x32d96,11,58),(4016,12,12),(0xf8615,12,56),(0x3df83,14,59),(45797,16,46),(0x6061e,16,58),(12405,16,66),(54826,30,58),(0x1c191,32,58),(0x18875,35,35),(0x4ee6d3,35,36),(23648,35,39),(20291,35,44),(0x16af29,35,46),(0x3d62ae,35,53),(0x2cae6d,35,56),(0xbb2c4,35,58),(0x4c683,35,60),(0x12f0cc,35,63),(0x27064e,35,66),(0x35543,36,36),(0x2a3f1,36,51),(0x34b2fc,36,53),(0x160198,36,62),(0x154aac,36,64),(0x84279,36,67),(4843,39,50),(13490,39,58),(0x40cb3,44,50),(89809,44,55),(0xd53d2,44,58),(0x4a8c1,44,60),(0x72fe7,44,61),(0x1fe6a,44,63),(0x34e4e,45,50),(0x1f1a0,45,51),(0x978fd,45,58),(61887,46,51),(0xab09a,46,56),(0xf0e26,46,59),(0x1231c8,46,64),(0x2c68f,50,61),(0x495d4,50,63),(0xeb4aa,51,60),(0x785a0,51,61),(0x31ae8,51,63),(83717,52,56),(0xe9aa2,53,56),(1007,53,61),(0x19b83,53,63),(0x190f3,53,66),(0x649b1,54,58),(0xa6b32,56,60),(0x4c0d2,56,61),(0x520f3,56,65),(0x54852,56,66),(0x4f6bc,57,58),(0xc4c51,58,59),(0x2ccf5,58,66),(0x58958,59,61),(0x4d4dd,59,63),(0x35aa6,60,64),(0x22d36,61,64),(9286,63,64),(0x2bc3e,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(491,![38,-8,-8,2,7,-5,-40,16,-6,-13,11,22,1]),(270,![14,26,30,10,25,-5,9,-17,-5,-27,-17,5,40]),(18312,![0,4,-1,-3,0,-1,-1,-1,1,2,0,1,0]),(552,![7,-3,0,-10,-5,14,-20,-8,15,-7,5,-40,13]),(392,![21,-12,-20,-2,23,-17,21,-40,22,-15,16,-1,-23]),(1335,![25,-15,-8,40,6,-18,-17,18,-15,-9,12,14,-14]),(969,![0,3,20,-2,-25,16,-40,37,-3,22,-30,-14,-2]),(1826,![6,-21,-22,-24,-10,9,-6,0,8,4,13,-7,-40]),(585,![12,-17,22,-24,-36,2,3,15,-24,-28,40,-4,28])]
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
theorem conclusion : AffineWireTree.Solves t16419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16419

namespace W113Vega13.C00.N16420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xdfea62a247d08a5e3ea50c,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014302]⟩,⟨2,0x1c8b837408930e8c7c766e,0x1001010112001,[.raw 2 0x1f775fd 8 0x142022204014302]⟩,⟨2,0xc04c4cc05d2c96d356734,0x1001012110001,[.raw 2 0x1f775fd 32 0xa420a40463f05360a2f0a2e3c2c02280a23141a22190612040f019b1b014302]⟩,⟨2,0x119a25bf9eefbcabe4cbe2,0x1021010110001,[.raw 2 0x1f775fd 34 0x234001a53f193519335f32462f0228039022181a18190418300f0e0d029d1b014302]⟩,⟨2,0x35cd5f685d6c5905a49c42,0x110102001110,[.raw 2 0x35dff57 32 0x143020a420a40463f05360a2f0a2e3c2c02280a23141a22190612040f019b1b]⟩,⟨2,0xa6e351e59e5259fa5fd80a,0x110201001110,[.raw 2 0x35fdf57 25 0x143021e3f1e3805341e2f1e2e01293c240a220a1a0c183c15]⟩,⟨2,0xfefe0326cd7767dc40b48,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020140013a013406]⟩,⟨2,0xcc1da8cb0847616a343cf0,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a430f400538053305320a2b14230216041404101e15]⟩,⟨2,0x49cb963dadb56f8a760da6,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020f430a420541053c0f380534142e0a240218041404101917]⟩,⟨2,0xdcd8f39e651e92267eda0e,0x110101000211,[.raw 2 0x35ddff5 14 0x143013c0138012f012e0a014002]⟩,⟨2,0x3c34890692c5ff3ca563fe,0x110101000112,[.raw 2 0x35ddfd7 16 0x143013c0138012f012e0a0142022204]⟩,⟨2,0x7a4d98d3522920335985a,0x102101110000,[.raw 2 0x37dd5ff 10 0x131020142013a013006]⟩,⟨2,0x4fbec9b81f34cd0bfb9a64,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x141020142013a01330224020b0a]⟩,⟨2,0x1dfdfaee2d194600d50088,0x2101111000,[.raw 2 0x3fdd57f 25 0x24301420141013e013b02380136012e022302130130020b04]⟩,⟨2,0xa7e87cd90750629d35710,0x102101111000,[.raw 2 0x37dd57f 30 0x284323421e3e1e395f3805365f311e2e012746230a200c1f019b19013002]⟩,⟨2,0x1ea09fa27909ac92c910d8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x142013a013506012d02]⟩,⟨2,0x2a7c8ec31b5ceaa4379c44,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1420141013a06012d02]⟩,⟨2,0x12179ccbbb83719e53a442,0x1001010111200,[.raw 2 0x1f7757f 14 0x140020143013c0138012f012e0a]⟩,⟨2,0x8f0c8e41c9ff77dc267778,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x58cbcf0613e0ae2c11c5d4,0x10120101100,[.raw 2 0x3ddf75f 12 0x142013a0136060134020b04]⟩,⟨2,0x80c8f0c6bd53ce22e7ea,0x10110201100,[.raw 2 0x3dd7f5f 22 0x142013a0136060143013c02380134012f012e02230e]⟩,⟨2,0xced067937ca7e602e2a22a,0x120100111100,[.raw 2 0x37df55f 10 0x140013a012f06012b02]⟩,⟨2,0x455afebde192a530d0bada,0x112011000011,[.raw 2 0x35f5ff5 12 0x137020b040142013a013506]⟩,⟨2,0x5015ccef589b36c0afc094,0x110120101100,[.raw 2 0x35df75f 12 0x142013a0136020b08013402]⟩,⟨2,0x574392b444db570e072c10,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1400224040137020b04]⟩,⟨2,0x3249d30edf2df41b914c84,0x1001011020011,[.raw 2 0x1f75ff5 10 0x134020140013a012f06]⟩,⟨2,0xb1e8eb722cf65a71936e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020142013a012c06]⟩,⟨2,0x1466b6d5de7614b5143a32,0x1120110101100,[.raw 2 0x17d775f 16 0x142013c013a01380136020b0c013202]⟩,⟨2,0xd472b13c080931e5208f8,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040140022404]⟩,⟨2,0x6c17a1150719cdca6691fa,0x1001010100211,[.raw 2 0x1f777f5 14 0x13c0138012e0601430140012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16420.length) := [(0x4ad029b04bb4b45cc9ea7c,13,14),(0x12fd428c6094a826cbe2bc,13,18),(0x5fe6cd358c4f464971b5ba,13,61),(0x11aa1442f14b082d1991e36,13,63),(0x74bb257836f7e277a5c680,14,14),(0x41a13fc1b669162e630728,16,18),(0x5ba5ca5c2b035280288920,16,31),(0x4eedca316a0904390a3a6e,16,61),(0x8ecbf754f2f591d0ce5d64,17,56),(0x1470d951b6acd9b0117c98,17,58),(0xa2d0fa130f4986e4d35e1a,19,44),(0x14be6ec9bbb85eefbc846cc,22,45),(0x687f9284a61c19804634b6,22,60),(0x376ee5e71a7f5876d4da4c,22,64),(0x15176d2c92bbb3debabb0ec,22,66),(0x77aff60d238130efe3f2fc,23,54),(0xd094ab956afb021684fe3e,23,56),(0x3e1b48ab441114d5ec6f5d0,24,35),(0xe6d5af231db6fb1ab6610,24,46),(0x2929bc54d4f9d631f3dbb5e,24,54),(0x1fcf7242a6ce2b074dd992,24,58),(0x4a44e5fb23b4b22d271d2a,25,50),(0x30f600d4de258d75c367fe,25,53),(0x6ceb6a46a09d923b813a7a,25,56),(0x54928d381216446ea5564,26,26),(0x24619adee381ef62e730518,26,35),(0x372a60e01ec6ccdb6e22da,26,46),(0x8e0869f8105439c996c03e,26,48),(0x5307319a1b682397dc9b97e,26,56),(0xac85f2c80a039554885984,27,35),(0x11fa995fff12a5ba03547e8,29,44),(0xb19f00c3f3536a1e281b0,29,59),(0x14820bb2b82ad234d885928,29,66),(0x5bd9911209977ca7e24850,30,56),(0xd734b5d07ddcea08b35364,31,47),(0x2c855c2374d21697fd0fea,31,58),(0x300ab2d9066814db255914c,33,47),(0x33e21708d4f2344c95434,33,60),(0xdb874d697081966a0903e,35,38),(0xc2c88021d52f326aa34d80,35,41),(0x2a636ea0b7c1523bc3e0,35,42),(0x13b406c855c93bcca45502a,36,38),(0x47133bf4264117f97535a7,38,46),(0xd99444fc0a82a9b6d9a760,38,56),(0x3c70617ea4c225acf18d5f,39,51),(0xed10ce86529f38eeefa35,39,54),(0x40cf16701ef8091bd094d1,39,63),(0x883e9588cad8cbd49a47bf,39,67),(0x2633564c7cb2b3240d5d8f,40,47),(0x13e6b6eaafeed55daef39b,40,51),(0x28c845f82e6c1a6a869ebf,40,63),(0x697feeda014232f62a744,41,47),(0x1ebe384923af8a502ae966,41,56),(0x28f1d3ddbe6ccca586dbe3,42,51),(0x159b7429f48cdbc9e62289,42,67),(0x718715e1bcbdf64a5ea901,46,46),(0x71bbff71020103f867ea38,49,59),(0xb73b4ea0ba32f472e56e02,54,54),(0x283ea57be121efb298de033,55,63),(0x999faf776f3db25e0362ea,61,61),(0xf146340d6ab40824a4f55,62,62),(0x3b625be632e83a618ea7c95,65,65)]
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
theorem conclusion : AffineWireTree.Solves t16420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16420

namespace W113Vega13.C00.N16421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,65167,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,38272,0x1001010121110,[.raw 2 0x1f77757 8 0x140020104012f02]⟩,⟨2,0x20279,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x14102012d020304]⟩,⟨2,88612,0x1001102111000,[.raw 2 0x1f5f57f 8 0x141020304012d02]⟩,⟨2,0x2e582,0x21011000011,[.raw 2 0x3f75ff5 12 0x137020140013a012f020c08]⟩,⟨2,55338,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,8266,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x2336d,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020140020104]⟩,⟨2,19226,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,68394,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013f013a012c020308]⟩,⟨2,15016,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,42431,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2046d,0x10110201100,[.raw 2 0x3dd7f5f 20 0x1360203040142013f013d013b0138022402230e]⟩,⟨2,1304,0x110101201100,[.raw 2 0x35ddf5f 14 0x13f013a012c0203080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16421.length) := [(4014,0,0),(8791,0,1),(8770,0,2),(8318,0,3),(8436,0,4),(8749,0,5),(9582,0,6),(7587,0,7),(8790,0,8),(8532,0,9),(8157,0,10),(7916,0,11),(8515,0,12),(0x19516d,0,35),(4064,1,1),(8141,1,2),(8193,1,3),(8579,1,4),(8293,1,5),(8049,1,6),(8876,1,7),(8394,1,8),(8697,1,9),(8744,1,10),(8947,1,11),(8220,1,12),(3870,2,2),(8546,2,3),(8256,2,4),(8259,2,5),(7618,2,6),(9435,2,7),(8334,2,8),(8730,2,9),(9103,2,10),(8912,2,11),(8283,2,12),(20075,2,35),(4214,3,3),(8612,3,4),(8922,3,5),(9218,3,6),(7925,3,7),(8783,3,8),(8100,3,9),(8351,3,10),(7436,3,11),(8801,3,12),(0x57bae4,3,35),(0x3505f,3,53),(42926,3,56),(37411,3,62),(0x1e2a33,3,64),(4321,4,4),(8574,4,5),(9140,4,6),(8123,4,7),(8629,4,8),(8192,4,9),(8571,4,10),(8702,4,11),(8073,4,12),(4207,5,5),(8044,5,6),(8901,5,7),(8411,5,8),(8268,5,9),(8809,5,10),(8932,5,11),(8319,5,12),(3649,6,6),(9947,6,7),(8199,6,8),(7528,6,9),(9113,6,10),(10080,6,11),(7823,6,12),(3412,7,7),(8842,7,8),(9155,7,9),(7906,7,10),(7217,7,11),(8846,7,12),(4194,8,8),(8207,8,9),(8716,8,10),(8913,8,11),(8283,8,12),(4636,9,9),(8427,9,10),(8658,9,11),(8970,9,12),(3981,10,10),(7559,10,11),(9092,10,12),(3630,11,11),(8989,11,12),(0xd1056,11,60),(4087,12,12),(0x8e1e2,12,35),(0x309caf,12,36),(0x1061a0,12,60),(0x56f98,16,46),(0x25b95,18,66),(0x1f762,24,35),(0xa959a,35,36),(0x14d8c6,35,46),(0x417fa,35,48),(0x33d8d6,35,53),(0x3763d8,35,56),(0xc4e28,35,61),(0x2145e6,35,63),(0x4c7f8,35,64),(0x30030,36,47),(0x65446,36,48),(0x2776af,36,50),(0x1f6de,36,53),(0x40e112,36,56),(0x26c0cc,36,62),(0x397a3b,36,64),(0x2308ea,36,66),(2673,39,62),(74232,44,59),(88136,44,60),(0x277cd,44,61),(0x910e1,44,66),(0x1c039,45,47),(0x3a2bb,45,51),(0x82982,45,62),(0x4f735,45,66),(0x10f5a6,46,52),(0x3af62,46,56),(0x10e8f8,46,59),(0x7f077,46,64),(26102,46,66),(0x286d3,47,63),(78661,49,59),(0x25410,50,57),(69404,50,59),(0x123ea0,50,63),(0x17b012,52,56),(0x2c471,52,63),(0x27d25,55,62),(0xb6b65,55,66),(50881,56,57),(0xcbd75,56,61),(0x59589,56,63),(0xfb067,56,65),(0x3470f,57,62),(0x18d5a,57,66),(52780,58,66),(0x6793e,59,59),(0x1874be,59,61),(0xdb247,59,63),(0xfb314,59,66),(0x58909,60,60),(0x193a0,60,64),(0x3fb4d,61,61),(0x1e20f,62,63),(0x305b3,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(271,![28,-19,-7,-1,16,-9,-40,33,-9,-13,7,23,0]),(425,![3,12,40,6,26,-1,-5,4,-1,-15,-35,-15,32]),(20001,![1,-1,-2,2,0,-1,-4,4,-1,0,2,4,-2]),(478,![15,-5,-22,24,-3,-14,-35,37,-10,-4,24,40,-19]),(787,![3,40,18,18,10,1,-11,17,1,-21,-25,5,29]),(1348,![9,-7,-13,17,22,6,25,-10,9,-40,0,6,-15]),(62,![7,21,-11,-40,20,-12,12,-3,0,12,-22,37,-13]),(106,![6,-8,-40,-25,9,6,-4,32,6,-10,-7,-27,19])]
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
theorem conclusion : AffineWireTree.Solves t16421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16421

namespace W113Vega13.C00.N16422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4f8a1855602be0772626,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x20d2e617aaaff68930a8,0x112011000011,[.raw 2 0x35f5ff5 12 0x1380137012d060135020304]⟩,⟨2,0x64a2315738e4b6be5690,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1340201380136012d020308]⟩,⟨2,0x4f971b9800782b982a6,0x1021010011,[.raw 2 0x3f7ddf5 14 0x13b02013c02380136012d02030a]⟩,⟨2,0x173fa73657ee9573796e,0x121001010011,[.raw 2 0x377ddf5 16 0x1380132012d06013c01380136020308]⟩,⟨2,0x31afa7bcbbe94c933a3a,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020308]⟩,⟨2,0x350a8b693eb2814a8b80,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x213510ebaac2b86f4442,0x21001010011,[.raw 2 0x3f7ddf5 14 0x13202013c02380136012d02030a]⟩,⟨2,0x9416940a08019d005de0,0x110201000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x84c498a60aee1f91ff6,0x110201001011,[.raw 2 0x35fdf75 31 0x1400203040f36283514340f2e0f2c01290a24041b1e18080f060e040d6e19]⟩,⟨2,0x4c89b752988a78cdbec,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x19e0e7d1ed346d84c5ce,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x2bede269c45eaa1562de,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13502030401380137012d06]⟩,⟨2,0xf31f5e56c90eb7b85b2,0x1001210111000,[.raw 2 0x1f7757f 25 0x53f053e053b05390f38053602190418041014130140020204]⟩,⟨2,0x1bf471db3c6cd321b632,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1f30509b88bb31504200,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x44087925f1065cfb2f1c,0x1001010100112,[.raw 2 0x1f777d7 14 0x13c0138012e06013e0138012d06]⟩,⟨2,0x10fb5a9c787daca9b3a2,0x110021000111,[.raw 2 0x35fdfd5 23 0x12d02053f053e053b05390f3805360219041804101413]⟩,⟨2,0x7147e726961b554d3f4,0x1012011011,[.raw 2 0x3f77d75 14 0x13902013f013c013a0138012c0a]⟩,⟨2,0x2b407f02dbd6c4758e2,0x1001011210001,[.raw 2 0x1f75dfd 23 0x233f053b05381e2c01280a240a230c1a0a193c13013a02]⟩,⟨2,0x1100019a0e77d297492c,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0x885a59391729a3471a8,0x120110101100,[.raw 2 0x37d775f 16 0x1380136012d020308013c0138013206]⟩,⟨2,0xf674a5c59fbf89cc816,0x110101200100,[.raw 2 0x35ddfdf 29 0x13f013a012c060540053f053e0a390a380a340a231422061a04101915]⟩,⟨2,0x97f0493a9bdd06243dc,0x110101201100,[.raw 2 0x35ddf5f 14 0x13f013a012c0203080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16422.length) := [(0x7488b5fcd9cf13ec5060,13,47),(0x2378de1b8e5042215bb8,13,56),(0x6057d59056b9a8f29622,13,61),(0xaa1e93e8e9df716c26c4,13,63),(0x119ba74ce31fe8d1cfff4,13,64),(0x47564427e9d7e346a862,14,59),(0x2a386972cef9edfaa254,15,26),(0x81034700cbcd5be07c14,15,56),(0xd4c40378cb5e2d1f3198,15,63),(0x36e8b3fb10be8c6cd4e4,16,31),(0x4810260b2d46e9c7f16e,16,46),(0x9393e8ddb72b3566a264,16,48),(0x24b237d6a8e1535f16a4,16,61),(0x5fd9c06781907dd772c4,16,63),(0x3269ec381d5bc277524,17,32),(0x6709366aa437e9eb15e6,17,44),(0x802878c228d78b9dc5c8,17,50),(0x7bf06577a76b13fd00b0,20,63),(0x4c7009a426175d8585e0,21,64),(0x14dcf775928bb20c0934,22,36),(0x82d85554ce8871600bc6,22,45),(0x9d997100c6b7a68e68e,22,64),(0x6d142f7d598f7be1abf8,24,24),(0x17ad80fa5377e92d2dba,24,56),(0x12415b18080e8f610a456,25,50),(0x6d5fc3efca23d0d252b4,25,61),(0x231d67a4b5dd6c0141ea4,26,35),(0x986676849d765f5478fc,26,47),(0x1f12b6193055a8cbb2e8,28,59),(0x3f3660dc646feb82838c,28,64),(0xb2196932ca57d3dda92a,29,59),(0x32ede7c5ff9693187c6e,30,64),(0x121fc0a4a7ba23377df5c,31,35),(0x2138e826802f6b7a070,31,56),(0xfdbaabddad8c32b75c6,32,57),(0x55bb96388a722c9a9490,32,61),(0x72a0f2a383acdc8540ba,32,62),(0x2228d046149747a28952,32,64),(0xb79e8a905ea2455d4a,33,56),(0x235dcc76017b8d374b96a,33,64),(0x4425ff6d8cd2e79ca310,35,42),(0x9646f96c1f574e38d07,38,56),(0x41b050941e811addaf8,38,62),(0x15bc722ddc84477c019,39,44),(0x63110202dd8b6adf4de,39,50),(0x184f53919c8bab133db2,39,53),(0x139a34925152c3683dec,39,58),(0x39c96cfaf0f90ef9dea,39,61),(0x2db4f44adcec918dd3,39,62),(0x18298fc58546c68f3ee,40,51),(0x45833a6488728075e2c,40,56),(0x3e821bd2e1ba1156e4a,40,62),(0x10cdef59621324b4619a,40,64),(0x7ad6d09457d9a141c97,41,56),(0x2c937699bfd5a87e268,41,64),(0x1e79df6631573f143d00,42,64),(0x1954240953b3e5adcde58,44,53),(0x541320d45107ee1fed54,44,61),(0xabb040eb32d710774f,45,48),(0x1e67327ac182e7637cbc,45,51),(0x16aed0e872027de5eb87e,50,57),(0x20d057d03648ca129ac1c,50,63),(0x75015145e3eb4f266917,53,59),(0x708e482a24b875d0a089,54,54),(0x1194adc9beeed76974b1a,56,57),(0x1d208270a2e0e6d72a289,59,63),(0x15d07c41915ea2bf9016e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16422

namespace W113Vega13.C00.N16424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x879d5310cd47506d6d36796,0x11021000011,[.raw 2 0x3d7dff5 32 0x1370201e13f193e7d3864347d2c0128042602de240196233c1801c80c029317]⟩,⟨2,0x18705e89755ece3098c8c540,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0xc89cef84a5a2339cb3eeddc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf3fa1eaee8cd83b8e9cb416,0x21011000011,[.raw 2 0x3f75ff5 29 0x13702143f053a0f380f350a32052f0a240a220c200216060f500c3219]⟩,⟨2,0x1ee8ea043127da5e06fb2e26,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3f053a0a38053605350532052f0620021a020f1915]⟩,⟨2,0x615a05fa8a9c5fdb589851fa,0x12011000011,[.raw 2 0x3df5ff5 31 0x13702019b3f01cd38019b35012a0a210a1d0a1b141a0a165c11140f039a17]⟩,⟨2,0x19582cc6c2e9e2cf33566ee2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7dab53d47dcad561a623166,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013702]⟩,⟨2,0x1e697ecb28c4868581a7ee92,0x110010001112,[.raw 2 0x35f7f57 21 0x13f02053c053705360a3505320a24021908121411]⟩,⟨2,0x18a48415756acb58d5ee7d5a,0x110010001211,[.raw 2 0x35f7f75 21 0x13f02053c053705360a3505320a24021908111411]⟩,⟨2,0x7a5ec9665266975ee62d0028,0x120010001111,[.raw 2 0x37f7f55 21 0x13f020f3805360a350532192b0a24082002191411]⟩,⟨2,0x177ad2922244c9bd920c7148,0x20110101100,[.raw 2 0x3fd775f 37 0x1360203044b3f4b3e3c3d053a503801eb32019b2f032750230813020e1a0d03d60c02c01b]⟩,⟨2,0x393e9ddce8bbc380545e8bd8,0x1020110101100,[.raw 2 0x1fd775f 34 0x136020c020306323f193e143d193864321931322f01271e23021d0213080d018219]⟩,⟨2,0x1f57a8ed1b245a0d2a426c3c,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,0x5a91c4393d4c580632e087c0,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013e01360132020c04030a]⟩,⟨2,0x2f160cf33429e46a5c02ae72,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x131020c04013f02]⟩,⟨2,0x7705e3cac8a562de4ea81d8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xda68d978421322f7f35ad06,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x10b7d51b35a8f816b249b2ca,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013e01370135022404030a]⟩,⟨2,0x855a8b35e7caa5cdbe08520,0x1001210101110,[.raw 2 0x1f77757 14 0x13e01370135022404030a012f02]⟩,⟨2,0x22abecdcf31c00788d94f11a,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0x143f9adb4ce9c61f5fc10c20,0x121001010011,[.raw 2 0x377ddf5 34 0x323f193e143d193864321931322f01271e23021d0213080d0182190136020c020306]⟩,⟨2,0xb88234280ac60c21f00a58e,0x110100121100,[.raw 2 0x35df75f 25 0xa3f053a0a38053605350532052f0620021a020f1915013402]⟩,⟨2,0xa070a9e2f0c757e419e4828,0x1021101110000,[.raw 2 0x1f5d5ff 21 0xf3805360a350532192b0a24082002191411013f02]⟩,⟨2,0x48887150e5c69b3160fc82,0x1110100121100,[.raw 2 0x15df75f 29 0x143f053a0f380f350a32052f0a240a220c200216060f500c3219013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16424.length) := [(0x6e5326c5a758445fbdecc7aa,3,38),(0x6f0cefc6b2c8ebfa4c55fa0,3,39),(0x8a4c91c2b08f68323a97db92,13,48),(0xa513f0f7365482987b00119a,13,60),(0x2307c965107175575f12fa32,14,50),(0x1c0ead547d2e63caf5d80314,14,63),(0xa2b799df58c5c7aea7b39cf4,15,36),(0x74a53bc5f6b8b04af0a1f6a6,15,46),(0x2a6129f540264922322105ee,15,63),(0xb2c42224578e8933ff5d210,16,18),(0x3c7f1760ad08cf700469afb4,16,46),(0xad7c6635445c586b1b27e38,17,39),(0x1a5ab7a3302d6e9578432d4a,17,44),(0xfafff55cc42fbd701c1a2f6c,17,56),(0x1c017fed9a8a57f2c4207e02,17,58),(0x2306d1c140df437c9a0960a8,18,25),(0x12d9172c3e61addf9101f1e2,18,56),(0x1c1fa82b29c845e7426c77ce,18,62),(0x1377904c852823ca11b750c,19,44),(0x7cd580033a764917e62c496c,19,56),(0x945e33c29aa6893e7119ee30,20,36),(0x285b89793c61a09c2232f90a0,22,36),(0x6b066cdf4c86ee5d698d7b56,22,54),(0x299d0e338ca8c76f1f75cc16,22,63),(0x1329da11fff5c220794f81690,23,35),(0x81bae81a6a1389849fa603c,24,24),(0x31d51929ae929a7df55cbe10,24,54),(0x1a2facda83b9eb1aead4d840,25,26),(0x821728e8cab31e15d80b6ec4,25,46),(0x131eb86f2b26cb45076d1eda4,25,53),(0x45dbd2c87e06ea8a632de5a,26,56),(0xa548e804a6ba279d6a928db0,26,59),(0x52d82ac224b7f94be98efea4,26,62),(0xdaabf0d09797ba515e3aaf02,27,50),(0x90003c6c69a59b702231b048,28,59),(0x3d5b7d793bd269928f819902,29,44),(0xec17285c126c9218f25debda,29,59),(0x2b8d16713d4bc0a7575ff18a,30,53),(0x9c07ae287073728e0725dbde,31,50),(0xf3e726b8152b4980d90d4a1e,31,58),(0xbf2506ef67adc4cfc0b42a18,32,36),(0x818a68eb3963456977acdf78,33,36),(0x17a238ddb913be785c9e3badc,33,44),(0xa82939c9a9d44d8a9b825fe,35,40),(0x1cb7e599baf5e1d7708a2496,35,42),(0x1dc8b1864a3fe18fdcbd0b14,36,38),(0x4e32913b78e04e87c84bee0,36,40),(0x4c699eaf64e5030d1a346968,36,41),(0x9adad97c27fc880ea517ff1,38,57),(0x409aa2488a3fa1b7e1c813a,38,63),(0x4b800c683f20249b1f1ce1,39,39),(0x14cc67812b5c9a644b115564,39,46),(0x41e97ad2504cfd1bd4f112a,39,51),(0x27142e4be428727f26a04f1b,39,53),(0x1befcc6ffd4325d8d07a60a5,39,55),(0xac24571317488629146ca7b,39,58),(0x1b6916aa1fa9d2d88acc4264,39,60),(0x1099c4cdf1c37cbd80a3625f,40,50),(0xc341d4ed3f2fdb1e662dc87,41,50),(0x35112d546a065bf67c5b2eb,42,50),(0x118314856b3b9b9b5673bb73,42,56),(0x1c3720cb414e33d1548d44209,44,53),(0x9b33c2d0612d793fc4fe9890,44,58),(0x2a360ac80ecff2cfe4225b6a,46,62),(0x89f73dee953e71ab35fff261,54,54),(0x65cb389b80fa98e3a62ff447,61,61),(0x920b700ec7b5dce1600ad544,61,62)]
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
theorem conclusion : AffineWireTree.Solves t16424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16424

namespace W113Vega13.C00.N16427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xd8ad21e8a429ebcb6b28,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x5acb50aea70a5bb011e6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8cb8f9393284b07e678e,0x21011000011,[.raw 2 0x3f75ff5 29 0x137021441053a0f380f350a32052f0a240a220c200216060f280c3219]⟩,⟨2,0xcee7c75d14be37b7744,0x11021000011,[.raw 2 0x3d7dff5 35 0x1370201fa41193e643b1939019638193601962c0128042602de240196233c1802ac19]⟩,⟨2,0x885fe0c8bfb5a569dd6e,0x12011000011,[.raw 2 0x3df5ff5 21 0x1370205410f3805350533052e02210611020f1911]⟩,⟨2,0xb09b94a7feb3efceae8,0x1110010001211,[.raw 2 0x15f7f75 10 0x1410201400135013106]⟩,⟨2,0x55cab6bd8c2433e05112,0x1110010001112,[.raw 2 0x15f7f57 12 0x14102013f012f012e020308]⟩,⟨2,0x24e03df1aeb98b0174c,0x1120010001111,[.raw 2 0x17f7f55 34 0x1410203f43f19394b3804a63607cf320390311128032701b4200a1c0196140b9117]⟩,⟨2,0xb5f83d1a190d567bf8ac,0x1110020001111,[.raw 2 0x15fff55 29 0x14102643f01af3b32397d366431192c04280127141e1e180a1002ac17]⟩,⟨2,0x9127b3715716df36db9c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013f020304]⟩,⟨2,0x6e50eb7c324a189411d0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f020140020b04]⟩,⟨2,0x4ce4873d9ad53cfe0468,0x1101110200,[.raw 2 0x3f5d5ff 10 0x1400135013106014102]⟩,⟨2,0x128ba12225250e5491b6,0x1121110000,[.raw 2 0x3f5d5ff 29 0x643f01af3b32397d366431192c04280127141e1e180a1002ac17014102]⟩,⟨2,0x1edb200a705d1f60a1b2,0x21101110000,[.raw 2 0x3f5d5ff 34 0x3f43f19394b3804a63607cf320390311128032701b4200a1c0196140b9117014102]⟩,⟨2,0x944cd867901cf295f81c,0x20110101100,[.raw 2 0x3fd775f 37 0x1360203046941643e4b3d693802b63201c82f0427642302200c13020e200d039a0c039f1b]⟩,⟨2,0x734619bc606cbdd60dae,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013e01360132020c04030a]⟩,⟨2,0xbe8b3d4096039be1d8a4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xbc65ec09a44d1291a1e,0x120101011001,[.raw 2 0x37ddd7d 16 0x12f020304013e01360132020c02030a]⟩,⟨2,0xac73d888ec63ecae6740,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x47586d9583495433de7c,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,0x8d7714839c6b86102f6,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,0xaeea85feda4f4c0969bc,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x2160d19671bd1d074e4a,0x1121001010011,[.raw 2 0x177ddf5 37 0x6941643e4b3d693802b63201c82f0427642302200c13020e200d039a0c039f1b0136020304]⟩,⟨2,0xef9d40230177f243fbc,0x1001011020011,[.raw 2 0x1f75ff5 16 0x134020141013801360132012c02030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16427.length) := [(0x8e7a2d864b748c9bce50,13,46),(0x9fa90f6eecd3a9b7144e,13,59),(0xc65d2d48ba09f7cfc588,13,65),(0x767fd35620cd42373994,14,50),(0x1e9d9feb940875dcc5ea,14,64),(0x23c4941bb1d183be0da40,15,36),(0xf338e5970598458588e2,15,46),(0x20fbf4d659aa07e01fc7e,15,65),(0x270749ee5dfaa322aacba,16,46),(0x1b53c874172392679e2d4,16,51),(0x1594ac028ef3dff15f2ce,17,58),(0xb57556fc58a58a98bbb8,18,35),(0x68f9f2cc35f5c388ae4e,18,50),(0x2384e0403806fef9995b6,18,56),(0x5f88b3e607aec3b097c0,18,58),(0x5b73f4887bd79429872,19,50),(0x2a552b0708e0c1b11e9c,19,56),(0x247e67509df31406620b0,20,36),(0x5078a49954eaef111918,21,59),(0x37095a5574af9c8f7fa54,22,36),(0x1245a20967b410f485f7e,22,59),(0x23b3c1f1347d202cfbd00,23,35),(0x829ca7a8efbec480949e,23,56),(0x130033702c2c67a45e504,24,35),(0x311c8d89dad4bc34450ba,25,53),(0x20f279655c87e2b25001c,26,59),(0x35acf41eba6773b2c804,27,35),(0x26ea6c09425428580ee,28,56),(0x25f91b856dfac1b4d7f48,28,59),(0x4ad2d654b4ea0fc1d4b8,29,47),(0x1c61e02490574c6a4518e,29,59),(0x9ac773ca0cb6e3c18dc8,30,51),(0x4736edcbff05d7bb21398,31,50),(0xa8129371ef9370da4d92,31,58),(0x34176dbcb5f4c2347866,31,65),(0x329a20e826baad51c116e,32,56),(0x46185bf429e812470b6e8,33,36),(0x3418c0962f02233e6ecf4,33,44),(0x2c8a125136e71e00633c,35,42),(0xc4462dd963f52a458a9dc,35,46),(0x96708538cf1056de7e98,36,41),(0x2c103c40c92d0e91dc4,38,57),(0x397a8a350aea6af57248,38,58),(0x3ccae2b5cf1451c19bcc,38,59),(0x21bf974508e1e2013027,38,64),(0x31e9b7715e15964b6e0c,39,53),(0x2aa74c845a8a60955145,39,58),(0xe36e054750e8f2ee942,39,61),(0x3993d4954ca007c3be08,39,64),(0x14cd386e2af34b661a4c,40,46),(0x4735d2ac94880b2c7b7f,40,55),(0x1bc267363b3df9b1f96b,40,65),(0x13500e203ab67d5758d0,41,59),(0xb9747e7bf3924105bf2,42,56),(0x1a12801ceb0286f21dc0,42,58),(0x279af87a99370e34efd33,44,50),(0x2858ac2628aa148b3a834,44,53),(0x41306dcd3840bce35e94b,46,62),(0x33b80b72dc44e855b745d,47,58),(0x2160f77006be6fcb0caf5,50,52),(0x5f4c6ccc563b5805a69d1,51,59),(0x1666185bd09c8a50f39b1,51,62),(0x1bb16f5e036fc90165374,53,57),(0x58ead60f8bd8ac2d1abeb,54,54),(0xb7443113272ee5b88f0f,55,55),(0x2afd42f2b9a8a9917ed38,60,61),(0x5fb1b8dc0eda8069da925,61,62),(0x6b5e626493e7e7a45af3f,63,63)]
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
theorem conclusion : AffineWireTree.Solves t16427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16427

namespace W113Vega13.C00.N16430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ca78aa67c1e20,0x2101110000,[.raw 2 0x3fdd5ff 12 0x14102014001380130020b08]⟩,⟨2,0xbf32c14da7fa2c,0x1102110000,[.raw 2 0x3f5f5ff 12 0x141020140013c0138020b08]⟩,⟨2,0x1dbca6044197b2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f020140020b04]⟩,⟨2,0x1266c1fe7b8c3e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013f013806012d02]⟩,⟨2,0x1190baa2e8f872,0x1001010120110,[.raw 2 0x1f777d7 14 0x142013a01340601400138012f06]⟩,⟨2,0x1528c37272b980,0x1001010100112,[.raw 2 0x1f777d7 14 0x13c0138012e0601400138012f06]⟩,⟨2,0x3080d73307e60a,0x1001010101112,[.raw 2 0x1f77757 12 0x140013c0238012e08012f02]⟩,⟨2,0x177c9a3388b680,0x110101020001,[.raw 2 0x35ddffd 14 0x12f020142013c013a013901380a]⟩,⟨2,0x7bfaca9d4f2c36,0x110101010002,[.raw 2 0x35dddff 12 0x12f020140013c0238012e08]⟩,⟨2,0xcded4e00e8c51c,0x21011000011,[.raw 2 0x3f75ff5 16 0x1370201420140013c013a0238012f0c]⟩,⟨2,0xab97311517a40,0x120100111100,[.raw 2 0x37df55f 14 0x1420140013a0138012f0a012b02]⟩,⟨2,0x18dd2d2dffd870,0x1120100111100,[.raw 2 0x17df55f 16 0x1420140013c013a0238012f0c013702]⟩,⟨2,0x64a98c22dddf2,0x1101201011011,[.raw 2 0x177dd75 12 0x13d01380137022408013602]⟩,⟨2,0x3751514af2d2f6,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13602013d01380137022402230a]⟩,⟨2,0x5ec08a0eee47f0,0x1001010210001,[.raw 2 0x1f77dfd 29 0x143020f40053f193a052f052c01270a23042102200219021302122819]⟩,⟨2,0x22cef3ca1e4998,0x10120101100,[.raw 2 0x3ddf75f 12 0x14001380136060134020b04]⟩,⟨2,0xe063cc58b6bde,0x110101201110,[.raw 2 0x35ddf57 29 0xf40053f193a052f052c01270a23042102200219021302122819014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16430.length) := [(0x3cc66bb2b34680,3,33),(0x606665b5d9d2ba2,12,44),(0x33f3fd6f3d18ed0,15,36),(0x7337c9a3ac9fdc,15,56),(0x4ff2d854bcb74e,15,62),(0x71ca09357a383c,16,36),(0x2cbf76eb0ae01c,16,46),(0x71f226d777213c,16,51),(0x390abf15254f14,18,50),(0x41cdaac0b73584,18,59),(0x12ac450f67fa300,24,35),(0x3953ddba37b1c4,24,62),(0x179710a158e737a,25,56),(0x8b8ca9d94fc504,26,36),(0x1bdf987984110f8,26,56),(0x95256ae8e934a6,26,64),(0x7bda5d36b31a48,31,56),(0x18e37472d3d7544,32,36),(0x2b14a2b3a28e8e,32,61),(0x253b80e04c6528,33,36),(0xb086cef9485af8,33,61),(0xb465863f74923c,33,62),(0x5011d5ec6de330,33,64),(0x59c0605f8d1c3ba,35,46),(0x117b8ef73e87248,35,51),(0xb761c34d3683b98,35,53),(0xa60669401f2c4,35,54),(0x8a7cee41f7db0d6,35,56),(0x3695a8dafea6bdc,35,64),(0xdc119f1cf049b34,36,36),(0x7270d6929cf1f66,36,50),(0x90279b1bca06692,36,53),(0x1fd5ff7e6cd6756,36,58),(0x43febf7dbee4d16,36,66),(0x39bb37025ce9,38,58),(0x4df2c5d47c148,38,62),(0x1f2287e56ec090,39,50),(0xd9a9222ac1946,39,58),(0x196635d25b3493,39,62),(0x9d9811176d4d,40,56),(0x4ea4757b3d5651,43,59),(0x1fcc646a4a66a17,44,56),(0x36d9c20154b09aa,44,58),(0x102012890ac4b41,46,47),(0xa673eeb5f33e,46,54),(0x45aaf2067d7d91d,46,59),(0x2c5ffddfb5ea7ad,46,66),(0x1a4326b1d41ac61,47,47),(0xe5d861be9f9e6f,47,51),(0x14feaad86ae91c3,47,56),(0x9072ed6972d16b,47,58),(0x3dffb4b737b796d,47,59),(0x25b6a7fcaccc8d,47,61),(0x19c0d866202d44,48,59),(0x16caf8396b1236c,50,60),(0x827b4ed168a51f,50,62),(0x10f075bff2b4e0a,50,65),(0x15ba580b3b87e47,51,55),(0x1232ea8534793a4,51,62),(0x11a76b3464cbdd8,51,67),(0x3af2d9cb0ed9694,52,61),(0x94dd5d2e843ab1,53,60),(0xc383672d3391a,56,57),(0x142b7df32f9df96,57,58),(0x18bcec86658e3a2,58,59),(0xac03bb295f41f7,59,61),(0x15ee8475db9e343,59,62),(0x121b4033454d09,60,60),(0xaa09ecf8da2e49,60,61),(0x1fe2e1da239a9fc,61,66),(0x1a6fbfdf665787,62,66),(0xba90aed8eda0ee,64,64),(0x1e4946b9a7ece0f,64,66),(0x2eccb3466d895be,65,65),(0x14872cdb2cbf3f9,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16430

namespace W113Vega13.C00.N16431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x24e9fc855e1aa061ddb038,0x110101001120,[.raw 2 0x35ddf5f 8 0x143020134022204]⟩,⟨2,0x1f06e82c0d6448da1e604,0x110201001110,[.raw 2 0x35fdf57 12 0x14302013801360134020008]⟩,⟨2,0x1d3f2dcdff828e5374bc20,0x110101000211,[.raw 2 0x35ddff5 18 0x143013c0138012f012e0a01420140013806]⟩,⟨2,0x11708be8c69da76fdce1b0,0x2101110000,[.raw 2 0x3fdd5ff 12 0x14102014001380130020b08]⟩,⟨2,0x7f75334bb71037d935bb8,0x1102110000,[.raw 2 0x3f5f5ff 12 0x141020140013c0138020b08]⟩,⟨2,0x3fcd5458ab751eb9964e4,0x10110201100,[.raw 2 0x3dd7f5f 22 0x14001380136060143013c02380134012f012e02230e]⟩,⟨2,0x1f65feb94d229bea718f4c,0x20110101100,[.raw 2 0x3fd775f 16 0x1400138013606013c01380132020b08]⟩,⟨2,0xc5c1693e58759568122a4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x140013f013806012d02]⟩,⟨2,0x1220e5a26dfaa82bdee5d8,0x100101111200,[.raw 2 0x37dd57f 10 0x1400138012c06013002]⟩,⟨2,0x8131b1467259226185494,0x110101020001,[.raw 2 0x35ddffd 25 0x12f020a430a4205390538053405320a23041a021804101415]⟩,⟨2,0x19b6d31b032fec859e5a10,0x110101010002,[.raw 2 0x35dddff 12 0x12f020140013c0238012e08]⟩,⟨2,0x388b6f2bd57ce6ec1da08,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020a430f420a400f3805370532052b0a230416021404101917]⟩,⟨2,0x3240bc9bedbf611a5f490,0x120100111100,[.raw 2 0x37df55f 14 0x1420140013a0138012f0a012b02]⟩,⟨2,0xbaddefbdd94dbd1b3868,0x1020110101100,[.raw 2 0x1fd775f 14 0x140013c02380136080132020b04]⟩,⟨2,0x4ef4f7365f18c7f914dc4,0x210101010001,[.raw 2 0x3ddddfd 10 0x12f020140013e013806]⟩,⟨2,0x3c2804a4ca2d9017383c8,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360134020008014302]⟩,⟨2,0x168929cadf3316ea886bb8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1400138013506012d02]⟩,⟨2,0x113be026b189809511f28,0x110101020011,[.raw 2 0x35ddff5 14 0x13a0134012f0601420140013806]⟩,⟨2,0x9a4489b9a44baf7e8ddf0,0x10120101100,[.raw 2 0x3ddf75f 12 0x14001380136060134020b04]⟩,⟨2,0xf984814e87752e336a5dc,0x1001010110201,[.raw 2 0x1f775fd 8 0x142020004014302]⟩,⟨2,0xcf7f4e342cfc6150c4f1c,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014302]⟩,⟨2,0xf5bb5dd1fab9ef6ece5e4,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x42a2ebbb7681570a9911c,0x112011000011,[.raw 2 0x35f5ff5 12 0x137020b0401400138013506]⟩,⟨2,0xd3ae818dfa8a7d7219978,0x21011000011,[.raw 2 0x3f75ff5 16 0x1370201420140013c013a0238012f0c]⟩,⟨2,0x2a129183b1cb673283ac4,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b0201420140013a0138012f0a]⟩,⟨2,0x79a70d13196da33eee5a8,0x11012000011,[.raw 2 0x3d77ff5 12 0x137020140013c0238012c08]⟩,⟨2,0x149b7cbf3c6dbd3f35acc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020140013f013806]⟩,⟨2,0xa87207070e4b0682f2358,0x1001210101110,[.raw 2 0x1f77757 25 0xf430540053c14380f2e0a2b0a240219061802101415012f02]⟩,⟨2,0x47953114ed1423133e80c,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1340201420140013a0138012f0a]⟩,⟨2,0x790f1a6f95f92233cd91c,0x111001020011,[.raw 2 0x357dff5 14 0x132020b04014201400138022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16431.length) := [(0x1aa192486bb1053ebad080,13,14),(0x539cdf50c5d0bf04ddb88,13,52),(0x1f380afbd4e9b505e09558,13,60),(0xb870f4abb5f7461977430,15,36),(0x206dc02b870e6e4ef44cac,15,46),(0x270b93a8d92b5368202360,15,56),(0xfade00f192bcdff1de73c,15,64),(0x17e8f12a3271a2336f4fe8,16,18),(0x29907484b7286331bcef8,16,31),(0x2c409560e90d041eddf9ac,16,64),(0x283167ef786824fe84e090,17,36),(0x48fa3e9162a09e2edd16b0,18,47),(0x166d83f1845455c3181d44,18,50),(0x252579a941072a66c78f08,18,67),(0x273af87c12109c54cda3f4,19,59),(0x1230cdd9ff40f684018d30,22,64),(0x11068ecad874e564810b48,23,35),(0x590278c2edb2ba79f1c924,23,47),(0x509797279e0e587cd38e98,24,35),(0x55f61db3ed8a8bda7606a0,25,56),(0x286f92e62106fa36a39b70,25,62),(0xb39f6e0a782b6b44aee60,26,26),(0xc9f88ac6841aa6f00b4ad8,26,35),(0x9563b8c5608db610532394,26,56),(0x4b6ca4a110e52975a4f780,26,66),(0x643cda1f89349b652a7d18,27,35),(0x3523ccf5d7adb18790d6c8,29,44),(0x9b06c15995f5cbc1a1ab0,30,56),(0x17b5afa86c5d2e276f96128,32,36),(0x284f48fa6bfc88abb5dfb8,33,47),(0x52231fe77dc00d2f4611c,33,61),(0xd11f5d25525a81aceb2b0,35,40),(0x9cfd160dbfebf6c245dc0,35,41),(0xad470a1adb5a64347f688,36,38),(0x19c2644a6b907c0a1fa646,38,56),(0x56acd3317a39430402f08,39,54),(0x19613c3a58bd1c5b3d9e4,39,55),(0x2782e43542dfd6cad3a4,39,60),(0x5f2b6e0f87684cc10f200,39,67),(0x148129d4f525fd7ec26fc,40,47),(0x8c1d313a4b506c9515e5c,40,51),(0x25872e9b715cf36e1654,40,54),(0x6c7e81f5b3c518879284,40,55),(0x482a8898b0146a876e06,40,64),(0x2b4c98a75e48b04d8f5f0,41,60),(0x2174da4a1f5cd122dc46a,42,67),(0x1af5ee791db6e29c06574f,43,43),(0xeb37dcf8d76883e94481c,43,60),(0x4327b64454f617193ffda,44,58),(0x78160a42cf0407a244d7b8,45,51),(0xafabf73ed681c2f2f3f436,46,66),(0x165d7caafa67b14d3ef8e0,47,61),(0x189be329b2417b300125f6,50,59),(0x1b86478523f688d279aa0c,50,65),(0x53496ea28ff3cb4d895e64,54,54),(0x173b9f08cf202b643a94e4,54,64),(0x32d172243049b8a08bf27d,55,55),(0x2745b251b96256e1bc2ef0,61,61),(0xe24f4022a97c01ea05ad6,62,62),(0x473d54ed1d0320efccc6d9,63,63),(0x8a361be811c3836556eb63,65,65),(0x28386b4aed39c8a5119b7a,67,67)]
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
theorem conclusion : AffineWireTree.Solves t16431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16431

namespace W113Vega13.C00.N16432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x94fcde4d03abe5f0fbaa,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x649117941d7c739624de,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x1bc3e38d013c0943554,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c020b060136020304]⟩,⟨2,0x12aeec624c6cf0de8462,0x110201000111,[.raw 2 0x35fdfd5 16 0x1420135012d06013801360134020308]⟩,⟨2,0x64f1e6d5a1fbe7f611ba,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x374d5f064ec0e80bb1d2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x2b0a0baacafe7dc4b7e4,0x1001210111000,[.raw 2 0x1f7757f 16 0x1380136013402030801420135012d06]⟩,⟨2,0x227cef9784e8903c2cb2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f020140020b04]⟩,⟨2,0x52c9aff413237d8552fe,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x3f137b29bb0b8090746,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x38fc6cb15944cbb81d3e,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x1a00202ce930ab30b6e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x50222ca3250c5c5a013e,0x110201001011,[.raw 2 0x35fdf75 21 0x14202053e053637350534052f322d02292c187311]⟩,⟨2,0x33b786d67c1bc3f310b6,0x110120101100,[.raw 2 0x35df75f 10 0x136020b020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16432.length) := [(0xa277c8d7a87ddf707068,13,47),(0x2a604d567264d3b578b2,13,60),(0x958e1e4c4de669fd0ee,14,56),(0x298d495eb1d09473828a,14,62),(0x1d91dd684e8579b5a2d8,15,51),(0x21f04fa46487d6cba55c,15,64),(0x75eff5617795e26ca55a,16,46),(0x4285f3723eddac34868a,16,51),(0x5934e7df540b1fdf8012,16,60),(0x38e3f63e204b5660e060,16,64),(0xad9495f60ce3a2dd023c,18,35),(0x118a88c6593946da2fc26,18,50),(0x51421779fc6c6b6c33b2,19,66),(0xc9d6d2da8b10068f0058,22,36),(0x459f41bafd4ffb22fc98,22,60),(0x422056a50ad80d119cd6,22,62),(0x159a188a234d579f8552,22,64),(0x1a10586f476a95d5ec9a0,23,35),(0xde1b3e55a2f98ce5eef6,24,56),(0xaed5b9b7456152e77964,25,35),(0x9937f8a0c03c6102de38,26,35),(0x1ddb4a4e99ed90ebaec,26,40),(0x19375361f5b9b3033cde6,26,45),(0x6aebedf6d5d4f91c7746,26,56),(0x295fa6fd4bac25f8f742,26,57),(0x8ed741fb2cc6a67ab538,28,36),(0x16aee3f9a48007595df2,28,59),(0x80a2fa534ede47eac58c,28,62),(0x4efd61c5b929c2e32600,29,62),(0x206252e8d958b4a694250,31,35),(0x167e82dafb5e2c9ed8902,31,47),(0x42e43e174283036ff5c8,31,56),(0x5c22551c1cff5df3c654,32,36),(0x65cb3657cb03e92d2626,32,46),(0x2c3050269a6b317b6f6a,32,59),(0x11a1d2eb837a4bc24e28c,32,66),(0x19f695cfefe9e8b46a3a,33,62),(0x1b8fd2c3db7764a0c1342,33,66),(0xb062d00117443517910,35,42),(0x4958f530e9d763f445c,36,38),(0x3d1d02aacd61bb46dac,36,39),(0x1eb35b98f957eccaa25a,36,40),(0x30405de7b89d8ffb027,39,50),(0x7910571a9fe65044f8,39,53),(0x8234a82d52ff52eb96b,39,60),(0x3b45c2a76c9b8af24c7,40,47),(0xf6a0f3d93e121f0ed10,40,51),(0xf466a25d19024efda72,41,66),(0x193beec14cefce013953,42,66),(0x85c0bb093d14d76c2fd,43,60),(0xe0d4aa14c15aa7ebd272,44,44),(0xa858b8df3d0a7d991e76,44,50),(0x3f6b915fc6a294abd3c8a,44,53),(0x7c7b876768f8b69f2ca3,44,58),(0x19edd5121e48399db4939,44,61),(0x126bb85d93ff7e3412a14,44,66),(0x1eca2021f519c4bee5107,45,51),(0x542ab50d78a92e52c295,47,47),(0x1804dd05f620b393322f,48,60),(0x19a0f7db52b941e5e784f,50,59),(0x3b16d69fc6dd856aafd0a,50,60),(0xd2e0aab5b8e8a85a4c6e,50,64),(0xeccca6185e02bc97c517,50,65),(0x339f3a4417e45986988be,51,57),(0x1ef33328a2f77049574f1,51,59),(0x13ec43c07f3d66270ff75,52,56),(0xbfecec14fa23cdfc0456,52,61),(0x2dde53b41409fc4dc74e,54,54),(0x2635302ed5b511aeedc01,56,57),(0x136348082a7eb05d06513,56,61),(0x90cfbc9d32cf7c5d93da,58,62),(0x524d9b8da7a91f3ddab3,58,64),(0x6724792e40e857e62ac2,58,66),(0x8f449cef895db18339cc,60,60),(0xb2b12ba944868f604af8,60,66),(0x13e92546d5d304f7cdd80,61,61),(0x174dab5cac60d6c603f4,61,62),(0x1da75dc6ba2f1f050ced,65,65)]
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
theorem conclusion : AffineWireTree.Solves t16432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16432

namespace W113Vega13.C00.N16434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4b04829e71ef5d408e1190e,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13f020133020b020306]⟩,⟨2,0x25d2dc926c53003018e386ac,0x120101010001,[.raw 2 0x37dddfd 42 0x12f0205bc4102ac387d3601e13501e132058a301527042605bc2301be2003cc1601fa1004d80c0eba1b]⟩,⟨2,0x11086f7f7c6c9f797191d420,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x2a5e295208fb8ce90f5967fc,0x110101020001,[.raw 2 0x35ddffd 37 0x12f020381413c3e5a3d1e3c02a7357832072601f0230a2001ea1a01b0100e0f0a0d06f51b]⟩,⟨2,0x414b0b328540160c71dbdbe8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f02012d020304]⟩,⟨2,0x115e62899fc2a4e1a00ecb7c,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13f0201330224020b020308]⟩,⟨2,0x129a11acfb0301a4f8576760,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x8f1ab9fd23e42482ae93982,0x1101201010011,[.raw 2 0x177ddf5 14 0x140013d01370224080136020304]⟩,⟨2,0x7713c2360b109c53eed031c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1a55977ce0442121485735d4,0x1001010120110,[.raw 2 0x1f777d7 29 0xa410a400a3e0a3c053605350a32052c061a0210020f1917012f020304]⟩,⟨2,0x6ade32ec92b0ec6e39fc906,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x25ea01cebbb3630905e89b40,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x980ceaf4597f2eb07dfa8a,0x1001010200111,[.raw 2 0x1f77fd5 38 0x12e020c040196417d3a01af38193601c82f01962b0428012702ac2402de236e20640303c219]⟩,⟨2,0x92e3effa0228b3c0f5beada,0x10210101100,[.raw 2 0x3df775f 14 0x1360203040140013d0137022408]⟩,⟨2,0x11a0b50e6d3831b209bca628,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1360203040140013d0137022402230a]⟩,⟨2,0x1b041ff0b1006f2fe2db5f62,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x1c817f76813c2c97ead94f10,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013f020304]⟩,⟨2,0x6b6409ec3dbddc6258b5f9c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x110926a48d3ebcfec9b50e68,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x98f1784a733e04466392616,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa0ff0708ba238681da1c5f4,0x1001010120010,[.raw 2 0x1f777f7 16 0x1410140013c022208012f0203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16434.length) := [(0x18987b60e47047a2c46075ec,3,40),(0x5ad1b43c5aeedb51e46521b0,14,35),(0x2fcc0f5eec644ee6a05cb152,14,60),(0x10296a24add1d95e7e2743a6,14,62),(0x203ce1e38c83901aed5ff0da,15,46),(0x28fae280505dc7dc4f0eeaf2,15,56),(0x49a1caca262b77c5df5eb62e,16,46),(0x23ab9905053533d7f56f7ca2,16,51),(0x510ebcff801290fd5b89574,17,58),(0x8e1f63f9c72133737c210c2,17,60),(0x9a647d4013635101a1d786a2,17,64),(0x13d4c76bcfef293ed2c81ad28,18,35),(0x918b9e41f992e3e8707d4b2,18,47),(0x683882594c969b33e0f1b012,18,50),(0x6cab99ff3ea952b0ebeb770,18,58),(0x4a7a12e75781af024a4bf7c4,19,64),(0x4be82811dcdc0efb8f641160,19,65),(0x7f96174ee92c4bfb386c5ece,21,64),(0x40ac20bb5ac2db28b4d52f34,22,60),(0xe07adef1777f043c1b2f082c,23,35),(0x21447042dc607f3a688f99a,23,64),(0x40263a7c947e3ce232d7a6aa,23,65),(0x10c58295adb6439b97c45cdf4,24,35),(0xfa4f220477efee4ee7e40974,24,36),(0x2e8d3357b26428682ef617d0,24,62),(0x4abd2ac8cacdbf0ef73f599a,24,65),(0x14692d86337167bdca5ca39e,25,51),(0x19a727e86f8ba00baaee6244,26,26),(0xcb703ed248e859d4c20bd14,26,35),(0x3e26678461e5cdd10c7ccf0c,26,52),(0x44435bbedb3c652e3e3b0778,26,62),(0x4618f1adad0e9ac67ff8d334,26,64),(0x99eb8ed47583f4dca670fd3c,27,35),(0x88f14561f4df241ebcd9cafc,27,65),(0x18de64cce24cccded1a60854,28,36),(0x86359384ddd97a20b158c58c,31,45),(0x7973b0bfcc345cc6b1a6f26,31,47),(0x2af9adc30ecd1e29004b81fc,31,58),(0x133f7c7c4ff2261fd5a8d0e2,31,65),(0x149ac0aa634e86e3a1837aad4,33,36),(0x7a53f2a5fe8a38ac24c34f80,33,44),(0x68a48fce436334e3212544a,34,40),(0xb3bbea0b5734262af881b52,35,42),(0xe07da3e7a6fc35dcfd0a16ba,35,48),(0x16fa7f72bbe1db3aca128a00,36,38),(0x226f0e4fdcd5170061f7bd8a,36,41),(0x2be92dcfa85189c32f65111,38,60),(0x3097c7d254586ffd731026c,39,54),(0x290dcb9b327b6baf552e67e,39,58),(0x902e9db5313186a5c8c08c,39,60),(0x1a6592b364f1266db352a92,39,65),(0x142ac717709127378eb5e0f8,40,47),(0x4696d099ee20a9746bf736d,40,48),(0xa1e140745f2d0af32e494bf,40,51),(0x69e23d1403cf28edfa99def,40,56),(0x1f137e22a05d549ff87a6d0,41,46),(0x59c39bd944b36e81f219073,41,64),(0xa2654fa3d6bb180f7eba888,42,60),(0xbaeb58b86b67e54bbce87dd,42,64),(0x355bf61235a32c03c1e57e4,42,65),(0xb9c8aa33dde1673776550d4,44,53),(0x1b61af4a0a864ecb17668b670,45,51),(0x675abab5a1be4fcb22c19038,46,54),(0xc442590ab17547024e1ae04,53,63),(0xb4779c28a807644103a5f4e4,54,54),(0x3d3524d96641f78b313c731,54,58),(0x7fcf64e4b9b7d275e9ac3af,55,55),(0x2297887bb6d13df034c7a46d,59,59),(0x31eaaaee0416c42c87ce18cb,61,61),(0x3ecaaa64e275d01da1611cbe,61,62),(0x12c2a48d7acb0ae1554288e2,63,63)]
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
theorem conclusion : AffineWireTree.Solves t16434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16434

namespace W113Vega13.C00.N16437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1aeb6,0x1001010210001,[.raw 2 0x1f77dfd 33 0x14302503c01aa3a37390a3719320a2f2d2c0427142414231220021e1c1201c31b]⟩,⟨2,0x3e04f,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f02012d020304]⟩,⟨2,9461,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,13576,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13f020133020b020306]⟩,⟨2,83660,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1360203040140013d0137022402230a]⟩,⟨2,18556,0x1101001210011,[.raw 2 0x177ddf5 16 0x140013d0137022402230a0136020304]⟩,⟨2,90977,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020142013a013406]⟩,⟨2,89524,0x1001010100112,[.raw 2 0x1f777d7 12 0x13c0138012e06012f020304]⟩,⟨2,12842,0x1001010121110,[.raw 2 0x1f77757 10 0x142013a013406012f02]⟩,⟨2,60134,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020308]⟩,⟨2,12864,0x12011000011,[.raw 2 0x3df5ff5 23 0x137020541053e053d0f38053302210220041802111913]⟩,⟨2,0x34b47,0x21011000011,[.raw 2 0x3f75ff5 14 0x137020142013c013a0138012f0a]⟩,⟨2,28234,0x110101201110,[.raw 2 0x35ddf57 33 0x503c01aa3a37390a3719320a2f2d2c0427142414231220021e1c1201c31b014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16437.length) := [(13628,0,0),(28543,0,1),(28640,0,2),(28249,0,3),(28074,0,4),(28514,0,5),(29192,0,6),(27607,0,7),(28307,0,8),(28384,0,9),(27950,0,10),(27604,0,11),(28257,0,12),(13826,1,1),(27733,1,2),(28232,1,3),(28009,1,4),(28389,1,5),(27701,1,6),(28676,1,7),(28128,1,8),(28245,1,9),(28515,1,10),(28035,1,11),(28058,1,12),(13799,2,2),(28189,2,3),(27960,2,4),(28198,2,5),(27718,2,6),(28727,2,7),(28087,2,8),(28342,2,9),(28574,2,10),(28512,2,11),(27823,2,12),(14098,3,3),(28227,3,4),(28175,3,5),(28229,3,6),(28198,3,7),(28182,3,8),(28235,3,9),(28225,3,10),(28199,3,11),(28204,3,12),(0xda5e0,3,35),(0x37b38,3,50),(0x5c88b,3,53),(0x1d152b,3,64),(0xfb5dd,3,66),(0x55eb1,3,67),(13945,4,4),(28400,4,5),(28168,4,6),(28419,4,7),(28221,4,8),(28342,4,9),(28356,4,10),(28258,4,11),(27957,4,12),(13969,5,5),(28032,5,6),(28227,5,7),(28200,5,8),(28135,5,9),(28154,5,10),(28754,5,11),(28209,5,12),(13481,6,6),(29067,6,7),(28135,6,8),(28010,6,9),(28626,6,10),(28762,6,11),(28129,6,12),(13766,7,7),(28281,7,8),(28246,7,9),(27841,7,10),(27787,7,11),(28428,7,12),(14089,8,8),(28206,8,9),(28287,8,10),(28263,8,11),(28111,8,12),(14039,9,9),(28188,9,10),(28206,9,11),(28438,9,12),(13996,10,10),(28114,10,11),(28347,10,12),(13287,11,11),(28687,11,12),(13908,12,12),(0x3678b0,12,35),(0xbed1a,12,56),(74345,12,60),(0x2e9a5,12,63),(0x1c2b8c,12,64),(87566,17,59),(0x3fad2,18,35),(0x2edb6,18,50),(0x680e5,18,59),(94690,18,60),(0x1a34e,18,64),(0x1b138,24,35),(0x38cf4,32,36),(0x42951,33,36),(0xb7b0e,35,46),(0x76cfc,35,48),(30036,35,52),(0x391898,35,53),(0x24981c,35,56),(0x2f11ef,36,36),(0x59590,36,44),(0x130b84,36,50),(0xb6f47,36,53),(59722,36,56),(0x1a36d2,36,58),(0x29d543,36,64),(0x392717,36,66),(4294,38,58),(27749,39,50),(51349,39,58),(2498,39,61),(86221,44,56),(0x46478,44,58),(0x1d55a,44,61),(41644,44,64),(0x44c13,45,50),(0x58c54,45,58),(86033,46,52),(0x7cbfe,46,59),(0x75bb2,46,60),(0x4cf96,46,62),(0xf6899,46,64),(0xa5327,46,66),(0x3c5e0,47,50),(0x4be93,47,58),(55959,49,59),(88039,50,57),(0x3dedb,50,60),(0x8e697,51,59),(96866,51,62),(3196,51,67),(0x3debc,52,61),(0x5d5ce,52,64),(6809,53,62),(0xbd107,55,59),(0x69108,55,66),(47822,56,61),(73810,56,67),(0x83cfc,57,61),(0x10767a,58,59),(0x5df1f,60,60),(0x4dbef,60,63),(0x80512,60,64),(64196,61,64),(0x5c92d,61,66),(39734,62,62),(0x8c94b,62,66),(0x1824a9,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(923,![33,-17,-23,0,-5,-8,-40,30,-4,-3,15,31,-12]),(699,![24,7,26,0,30,-10,-27,-3,6,-29,-7,-17,40]),(0x208d3,![0,2,1,0,1,-2,1,-1,0,0,-1,4,0]),(898,![1,24,12,0,8,-18,8,-9,2,-1,-10,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t16437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16437

namespace W113Vega13.C00.N16438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x75e17eeb262823a34cfbe,0x110201001110,[.raw 2 0x35fdf57 12 0x14302013801360134020008]⟩,⟨2,0xbb7456b13b4fd55aa380c,0x110101001120,[.raw 2 0x35ddf5f 8 0x143020134022204]⟩,⟨2,0x277c4aacc09e1af0a038a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f02012d020304]⟩,⟨2,0x2c7e6ac772416871f56c4,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13f0201330224020b020308]⟩,⟨2,0x80e3b22c5e498a4d9602,0x120100111100,[.raw 2 0x37df55f 10 0x142013a012f06012b02]⟩,⟨2,0x693542a1e9520d865f040,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x149cdf230dc85666361d2,0x1100102110100,[.raw 2 0x17df5df 12 0x13c0138012c060137020304]⟩,⟨2,0x14d4de7807bdb612158b6,0x1100102111100,[.raw 2 0x17df55f 12 0x13c0138012c020308013702]⟩,⟨2,0x72bb0110f03247de4e5b4,0x110101020001,[.raw 2 0x35ddffd 21 0x12f020a430f420540053b0532041a021904101411]⟩,⟨2,0x54b541a0f493bf6a90f5c,0x210101010001,[.raw 2 0x3ddddfd 8 0x12f02013e020304]⟩,⟨2,0x184161538166ddf7da8b0,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013c01380132020b08]⟩,⟨2,0x57a881f68e17f3a3aef18,0x10110201100,[.raw 2 0x3dd7f5f 16 0x136020304014301400134022302000a]⟩,⟨2,0x416a4a7b6b4ceccd846e4,0x110101000211,[.raw 2 0x35ddff5 15 0x24301410134012f012e020b014202]⟩,⟨2,0x155fe731110f2bc76da78,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0134012f06014202]⟩,⟨2,0xce0386d0a0a8350b544a6,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014302]⟩,⟨2,0x1569b0fd02c183922341a,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360134020008014302]⟩,⟨2,0x26d5ae1eea3e004f56402,0x1002100110100,[.raw 2 0x1fdf5df 10 0x135020137020b020306]⟩,⟨2,0x12ca4003dc2131f7425b0,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x16105509e859124c324ea,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x31b8440870128a75edb2c,0x1001010120110,[.raw 2 0x1f777d7 16 0x1420140013c013b013a0a012f020304]⟩,⟨2,0x9c9917ebe0c9db7cbbdbe,0x12011000011,[.raw 2 0x3df5ff5 23 0x137020541053e053d0f38053302210220041802111913]⟩,⟨2,0x2e0b4940fafee081e466e,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013c0138012c020308]⟩,⟨2,0xf44614bcf5cdb6ff357a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013f020304]⟩,⟨2,0x6ad5b4333764b914fe28e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x536495e7de1bebb1da2f8,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020142013a012f06]⟩,⟨2,0x15a91f9314cae9884afb6,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x2311546c40b6e1f73b24a,0x1001010100211,[.raw 2 0x1f777f5 14 0x13c0138012e0601430142012f06]⟩,⟨2,0x569f8dac12d78f3c14ca,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x1bb6083d3a62c53462dbe,0x1121001010011,[.raw 2 0x177ddf5 14 0x13c01380132020b080136020304]⟩,⟨2,0x772e542c3b43ce78e0182,0x110101011200,[.raw 2 0x35ddd7f 14 0x1430142012f06013c0138012e06]⟩,⟨2,0x18ef2f8c3b104f34865d0,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040142022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16438.length) := [(0xc7f37c822ad0a50528b8a,3,40),(0x3d80c342dbd805958e0dc,13,14),(0x82fe9472ac68b9a75f278,13,18),(0xe20866d36c420d0e44d4c,13,45),(0x9e86743f8337cd50d867e,13,60),(0x312039fdb30877d90b2da,13,65),(0x151675497ba68bd3e74d0,14,62),(0x127e8e049a9f2d48909412,15,46),(0x1fdfe09d4edb4421f22206,15,56),(0x8d806eb147f0d7e67aeca,16,65),(0x410ef9f714a93c1d272ba0,17,64),(0x8d69843bffcf7b3d87de,17,67),(0x13586f5147d061e93531e6,18,47),(0xa17dd2ba8edb20d2f3750,18,67),(0x255542ca5d5b8c630071e,19,59),(0x148a9c2c7fe33ffea4b95c,22,60),(0x10f675c90d86394fd4b87e,22,66),(0xc6dfeffbc1f1d27e9e7f4,23,35),(0x5a96eff8524d47500d7c6,23,64),(0x184539d46089086d222cf0,24,35),(0xffd5d8118d28a335b4232,24,56),(0x1707c181fe030f7c824936,25,50),(0x412689016a1984dbbdc9b6,25,64),(0x5e2c9cee55e35c0c436c,26,26),(0x3785db945a921dedccb94a,26,62),(0x792f3ac6ecf47bb0df0e,26,64),(0x747c671cb8d23ebc56ca2,26,66),(0x661e80c289f19d860cd20,28,59),(0xcf9e7d6d48158719079ca,29,59),(0xb6ccd691e7f7da584c852,30,64),(0x14f1c046555b32239b27d4,31,58),(0x7f70c1a5bbf1ace74d05a,31,62),(0x599d37309eb42d4951c02,31,64),(0x17009145ac1d0a8403d89c,32,36),(0x764df3e9b623163594c20,33,47),(0x7b71fb329802ecbe64814,33,61),(0x48773edd93122c7176ba0,35,40),(0x69fedbd8188438fde7c8a,35,41),(0xd75cfc3c9b5fd89561ee6,36,38),(0x15ca2d766c9f10ba175de,38,55),(0x2e76067493b90e077166b,38,56),(0xc5331fbd5cae7043c36c,39,47),(0x6fcbd110792d2f100bd28,39,55),(0xe8337f3287275036e722,39,60),(0x57a8e8967e87ba8056197,39,64),(0x1e50a70a62f643ea2bb2e,39,67),(0x1852496f6cf08d36fa770,40,47),(0x51c25d0c768f89b5b7535,40,51),(0xe45cf27fef38b403c9aa,40,55),(0x4ae51e734ee50d991d4c,40,60),(0x42422cfe436aa7e4373a1,41,47),(0x1fb83ca0acb00099aeee8,41,60),(0x1ab42f9a391b29c1f37,42,59),(0x124c35bf7a43a31834b9c,42,67),(0x1211b444c38679f9106dee,43,60),(0x5a76d80620997b9cdf7dd,46,51),(0x2dd27857e1a613c124af9,46,59),(0x1a9385fb3b4b3badf87584,46,62),(0x2d2dfb1494ee5aa22e850c,54,54),(0x68eedc60d40d775a1b47,57,65),(0x5088bcdcc6c05316a81a52,67,67)]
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
theorem conclusion : AffineWireTree.Solves t16438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16438

namespace W113Vega13.C00.N16439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3d0edbb220b42e5ce67dfe,0x12011000011,[.raw 2 0x3df5ff5 23 0x137020541053e053d0f38053302210220041802111913]⟩,⟨2,0x1d16df5d05421fec24f378,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x1750d9ffea0b11c366030,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x9e14ce0b63a7340956f6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1f7983bd105f72dbbe0f8e,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0xbf5036665cd3b4dacb67a,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040137020304]⟩,⟨2,0xf2f9a4b0467fe8223149a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x1a63850bb76ca95298547a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x11fe4f58f21e4f3cdc7c60,0x20110100100,[.raw 2 0x3fd77df 12 0x136020132020c020b020308]⟩,⟨2,0x95eee5b1e16869327b7da,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x180ded828802e702dc4b6,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x83da5799cd837370bac0c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13f020304012d02]⟩,⟨2,0x2336df9d92a9d6b1112eb8,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x941619697d732d2854142,0x1001210110100,[.raw 2 0x1f775df 21 0x540053637350534372d02292c18730f0142020304]⟩,⟨2,0x2932949b36e295a4ab684,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x9567e86a685aea6331a20,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x29932ecf13e89098d3eaf6,0x110201000011,[.raw 2 0x35fdff5 22 0x14202012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16439.length) := [(0x37ac323aa901888f9be9a,3,38),(0xcbbfb2a4094e0990ed2f8,3,41),(0x3687e6768fd771570732f8,11,26),(0xa5cd9a0107d2c1f6a2ce6,13,45),(0x2a076c48a230e8b8d15092,13,47),(0xadd0e5b338317aa9adff2,13,52),(0x49b0e0b52d5d1fd804200,13,57),(0x1c19c6d9b2896c2b0836cc,13,60),(0x2b68eff59bcc732ec6a38,14,52),(0x26acaccee74e592c2eceee,14,66),(0x10f818a0d1a8c7b3bb8c78,15,51),(0x22856d71432c3ede542758,16,46),(0x174b831eae029a2ec17672,16,51),(0x190fd955287e4e701849a0,16,60),(0x4a38b67dca100ae106dd9e,16,65),(0x33c905c265a19aaf581ce8,17,61),(0x2a965b96a475f609c4a9c0,18,33),(0x4c3cd2753b25c72511ca88,18,50),(0x3462cda89a7eada73db60e,18,64),(0x687a912e857a803d4a3da4,19,35),(0x7e34a5630e1c7ef2393b2,21,66),(0x4a553aca20d1772721feb4,22,59),(0x3f91c453eb2fb820ceeb2c,22,60),(0x51a360b790c366644f3784,23,35),(0x5cd2318d38f8a03e7f2bac,24,64),(0x23b4d88eed5333b0f2fee,25,64),(0x3f8eb50c7c7fdc444a3b3c,26,35),(0x3570fdc3c71c973f4b6ba,26,40),(0xa7a443770f867300dbdb10,26,45),(0x6c46b80468215c0c81766,26,47),(0x2229b8b90dd193477f84c0,26,64),(0x9b9893c768153008c73fe,28,59),(0x8feff060271e2e99836a66,29,59),(0x1f27acba68fb95b509d0fa,29,62),(0x1fa46049025cf3bb1d5d78,30,66),(0x1b156d8292ae57347ce0d8,31,35),(0x355100ea684e78e46b8386,32,57),(0x7ddb0cf0d5cdc4300b5a74,32,66),(0x33968f5dca21fc69fe69c0,33,35),(0xc0de439f55cf395c2031d0,33,66),(0x257e0f006ef25d700f722,35,41),(0x10e2fd5fd8a415a3215ad4,35,42),(0x15a7be674806ac02804ae,36,38),(0x8c7c7c9430623a9e6449a,36,40),(0x1a94f218a1e03e591f97c,39,50),(0x4dd85589ed0a32f61a88a,39,53),(0x122dc902f8bae403e09c4,39,58),(0x99b2f3a70e0a068ac289,39,60),(0x14dfe0be5083d13122151,39,66),(0x64935af97dc52d642a5ff,40,47),(0x4bcd1010d2ecf812c9244,40,51),(0xa86a977294cb03518e889,41,66),(0xd99c5e6dfb027e576c9ad,42,66),(0x141bc600675ebc178b941a9,44,53),(0x9de7f9d2464857d4e8e669,44,61),(0xde38bf3bcb82f6abc2f9c2,45,47),(0x437db5590711934937096e,45,51),(0x2d96bdc05b57cbe5f60805,48,52),(0x6a93d1f900a888d624807,50,57),(0x3912fe9ab8727380541ede,50,59),(0x138d3b8ebe311c13ef97878,50,60),(0x2cd8a1d6fc1f0da77ac35a,50,63),(0x4a060d2695cb517a1945a0,51,57),(0x1085f9e2895809951d0bcc9,51,59),(0x2a6c3d920c25f34154df2c,51,62),(0x25fb25e7fbb7cbc9460ad3,52,61),(0xcf4293f3b6fc636e8e6db7,52,64),(0x5d49d32b77ec67a1a190c9,54,54),(0xc64dd331e73a241bdf8638,56,59),(0x5215aef74fc63a6738e53,57,65),(0x3c1141e684be0d9227a9fe,60,60),(0x3beb90bd146a93b5e89b6b,61,61),(0x2811585fb77de886bfe317,61,62),(0x1b90b4bdf03a8fe973cea,62,64)]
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
theorem conclusion : AffineWireTree.Solves t16439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16439

namespace W113Vega13.C00.N16443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9e0a1ff,0x1001010101112,[.raw 2 0x1f77757 12 0x13c0138012e020308012f02]⟩,⟨2,0x2eb2056,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x533aa4c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0xef1361,0x1001120111000,[.raw 2 0x1f5f57f 25 0x53e0a3d053914380a34021a021802170214020f1e15012d02]⟩,⟨2,0x191b6f,0x1001210110000,[.raw 2 0x1f775ff 25 0xa401e3d0a380f3514340a24021b0a180413040d3715013f02]⟩,⟨2,0xb685537,0x110101020001,[.raw 2 0x35ddffd 14 0x12f020140013c013a013901350a]⟩,⟨2,0x3563858,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0xb469bc,0x1001010121110,[.raw 2 0x1f77757 14 0x140013c013a013901350a012f02]⟩,⟨2,0x1e9dd91,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x6460a6f,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013c0138012c020308]⟩,⟨2,0x5ee6b32,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x40a1b13,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13602013f01380134022308]⟩,⟨2,0x15cc87e,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩,⟨2,0x3f11868,0x110121001100,[.raw 2 0x35ddf5f 12 0x13e0138012d060134022204]⟩,⟨2,0x1a9e81b,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x134022204013e0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16443.length) := [(18953,0,0),(37874,0,1),(37863,0,2),(38403,0,3),(37772,0,4),(37765,0,5),(37593,0,6),(37896,0,7),(37678,0,8),(37299,0,9),(38307,0,10),(38316,0,11),(37859,0,12),(19221,1,1),(37969,1,2),(38377,1,3),(38042,1,4),(37421,1,5),(37099,1,6),(38384,1,7),(37858,1,8),(37729,1,9),(37735,1,10),(37696,1,11),(37853,1,12),(0x271ef8c,1,51),(0x6bfb64f7,1,53),(0x15e79b17,1,62),(18982,2,2),(36562,2,3),(38159,2,4),(38182,2,5),(37948,2,6),(37881,2,7),(37911,2,8),(39122,2,9),(36302,2,10),(35955,2,11),(37828,2,12),(18679,3,3),(39081,3,4),(37277,3,5),(37126,3,6),(39007,3,7),(37487,3,8),(38667,3,9),(36884,3,10),(36649,3,11),(37804,3,12),(0x3df73f21,3,35),(0x146cb81d3,3,36),(0x26d61fe5,3,44),(0x18f38174,3,46),(0x194b55d7,3,47),(0x196e1ce33,3,64),(18851,4,4),(37645,4,5),(37249,4,6),(37958,4,7),(37800,4,8),(36929,4,9),(38583,4,10),(38716,4,11),(37787,4,12),(19293,5,5),(38176,5,6),(37329,5,7),(37695,5,8),(38250,5,9),(37370,5,10),(37065,5,11),(37870,5,12),(19419,6,6),(36969,6,7),(37981,6,8),(37824,6,9),(38092,6,10),(38305,6,11),(37896,6,12),(19199,7,7),(37812,7,8),(37099,7,9),(38415,7,10),(38404,7,11),(37743,7,12),(19085,8,8),(38107,8,9),(37513,8,10),(37626,8,11),(37735,8,12),(18530,9,9),(38468,9,10),(38571,9,11),(37784,9,12),(18768,10,10),(37519,10,11),(37896,10,12),(18859,11,11),(37847,11,12),(0x6b9c4d1f,11,50),(0x229b7f0d,11,60),(18900,12,12),(0x19fcb788,14,36),(0x40d4a2a,14,58),(0x9dfd011,15,60),(0xde59afe,18,61),(0x8a97cc4,19,60),(0x857a36,24,60),(0x7c9b19f,24,61),(0x319903f,26,56),(0x134b6874,26,60),(0x90c4325,27,60),(0x2bc6d9c,28,60),(0x706273f,31,60),(0x28186bc3,33,56),(0xe1eb0c3,33,60),(0x537a5bf4,34,60),(0x2405a407,35,46),(0x2950caa1,35,48),(0x21bc08e2,35,51),(0x9f4fb7d,35,61),(0x394754a1,35,62),(0x67b49e0f,36,50),(0x47a9f4e,36,55),(0xf103f53d,36,58),(0x46f5a252,36,62),(0x86ee62d6,36,64),(0x2b88c6,40,61),(0x5c0252d3,44,56),(0xf39a63b,46,50),(0x79f75ab1,46,58),(0x9d830f02,46,64),(0x207c68cc,47,58),(0x246c4e69,47,59),(0x4e4a874,47,60),(0x42852eab,47,61),(0x3cb8c1ad,48,61),(0x6618d68,48,64),(0x461b7ffb,50,56),(0x1f050576,50,61),(0x1217f63e,51,52),(0x148a66f2,51,59),(0x491d125,52,53),(0x3c67d6ad,53,56),(0x22ace310,53,61),(0x2482ed24,53,64),(0x629221c5,56,58),(0x16acd476,56,60),(0xc71007e,56,62),(0xec990fca,56,64),(0x54896c8b,58,62),(0x8b1aee3,59,61),(0x478f6c83,60,64),(0xb58300c,61,61),(0x2778f468,61,62),(0x3e993762,61,64),(0x19dd2112,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x119206,![12,-6,33,26,14,24,-28,11,-13,-14,-25,-40,0]),(0x181bb5,![11,-17,-35,-1,5,-10,20,-4,-11,-17,31,40,0]),(0x4c636,![12,25,-23,27,27,-25,-39,40,-8,-4,-1,-2,1]),(0x47a7b,![11,-4,-35,-40,20,-17,16,1,13,20,-17,-25,-1]),(0x192638f,![4,0,-4,1,2,-2,-2,-1,-1,-1,4,0,0]),(0x4eb89,![3,-3,-17,-26,-3,4,40,-29,-2,5,12,7,-21]),(0x7cc5b,![9,-10,3,7,-3,40,-4,-12,-33,3,1,-19,7]),(0x3f3c6bb,![1,1,-4,-3,3,-1,0,2,-1,4,-3,-4,0]),(0x60be8,![13,7,-35,-34,29,-10,-4,24,-7,36,-34,-40,2]),(0x6157b7b,![1,-1,-4,-1,0,-3,1,-1,1,0,4,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t16443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16443

namespace W113Vega13.C00.N16445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x27086ddd1c1586faf2499c,0x1001010111002,[.raw 2 0x1f7757f 12 0x1410222020c060140020b04]⟩,⟨2,0x782aa873d008cf96dee54,0x1001210111000,[.raw 2 0x1f7757f 25 0xa3d0a390f380534041802170214020f0a0c1e130140020b04]⟩,⟨2,0x7247eca1afcc1e0ff80ec,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x7de71f5e78f94150d08,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x167d72de2fa2246014591c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x123690a0111559a2acdb8,0x1120110000,[.raw 2 0x3f5f5ff 29 0x143d143b0f3805330531052e052c021d0618020f2315012d020c020306]⟩,⟨2,0x5e2bfc082f5db3c9ff1e4,0x1001120110000,[.raw 2 0x1f5f5ff 29 0x283d19380a351934052e052c0a2410180413020e080d4617012d020304]⟩,⟨2,0x5dfac94694cb227660f44,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x9a6b05b811fe112f4934,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x14001380134022308013e0222020b06]⟩,⟨2,0x816dfddef83cc42520ccc,0x1101001210011,[.raw 2 0x177ddf5 16 0x140013801340223020b0a013e022204]⟩,⟨2,0x1274af5acdb85619a6878,0x1001210101110,[.raw 2 0x1f77757 16 0x13e013a01380134012e020c0c012f02]⟩,⟨2,0xd00be5fa22218105e20b8,0x110101000112,[.raw 2 0x35ddfd7 12 0x140020b0401410222020c06]⟩,⟨2,0x1d11539668e6cab7ef1b40,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0xc7a04edca4521164425a8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x6344fb9e689f511c4ba60,0x1012011000011,[.raw 2 0x1df5ff5 17 0x12b020141013a02380133012c0202020d]⟩,⟨2,0x7242f8df81ab71726b940,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x113827b3c1d86e8243af1c,0x20110101100,[.raw 2 0x3fd775f 12 0x13e0222040132020c020b06]⟩,⟨2,0x4e9d3ed42221fe479bdb8,0x1021010011,[.raw 2 0x3f7ddf5 12 0x13b02013e0222020c020b08]⟩,⟨2,0xc37d25e504e8eec3c70e4,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13e0222040140013801340223020b0a]⟩,⟨2,0x9c6935a72039ea255fe00,0x110101201100,[.raw 2 0x35ddf5f 16 0x140013e01380223020b0a0134022204]⟩,⟨2,0xa999db209d453275bf204,0x1020110101100,[.raw 2 0x1fd775f 12 0x13e0222020c060132020b04]⟩,⟨2,0x1d4de2f80915378f6f7e0,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x1319d7e3988153e5eb7b6c,0x102101111000,[.raw 2 0x37dd57f 32 0x4b41053d413a32394b380f3255310a2f1e2c03270a230e20161201e11b013002]⟩,⟨2,0xc5c6534384d443cd9664,0x1110101200110,[.raw 2 0x15ddfd7 41 0x553d02ca3c03db3a2d35019132018c2f02cf2c1127018c235a13140e040d08fe0c05f81b0141022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16445.length) := [(0x6c5137bd5c99010d699518,3,26),(0x432ba46c3a77dd838e56b0,13,64),(0x13622d45e50393d17e6824,14,44),(0x7087039bbc19409aeeb640,14,45),(0x4aecf83de8eddfe089814,14,51),(0x7e72cf76596469e09eefdc,14,59),(0x38bc7502100d27939d6dc4,15,64),(0x7518b03f5ce928ba843f8,16,22),(0x9bb8b893f0dbd2d76a69a0,16,35),(0xad8f80d9a00eb5e16ae18,16,46),(0x1824794c1e58a2f25d00d0,16,65),(0x4a9fd7c0a3faae4df65c8,17,56),(0xd69e25fe35f0925e3de4,18,59),(0x23f80c1037bf56d48e82e4,20,60),(0xb4258297fe295919e73680,22,60),(0x6806bd64b7e6c8b62525fc,22,61),(0x8f53b7357c2a8eefc5f18,23,58),(0x3308e10f326bfefa13ad80,24,35),(0x22a2057d67a87c18c5bcf0,24,58),(0xb2448b9afcffecfd7eb30,25,50),(0x9a67c35d494322d6b71bac,25,56),(0x28d9568f3de4fe0d18c3f4,25,65),(0xf63c0221b36818d69c810,26,26),(0x129b7b672383f3fbdcafc40,26,35),(0x8f53eac5819878901bcb94,26,56),(0x1515fea17814df147eb698,26,57),(0x2455a50d9b6384f2a7491c,26,65),(0xcbeb7a93cfc9b3ac945b0,29,59),(0x4c437d0399d69b15ed1710,30,35),(0x214e2ca2aaad8d538aa170,30,56),(0x5ecdc14f75581beb4c7504,31,58),(0x18ec8496459d3281d660bc,32,61),(0x2811adb74fd72b0a5af848,33,36),(0x7ab98f5243ae9c6d944398,33,56),(0x28e59ca9ac74f9ad10ec36,33,64),(0x32f4a1e058f78e9b500e14,33,65),(0x4a4b7903590cf5199e8b4,35,39),(0x30d0f80c0cb75fef146554,35,61),(0x1e248a8e6473eca022e38b8,35,65),(0xca06446e3a42966b4c0c8,38,56),(0xb111b7d3a3f65ebe40fa,39,44),(0x3193dc8937ad30d55fe18,39,50),(0x25763e599d61b40d3766a,39,53),(0x159e00b22aa0cc5a957e0,39,61),(0x8a0e52d81fb614bf7c3e,40,58),(0xbcfc7576e97fb2d6dea8,40,61),(0x4cff5d74285d0e462d210,40,65),(0x918d74cfa5e6519934368,42,56),(0x575ef6ab5c672966f573d6,44,56),(0x1a67bbb127c1f0173d7af4f,44,64),(0x126035328811e348534414,46,51),(0xd74ccbd0e321d6468c6594,46,53),(0xff468795635c0ac0e8362,46,58),(0x537e243c9a5d430475116c,46,59),(0x1266a7b67e9e5947288bc6,50,59),(0xfc7bf81eec8900a80f489a,50,64),(0x20a1443ac7d79c14b16f76,50,65),(0xb6cf176a8d9e596732e417,52,64),(0x1eec5c006201096d1c4fee,53,53),(0x13ead7a03db3296c9e44bb,53,64),(0x54dd02af4713490b68bbf8,55,61),(0x5f37af75420008c600dee,57,65),(0x293f7d19f47fb9ecd0b6fe,58,61),(0x1d434312f24152ed24f994,60,60),(0x54d6c40c610f0ca6e68a74,61,61),(0x908b7285153a3da08ab24,61,63),(0x8883138a4f68fd66e3f25e,61,65),(0x1c0c1beee4d5532ef8b899,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16445

namespace W113Vega13.C00.N16447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1ff1a19c400f8def4ee6ecc,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x375bceb420571c142d2f02,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x3a9654a07d00baada44eb8,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201380133012c020308]⟩,⟨2,0x118b3e6b386d151688518e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xaf8f53d1967966d456a58,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xe3b0a2b29d4c524e1c7b32,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350203040137020b04]⟩,⟨2,0x16357f4ee5d64cb42779d60,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x58a0c541c4ceb05caea4e4,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x79bc849faf65f6fcb6fe22,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2888476bc6c855521f7a28c,0x110201000011,[.raw 2 0x35fdff5 22 0x14202012a01290128012701261421141a461801af11]⟩,⟨2,0x2c9cd1d41836c7f1579d1e,0x2101111000,[.raw 2 0x3fdd57f 18 0x142013e01390138013502230c0130020b04]⟩,⟨2,0x48f2c1fd745f0d0d6a4604,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x44a20b8b2c1286bbc40d0,0x1002101111000,[.raw 2 0x1fdd57f 16 0x140013e0238013402230a0133020b04]⟩,⟨2,0xce803d219c5340c8c8088c,0x1001102110000,[.raw 2 0x1f5f5ff 18 0x142013e01380135013402230c012d020304]⟩,⟨2,0xf5189526a31bc504111f0,0x1102101111000,[.raw 2 0x17dd57f 23 0x542053e23381e3401270a230a200a1202113c13013302]⟩,⟨2,0x511cbaa493f24edc6c9e44,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x6f0c44730fc35f9ec23f30,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4e42728dbcb67e164ecd14,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x3e31b4a11d63c768c4eb12,0x1011010200011,[.raw 2 0x1d77ff5 25 0xa420f3d0a380a300a2304190a160213040d2313012c020304]⟩,⟨2,0x9df9a238ff128595f1879a,0x1021010111100,[.raw 2 0x1f7755f 25 0xa3e0a3805320a3014230220021a0218020f020d0f15014202]⟩,⟨2,0x9870b68520d221ab9aafc2,0x20110101100,[.raw 2 0x3fd775f 12 0x13e0222040132020c020b06]⟩,⟨2,0x14aa27f3b2a321c983c2ab0,0x110101200100,[.raw 2 0x35ddfdf 27 0x142013e01350223020b0a0542053d0538061a0219020d14030f0f]⟩,⟨2,0x2536f232bee5afbad68cb0,0x120110101100,[.raw 2 0x37d775f 12 0x13e0222020b060132020c04]⟩,⟨2,0x5e78f164dc2535fb12741e,0x12010000111,[.raw 2 0x3df7fd5 23 0x133020542053e23381e3401270a230a200a1202113c13]⟩,⟨2,0xb51553bdeba58381b73d0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x12497db534192e6427f8a6,0x1001012111000,[.raw 2 0x1f7757f 19 0x13e013801340223080142013f0135012d0209]⟩,⟨2,0x2050c3da2da41129c372ea,0x1001210101110,[.raw 2 0x1f77757 16 0x141013e01380134012e02030c012f02]⟩,⟨2,0x8367394153d2929fc1f45a,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b04013e022204]⟩,⟨2,0x109064f4c0bbf4f69ab2be,0x1001011210001,[.raw 2 0x1f75dfd 23 0x53d053c053b0534052f142304180412020e0f13013a02]⟩,⟨2,0x9e81a3a5fd1a4de5e9fe0,0x1021010011,[.raw 2 0x3f7ddf5 12 0x13b02013e0222020c020b08]⟩,⟨2,0x950c6443fbfcce256476d4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13402013e0222020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16447.length) := [(0x171cb9bee088390b54c21c8,13,14),(0x2c349d477b23d3b5e832d9c,13,47),(0x2d24893e0afd03af308cb8,14,14),(0xcbf8c4ec684f34f4b8d88,14,16),(0x64fa392a8afc946de7b8e,14,45),(0xaed21de139e555cab63a7c,14,59),(0x13fad3705206ac5ff9b3154,15,26),(0x38b9dcd85b3a92a11559b24,15,36),(0x1c10410513cabcbe9e98de,16,46),(0x25f3a5fbde65f42a6ba9dba,16,51),(0x3e35d1e7db0b6aab27f05ea,17,44),(0x22acbea1698d05865fd73aa,17,56),(0x147ddb9e45ca2116a361fb8,18,33),(0xdc816c68f7fd71bb1615a6,18,50),(0x13cbb3a7238a34e2380474,22,35),(0xfb21d978ebac6b8eeb5f80,22,45),(0x3115f191feaabeed9c3868c,22,60),(0x12f44f2b5e28c95f3d433c8,22,61),(0x2309398463e66f03843072,23,56),(0x131c1e593a713670b81deb0,24,24),(0x30a51ea05cc812c8aab0a6,24,56),(0x753133052e05982739c2fdc,25,50),(0x6953a6afb50fb436981cbf0,25,56),(0x449fdab3ebf5ba33ac6c80,26,26),(0x76150ce7543647b855511d0,26,35),(0x2181371f3bd7cf103f31738,26,56),(0x5adb4e101eab403a263904,27,61),(0xd6a56c85c54bc4d296534,28,57),(0x26ef001da3d148fa41580b6,29,45),(0xfcf9a5b94feedb0bef0602,29,66),(0x19d1d1c10ec73e9885bdd70,30,66),(0x12e28f37d8521b4c324be58,31,35),(0x8d1f085e13644953156144,31,45),(0x3ad3750ee63deec21cd1cb2,32,62),(0x218b34219fb09a640e2e7c0,32,66),(0x377441b159bca84fdab77b4,33,35),(0x103e09838e6631edc9b258,33,44),(0x8150c0289bdcbb714c5da96,33,66),(0x12b59ca4f6d8a9909656442,35,42),(0x6e4f304b5e935c1a0c0e08,38,56),(0x3f665db60ee28239824f4,38,60),(0x1bbbbd53037e73cdea4935,38,62),(0x1222cee3660dcc2045330e,39,53),(0x18709467773003102f12d4,39,65),(0x37e7d73a85d006217438e,40,57),(0xc34044d0aa22b17090931,40,59),(0x5a026d264fc8a2ddec3b91,40,61),(0x59b135f8c2dc86f1e3ad88,41,66),(0x11ec785595601504d514c2,42,45),(0xb83a65da52757b325f57e,42,61),(0x9875c6fe7416b31060ff8,42,66),(0x5b3b4bf23b425a42bde243f,44,53),(0x202b1703888403c6a43e9f,44,65),(0x366f81ff9ed12ac0b2ea652,45,51),(0x9a9546bb93362d561c966a4,50,62),(0x2e2ea9b829adb2468183cc9,51,61),(0x25ad5d86dbb0ba18217b4c1,52,53),(0x247c74d83798984bbbaff7,53,62),(0x4d3505c1f97f1562c2abcc8,54,61),(0x1a42b780b6a01b326cc898d,60,60),(0x43e89a635a54dfcdf791ad1,62,65)]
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
theorem conclusion : AffineWireTree.Solves t16447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16447

namespace W113Vega13.C00.N16448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xe5c2767505ca9fc,0x1102111000,[.raw 2 0x3f5f57f 16 0x140013e013b023802230a013c020b04]⟩,⟨2,0x31ad22698222d9dc,0x1001010111200,[.raw 2 0x1f7757f 8 0x142020140020b04]⟩,⟨2,0x1096ce62d0f7be98,0x2101111000,[.raw 2 0x3fdd57f 16 0x140013e013b023802230a0130020b04]⟩,⟨2,0x5d2f5001d697c24,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201420141013906]⟩,⟨2,0xfab808dd42e8ee0,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xad0c869e1de75e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x9939a4eaf623254,0x120100111100,[.raw 2 0x37df55f 10 0x142013a012f06012b02]⟩,⟨2,0x49437c7ed6f53a2,0x1120100110100,[.raw 2 0x17df5df 12 0x1420141012f060137020304]⟩,⟨2,0x61f8ad0414eee4,0x1120100111100,[.raw 2 0x17df55f 12 0x1420141012f020308013702]⟩,⟨2,0x4c1db77378900f0,0x110121001100,[.raw 2 0x35ddf5f 10 0x13e020b040134022204]⟩,⟨2,0x121846000c58abfa,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13e0222040140013801340223020b0a]⟩,⟨2,0x48fb332e17cd674,0x110110201100,[.raw 2 0x35d7f5f 18 0x142013f013d020b08014001380134022308]⟩,⟨2,0x2633c3d2c784e4,0x1010110201100,[.raw 2 0x1dd7f5f 20 0x142013f013d020c080140013b01380223020b0a]⟩,⟨2,0xecb819f6978448,0x1201111000,[.raw 2 0x3f7d57f 18 0x140013e013b023802230a01300224020b06]⟩,⟨2,0x10a7a672a3d829a,0x1001201111000,[.raw 2 0x1f7d57f 18 0x140013e0238013402230a01330224020b06]⟩,⟨2,0x146c8474f9c2c256,0x21011000011,[.raw 2 0x3f75ff5 12 0x1370201420141012f020308]⟩,⟨2,0x173f15b937b09126,0x12011000011,[.raw 2 0x3df5ff5 15 0x137020142013f01380135020b020b]⟩,⟨2,0x236bc81c6e67a9c,0x112011001011,[.raw 2 0x35f5f75 10 0x137020b020306013502]⟩,⟨2,0xdca4db83fc80da,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020142013a012f06]⟩,⟨2,0x960be7c0f38f7c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7f7148fb8ef275a,0x110101000211,[.raw 2 0x35ddff5 8 0x140020b04014202]⟩,⟨2,0x8a42116570d0eb8,0x110101020011,[.raw 2 0x35ddff5 10 0x1410139012f06014202]⟩,⟨2,0x1427c93abf6bda68,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16448.length) := [(0x1abf4f5c9a18be3c4,3,33),(0x64f5279248c506dc,12,33),(0x574a1e467c29ca84,14,45),(0x1363ab60123d791e,14,59),(0x205e248d5504b5fc,16,36),(0x3613ea1169584d6,16,45),(0x16c5053864650c3e,16,61),(0x1be9cac69e359eba,17,64),(0x205e248d5504b5fc,18,36),(0x1d1ec900930f6cb4,18,50),(0x4be8ebb9622c426e,22,60),(0x74f60c6983d3fd92,22,61),(0x9c27a251643d916,23,56),(0x2688de3bcd60eb40,24,35),(0xb8d93d29be707238,25,56),(0x301fd60ed14ce2ac,25,64),(0x975a814e3267108,26,26),(0x132d84f35cfcdb544,26,35),(0x14348d8abf85ed44,26,36),(0x80d2a5f0be650d94,26,56),(0x2289f789264a09d6,26,57),(0x2c2ddfacbfa171ec,26,66),(0x4ad5f8b782603954,27,35),(0x5e10bbaf86ceda0,29,35),(0x2a4281c6bfe8caa0,30,56),(0x2bbae0a2216c3ad8,31,35),(0x150f354f15146fe6,31,56),(0x359614b8fa699018,32,56),(0x3bced80a4ad0160a,32,61),(0x2bc10dba5db5e02a,32,64),(0x100c39747e7eb5894,33,35),(0x165f73e8976df5c2c,33,36),(0x6579ba6e1d3c008,33,60),(0x208fdfd4a9af272a,33,61),(0x418a7380eb296f98,35,51),(0x3f24ff10a7240bd8,35,64),(0xbc1ba5b9dbb7e4f,38,56),(0x1f0c2ad7fd54d85,38,59),(0x2e97a800eb4be12,39,59),(0x34000c35dc3b1c1,39,64),(0x3d97f1aaec79fb4,40,61),(0x2c7159eb569a9,42,56),(0x814f0c7db1fec34a,43,60),(0x17fe0103e26063da,44,44),(0x17a6243437e01a94,44,46),(0xb25e573cad6c563b,44,56),(0xc91b8a719be6536c,44,64),(0x5299461e9f7b96d,45,45),(0xc8655ad9743585a,46,59),(0x9d5c4f643f1cab,47,57),(0x8d01b7cecc3392d,50,52),(0xa7f4a156e361f29c,50,57),(0x2b86f05d805c72ba,50,61),(0xc2ced49d70ad7c2,50,64),(0x6c8d8a4ac6b1a07c,51,59),(0x4e2edaec56c53619,52,53),(0x372c094050641ac0,53,59),(0x4fd195cc39fa1056,57,61),(0x9d5c4f643f1cab,57,65),(0x2750dc8e1681f9f9,58,61),(0x61419844da1237f7,60,64),(0x3d6b24cc0f24b2a3,61,61),(0x15a3d8131306f48e,61,62),(0x855008b3c191c1e,62,64),(0x591ec6ddb09b8b2f,66,66)]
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
theorem conclusion : AffineWireTree.Solves t16448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16448

namespace W113Vega13.C00.N16449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x113f121c09b10720ad7c4a8,0x1102101110000,[.raw 2 0x17dd5ff 10 0x131020c040133020304]⟩,⟨2,0x6bc4b504e1fc027d9d8da,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6a552ce74bb1542584ee42,0x1010101112,[.raw 2 0x3f77757 10 0x12e020304012f020c04]⟩,⟨2,0xf11ad9765db7cd5d128b70,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x7695c7589f50c15d5cde16,0x102100111100,[.raw 2 0x37df55f 12 0x1380133012c020308012b02]⟩,⟨2,0xe8474883ffd5b3ecda76a0,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0xa25dfc6a3fc66a4fccab2e,0x101100111002,[.raw 2 0x375f57f 12 0x138012f012e020308013c02]⟩,⟨2,0xbc0eb577324f78c2410280,0x1020110001,[.raw 2 0x3f7f5fd 22 0x13f012f012e020308013e013a01380134012d020c0c]⟩,⟨2,0x59cc7d81796aaf63fb162c,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x13f020004013e013a01380134012d0a]⟩,⟨2,0x3f72d5e7e4d1d1b2e6b2c,0x1120110000,[.raw 2 0x3f5f5ff 29 0x143d143b0f3805330531052e052c021d0618020f2315012d020c020306]⟩,⟨2,0x2ada2b14e18c275ed7b4d10,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13f02012a01290128012701261421461f141a01af11]⟩,⟨2,0x143f3a5d1d8389031dad946,0x1001010120000,[.raw 2 0x1f777ff 20 0x13f02012a01290128012701265a21141a01af0f]⟩,⟨2,0x590e3d09430a870a35dd10,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020f3f053c0a3a0a3905300221021a041102100f13]⟩,⟨2,0x842e882814c5af63f66ada,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02323f053c0a3a05320a3002270e210220021a10161e033c17]⟩,⟨2,0xb188b6d147d80f1fded7b0,0x120101011001,[.raw 2 0x37ddd7d 35 0x12f02030401cd3f233c733a2d352d335a32503005271220121a24152810120e02d41b]⟩,⟨2,0x87eb4cb8912cf11e4d489c,0x110101021101,[.raw 2 0x35ddf5d 14 0x12f0203020206013f013a013406]⟩,⟨2,0x8c417eb999de360e96412e,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013f02]⟩,⟨2,0x1e241b466c6b05fd4b9ea2e,0x1021010100110,[.raw 2 0x1f777d7 35 0x1cd3f233c733a2d352d335a32503005271220121a24152810120e02d41b012f020304]⟩,⟨2,0x1f39dd00aaa6700d1df060,0x120101110000,[.raw 2 0x37dd5ff 33 0x463f373a053905380f3201822f0a2c032728242823142010190187190130020304]⟩,⟨2,0x5c16911c762f98e57bf0c2,0x1120101110000,[.raw 2 0x17dd5ff 32 0x323f0a3a0f32412f02273224322304210c200613021001820c50190133020304]⟩,⟨2,0x4835495494f62982fe6c1a,0x110121001110,[.raw 2 0x35ddf57 16 0x13e013a01380134012d0a013f020004]⟩,⟨2,0x30a277ecd3f8b741f76b72,0x110101020101,[.raw 2 0x35ddfdd 14 0x12f020204013f013a0139020c08]⟩,⟨2,0xc02c63f31580ca48bb19ac,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013802]⟩,⟨2,0x7b4422d37554a8deca5bc8,0x2010011000111,[.raw 2 0x3df5fd5 6 0x13c02013802]⟩,⟨2,0x30cdb6d34d486ac07d85e,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201380133012c020308]⟩,⟨2,0x17ea8d6230240d4b10fc9a,0x1010011000121,[.raw 2 0x1df5fdd 10 0x13c02013b013a013806]⟩,⟨2,0x12d8b28aeba81bbce2da08,0x12010000111,[.raw 2 0x3df7fd5 25 0x13302053f0f3914380532052f0a2c012704200812280c2d15]⟩,⟨2,0x37865fd727786bf60198e2,0x110021001111,[.raw 2 0x35fdf55 28 0x12d02030401963f4b3d4b384b34032a02290196241e1d501802de13]⟩,⟨2,0x4dc03299f6e5631bb6974,0x20110101100,[.raw 2 0x3fd775f 14 0x13602030401380132012d020c08]⟩,⟨2,0x1149d741809fdfc56ae56a2,0x10010201111,[.raw 2 0x3df7f55 14 0x133022402230203080131020c04]⟩,⟨2,0xb15587bf8568ca03c3c86e,0x10210001111,[.raw 2 0x3df7f55 12 0x13302240203060131020c04]⟩,⟨2,0x22c11584869a58434bf3e,0x1020110101100,[.raw 2 0x1fd775f 14 0x136020c02030601380132012d06]⟩,⟨2,0x232be4cdd86d566f2d5ec6,0x1021010101100,[.raw 2 0x1f7775f 16 0x13e01380130022308013a0134012f06]⟩,⟨2,0x2350ca4e5dd101d56a346a,0x1010010201111,[.raw 2 0x1df7f55 10 0x13c0222020306013102]⟩,⟨2,0xe81069936a4786df90d2c,0x10211001110,[.raw 2 0x3df5f57 16 0x13e013a0134060138012f012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16449.length) := [(0x4ef65d57a69882840cb3d2,3,40),(0x254726d639def2f7391fa4,14,14),(0xa55f0c62e534a335bf8c70,14,16),(0x33fd4330be3d3a8b5ec16,14,39),(0x1c93086220283a63a6889c2,14,43),(0x1f1aea6f114dd1e33fe137a,16,46),(0x1a48895ce7203ebd0968fd8,16,48),(0x1607f8ae30fecfba51a6d18,17,36),(0x2e55e6321a8640f0032358,17,39),(0x29c5b5f5e20cf710a446b78,17,53),(0x2b0934833475b11c54b3350,17,56),(0x9d745f1af76b0606a70fbc,17,58),(0xad8661bae9595fdc2bc3aa,17,61),(0x9fea499a1755bffbee2488,18,25),(0x29d572baa7f726cecab200,18,39),(0x21608e2efdaab6d1d8da582,18,57),(0x193c98239fa2276744d3bfa,18,61),(0x1d2d8fa155f3f6b5e8baf36,18,63),(0xb72191c86a9121d8ab5148,19,29),(0x2675406a94361f37aedb0ae,19,56),(0x260cff1a71d4fd71f002aec,20,60),(0xa8cfa4cd9edb2251ebeed8,21,60),(0x22023e4b129137790d4f4e8,22,22),(0x2916338a66b0e25154fb832,22,58),(0xeb71a8fa97cc0c8db4ae70,22,63),(0x877b3b42a8c04e7536815a4,23,63),(0x1b8979066a7c1f1a1f001a0,24,35),(0xc1965ad839f0c3ebd2e5e56,24,58),(0x645abd02d8f11d1d94a50e2,24,63),(0x47761ad5fa849a9666af04,25,50),(0x3d7712d5a5c8a2aff52a460,25,51),(0x50ff50bcc084d1b865f4032,25,53),(0x7b93a4bfd6acdf4dd6b3902,26,63),(0x3cf5b50023406fc7f9619aa,28,61),(0x1b7f1c0e382743c668b1ff8,31,31),(0x1f9ca5f2a19c5f6fddcc026,31,61),(0x235ad4281a972c58d088708,32,53),(0x2e8c82352d28e4042331cee,33,58),(0x56dcdd4d89f2885a7bd83e,36,39),(0x57e2a5604807c5382123ce,38,56),(0x2137b1ed9fe9644e339b11,38,58),(0x47934909c211fe3adbb06,39,39),(0x91bc7a623f2c52cd916d09,39,46),(0x1b017223d709956be91e0f,39,53),(0x763ba074b2a4becda0b2c,39,60),(0x3ec32756b472ae2eca73a7,39,62),(0x1e6619f0651f587f6b160c,40,55),(0xd35f1e28041e7509276946,42,58),(0x5d6534a27f33ce8246a8b9,42,59),(0x6916cd063fd2fa7f7cdcb2,42,60),(0x1050da2641b06db2bcf2410,42,63),(0x11a8e69d814755a5ce94167,44,53),(0x4fa859e24bdd57641a5928,46,61),(0x1f372ff89a0967c0b4834b,46,63),(0x36b2fc198d13862a9f82790,50,50),(0x60b45ce75316bf50123a121,55,55),(0x4256226e4002630d81f2ef6,61,62)]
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
theorem conclusion : AffineWireTree.Solves t16449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16449

namespace W113Vega13.C00.N16451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x430344e2f65a65c944644405c,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x392b2e306c848ae6ecf8688ac,0x101102110000,[.raw 2 0x375f5ff 8 0x13102013c020304]⟩,⟨2,0x3b73f14ad72ed1db6c2c6b990,0x101120110000,[.raw 2 0x375f5ff 29 0x193d1e3b41380a330531052e232d0a2c021b0418040f2d17013c020304]⟩,⟨2,0x60e987c145bd213bde996102e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xad22ab3537e0ba278936b152,0x1101200111000,[.raw 2 0x177f57f 17 0x13802053d053c0a350532081f02190f0d]⟩,⟨2,0x5b79b5a4e99efe481236cf4e4,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x20286e1335105a1db58922f4,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0xdeac2deaac0291bc868148dc,0x1001010121000,[.raw 2 0x1f7777f 33 0x13f020f3e143c0a36053401e130052d01f02c0829142401ba21101d040f03f419]⟩,⟨2,0x15e9c1b2d4324d8a03fea00948,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13f02193c5a2d192c012a022901b4240a211e1f381b0a1a0a0f02b117]⟩,⟨2,0x18ad96ceeb086c279e3c3818e,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13502030401380137012d06]⟩,⟨2,0x74fc798ae3f28df6f2dbda51c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xc55afd3afe66b42f06234a9a,0x1100101110200,[.raw 2 0x17dd5ff 10 0x12c020c040133020304]⟩,⟨2,0x3d68a367a68b8718ad8ad9d22,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0x7e6eee7104c1ac90be6de84a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x33d640ea52c72f0e873b633b8,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x1caf32fb25f96f123717bde8c,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013802]⟩,⟨2,0x3d4fcfc47cd725b4174026c0e,0x12010000111,[.raw 2 0x3df7fd5 25 0x133020f3f0a3805340532052f0a2c0127042108120a0c2315]⟩,⟨2,0x33f5870a011a6c3992cb65cb4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x233faa36ed43712640bdfcbca,0x1010200111,[.raw 2 0x3f77fd5 31 0x12e021e3f053e0a3c0a3a0532192f012714240a230421042004121e0c1e1b]⟩,⟨2,0x36d6437ee61381daccea6ab3a,0x110021000111,[.raw 2 0x35fdfd5 30 0x12d022d3f193d19393238193401283224081d1c1808170a14081001a519]⟩,⟨2,0x4f4b103c9daa1fd54731ee74,0x110101020111,[.raw 2 0x35ddfd5 33 0xf3e143c0a36053401e130052d01f02c0829142401ba21101d040f03f419013f02]⟩,⟨2,0x17b9bce41fc2d1fb2883afabe,0x1001010200111,[.raw 2 0x1f77fd5 33 0x12e020c044b3f053d233a0f390f325a2f03273c2446230c210e20021908126e1b]⟩,⟨2,0xc4d30af95509b747f7ece8f42,0x120101010001,[.raw 2 0x37dddfd 26 0x12f02413f0a3c143a2d32373004271220121a12160e10019b15]⟩,⟨2,0x129a582bbaae84af63c75073c,0x1001010121010,[.raw 2 0x1f77777 12 0x13f013a013406012f020204]⟩,⟨2,0x46749f0aa91b2cbbe851debf2,0x110101021011,[.raw 2 0x35ddf75 16 0x13a0139012f020c08013f0130012c06]⟩,⟨2,0x1553f46327836e06b1934ce44,0x20110100100,[.raw 2 0x3fd77df 14 0x1360201380132012d020c02030a]⟩,⟨2,0x13e61129ddef5bae6457b4c0e,0x10110200100,[.raw 2 0x3dd7fdf 29 0x136020f3f463e233c19390a320a2f142c02271e230821101278035519]⟩,⟨2,0x28db957b33d1d3d48ca10fbea,0x1020110100100,[.raw 2 0x1fd77df 14 0x136020c0401380132012d020308]⟩,⟨2,0x24db8046e35297c529d874fc0,0x1010121010,[.raw 2 0x3f77777 14 0x13f013b013a06012f020c020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16451.length) := [(0x31eb38b9bf04f28ce308bd8b0,3,40),(0x4d705edad071e97b9546e2f20,3,41),(0x833e7ec018a2d9d3ccf34cde0,13,18),(0xe29a392dbbf2ac5745331f23e,13,57),(0xd5d54e83afe1030eb097230b0,14,14),(0xa16436882dac88180e22ece4,14,31),(0xe920ff49a965575c7c220ec2,14,39),(0x993e7b27110aa929d69a957c,14,57),(0x3ebe282d9bb9ec0d65ea9cea4,15,58),(0x72661010267c966e00646aa40,16,58),(0xc5229674ed54f3b07a46fca0,17,39),(0x96c9adc163451cb93015baf3e,17,44),(0x41c0c051fd27195436611e58a,17,62),(0x761f5f16607b448cc5ce91e0,18,25),(0x43d67a5d226c0c877a1236b0,18,39),(0x3b4abdd5ad99deb9609b780c4,19,56),(0x82bcae3b42d8a73f3476bbf50,20,60),(0x1d2e8605104984f5d2ca37d0,20,61),(0x195559eed6466352405caa5444,22,46),(0x36493a89b177db1244e0419d74,22,60),(0x17b4fc1c1455142210761a1070,22,61),(0x11ac649df5588cf9c82ec6990,23,63),(0x42503270bd607b0304c4b3ce6,24,46),(0x11a46e71e80ffdad752d235d3a,24,62),(0x17ce7f920a74dafe075b958488,24,63),(0xacd65bc10a310930619e2098,25,50),(0x183b859c36b2a8a8200f8425a4,25,53),(0x7947afbe7d4d83572455df41e,26,46),(0xe36cde1503a96a4577d547520,26,62),(0x171755a294a0def9b22fbefd28,26,63),(0x1f0b5b47f6502d48460b5b0164,27,61),(0x21a912733bbae4c8906a67811e,27,62),(0x156760f5f0926fb2ab83f989de,28,61),(0x432d7684b62107b434ee37d9e,29,50),(0x120f9598c1fa94384f353f93b6,29,59),(0x1b087a3caa476ca5f1c76bb08,31,39),(0xcc51f120f9c6000106bfae9ae,31,60),(0xe9478b035c8704188137da2,33,58),(0x3985862653d2d2db8962045d4,36,38),(0x72f4041d7bf24de1ddde04686,36,39),(0x2408f8fa15f137068e24ddb91,38,61),(0x2752e38d25ec6aa993d2e66,38,62),(0x1135a67cd44ef67db9807106,39,39),(0x31cdc849360a17783ecc1f87e,39,46),(0x3678303d274799b6880fd2e11,39,53),(0x118b4e6a43f49da128cc6201d,39,59),(0xcb97f35adf8d8e183727290d,39,60),(0xdafae287e22a6967df6ba0c3,40,57),(0x230d37cec22e31053cc70e699,40,60),(0xc3ff92497b148ab852d6fcb7,40,61),(0x2465253bebae598913690d30c,40,62),(0x14c35b03ede88e8130cb3c172,40,63),(0x213d16a56537966c8443a19b,41,50),(0xe977e4210c3a35c8b3203663,41,56),(0x1613a54559fba23711a1909f2,41,62),(0x31852d37d79a596938e84fb98,42,59),(0x1e18fd521262f2ec7f2fe6ad5,42,61),(0x1a703e8290dd24e1e9905a7a5,42,62),(0x41ac6aa3db563be475cc0736,42,63),(0x27502b6cca7b7dd6e7997766ec,44,53),(0x72a681b2a06be4f3b95a73df2,46,51),(0x1669cfaf12292f25651d045d01,53,53),(0x1114d3d36f2a94f92b924f8fd2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16451

namespace W113Vega13.C00.N16452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x35f3c44ead6778cf191c,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x95f7074db9e72974086,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x320ab9f8599a0f12a06,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xf57f701414c9cbeaf08,0x1001210111000,[.raw 2 0x1f7757f 23 0xa3d0a390f380534041802170214020f0a0c1e13013f02]⟩,⟨2,0x938489bb8c2aca54e60,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x484b867cd4c640aa32e,0x1001120110000,[.raw 2 0x1f5f5ff 34 0xa3e503d28380f353734052f0a2c021b221808130210040e0a0d01871b012d020304]⟩,⟨2,0x66e3d3ea98ca1ffd524,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa3d0a390f380534041802170214020f0a0c1e13012d02]⟩,⟨2,0x71d821780203d03c7e,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x860c1d0d36d7cf19c4,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xb488ba5ef3ffe0afb0,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xd2f2af83c68e2cac8c,0x1101201011011,[.raw 2 0x177dd75 12 0x13f01390138020c08013602]⟩,⟨2,0xca0ee0fe5f7fc00f7a6,0x110201001111,[.raw 2 0x35fdf55 34 0x13f0203040a3e503d28380f353734052f0a2c021b221808130210040e0a0d01871b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16452.length) := [(0x1f23f2f9a844c01fd920,3,30),(0x974a2d5d1731d8eb0d9c,3,32),(0xcd226bf6ce1b74c592b0,3,33),(0x169a5a278ecaee4a9cc8,3,41),(0xb9db5a5385d3dc2382c,3,42),(0xed0915b1423325b385a,13,61),(0xe77973f707b2f6e2310,15,52),(0x1e0804b1b5541f6ae9e2,15,57),(0x627d52704da07eed7f6,15,61),(0x18efd103121124fff5d6,16,48),(0x2554109b5ba08c8f59f0,16,51),(0x8f7f54a216915e72284,16,60),(0x1ffa50fe2204f2479a1e,18,50),(0x79dbeafe51938606608,18,58),(0x2e554107003aa3d39bb4,20,60),(0xd2cd87ac38fc7cc89d4,22,57),(0x17e845e66abedadfe582,22,60),(0xe487595908cc2b10706,22,61),(0x122f70efe3d1988574e4,24,24),(0x514ebab28a444827dc46,24,56),(0x1113758f6d65c8de516,24,59),(0x9add0416667807a0c4e,26,51),(0x3bcd25f96a277cff4b24,26,62),(0xe1c4c560c6a4809c7d0,28,57),(0xb1b9788c2b0cd24e398,28,62),(0x13c072d9586539034a78,29,57),(0xd1384a57b7a208e2fa0,30,61),(0x8eeeec1e26d94fd0d04,30,62),(0x462688cf11c74c03af04,32,36),(0x2b32116178b23c05a82a,32,60),(0x5197e344eaf557cbe1e,32,61),(0x119bdb6c8b355e74da74,33,36),(0x96995868c239e77be10,33,57),(0x281520e5f7fdf90fb274,33,60),(0x597fd71c180f33a25130,33,61),(0x653a3c4c0ba63f7ceb38,33,62),(0xaad215a8c02e8d06538,33,63),(0x34d2f5029aa535e5fdc,35,39),(0x2c5da66317c93ee45d74,36,50),(0x9cd16ba0b9f476acbe40,36,58),(0x363da1c0337825040b90,36,63),(0x177dbf7da374a266d69,38,56),(0x50510ce4198b0a143a4,38,61),(0x705ca9e027e0f5da36b,38,62),(0x15cc799d79c2e0d56,39,39),(0x369dab7c55d1142025b,39,44),(0x51f00f0c325a2460e6a,39,50),(0xa0e9f9f74111f0bcce,39,58),(0x17899c10b65fb799510,39,62),(0x2602c9df1357f76bdd,40,59),(0x62d8f02ad5910b21e7c,40,60),(0x48d615581ca3cf9c0f4,40,61),(0x3033f3ff149b82b9600,40,62),(0x205e9ac3905560ac598,41,60),(0x65c353a60c344ee7354,41,61),(0x57e0ba87dc3138915a9,41,62),(0x6a84990fb0811255d82,42,62),(0x86d2d2f8f942d70a152a,44,50),(0x71b830d3450c011c8beb,44,53),(0x3a42a4a898edcfbeea36,44,56),(0x2b140a07da1d15155beb,44,58),(0xb6944e0f7904a1d6b830,44,63),(0x38877b823a31de151e6a,45,48),(0x4e6a9d550e6e3d116c90,45,51),(0x2a0cc9cd8727c70bd675,47,50),(0x2554b5642a1e4866ad04,47,57),(0x27d8e651ef3d90e4b286,47,63),(0x57de15a219f65709a92f,48,59),(0x9793dc8ae53baa51dcb4,50,50),(0xca86cc11f1f5fc699083,50,60),(0x18ad1f9a9273dd513d3b,50,61),(0xb683ca33076e9b38d62,51,51),(0x73d04ef4ed58647f6fbb,51,57),(0xab6be059c529ef67fdf1,51,61),(0xaab21989f5df1aed72,53,53),(0x83b4fdb43ac305d7f3c8,53,59),(0xbc7d932e3ce81853094c,56,59),(0x272dd38bbde26a6df83f,57,58),(0x73ba93155a5d7e60afb,60,60),(0x3b93360fa61cf109e4df,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16452

namespace W113Vega13.C00.N16457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xc5aa5439d4ca776657410f1c,0x21011000011,[.raw 2 0x3f75ff5 27 0x137020f40053e0a3d0a3a0f380f3505320a2f0a230420060f2317]⟩,⟨2,0xb45d6c23802c50c1806d5baa,0x12011000011,[.raw 2 0x3df5ff5 33 0x13702018240019b3c4b38019b35012a14210a1b141a0a165211140f0a0e039a19]⟩,⟨2,0xb4683773605383db90bdaf68,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0xe8224b3b9ad66b92b5ec68a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x668292544ba4e3bcdb904856,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x30123a25e403ab66d877d9e4,0x1002100111100,[.raw 2 0x1fdf55f 12 0x135020304013c012d012b06]⟩,⟨2,0x2fa499779f9d58c1becb91e4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13e02012d020304]⟩,⟨2,0x3fe6f12ea7da10503f89f41e,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x13e021e400f3f0a3c0a33142f052e101f06180216021204103217]⟩,⟨2,0xa588e050cab3c8c4a39ec850,0x1101110020,[.raw 2 0x3f5d5ff 32 0x693f1e3e193d19390a372832322c02271424021f061e06190a1201911b014002]⟩,⟨2,0x571760a901369cc91c432bcc,0x21101110000,[.raw 2 0x3f5d5ff 35 0x2933f04bf3e04bf3606eb32022909280b270d26782001821c0a170a140bc319014002]⟩,⟨2,0x39c680d97f406a3fdfbbaec4,0x1120010001111,[.raw 2 0x17f7f55 35 0x1400202933f04bf3e04bf3606eb32022909280b270d26782001821c0a170a140bc319]⟩,⟨2,0x5aa57ce88a6c5134a0793a6a,0x1110020001111,[.raw 2 0x15fff55 27 0x14002643e193c01c83b64363231192c042801271e1e1e18029315]⟩,⟨2,0x85dc9815d0866490886bbfb8,0x1110010001121,[.raw 2 0x15f7f5d 32 0x14002693f1e3e193d19390a372832322c02271424021f061e06190a1201911b]⟩,⟨2,0x6b6c917523b10f0efde4bdd2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013e020304]⟩,⟨2,0x47dee4cccb93bac074553e70,0x1100120111100,[.raw 2 0x17df55f 33 0x1fa407d3b019638193601962c01280127032602ac240196233c18029317013702]⟩,⟨2,0x3899cd9d693ce03091cfcc70,0x120101010001,[.raw 2 0x37dddfd 27 0x12f0223400a3f0a3d0a380a362832022732231018061602104117]⟩,⟨2,0x5c9a660ce93d7979cb45d234,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x5f65f845442f0a04be204906,0x1012010000111,[.raw 2 0x1df7fd5 27 0x13002053e1e3c143905370a2f0a2c01270a230420061202113717]⟩,⟨2,0x9f516c40f376f84d6fbb16d2,0x1001010100112,[.raw 2 0x1f777d7 12 0x140013e012e06012f020304]⟩,⟨2,0x1c643d57f478be208b0381e0,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020540053f0a3d0a390f380a3505300f2e01271e2402180a031e19]⟩,⟨2,0x3285231d75b57b078ea74b42,0x1021010101110,[.raw 2 0x1f77757 27 0x23400a3f0a3d0a380a362832022732231018061602104117012f02]⟩,⟨2,0x94367b421ac68adff793d586,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0xbb3da442e835568c7955ebe,0x1101021010011,[.raw 2 0x177ddf5 12 0x1380134012d060136020304]⟩,⟨2,0x6378f45b977aadad3638d406,0x1121001010011,[.raw 2 0x177ddf5 31 0x4b40053f1e3e2d38143446321e2f142c01271e2302130a0e50190136020304]⟩,⟨2,0x27966725bc173288d751b852,0x1001011020011,[.raw 2 0x1f75ff5 27 0x134021e400f3f143c05360a3505330f2f1420021a0416040f3c17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16457.length) := [(0xb02f1f08b2c57aef25dbc632,3,38),(0x46df1a9f1ce75ef743ff1674,3,40),(0x118f99ae052da7f3f6239a288,13,57),(0x2f18d5fb96fd8ebba7444ca4,14,14),(0xd540d1ecb1d39cab0c24986c,15,36),(0x4435ba996a66aebfff1a8350,15,61),(0x20e32062fb7420d391a006fa0,16,46),(0x1fda6f66f7bd1a03c4e2b6ea,17,39),(0x170e2bbe90430ea2d6d1f9ee8,17,44),(0x28a98bfdb8e59abb346c5b068,18,35),(0x23385f84279b2473710740e40,18,62),(0xe0e0a9d3beafb970f01e7fb2,19,63),(0x73ac68f545a1e676866a86570,20,36),(0x2841b293c52ed03f585f47250,22,59),(0x120fa82a89d30109151b240b4,23,35),(0x223f93ff90a1d6ed9d2575eaa,23,63),(0x220cf7d51a2ed2f4ac408ec0,24,24),(0x102e8ec35363229c07cdc8270,25,26),(0xb1805ac5d81454f42ae78cba,25,46),(0x21de545e2d61afe197811b2ec,25,51),(0x5c428c28c01009311a8bbee16,25,53),(0xd6c29de47b666b079fa0c82c,26,35),(0x1990b137ae08b704f54dca60,26,59),(0xdf90a9b8904fc40c843e1018,26,60),(0xb0de0d1600682bd7b3216642,26,64),(0x15c9a417c854e72a5995fc630,27,35),(0x3944461299a20178da768aac,29,47),(0x31acc086d3c3d888aacdbf324,29,59),(0x15d3124789415ca98da578820,30,51),(0x5175a8dc6b05d98c18b201a2,30,63),(0x57a14b0bab56f84ab4c8a94e,31,50),(0x288ac058519f9daf6aac43cd0,32,63),(0x5f802fea6598bd1b359054bdc,33,36),(0x3bbfef22331da3138984cfb30,33,44),(0x681cc97827cb343fb3595a34,35,40),(0x557491048283be0b4a7ba2c2,35,42),(0xd82957930410a8d8072ea756,36,40),(0x26adb4040cdbd8ed21b2bc82,36,41),(0x3308831962d3228fedadd3d2,38,46),(0x39381467a4fb9e32a357783,38,57),(0x8fcbdee69261d8a186829fd,38,61),(0x270cb6e808d74deffecc8a3b,38,63),(0x1f136ebfaafe1e0452d15cfb,39,46),(0x42d93531157c9502d0db511b,39,50),(0x2873e64a4dfae71475ff9f7f,39,53),(0x1f02b9201774502fde9343db,39,61),(0x1d48eef9c63ada312cf42464,39,64),(0x40ce34b7e085350af65e144a,40,47),(0x167ac3cdfa027d5a58e73b24,40,55),(0x2b51dcb3710c55f9e390ec48,40,57),(0x1292e72aa0c010d3abdca492,40,60),(0x3f553bc3cc67a3fb7e563a6,40,63),(0x1ff885a23c4adaf5fbec1b0e,41,47),(0x7cb5f5c6c74b66070ecac57,41,50),(0x2ed1affc122ff2c7706a207c,41,59),(0xd1b3ff8c6f555ee20fcd424,41,63),(0x3a4617c37adbd5ca449a4742,42,63),(0x286edc2a8eef64e3fb90a014,42,64),(0x121fe4814fe5004aa1dfbf8a9,44,53),(0x29ccab9f245de19c473f8c4b6,44,63),(0x102de85e7c05038fecbe2cbb6,45,51),(0x1525a892ef1fab7df889cee52,46,54),(0x4f9afcff9d82efbe3c2d4db6f,46,60),(0x6861f747425562bb5d85aec35,54,54),(0x567db10f03aba78e09fe82b7d,55,55),(0x203836046e20b4aa971cd1261,60,60),(0x12e9ea6a3203b86cd7021f10f,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16457

namespace W113Vega13.C00.N16459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1d834b0333197843ac84,0x1102110000,[.raw 2 0x3f5f5ff 8 0x14002013d020b04]⟩,⟨2,0xa6e2c63bfa55c6a580,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13e02013d013c012d06]⟩,⟨2,0x11335bbd94d23809e0a,0x2101110000,[.raw 2 0x3fdd5ff 12 0x14002013d01380133020b08]⟩,⟨2,0x65e392d988e42f51e26,0x1201110000,[.raw 2 0x3f7d5ff 14 0x14002013d013801330224020b0a]⟩,⟨2,0x656885f1f4bc9cdf46a,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13e02013d013c01330224020b0a]⟩,⟨2,0x283d7ed9ae6f7d9ad54,0x102101110000,[.raw 2 0x37dd5ff 10 0x13102013d0138013306]⟩,⟨2,0xe205aea9b22fdb9ecc,0x110101021001,[.raw 2 0x35ddf7d 29 0x13d013c012f060a41053f05350533052c0a23041a0210020f020e1415]⟩,⟨2,0x1335464f23ae5a294b4,0x110101020001,[.raw 2 0x35ddffd 27 0x12f022841053d053c233a053301260a231a1a02180211020f4b17]⟩,⟨2,0x12a77d4233888629e4f4,0x120101010001,[.raw 2 0x37dddfd 27 0x12f0232410a3d053a233805361e3301270a231220241608106417]⟩,⟨2,0x31d410b776083f3c9de,0x101101210000,[.raw 2 0x375ddff 8 0x13102013d022204]⟩,⟨2,0x1290fa587f50c15ebe4c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x453a244a6dcbdd5127a,0x1120110000,[.raw 2 0x3f5f5ff 12 0x13c0136013406013d020b04]⟩,⟨2,0x12425f45a3804068e6ee,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013c013506012d02]⟩,⟨2,0x76e195523d620628c40,0x20110101100,[.raw 2 0x3fd775f 14 0x13d013c0136060132020c020b06]⟩,⟨2,0x2230e79de97c53ce6e4,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d01380136060132020b04]⟩,⟨2,0x8b80853747001b6d94a,0x1001010120110,[.raw 2 0x1f777d7 29 0xa41053f05350533052c0a23041a0210020f020e1415013d013c012f06]⟩,⟨2,0x404e8db3a5ee603b32a,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0138012e06012f02]⟩,⟨2,0x737cccdc6b5f50ef3bc,0x12010000111,[.raw 2 0x3df7fd5 27 0x1330201e14101e13802290b27022614215a20141a01c81205d513]⟩,⟨2,0xc1ce381a7e6407ed824,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0x9967755cca59e678324,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013c013506]⟩,⟨2,0x1c0742a46dfe1d9f310,0x1012010000111,[.raw 2 0x1df7fd5 23 0x130020541233c14390a370a310a2c01270a200c124b13]⟩,⟨2,0x57e69f0572e6c3b1602,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013d013c012c06]⟩,⟨2,0x3bcf06c621d3f4a8fe0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013d013c012c06]⟩,⟨2,0x2a4adfcb0f83f19a14c,0x1110101010002,[.raw 2 0x15dddff 12 0x12f020c04013d013c012e06]⟩,⟨2,0x5007d696964d77c5d80,0x110101211000,[.raw 2 0x35ddd7f 41 0x1e1411940323e02c53d02f73c01fa3a323602c52f082802270196240390234620048d1b012e020c04]⟩,⟨2,0x35e057b4ec57f3082dc,0x1001210101110,[.raw 2 0x1f77757 27 0x5410f3f1e3d233805350530192e01271424061f06182d17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16459.length) := [(0xd88d0bae5e570ac2bc,13,48),(0xf61b02b0a166185571e,13,61),(0x147e75f4882c35275de4,13,65),(0x815607bb13309507080,14,14),(0x541701c59db21da1cf8,14,45),(0x39c75343c6359db65d6,14,48),(0x83b7621de0c6f4aae7c,14,65),(0x3b58319010a52cde3a0,15,18),(0x28eaa59b7dd2376c6318,15,36),(0x273024cedaa073240124,15,46),(0x2c25bcc10723609cf40,16,31),(0x2f4b9fd5f7f0dc442fe,16,48),(0x34763c0ff0922daac8e0,17,56),(0x3ac5b6827f06312cb088,17,65),(0xd8c3132baa38d73878,18,33),(0xab4db254cbc79ffd8da0,18,35),(0x5d81eb508dda8e7819e8,18,47),(0xc36a676af5ffaa9809e,18,65),(0x2e7463697ef2e9e75a48,19,65),(0x42d82f3d43d11a5513cc,22,35),(0x5751909197c0f1425918,23,35),(0x3794247fe5b3cc643edc,23,36),(0x20152b8ac6d1c0501934,23,65),(0x7e2d11185524095b7fb4,24,35),(0x478b8dc5930efbd052f0,24,36),(0x409d36b77df899673c8,24,58),(0x3905c6b8ee60cae8968,25,47),(0x669c5f99d44786f2afbe,25,51),(0x20152b8ac6d1c0501934,25,60),(0x10a4c470d76b4bd347e4,26,26),(0x45b03ccdaac16172d0a8,26,56),(0x2194e617c3798dcb3e36,26,65),(0x4429ec224f3fd764c4f8,27,35),(0x1b899f36d4b5249f1c3e,27,65),(0x2dbac3f1daf13a1e12a8,28,60),(0x2930453426c4c59e588,30,36),(0x53bb09017736ec6f83e,31,45),(0x12dfa2970171484e3be4,31,61),(0x8e60e49da57b29f5120,32,60),(0xb2d608512a201934c948,33,36),(0x264694fdfc16a02f4efc,33,44),(0x2df1dd54c85dfba84922,33,45),(0x5d3f4f8d5c23e4ad2e,33,65),(0xe571d79da97a7a16c4,35,40),(0xe927fea40d5c39db7d4,35,42),(0x2f3e4d630eaec70d753a,35,51),(0x8dbdec2ca9534920dbe,36,38),(0x1606ac468c90d811cd80,36,41),(0x1e55ec54e6c45f24701,38,60),(0x1342419ebc319c1bd59,39,54),(0x200172202a9a23dae2,39,65),(0x403be3d15d055e0eac3,40,47),(0x4900837d8f9c31bdbad,40,51),(0x198c62f86214122ce3c,40,61),(0x304881c89f111842461,40,65),(0x6d6bcd95f4f1a12254b,41,60),(0x7ab1c8a1dc64f11b66,42,51),(0x2b676ca9e7e365f881ce,44,53),(0x482b22faf901860878e5,44,63),(0x2b36b9795ebb921a0e2d,45,51),(0x1003c7ca74ac81248cbb,46,63),(0x89fafc3df29ae3c9d94,47,57),(0x318f9cbdc6120d1f6340,54,54),(0x1c5b1606ecf0a9d3d77,54,55),(0x27770c311a63352741cc,54,63),(0x16cc5b08fe9e2e940a9a,63,64)]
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
theorem conclusion : AffineWireTree.Solves t16459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16459

namespace W113Vega13.C00.N16461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x106553e9c2844a8baff62d318,0x1102110000,[.raw 2 0x3f5f5ff 8 0x14002013d020b04]⟩,⟨2,0x1ac235499410bd2ae262995c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1400201300224020b020308]⟩,⟨2,0xeb2e2aacc6cbb21d3e37c788,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13e0201330224020b020308]⟩,⟨2,0x5252385797061d190175cd86,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x5d502f732ca9c4eed775216c,0x1120111000,[.raw 2 0x3f5f57f 28 0x1e42553c50390537373601283c240c180a140a03018c15012d020c04]⟩,⟨2,0x28e6dd91ac43919da389e428,0x102100111000,[.raw 2 0x37df57f 21 0x13c02053e0a3d05320530021b02180215040e1911]⟩,⟨2,0x36a428f4d9cb3a6deeac2e82,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x83b5fd5e832454b169af9bd0,0x1010101112,[.raw 2 0x3f77757 10 0x12e020304012f020c04]⟩,⟨2,0x531921e4d002fd77a55837b0,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x21a02a0052bd02dd644a00c,0x1012011000011,[.raw 2 0x1df5ff5 8 0x12b02013c020204]⟩,⟨2,0x7716374f4a83941384a65fa,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a420541053c053a053004210420020f1411]⟩,⟨2,0x1fe2070c2a78941df6d4c05a,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x24b63815677500675c651e77a,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x14202012a01290128012701261421461f141a01af11]⟩,⟨2,0x205f93379274e295e3bb18a6,0x1001020111000,[.raw 2 0x1f7f57f 34 0x14202030419363234019b2d192c042a02290284241e21321f481b0a1a140f03e519]⟩,⟨2,0x748ae91bacb54c8e41b852f4,0x1001010120000,[.raw 2 0x1f777ff 20 0x14202012a01290128012701265a21141a01af0f]⟩,⟨2,0x486a1bea9d5c1b543d0d21ea,0x120101111000,[.raw 2 0x37dd57f 37 0x196424b3f643d643a6439643802f72f0128092701962402ac23462002de0303901b013002]⟩,⟨2,0x266808368e942c20fd98ceb8,0x1021010100110,[.raw 2 0x1f777d7 34 0x1dc420f3d7d3a37355f32019630372d06271020101a2615201002e319012f020304]⟩,⟨2,0xf3b4a14048bfee7f3cf750c0,0x1001010210000,[.raw 2 0x1f77dff 31 0x14202144105400f3d143a0537052e0a230a21021f081e0615061308123c1b]⟩,⟨2,0x2f0656bb38f0286ca86d9518,0x12010000111,[.raw 2 0x3df7fd5 29 0x133020a3e0f3d0f3941381934142f0a2c0227142308200c1204116419]⟩,⟨2,0x678f482ea62c16e4b0c674ba,0x12010001111,[.raw 2 0x3df7f55 29 0x1330203040a42143e1e380a34142f142c01270a2304130212060e4117]⟩,⟨2,0xa2851d655599abaf3cb31f38,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013e020304]⟩,⟨2,0x307538e73d570f4e47ae1632,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013e02]⟩,⟨2,0x25d7b51bb5a629befbd2da4e,0x1010011002111,[.raw 2 0x1df5fd5 6 0x13d02013c02]⟩,⟨2,0x515ae473398b1f0f33bad5e0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1484e05d711a6fb606d1075a2,0x120101010001,[.raw 2 0x37dddfd 28 0x12f026442193d323a193219300427012614210a1a1e163203019617]⟩,⟨2,0x4494ece20e2a89b204a32f2,0x120101011001,[.raw 2 0x37ddd7d 34 0x12f02030401dc420f3d7d3a37355f32019630372d06271020101a2615201002e319]⟩,⟨2,0x1d7664604ae1c4b4f24b082,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x7017d7cd11831fe3637a6b6a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x10dbc493ab141f5fc83a1402,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401420203020206]⟩,⟨2,0x68190a566205a9c9de7c2676,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x91f3978efce50df8da857932,0x1020110100100,[.raw 2 0x1fd77df 12 0x136020c040132020b020306]⟩,⟨2,0x1b78cfa3d5a4f38c12f31524,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d01380136060132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16461.length) := [(0x2c1b5efe36388c434fb27f50,12,38),(0x13108ce2e81e29de71b9c7304,13,18),(0x22e361173f6c53201ad2f00d4,14,14),(0x741eb64d803cb380e7f9e5c,14,39),(0x5f60b87fa70fe50bad780e04,16,26),(0x6f72f8e39fefa23f0238c0a2,16,61),(0xcedae530eed039144d12036c,17,17),(0x9b2d25eaad363d680e35f80c,17,56),(0xd28d817618f3ce67cfd24a0,18,40),(0xc850449715d17a54ef9b592,18,41),(0xda3d2f79717a8ce4a4e0d572,18,66),(0x3b670ea094fad265e4d781bc,19,19),(0x557cbe0cf624f1c95ca2e7dc,19,33),(0x38a90895e4252904ed053d190,19,63),(0x44098748c024f8aa0c734982,20,61),(0x4bf0fea13d770ce2fed96884,21,63),(0x5c01aa7d55b5a6fde27b1ac,22,22),(0x1449f2b1ca6eb3baae0f54a08,22,46),(0x158e220d76243a141cca30c26,22,65),(0x575d073f79f196377b707880,23,66),(0x60318364a6a827f8853083268,24,35),(0x23c94d60ae3d9ea7f75e28e06,24,58),(0x128f4ad1cd888ca773ee0cb20,25,48),(0x24c04735dba98c9883cbd9dc2,25,53),(0x1d90f8ad23dfbd54d8ec6fe8,26,26),(0x4d73c9c8b7f45145d413a0fcc,26,35),(0x53a118eec4d12dfdfdafce02,26,58),(0x2872d0989eecda6b9194e6ca2,26,66),(0x6800b301c2c2782ffd25ba4b0,27,35),(0x1411538593cdf869abf127632,29,50),(0xa2c2f6dc006764d17755c898,30,46),(0x3e8ec2682311806e5912adbc,30,51),(0x473ac17c8cb6c322825b0543a,30,65),(0xf6825c61341eba3c74a40f20,31,31),(0x317600dd8cc8ca8882471d28,31,39),(0x1601562bb28db67954cbdf736,32,63),(0x20356cf08cad34af94d19c68,33,33),(0x3bf4cecb57c5deeacdfb83ec,35,40),(0x2feaffc6705b4a7e0abde8c,35,42),(0x7c111262dc8b46dadbda7eb2,36,42),(0x83b89ff8dfbaaa62c5c56b5f,38,63),(0x17e8eb966cfeb0c6856056a9,38,66),(0x16f2979157d56dd9239a628,39,39),(0x126eb980f1bb5c14ebe7f053,39,46),(0x428b9c967e17438f3f6b6126,39,61),(0x14f1c675ebc352dacad74012,39,64),(0x376aa229bead50971e9ec575,39,66),(0xc185e69dbda8835651c3764,40,55),(0x22ae28871c1c48990d9bf6ed,40,61),(0x2ab7190f621bcd39cfa87574,40,65),(0x37fe8aee30261118341941ab,40,66),(0x15a286650a4af5eeddd90d5e,41,63),(0x115d22d41649866e3038e3db,42,55),(0x5438bc2509f82a6c2532fbf0,42,58),(0x2475a74830f793420adffb24,42,61),(0x3fa5333f33d692d86b8d2fb,42,63),(0x87b8b0c20ecb4544be2d0d7c,42,66),(0xdc7457ed2225af59899b7a4c,46,46),(0x4b07dd10db862ba1bb95becd3,55,55),(0x3e6fc6a29f5e018794394185,65,65)]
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
theorem conclusion : AffineWireTree.Solves t16461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16461

namespace W113Vega13.C00.N16463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x546268848354e22ea4826,0x110201001110,[.raw 2 0x35fdf57 12 0x14302013801360134020008]⟩,⟨2,0x91b9b50ce58ffde68f68a,0x110101001120,[.raw 2 0x35ddf5f 8 0x143020134022204]⟩,⟨2,0x4198296e5489d5d734b60,0x100102111100,[.raw 2 0x37df55f 10 0x13d013c012c06012b02]⟩,⟨2,0x12182214c15b9b21668e4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13e013d013c06012d02]⟩,⟨2,0x7d7c6dbb020938e9b424,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13d013c013506013c012d012b06]⟩,⟨2,0x8a6804eba9c93e1b8032,0x1102110000,[.raw 2 0x3f5f5ff 8 0x14002013d020b04]⟩,⟨2,0x881765ca8765212486670,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013c013506012d02]⟩,⟨2,0x1d954aad4d3d2776da716,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360134020008014302]⟩,⟨2,0x9af0a9b00d15d462fc88,0x102101110000,[.raw 2 0x37dd5ff 10 0x13102013d013c013006]⟩,⟨2,0x206cd17479c5568186a38,0x100101111200,[.raw 2 0x37dd57f 10 0x13d013c012c06013002]⟩,⟨2,0x1b5b10ab5fc0f73386146,0x1102101111000,[.raw 2 0x17dd57f 34 0x6443323e193d193902933801af34322c04280627642328203c12141103f41b013302]⟩,⟨2,0x4d34570d88b34a79e8160,0x20110101100,[.raw 2 0x3fd775f 14 0x13d013c0136060132020c020b06]⟩,⟨2,0x512ba57efef02ca392e1c,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d01380136060132020b04]⟩,⟨2,0x81153d690c658aac37d4,0x120101001110,[.raw 2 0x37ddf57 21 0x14302013d01390338023601340230022f04230211]⟩,⟨2,0x236a7ae9250ae29cb7fd0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x7d0801e05310fdf3a982a,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020a43053d0a3c05320a300a2b1e23061804101413]⟩,⟨2,0x213700bd0a0a91e649640,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014302]⟩,⟨2,0x2ce5d8a2ad3ade4c5fe94,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013c013506]⟩,⟨2,0x46a0f9693558b816ada04,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x5649bba286631973b2286,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0x1d5f21511363246510852,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e013d013c06]⟩,⟨2,0x6f588366dd219d5fe222,0x112011000011,[.raw 2 0x35f5ff5 14 0x13c012d012b06013d013c013506]⟩,⟨2,0x44e299197a8f140ccd8e,0x1012011000011,[.raw 2 0x1df5ff5 8 0x12b02013c020204]⟩,⟨2,0xaa3f213c5118f38972,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013d013c012c06]⟩,⟨2,0x321d140d69a84d0b27440,0x110201010001,[.raw 2 0x35fddfd 36 0x12f022843553f01a03d01c83828342d3001a02e072701aa24121f041a3218021202a71b]⟩,⟨2,0x7054240cf13fdb5370e0,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013d0138013606]⟩,⟨2,0x1688aa22ba79afacd88b2,0x1012010000111,[.raw 2 0x1df7fd5 30 0x13002324319407d3c64394b31192c01280327012632231420281202c519]⟩,⟨2,0x101243994f52e8fe0d4e0,0x1001210101110,[.raw 2 0x1f77757 36 0x2843553f01a03d01c83828342d3001a02e072701aa24121f041a3218021202a71b012f02]⟩,⟨2,0x2429421adecec8b7f0966,0x1021010011,[.raw 2 0x3f7ddf5 12 0x13b02013d01380136020b08]⟩,⟨2,0x115cb599de51b3470c84c,0x10120101100,[.raw 2 0x3ddf75f 12 0x13d013c0136060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16463.length) := [(0x15d4ad1b816511f5b43386,13,52),(0x528fde65cf221cb6e0b0,14,26),(0x15739716999b3a2c173ff0,14,45),(0xe43b9eb695ecad875ee3e,15,46),(0x2c9ac8caa5f11bf618dd6,15,61),(0x183d4276a8000428248aa0,15,65),(0x159888cbe6b9959d4ad14,16,16),(0x3ba623f7560ad706ba14a,16,54),(0x15fc42cdcca34cf9bdf8f2,16,61),(0xaa7658e6f2dc464c0950c,17,56),(0x36c50a37712c6444feeba,17,63),(0x1017e4996c3b8af3f47f24,18,47),(0x215ceb09cf5bc5478e7e2,18,50),(0x7ae4877104d8ebc1f3f6,18,63),(0x272180a8cf3aa42c00f54,18,67),(0x2230e2f2bc2e523db0c46,19,44),(0x973b2e9c9b810de641a38,19,67),(0x2ac87df1bfcddcd7ab1ef0,23,35),(0x498c368b9ccdf9e4ab99c,23,47),(0x32783258583f851097e20,23,54),(0x2ab16e138b76f1cb8e568,24,35),(0x6d97e09b7cb49002caed2,24,65),(0x8520077fa8f2c4c86726e,25,47),(0x8a9f3a798521df1400908,26,26),(0xb55c845886c1306884fb0,26,35),(0x8fb2581f38ad5ee5ff120,26,44),(0x28e6ca9740527d830d296,26,51),(0x1310d1ac3f672551cacba,26,53),(0x1161eeaac06accd5763e08,26,56),(0xa892c2ed61e7da29beef4,26,60),(0xea9993eec74b83583c802,31,58),(0x6c7231904132ff1758090,31,60),(0x53bfdf85f54a1987a173a0,32,36),(0x2303e1eff68a3ac9c8a6e,33,44),(0x1897f47867a70f14a67b20,33,47),(0x13d123ec8721eea33a8204,33,60),(0x7720916949078a720576,35,41),(0x356e20629130afb1ba564,35,42),(0x235aaeb64922c9dc9eaa8,36,38),(0x4706f6f2cf02da6ac8f61,38,56),(0x26dc2caa959952203432,38,60),(0x203de62551994cedf11f1,39,63),(0xb5e8dd645fa87f1a403d,40,47),(0x56dd2973d922c998ae7c,40,54),(0x2cbbee19715c093f6c68,40,59),(0x9b6d40de0aee3aac2ad4,41,59),(0x95db7e2ba9e3c02c35855,44,48),(0xeded52602b0a90dc002fe,44,53),(0x2b7742440fc3b80a794dca,44,63),(0x1127002422ddb12ea43382,45,65),(0x1c74e80b8756f92f470fff,47,52),(0x2be505ddc0a9f4d10705a6,47,57),(0x27e50af84c5316a56ae12,50,52),(0x264887c3947f8213a0e7,53,53),(0x4be2f46ca517b28cc1f58,54,54),(0x3ffb44bf702085cf89fb82,54,55),(0x4e1f0ab9d1da342dd9b4,54,61),(0x8fc8ccc7339860d25064f,55,55),(0x9ab78f2e57839513a7dc1,60,60),(0xf89144938081193e50828,63,64),(0x188a6b4d85ff0381ab0d82,66,67),(0x13c1493804571c3858fa9c,67,67)]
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
theorem conclusion : AffineWireTree.Solves t16463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16463

namespace W113Vega13.C00.N16464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2599d,0x1001010110002,[.raw 2 0x1f775ff 6 0x14302014202]⟩,⟨2,0x22f35,0x1102110000,[.raw 2 0x3f5f5ff 8 0x14002013d020b04]⟩,⟨2,24814,0x1102111000,[.raw 2 0x3f5f57f 12 0x140013d013c06012d020c04]⟩,⟨2,13195,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13e013d013c06012d02]⟩,⟨2,22609,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013c013506012d02]⟩,⟨2,28115,0x2101110000,[.raw 2 0x3fdd5ff 12 0x14002013d013c0130020b08]⟩,⟨2,33506,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0138012e06012f02]⟩,⟨2,50476,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x18b17,0x20110101100,[.raw 2 0x3fd775f 14 0x13d013c0136060132020c020b06]⟩,⟨2,60734,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d01380136060132020b04]⟩,⟨2,0x23786,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,53091,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,47634,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013d013c012c06]⟩,⟨2,0x1dd74,0x110101001112,[.raw 2 0x35ddf57 6 0x14202014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16464.length) := [(13334,0,0),(26528,0,1),(26734,0,2),(26698,0,3),(26714,0,4),(26562,0,5),(26952,0,6),(26482,0,7),(26862,0,8),(26658,0,9),(26725,0,10),(26618,0,11),(26727,0,12),(12968,1,1),(26524,1,2),(26696,1,3),(26508,1,4),(27058,1,5),(27160,1,6),(26468,1,7),(26864,1,8),(26480,1,9),(26913,1,10),(25886,1,11),(26709,1,12),(12650,2,2),(26738,2,3),(26386,2,4),(27133,2,5),(26224,2,6),(27528,2,7),(26822,2,8),(26171,2,9),(27325,2,10),(26458,2,11),(26828,2,12),(13352,3,3),(26672,3,4),(26819,3,5),(26642,3,6),(26778,3,7),(26542,3,8),(26745,3,9),(26655,3,10),(26620,3,11),(26618,3,12),(0x2b00c,3,44),(13301,4,4),(26735,4,5),(26782,4,6),(26822,4,7),(26672,4,8),(26699,4,9),(26845,4,10),(26488,4,11),(26508,4,12),(13542,5,5),(26230,5,6),(26771,5,7),(26573,5,8),(26574,5,9),(26405,5,10),(26940,5,11),(27273,5,12),(13180,6,6),(27098,6,7),(26689,6,8),(26785,6,9),(26837,6,10),(27288,6,11),(26473,6,12),(13014,7,7),(26867,7,8),(26704,7,9),(26357,7,10),(26528,7,11),(27020,7,12),(13076,8,8),(27182,8,9),(26640,8,10),(26707,8,11),(25837,8,12),(13183,9,9),(26960,9,10),(26681,9,11),(27143,9,12),(13193,10,10),(26935,10,11),(26641,10,12),(12904,11,11),(26294,11,12),(0x360f8,11,45),(12896,12,12),(0x300ee,12,13),(0x4a1bf,12,15),(81846,12,24),(0x66508,12,52),(74063,15,43),(0x23724,15,46),(66415,15,56),(40085,15,58),(7144,15,65),(0x3534c,15,66),(0x1c4c3,16,48),(0x54a36,16,51),(27251,16,58),(16352,17,63),(66430,18,63),(21069,21,63),(0xd07c5,24,35),(37492,24,58),(0x1d229,24,65),(70002,25,63),(0x3d3e7,26,56),(87873,26,60),(0x239f5,32,36),(12187,32,56),(0x29334,32,58),(0x25a48,32,63),(23699,32,65),(53886,32,66),(84458,33,50),(0x29239,33,60),(0x80cde,33,61),(17872,33,66),(63600,35,39),(0x1e3f4a,35,52),(0x1fc26d,35,54),(0x92829,35,60),(0x8a42b,35,63),(0x322317,35,67),(8168,36,39),(0x2f07b,36,50),(0x169bb2,36,53),(0x178b85,36,54),(0xaed9c,36,60),(5962,39,67),(56272,43,44),(18103,43,53),(0x1052a2,44,56),(0xb6b7c,44,63),(25958,44,65),(0x87bb1,44,66),(0x36c26,45,45),(86851,45,47),(0x7b251,45,50),(0x4619d,47,47),(78533,47,50),(0xa67ee,47,59),(28186,47,60),(29131,48,52),(0x161c06,48,59),(0x25b75,50,63),(0x26c17,53,55),(0x20be1,53,61),(57781,55,63),(0x6f007,56,57),(0x4944b,57,58),(0x1e92a,57,63),(0x1aae2,58,61),(97503,60,65),(0x1990a,61,63),(0x5c4ea,63,64),(0x3f9b7,63,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2244,![1,-13,-40,0,-9,9,-4,18,6,-13,20,-13,-1]),(370,![10,38,-15,0,5,-13,-34,26,-6,2,0,40,2]),(503,![11,-5,-14,-4,7,-40,23,-7,13,10,8,9,-20]),(1447,![5,1,2,-6,-6,9,-3,11,-29,19,0,-11,-40])]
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
theorem conclusion : AffineWireTree.Solves t16464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16464

namespace W113Vega13.C00.N16466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9ed654d3a06e5708239d4,0x21011000011,[.raw 2 0x3f75ff5 27 0x137020f40053e0a3d0a3a0f380f3505320a2f0a230420060f2317]⟩,⟨2,0x190cd4e1159ffd393e070,0x12011000011,[.raw 2 0x3df5ff5 33 0x13702018240019b3c4b38019b35012a14210a1b141a0a165211140f0a0e039a19]⟩,⟨2,0x246b3110f243f34380edc,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0x36985b78412db427f46cc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a4f49c37f0d16ccf4eac,0x2110010001111,[.raw 2 0x35f7f55 6 0x14002013e02]⟩,⟨2,0x54fea4819b77de6bcd6ac,0x1110010001121,[.raw 2 0x15f7f5d 10 0x14002013e013b013a06]⟩,⟨2,0x1994457a88a707c233e28,0x1110010001211,[.raw 2 0x15f7f75 12 0x1400201370135012c020308]⟩,⟨2,0x5579dc2f3b8efbe441fe0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3d3339e0906e088cfff90,0x1101110020,[.raw 2 0x3f5d5ff 10 0x13e013b013a06014002]⟩,⟨2,0x3d59dcb7df7d5dfadd658,0x21101110000,[.raw 2 0x3f5d5ff 31 0x4a63e01af3c04a636079d32082907280f27019620501c50180a9415014002]⟩,⟨2,0x1096f5c6fe6cc7cccad94,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102014002]⟩,⟨2,0x1c8a88bb4cf0c99d18218,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x13e021440143c19330a2f1e240e1f021d041a0218021206103717]⟩,⟨2,0x8fd7ea5d8cee534602c4c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x455f9dd17fe86b6d7cb14,0x1100120111100,[.raw 2 0x17df55f 27 0xa40053f053c053b05380a2c0a24021904180210020f1417013702]⟩,⟨2,0x21b5b9a30b5f4d70ce8c,0x1102100111100,[.raw 2 0x17df55f 33 0x18240019b3c4b38019b35012a14210a1b141a0a165211140f0a0e039a19013702]⟩,⟨2,0x67fc8671f0a89ef2fd6e4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013e020304]⟩,⟨2,0x223dd7246c396f06d8484,0x1001010100112,[.raw 2 0x1f777d7 12 0x140013e012e06012f020304]⟩,⟨2,0xaaa130ffb7932942ed3c,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0138012e06012f02]⟩,⟨2,0x208e0dc7ea6a8819b1538,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0x436359747cdf0985b6c,0x121001010011,[.raw 2 0x377ddf5 14 0x1380132012d06013d0138013606]⟩,⟨2,0x2a5fa9f1d382859432610,0x1121001010011,[.raw 2 0x177ddf5 16 0x14001380132012c012b0a0136020304]⟩,⟨2,0x493435012f20d7ed4c84,0x1001011020011,[.raw 2 0x1f75ff5 25 0x134020a400a3c053a053605350532052f0620021a020f1915]⟩,⟨2,0x74956e51fde313a92af0,0x1010210011,[.raw 2 0x3f77df5 12 0x13b022204013f013e013a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16466.length) := [(0x102f67ff954b159173bc88,13,46),(0x3f892c424272efc1120f0,13,61),(0x6f5547a6b7ad63442e634,14,59),(0x97b7534a0ec550d3d57fc,14,64),(0x2f33abafcbb59810db39a8,15,36),(0x236007838aa499ddb90dc,15,46),(0xa8994f1207b2e70adc470,15,57),(0x14f42f7f146aed3d7cd498,16,46),(0x12b3aef195f161c42c1e24,16,61),(0xdafc6cd082a485e804664,16,64),(0x119042c8de920e79ae5a0,17,39),(0x25d95bdb84d28c0ccbe14,17,44),(0x5ff43958c70d237caf49c,17,58),(0xd5dd8e99fab647441f20,18,25),(0x14b5b1cbb76cc8b20ea18,19,19),(0x41154f14e140f6e8d79e0,19,44),(0x93a2924390ce5925a6ee8,19,50),(0x7c86b16a3374ea6d4618,19,62),(0x37ecd14a7731aaa5e3ffb0,20,36),(0x2a7fe6b87cde85d4108bd8,22,35),(0xe4690db24eef8d1fdd9c,22,64),(0x17507799829c63b2c3eeb8,23,35),(0x2f7e1536bbf8f78e52f10,23,50),(0x10421eb1ae574854b6bb78,24,35),(0x339fb1fa024a27e64c714,24,58),(0x14367651cbf58e0380a68c,25,50),(0x2dc6bcd6cb1b054f6db6f0,25,53),(0x3e49cb20cb4fbcd65e228,26,35),(0x1e91ee326c3ac8894464b0,26,59),(0x18c09e817fe51dfb86ca6e,26,60),(0x6fd59fb937d453f0798f8,28,59),(0xa89380b4417ac8d92be92,28,60),(0x8c207bfed1573c74802b8,29,59),(0x35fb7490c34f0611314b0,30,46),(0x3c65a3636da7268a700e4,30,51),(0x17de2a5ef4fba5e36ec6e,30,60),(0x12bfe4a97b9b463e0ce850,31,50),(0x2ecc4400fa261e01c121c,31,58),(0xd03cb56f21d54af785244,32,58),(0x10b0098dc5e300ff29af4e,32,60),(0x192ede0625bd95c9b95078,33,36),(0x1d1590dec18a9ae5852ed8,33,44),(0x16b3339360b2f313d9c,35,40),(0x1ae8261b3c7f3c6e70c5c,35,42),(0x66751857ba7ca9044f5dc,36,40),(0x74806b21a7a8d9a08db3c,36,41),(0x149b740203e260a051c4,38,58),(0xfe2c2f54665c6526fc9a,38,59),(0x1399222fd8b930fc78a98,38,60),(0x2943b76fc9961e027d18a,39,50),(0x1fb4a9460d794725d560e,39,51),(0x10a974feb956b3a9a2310,39,53),(0x1e109f77965141a001a5c,40,50),(0xa81f1616bbc92c87f5a,40,64),(0x15cfe02eec24570a6141a,41,50),(0x293656243ea7cf808a8a3,41,60),(0x35682d208026aaa230e,42,50),(0x2096a783a8c645861e332,42,59),(0xc1a57bd80bae5137d67a,42,60),(0x2393c181c5ede01bcf7c46,44,53),(0x36d2292b07370aa66a3d0c,44,58),(0x1074329a00f56ec47ee99a,45,51),(0x22663bad0da4b6299a8910,46,54),(0x132fe7fff5c26622a88cff,46,60),(0x21516e5088b3d29073aa20,54,54),(0x28fdcd8cdd33998bc31df4,55,55),(0xcc0dee3c953bd66d496d2,62,62),(0x39535a55f1787f3f49362,64,64)]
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
theorem conclusion : AffineWireTree.Solves t16466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16466

namespace W113Vega13.C00.N16468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x39b9163,0x20110101100,[.raw 2 0x3fd775f 14 0x13d013c0136060132020c020b06]⟩,⟨2,0x216029c,0x120100111100,[.raw 2 0x37df55f 12 0x141013a012f020c08012b02]⟩,⟨2,0x29e8677,0x1120100111100,[.raw 2 0x17df55f 12 0x141013a012f040c08013702]⟩,⟨2,0x143fbb9,0x1001010121110,[.raw 2 0x1f77757 12 0x141013a0134020c08012f02]⟩,⟨2,0x924ca7d,0x110101020001,[.raw 2 0x35ddffd 12 0x12f020141013a0134020c08]⟩,⟨2,0x19ab0b3,0x1001010121100,[.raw 2 0x1f7775f 12 0x141020c04013a0134012f06]⟩,⟨2,0x8cc56f7,0x1102110000,[.raw 2 0x3f5f5ff 10 0x14002013f013a013406]⟩,⟨2,0x336daae,0x1001102110000,[.raw 2 0x1f5f5ff 13 0x13e02013f013a0139012d0209]⟩,⟨2,0x4334d93,0x2101110000,[.raw 2 0x3fdd5ff 17 0x14002013f013a013901380230020b020d]⟩,⟨2,0x776132,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013c013506]⟩,⟨2,0x5780fb,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053f0a3c05380a350221021a02110210020e1413]⟩,⟨2,0x182aaf9,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0xb2fe58e,0x21011000011,[.raw 2 0x3f75ff5 12 0x137020141013a012f040c08]⟩,⟨2,0x4245f41,0x1001010101112,[.raw 2 0x1f77757 10 0x13d0138012e06012f02]⟩,⟨2,0xc94453,0x110210001111,[.raw 2 0x35f7f55 19 0x13f013a0139013802330424020b020f013e02]⟩,⟨2,0x1caa106,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340222040140013f013a06]⟩,⟨2,0x2d7021b,0x110101201100,[.raw 2 0x35ddf5f 12 0x140013f013a060134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16468.length) := [(0xa6969,0,0),(0x14d0c0,0,1),(0x14d0d4,0,2),(0x14d1d4,0,3),(0x14d272,0,4),(0x14d2f4,0,5),(0x14d3ee,0,6),(0x14d153,0,7),(0x14d25a,0,8),(0x14d210,0,9),(0x14d480,0,10),(0x14d37f,0,11),(0x14d245,0,12),(0xa695c,1,1),(0x14d240,1,2),(0x14d056,1,3),(0x14ceb8,1,4),(0x14d4ac,1,5),(0x14d096,1,6),(0x14d2d3,1,7),(0x14d48a,1,8),(0x14d49a,1,9),(0x14d2f0,1,10),(0x14ce47,1,11),(0x14d1c7,1,12),(0x7cf76e8,1,56),(0xa90d9081,1,60),(0xa67fc,2,2),(0x14cf38,2,3),(0x14cd48,2,4),(0x14d4f0,2,5),(0x14d05e,2,6),(0x14d27d,2,7),(0x14d4f3,2,8),(0x14d4f3,2,9),(0x14d4bc,2,10),(0x14cd93,2,11),(0x14d14f,2,12),(0xa6769,3,3),(0x14ced4,3,4),(0x14d49e,3,5),(0x14d2ac,3,6),(0x14d0f9,3,7),(0x14d3ef,3,8),(0x14d3ed,3,9),(0x14d5b0,3,10),(0x14cf31,3,11),(0x14d193,3,12),(0xd59c86c,3,52),(0x709abdd,3,65),(0xa679e,4,4),(0x14d4e4,4,5),(0x14d39a,4,6),(0x14d061,4,7),(0x14d349,4,8),(0x14d2ed,4,9),(0x14d76e,4,10),(0x14d0cb,4,11),(0x14d159,4,12),(0xa6897,5,5),(0x14d244,5,6),(0x14d359,5,7),(0x14d217,5,8),(0x14d21d,5,9),(0x14d026,5,10),(0x14d3f3,5,11),(0x14d34b,5,12),(0xa69f3,6,6),(0x14d22f,6,7),(0x14d139,6,8),(0x14d167,6,9),(0x14d46a,6,10),(0x14d467,6,11),(0x14d294,6,12),(0xa68e9,7,7),(0x14d3df,7,8),(0x14d3ef,7,9),(0x14d327,7,10),(0x14d07e,7,11),(0x14d23a,7,12),(0xa695b,8,8),(0x14d2c3,8,9),(0x14d035,8,10),(0x14d24c,8,11),(0x14d2e0,8,12),(0xa6984,9,9),(0x14d035,9,10),(0x14d250,9,11),(0x14d2db,9,12),(0xa684c,10,10),(0x14d705,10,11),(0x14d3c0,10,12),(0xa68d9,11,11),(0x14d1ad,11,12),(0xa6931,12,12),(0x44cd19cf,12,26),(0x3ac7598e,12,44),(0x53d285,12,56),(0x522cfff,12,61),(0x23eb610e,15,36),(0x9976e84,16,36),(0x19b3c6b9,16,46),(0x19bc2e0,16,58),(0x4566722,16,63),(0x7b9a2cd,18,59),(0x3473d18,26,56),(0x171d67c5,32,36),(0x3efda6d,33,59),(0x2163c15,33,61),(0xcfc145b2,35,36),(0x456c3f5,35,44),(0x3c9a4e99,35,46),(0x6ff770bf,35,51),(0x137b2fd0d,35,53),(0xbf8c483,35,58),(0x17f141096,35,60),(0xdc8dd110,35,61),(0xbbdcddf,35,65),(0x10e25be14,36,36),(0xb4c909e9,36,50),(0xa6f19806,36,53),(0x129a9498,36,54),(0xb942db58,36,56),(0x93ec6776,36,58),(0x871eedd7,36,65),(0x270298,39,44),(0x8faf7c,39,50),(0xba8a5,39,58),(0x6e8e42,39,60),(0x88c5098,43,44),(0x1f3e173d,44,56),(0x12d18088,44,58),(0x9ccdb8f,44,61),(0x26ad9e7,44,62),(0x2256fa4d,45,50),(0xaa67b43,46,50),(0x4d681d0,46,53),(0x23a30eb,46,54),(0x3cc40c45,46,59),(0x2689788e,46,65),(0x2f90b44,50,59),(0x23e8cb7a,50,60),(0x23b7a4d8,51,59),(0x1bf5d9a1,51,60),(0x583c9ec,52,53),(0x137f4c2d,52,56),(0xf63ff41,52,58),(0x175c6ef5,52,61),(0x1efc5d24,53,59),(0xbb6bfab,53,60),(0xb0ff13b,54,58),(0x10e24f35,54,60),(0x17aa47b7,56,56),(0x2c960624,56,65),(0x44d3fb9d,58,63),(0xc3cb620,58,65),(0x303f24b1,60,64),(0x22d6369d,60,65),(0x37f6b5cf,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9b375,![5,23,40,32,36,-19,1,11,-10,-10,-36,26,11]),(0x32555c5,![4,-1,-3,1,0,-1,-3,3,-1,-1,1,3,0]),(0x819af,![0,23,-19,0,8,-28,31,-40,4,4,30,37,1]),(0x81100,![14,22,-11,38,16,-18,-25,40,-14,-14,-3,28,0]),(0x1049d1,![24,-37,-40,-6,20,-9,36,-20,-21,-21,37,36,0]),(0x3b937ba,![1,-1,-1,1,2,4,0,1,-2,-2,-2,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t16468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16468

namespace W113Vega13.C00.N16469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2214c4154b000da750,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053f0a3c05380a350221021a02110210020e1413]⟩,⟨2,0x6cd87af5bc2545603e,0x112011000011,[.raw 2 0x35f5ff5 27 0x541053f193c19370f2d02190210040e020d2313013d013c013506]⟩,⟨2,0x58b32a533a771e2510,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0xd8d579d409b52d20d6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x43858303b9208e8ac0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x14002013f013a013406]⟩,⟨2,0x64e8e3f438829d138,0x100102111100,[.raw 2 0x37df55f 10 0x13d013c012c06012b02]⟩,⟨2,0x1e342c036da63c213c,0x110101011002,[.raw 2 0x35ddd7f 12 0x13d013c012f06012e020c04]⟩,⟨2,0x820cc8a72ba64e366,0x100102110100,[.raw 2 0x37df5df 10 0x12c02013d013c012b06]⟩,⟨2,0x264b8097a83f4afd56,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013d0138013606]⟩,⟨2,0x62bade9a986bdf416,0x1121001010011,[.raw 2 0x177ddf5 14 0x132020c020b06013d013c013606]⟩,⟨2,0x1c444d24692ca0a69e,0x1101021010011,[.raw 2 0x177ddf5 12 0x134020b04013d013c013606]⟩,⟨2,0x13f97fb14c55b62958,0x1110201000011,[.raw 2 0x15fdff5 19 0x14102053c053905360220021b021a04180f0f]⟩,⟨2,0x3365bfd48a2956172,0x2101110000,[.raw 2 0x3fdd5ff 17 0x14002013f013a013901380230020b020d]⟩,⟨2,0x417a054af64f9c62e,0x2101111000,[.raw 2 0x3fdd57f 12 0x140013d013c060130020b04]⟩,⟨2,0x1a97ac84dbcc5ddbe,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013c013506]⟩,⟨2,0x328343293c2438e5c,0x20110101100,[.raw 2 0x3fd775f 14 0x13d013c0136060132020c020b06]⟩,⟨2,0x6b720f5b7f8eefb0,0x1210111100,[.raw 2 0x3f7755f 19 0x53c053905360220021b021a04180f0f014102]⟩,⟨2,0xa6f6d22f4b48bedc0,0x1001011210001,[.raw 2 0x1f75dfd 25 0x143f0a3e0a3c05360a330a2f0a230e19041802122315013a02]⟩,⟨2,0x55ccb8365b3d3623d6,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x134020a3f143c0f36052d021f021e02160210020f1e13]⟩,⟨2,0x29c75f5e9d35a18260,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340222040140013f013a06]⟩,⟨2,0x2911290ee22bca0c36,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e013d013c06]⟩,⟨2,0x15879727b8dccd9020,0x100101111200,[.raw 2 0x37dd57f 10 0x13d013c012c06013002]⟩,⟨2,0x5cb3c7a3986857472,0x1110201001011,[.raw 2 0x15fdf75 35 0x141013d013c064b3c7d3b7d36019633642e01c82c03290226281d019618140f03f417]⟩,⟨2,0xa97eae58838e0bf42,0x110201000111,[.raw 2 0x35fdfd5 23 0x141013d013c0133012c0a013d0139033802360134020b]⟩,⟨2,0x1addc832d6a088f256,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c04013d013c012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16469.length) := [(0x268e6f2f995619b6bb4,13,46),(0x134f4c610edf0f2256c,13,63),(0x3530db988f66897450,13,65),(0x332158aa79b428e512,15,57),(0x116006d15521e63e444,15,59),(0x250a3d3e472751a77dc,15,60),(0xf30e0ff27f05265862,15,63),(0x10f2b3a3e9061429c62,15,65),(0x21f2c5c902748b436c,16,46),(0x113ba494816450acb3c,16,51),(0x9b0a0c3399ed7b9456,16,63),(0x1364843157aa6902114,16,65),(0x134d639ed3febf778,17,26),(0x1879ca3909e268a570,17,35),(0x1d03b3fa7fb4c33ebb8,17,44),(0x3e39e0289bc4ea5548,17,56),(0x1497b4b10020fdc9b0,18,35),(0x1fdbaa4b9bd1c5f8ace,18,50),(0x35a5a1e5fa7d8478a,21,61),(0x130e55b35ea5a624fc0,22,35),(0x5dcca300b0a51846fa,22,59),(0xdbded5d4c617c72ebc,22,63),(0x1c79bac02b9b941ce0,25,50),(0x54c394f727ab2efc38,26,26),(0xcdacc0e6b2a49a867e,26,44),(0x59e51e65f76c4aaf02,26,52),(0x2f18dc053cdea99d4c,26,56),(0x822a858a288d03247a,28,60),(0xad430bc1658b6a6a4,29,57),(0x241bb0413d9f71dbb9e,29,59),(0xa9943660b553c2d566,29,63),(0x6934f2bbb446ab0954,29,65),(0x96e88afaac5795949a,30,51),(0xf7d28fcb2fbb6a5da4,30,60),(0x38d42a73a1791d5360,31,50),(0x58aabd45fe215d758e,31,51),(0x72758364970d7b3738,32,65),(0xd9469ed290f32862fa,33,44),(0x6da0ab0bf4a324925a,33,46),(0x8c6fd0b7d382fd79c6,33,59),(0xbc2a4621efa9d94b7a,33,63),(0x218b7116f2f7ed4ac92,33,65),(0x2a3943b1b871f13f7e,35,42),(0x3210cb9a3f727944678,35,46),(0x1f2e3c75a97a6b39d8,36,40),(0xbbf02dc7407f1656e,38,57),(0x11bd214e23dda1a299,38,59),(0x2ea5b8593ffc33950d,38,65),(0x214b743fc44a4d9868,39,50),(0x14b8b7c9d68b9f1f4f,39,58),(0xcd769ab5d72d643d8,39,61),(0x6d94307f3a1e31946,40,57),(0x5a9a7392aed0adcac,40,59),(0x178c54ca9a427a75d,40,60),(0x2243d3e71a4fac13c,41,61),(0x395d0fbfec373b60a6,41,65),(0x154e49862ee1d32ea8,42,60),(0x12fad65d0dfdcd213b7,44,50),(0x6a9ee1b75f8ccfeb6f,44,53),(0xef3ec4eee2657be55b,45,51),(0x7dfe8883916b5f1f6,46,58),(0xa228d0fdbebc5f7bba,50,57),(0x12e6faa56abd2a930c1,50,59),(0x2f0756b7262de6e49c,50,63),(0x5b9ee05bc2e3a7068e,51,63),(0x1e2e564906848096360,52,53),(0x408d2a81d1c03db6780,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16469

namespace W113Vega13.C00.N16470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1fdfd3a8a383f0bcf51e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013d0138012c06]⟩,⟨2,0x5974237bcec3c04061016,0x21011000011,[.raw 2 0x3f75ff5 27 0x137020a3e0a3d0a3a0f380f3505320a2f0a230420060f1e0c2317]⟩,⟨2,0x9c50dac218b6057889788,0x12011000011,[.raw 2 0x3df5ff5 31 0x13702019b3e01cd38019b35012a0a210a1d0a1b141a0a165c11140f039a17]⟩,⟨2,0x4adb6dad2c75f8ed1535e,0x1110010001211,[.raw 2 0x15f7f75 14 0x13e020c0401370135012c020308]⟩,⟨2,0x300196eb610e580245fc,0x210010001111,[.raw 2 0x3df7f55 8 0x13e020131020c04]⟩,⟨2,0x8079c9cb2c9d0c37da20a,0x120010001111,[.raw 2 0x37f7f55 21 0x13e020f3805360a350532192b0a24082002191411]⟩,⟨2,0x2152c71a3d3c129ceb732,0x110010001112,[.raw 2 0x35f7f57 21 0x13e02053d0f371435052f14240a23021908121911]⟩,⟨2,0x2a42040a13815652f4056,0x120100111100,[.raw 2 0x37df55f 29 0x143e0a3c053a05380f350a32052f0a240a220c200216060f3219012b02]⟩,⟨2,0x41ab9b08dbf862c47fb0,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x383969ca5369380a02090,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x17ab89ee7e5c3d504e4ac,0x20110101100,[.raw 2 0x3fd775f 14 0x13602030401380132012d020c08]⟩,⟨2,0xbfdfad4ea78d1e206784,0x1020110101100,[.raw 2 0x1fd775f 14 0x13d013801360601380132012d06]⟩,⟨2,0x100db6d0cf8c43551dad4,0x1101110200,[.raw 2 0x3f5d5ff 14 0x1370135012c020308013e020c04]⟩,⟨2,0x542a4d2f1e9ea0f656284,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x131020c04013e02]⟩,⟨2,0x103785e9bee922be554a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x54ab434ddac066bd1a93c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013d0138012e06]⟩,⟨2,0x5599f9019b43f0d74e14,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x436c78e9907c1abd70438,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0x4fd6acf6905cdb017f54,0x1110101011002,[.raw 2 0x15ddd7f 10 0x13d0138012f06012e02]⟩,⟨2,0x2168f290cb2d9e7b7efdc,0x121001010011,[.raw 2 0x377ddf5 14 0x1380132012d06013d0138013606]⟩,⟨2,0x138e84dcbb774e13516be,0x110100121100,[.raw 2 0x35df75f 29 0x143e0a3c053a05380f350a32052f0a240a220c200216060f3219013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16470.length) := [(0x4eb7e4898e5461ec5f596,3,38),(0x782a35febc2321bdbfa8c,13,46),(0x1627da4e81c30c8b97f7a,13,50),(0x45224284eb5b21fea7ffe,13,56),(0x67c334777cf5f56e7ebd2,13,61),(0x5bac3a899dc9f1b8c694,14,14),(0x7a86e30171d1c47c8c130,14,50),(0xcd102e7f295973e5ce18c,14,52),(0xc7457ff1dcf4ca7fc1f8,14,56),(0x2477207ccf4a3c2cfea898,15,36),(0x86df4f663db1d34f6ff1c,15,46),(0xab9861612f55eb23a3be8,15,61),(0x128828673f633c14142234,16,46),(0x13c6225d5519a670271c7e,16,61),(0xa650b34576d6f6a2966be,16,62),(0x1cb6ecaf1a8473ff54e54,17,17),(0x121ed2a1cbd3843b9fe74,17,39),(0x50fada1ea4c48ee096e66,17,50),(0x2b7f8f643c589eb86ad12,18,44),(0x3494ef2326bdf3ee172d0,19,19),(0x1bba740cc8d48aa70508f4,20,36),(0xcb5f0c143151ee4199810,20,54),(0x33f7347c73c6ec0af7dc8,22,25),(0xa25f48726674d3f8f0230,22,35),(0x4f5c6598765718c18a8f8,22,36),(0xc4ce0015a96fc836f65fc,23,35),(0x4fef93aa1760ed4b6574c,24,35),(0x3c8894000dedafe571f40,24,59),(0x326637f701f89bb5f1244,25,25),(0x3f6a5448f5bba2569ae48,25,35),(0x2392e003c30fc8b1072a74,25,53),(0x7094034aab5cb40aff3d4,25,56),(0x2a040a85e48c7a299a3a8,26,44),(0x498ffffdee70fabb512a6,26,52),(0xff099602fb406847560c6,26,59),(0x1992ef6e7b70ebdd927542,26,60),(0x11b753d29e2dc9d08421a,28,59),(0xf5339076dc2f2956b15ec,30,53),(0x16093fce8028703ea65354,31,50),(0x10b02721479f92487e02a0,31,58),(0xd544348ab3bd2e567f480,32,36),(0x9e54345695ee262fd7d0,32,53),(0xdc0e2ab91ff3d68d3e774,32,57),(0x1aa609255eee7aa254606,32,58),(0xc8cdb0516f691a1e0d6c,33,36),(0xe7dc707c634d42f3bd0a4,33,44),(0x1bfe75321285de6abbe2a,33,52),(0xb23b3302617f0da832cee,33,59),(0x5794bb80d8b96973b5c2e,36,40),(0x5fd0d127caa70d67403fc,36,41),(0x56add1f42e40919f290a,38,50),(0x3f4687f8cf805c7d3734,38,57),(0x23a4a08eb7d8601bd53b7,38,60),(0x1fa96e59eb25f3a0b59f2,39,50),(0x4383d2b4187ddd2575d,39,51),(0x14f86d37f0ca41c2a97e7,39,53),(0x3db328e71a3d3fb3f550,39,55),(0x4e09c8a60c6f4a7ae69a,40,46),(0xb532057e6375bcd5978a,40,50),(0x98f3085c5feb25695bb,41,46),(0x331d0a9465a8f417fa27b,41,50),(0x19ff08b78d4a703f09360,41,60),(0xec7253affab457c5ab98,41,62),(0x89bade529ae0066ba1,42,60),(0x1a85ba88cc87c7ef1f4110,44,53),(0x383b4450fe2df8e53277e8,44,58),(0x59eaea075189a6065c0e0,54,54),(0x9e2d97d0c3afb9480b61d,54,57),(0x24cd6439fada0a5e0ea60,54,61),(0x3cb47297f9baea35b0bae7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16470

namespace W113Vega13.C00.N16472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x643c586b92a3cccd6e2f7e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x260d311cc7b5e01ff329e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x26a7089cc3b646084da82c,0x12011000011,[.raw 2 0x3df5ff5 27 0x137020f3e053d0a3c0a380f350221021b021a02160a11020f2d17]⟩,⟨2,0xccbd93304de703948833c2,0x21011000011,[.raw 2 0x3f75ff5 29 0x137021e3e0a3a193819350f320a2f14240a23102004160a0f320c4b19]⟩,⟨2,0x28d7450d722e9a53edea78,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0x62bac802dd28956465ee,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x956ba0a336772ac0246630,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9ba44a57b741c811205750,0x1110010001211,[.raw 2 0x15f7f75 12 0x13e0201370135012c020308]⟩,⟨2,0x42a65204dab560cfa5cd22,0x1110020001111,[.raw 2 0x15fff55 17 0x13e02013901380236013401310206020d]⟩,⟨2,0x8a734a3d094e825bad7474,0x1210010001111,[.raw 2 0x1df7f55 6 0x13e02013102]⟩,⟨2,0x2edb6ee01c50715492379c,0x11021000011,[.raw 2 0x3d7dff5 31 0x1370201e13e193d643c64347d2c01280127032602ac240196233c1801fa17]⟩,⟨2,0x2013ec843f4153e36e13d6,0x1120100110100,[.raw 2 0x17df5df 31 0x143e0f3d0a360f350f320a2f0a2c0a2304200410020f3c0c23190137020304]⟩,⟨2,0x100eb46ea7617034d1bfaa,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040137020304]⟩,⟨2,0xc2c1f09fb7ef86a72ddb4a,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013e02]⟩,⟨2,0x5c483ab16d678585b10fa8,0x1121110000,[.raw 2 0x3f5d5ff 17 0x13901380236013401310206020d013e02]⟩,⟨2,0x27cef5faa5ed07bd31f748,0x1102100111100,[.raw 2 0x17df55f 27 0xf3e053d0a3c0a380f350221021b021a02160a11020f2d17013702]⟩,⟨2,0x270672608078ee57b52b78,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xe2f89569d7a38eeb0b0db2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x6ab46f22e43cd83906a5fe,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4a4afc938d899c9eb135da,0x10120101100,[.raw 2 0x3ddf75f 12 0x136020304013e0134013106]⟩,⟨2,0x4f82411bd23d5afdcfb10e,0x1121001010011,[.raw 2 0x177ddf5 36 0x5a3e0a3d50382334019132322f282c022732230613100e020d01820c01a01b0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16472.length) := [(0x10b9ea52be2831a0e49808e,3,38),(0xc78ab6dc53399254011f6,3,41),(0x3610a78233912befba8844,13,46),(0x8ca1fd77ba64d2f4a873ea,13,62),(0xa3843d62f503a8b8d5d8d4,14,59),(0x6f929ce56d4c5ef2b871f0,14,61),(0x256d8027ac2642ef62dc98c,15,36),(0x11bb89e27f7e0a86cfde5d4,15,46),(0x26ea1d2eb39709e1ed98d48,16,46),(0x1c8c14aa5a0dc9d79db820,17,39),(0x268f92708fefb10163cb7c,17,44),(0x2f2f6f5b5dda239acba5ec,17,58),(0xfada68f4fa6e5bb15890cc,18,50),(0xc6caa8c56f613cf48c77c,19,33),(0xa9d282e08704966dd19b8c,19,44),(0x1184b6ed9f26d4a7a684148,19,50),(0x2fae1b1d2ee0e9dfc67368,19,52),(0x6f59c640203dd26789ca3a,19,62),(0x557a09a85623cb43a8b1dac,20,36),(0x44a6cb044ea41bef7c5fb6,21,61),(0x18917fd7b16e08478d3b56c,22,35),(0x16e7d5aeaa60f2130c6dc50,22,59),(0x1c1c6154e0937e5b7a59db0,23,35),(0x1479e2e6277fc59e5112e04,24,35),(0x7c181ec45642bf50e19be4,25,26),(0x44bd4fb9c0de1a5577dbe0c,25,53),(0x257e4e67ec33fc2420b242,25,60),(0x14969a0fe19ddac6922940c,26,35),(0x20652ff0ee6257684682fda,26,59),(0xd8df8e47e9159ce208d5f6,26,61),(0x17afc407329197aa538deb4,27,35),(0x16f63a9f42dd7fe8d52734,27,61),(0xcc4c328931c797461611f0,28,35),(0x7804ff6bd90458e9a8282c,28,59),(0x358c2b14fa2df750fdf79a8,28,61),(0x48436c6516206180a244670,29,59),(0x52c36937e3a29c6f4e4ef6,30,50),(0xa00174980cfb515d1dd3a4,30,61),(0xb5f999ecad50d936132fba,31,58),(0x332737cbf40aacb5b63190,32,53),(0x1e48a6a9f06a9d3a09bfcbe,32,58),(0x165ebafbcde71d24650730,32,60),(0x5b3d4e818df388caad60ec4,33,36),(0x1d25641afde54f37b05af92,33,44),(0x24ddf0db896bb77b6bc3b6,33,52),(0x4af95011c2d1909644eb9c4,35,46),(0x4d49217b85a902eb2d857a,36,38),(0xb372126bdfff9d3d3ef9c8,36,40),(0xa78ddf0fdb3126a1edca08,36,41),(0xb40f56cd6ba05a0b1605e,38,46),(0x3ec7365c531128e639c857,38,57),(0x1cea4166f603e8edbbda3,38,58),(0x1926777f36286a3e00382b,38,60),(0x45acec78c23069f846909a,39,44),(0x4aba0087d7472e519c5831,39,50),(0x23536ca400db17c167e26f,39,51),(0x42756fdd2a2a7cfdf8eb15,39,53),(0x21667270c3142393c8cf0b,39,55),(0x381c42de7f38f63c25fa5f,40,50),(0xf0f5de2e9b6abfafd5402,40,55),(0x2833eb2720249114f007e,41,57),(0x185c9022fb5f62ca382c35,41,62),(0x21d59e15318bfeb9f173f3,42,50),(0x15d25938bab1aa6d142c0a,42,62),(0x379320aceac1b05c8d48687,44,50),(0x548cb037447bf3ad3ca1fd9,44,53),(0x274aa9aec355dcbcd5bb09c,46,61),(0x29d8ccedd4f62f1d19f7637,54,54),(0x882f28c1b608e12ca03d45f,55,55),(0x48461ff0833f7d1efd6ea8c,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16472

namespace W113Vega13.C00.N16474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xaae11d424ccaad66d5e,0x1102111000,[.raw 2 0x3f5f57f 10 0x13e020304012d020c04]⟩,⟨2,0x72426f1464116cf12b818,0x2101111000,[.raw 2 0x3fdd57f 12 0x13e02030401380130012d06]⟩,⟨2,0x13d9d73b1abc5b063324d6,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0x12b8f2f81425562bf4cce,0x120101111000,[.raw 2 0x37dd57f 37 0x1963f7d3a01af38193601c82f01962b0428012702ac2402de236e2003900303c219013002]⟩,⟨2,0xbe9dddf6082ac8fdd1522,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13e0201380130012d022402030a]⟩,⟨2,0x876afba66f800de5e4a8,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x13e020c04013c0130012d022402030a]⟩,⟨2,0x150b7519de9658fb1bfb80,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02323f053a193805361e3001270a231220241608103c0c14036419]⟩,⟨2,0x734b1522ac5c215d0800e,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020f3f053805300420081a0216021104100a0c1913]⟩,⟨2,0x781e53445c4cead7c64fc,0x1120110000,[.raw 2 0x3f5f5ff 19 0x13d0139013802360134020b012d020c020306]⟩,⟨2,0x1166d4ee0f4e2373186c7e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x367e9bfda100176d7d346,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3160ed5527925b2111068,0x1010101112,[.raw 2 0x3f77757 10 0x12e020304012f020c04]⟩,⟨2,0x6b0c8d50e4b94692e25fe,0x1110101020001,[.raw 2 0x15ddffd 23 0x12f020c040a3f053c053a052d0220041a021802160f11]⟩,⟨2,0x6ec43da8459197cc33a14,0x12010000111,[.raw 2 0x3df7fd5 19 0x13302053f1938143401270a200c120a0c370f]⟩,⟨2,0x76cacca3a1bb9e0071072,0x12010001111,[.raw 2 0x3df7f55 33 0x1330203040a3f0a3e503d462f0a2c03270a23181906121811020e01c80c01a519]⟩,⟨2,0x1090c1faf33919ecf88276,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x17e01f6afb77578d03274,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013901380136020c08]⟩,⟨2,0x7e530463b5fb643f1e794,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e020c020306]⟩,⟨2,0x27e28506783aff2c0e40,0x1010120110,[.raw 2 0x3f777d7 36 0x553f233d143537330f32142e282c28230a201e1a02151610060f018c1b012f020c020306]⟩,⟨2,0xc07152f29a383bdfff848,0x1001010120110,[.raw 2 0x1f777d7 23 0xa3f0a350530052c0a23041a0410020d1411012f020304]⟩,⟨2,0x97473b0f6d818fdf900a4,0x1110101010002,[.raw 2 0x15dddff 10 0x12f020c04012e020304]⟩,⟨2,0x1a3b3980c2e99b0b571ec,0x110101210000,[.raw 2 0x35dddff 27 0x53f0a3e053d142f052b1423042006100a0c1913012e020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16474.length) := [(0x130b1b1b6aa22cce1601d0,3,40),(0x20f98362b755dc97b2d56,12,38),(0x1000ca1682cd63ce28ea68,14,14),(0x663eb62a319516b7ffb8,15,18),(0x492b704a0bd70860ef26ce,15,46),(0x10595cb1584eab86bfccc0,16,31),(0x93cd0aaf44b9904cf654a,16,46),(0x14c63351b05d63d27813e4,17,56),(0x167cbb9c11731627a66c0e,17,58),(0xce364892a74ad8ef5ef3e,17,61),(0x1f580a43efd91e895106ea,17,63),(0x7657ca702d20adcd9812b0,18,35),(0x1b9e1a6dfcaad3042c02b6,18,50),(0x8878ad20e42a8bc207e8c,19,61),(0x1b456519fd7f67ff8b414c,19,63),(0x417497928cbbf6f1a44fdc,20,36),(0x854661e179b2648a64efcc,22,35),(0x200c423182ccf58a93d4b4,23,63),(0x1b68874dde7b7239a2db14,24,35),(0x7821f6967870dc7297ea0,24,36),(0x131316b20526f8f33b9550,24,58),(0x7c7faba92a7a3c25cb4a6,24,63),(0x6de0c98a0e5daa59bbf3c,25,26),(0xd5bdb7215bbd46aeb06e2,25,48),(0x1d2966b4cf559d451108dc,25,56),(0xf3f9cd96ba4e5d1eabb7c,25,61),(0x82727e0e42a6fc4f99270,26,26),(0x27f056ce0ed3eb0640a054,26,52),(0x2b63588444c4c65a15fe42,26,61),(0xf5c78721f09d5c02958c8,26,63),(0xd45c908fd6e7665c9bcf30,27,35),(0x48f3fa28263845f66aa08c,27,63),(0x1c81c4beb338f451b48446,28,61),(0x7c3a46892b66b28a37370,29,47),(0x66e8e887b4a166933810c,30,36),(0x112960e545b24756a4e726,30,51),(0x2501fe83570651e5b7178,30,63),(0x316106f724ffdfab0fe58,31,31),(0x1d57090fa2b63c3a6e9a4,31,33),(0x2a2b99d673e17cad5d56c,31,36),(0x6432bd07b7cb3d79b9a60,31,45),(0x143c321cd17e9fd001a432,32,60),(0x215a6b94f0df88fbba584,33,33),(0x9db56bf1cd382c7ef40284,33,36),(0x16c0d2344679094732c84e,33,44),(0x13677c46a8be6fa689cdc0,33,45),(0xfd2ae5cbfa9997971c7a8,33,47),(0x3ceb0fd580ca2939df9b6,33,63),(0x4232ce059d17f82d36b0e,35,40),(0x12c8c9e0b1d088c8b0f2e,35,42),(0x11c7808da3071a518f8582,36,38),(0x12e8e49fd17dc5800f6fe6,36,41),(0x391c08764516b3658c2b1,38,56),(0x143177c5b87498d293cf9,38,63),(0x2ffe2e6f110155a88f682,39,51),(0x667fb9ac0b0988c234c,39,58),(0x6522513a985bb7ebdb56,40,43),(0x90a4a7f6b700a040f837e,40,47),(0x33f60e285f279474719d7,40,48),(0x6451345402f0dec505047,41,61),(0x31c250409993b29d34d4,42,51),(0xd0311027e491bbcc53e2,42,61),(0x8cb8bd7281dc90b0771e,42,63),(0x16dcf8f497b170d0ccf11c,44,53),(0x6c0e0546689e8e96d83c49,45,48),(0x22a866b6deca1cddc02acf,54,54),(0x344aa4c12c51b848ed18a0,54,55),(0x37f51ff5f28fbb21bd22b0,55,55),(0x2330db91e5558678ab199f,61,62),(0xa239f03bf37ad35f1ce09,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16474

namespace W113Vega13.C00.N16477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x880132e0839a893bcf8cac,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x21116b87992ed5ebd3f5a0e,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020a41053805320a230218041604140a0c0a031413]⟩,⟨2,0x13c9a52d5bc0ae9fadd9d10,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x16d743ef35a6c607cb6bf08,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13e0201300224020b020308]⟩,⟨2,0x18076ad19a0da77b80c2462,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0xa290225773f8fb827e5108,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13e020c0401330224020b020308]⟩,⟨2,0x1c2ee467cb7c5f33b1e1112,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13e020c04012d020304]⟩,⟨2,0x1355ffba42745b70f11a950,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e020c020306]⟩,⟨2,0xdf7db0af18c191c1d520e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x10a27b33b4bb44a59076f9c,0x1110101020001,[.raw 2 0x15ddffd 29 0x12f020c042d410a3e193c193a1939053614321423161a101802104b17]⟩,⟨2,0x3e525a105b52b4aea14d50,0x1110101010002,[.raw 2 0x15dddff 10 0x12f020c04012e020304]⟩,⟨2,0xd3c007d557c3c78bcecb2,0x1201110001,[.raw 2 0x3f7d5fd 16 0x13e020004014101380130022402030a]⟩,⟨2,0x198e7cbbad45ec9e05dfa5e,0x110210000110,[.raw 2 0x35f7fd7 18 0x14101380133022408013f013e0139020c08]⟩,⟨2,0x13e987ed2f7235b0835ada,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x1178f4cd5d756634da9209e,0x21011000011,[.raw 2 0x3f75ff5 25 0x1370201410140013a013801360235022f0223060c06030315]⟩,⟨2,0x6281acd17f4cb11c309c0a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0xbd4cc0385a20f95bd12ae2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7aae9b3b0ff7856a3acf16,0x12010000111,[.raw 2 0x3df7fd5 23 0x133020541053e05391e38143401270a200c12140c3c13]⟩,⟨2,0x158a9ea5b445a878f22e848,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x31f4932ed55e5116fc44e,0x1021010101110,[.raw 2 0x1f77757 23 0xa41053805320a230218041604140a0c0a031413012f02]⟩,⟨2,0x3a25d9e86b534d678eea50,0x1001010100211,[.raw 2 0x1f777f5 14 0x12e020c0401410135012f040308]⟩,⟨2,0x2087c8447fa8384474491a,0x20110100100,[.raw 2 0x3fd77df 12 0x136020132020c020b020308]⟩,⟨2,0x1d54873e6c7d64fce9491e,0x110101011200,[.raw 2 0x35ddd7f 14 0x1410135012f040308012e020c04]⟩,⟨2,0x1c92ac5d1727fd6bd565782,0x110101021100,[.raw 2 0x35ddf5f 14 0x1410135012f0403080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16477.length) := [(0xda7873bac965a82e5f7c4a,3,40),(0x1b6d84b367bec3ebcbab26,12,42),(0xeb724acbe4ade7fab3bc4,13,18),(0x508733e5a8dfb5e98c45862,13,52),(0x9a0c453a4b616f66d9985bc,14,35),(0xc115433e47e978302936b4,14,48),(0x9f23d8023f3073d6cb15ea0,15,36),(0x10bb1b2582da4d739954948,15,46),(0x4282e833284dc06300b2afa,17,56),(0x20ec112746171d6ae13489e,17,65),(0xa26d0608eb258b295bff9bc,18,50),(0x81120faf4f73cb513ee7764,18,56),(0x8754023ff2576bebac8d20,19,61),(0x289649a446cd905f40715de,20,65),(0x16e36dfcda04e4b8c09aac8,21,61),(0x7282d39c292392df9f2374,24,25),(0x27bd37ebcdbc9dbbcc64330,24,35),(0x51ba2f3885b1802dfac8aac,24,36),(0x289d586cce32e78079ec88e,24,58),(0x796233f9e1945bffc8125cc,24,65),(0x376fe0f8f264449fde0b366,25,48),(0x2f4a1b6cdd5ae124b6c7e70,25,56),(0x19c6c59d8bc947e07e92786,25,61),(0x115e6cfc31c34d950b4295c,26,26),(0x20f60c2f9fcb8efc501fb50,26,46),(0x274bc1aed28b249ed14e22,26,52),(0x9c48ba4e0323d9092735eee,26,61),(0x2ed350c32fc3c05da833ebc,26,64),(0x108d9ac1273f954d2669f1e,26,65),(0x66fe80767a1c1a1ff1ea1fa,27,65),(0x2ee8bbf32a5cb5df36d46f2,28,61),(0xa3dd89c2955bffcef9f8430,29,65),(0x26fabb7bfe479709620b0f8,30,36),(0x2f2ccd75bdd0de786c67ef8,30,51),(0x1c29a5b1429a06721403538,30,60),(0x244f3cf261b55159074a6bc,31,50),(0x54b2e1c78694015e45bc42e,31,64),(0x1c37de83358b1813e9e7546,32,60),(0x31275ba67e8d423d6f0a67c,32,61),(0x19a546632a581874fba285a,32,63),(0x1fa5f87865231229fc3ce0c,33,33),(0x48857b259794cc80277ff1c,33,36),(0x23550ebe71fe7eed2ee0d6c,33,47),(0x7129f7aba2da929491bf6c,33,61),(0x50acd5838c3b5fbbe534692,33,65),(0x1102384da8dbce93b7e215c,35,42),(0x4e2f74e707ba00c32b5b38,36,38),(0x2433f6a805ca79620643074,36,41),(0x50407042cacb26bf8425d3,38,63),(0x20843c5ad346fe81393b19,39,50),(0x48337f05c01eb4dc4c3798,39,51),(0xadae8884a11026da28876,39,53),(0x41c98cdd105395a78e07ea,39,58),(0x4d86c9f62a6106495cdbae,40,47),(0x4a8db372fc63aaf5010131,40,50),(0x90ec55d9f6143b5b747da7,40,51),(0x52b02ea957bb8d6faf74d0,40,55),(0x2d1197535bccd09a1da8d,40,63),(0x2bdeb20d429dddf5fdf2,41,51),(0x99fb1e8d2e94d4e84360e1,41,60),(0x489a241fd119c125e507df,42,50),(0x53762c4d2452d10fb09cc,42,61),(0x1439748335bfcc5999e4b61,54,54),(0x3226c60572fc28d61dbd97,54,55),(0x19ac1e60db3262e9d7bb82a,55,55),(0x2005214cead2bdc5280d8a3,57,57),(0x2a894c04f6d8656735b2fcc,59,59),(0x8ba839df6b091c44b168942,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16477

namespace W113Vega13.C00.N16480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x196dbb2999149a7a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x11248c55b207ce64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d80f8836cb81bd6,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x2bd2b24b0fc3fac,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1d256518c08cebf6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1ab13329706e5b8,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013e020c04]⟩,⟨2,0xd6f7041a9bfd05e,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13e020130020b020306]⟩,⟨2,0x19db666931a9d1e,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13e0201300224020b020308]⟩,⟨2,0x5f0ca06cd8a924c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13e020c04012d020304]⟩,⟨2,0xdcf0bcbfd0b1e5e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13e020c020306012d02]⟩,⟨2,0xcaba7d4d756bd7e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x1cddb44cd54f607e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020143020204]⟩,⟨2,0x10302ade7fdb9f02,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401430130012c06]⟩,⟨2,0xad564af39b04132,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x65fc7bae51640e8,0x1001011210001,[.raw 2 0x1f75dfd 25 0x543194205360f34142d052c01280a23041908183215013a02]⟩,⟨2,0x4f3b8f8787de9e,0x1021010011,[.raw 2 0x3f7ddf5 12 0x13b020136020c020b020308]⟩,⟨2,0x10870cef324e4246,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0xdfbf1a69173b30c,0x1001010101012,[.raw 2 0x1f77777 8 0x14302012f020204]⟩,⟨2,0xc2ddbcc770c9850,0x1001010201011,[.raw 2 0x1f77f75 29 0x14302053a053605350a320f30052f232c012916200215040f040e4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16480.length) := [(0xa8ee3b03d86790b8,3,33),(0xeec4b3a8c51613c4,12,14),(0x3121564c4498b924,12,33),(0x1664a82da1b00e86,13,47),(0x131fb3587263f78,13,52),(0x3e3fa8237a74db00,13,67),(0x69147e5cf5976dc,14,35),(0x2a6b17e4a98e34a2,14,45),(0x96d6bba3087af60,14,52),(0x58003391e762f6c4,14,61),(0xedaec62193530d0,14,64),(0x605c610942e09e6c,15,67),(0x698a1d21917045cc,16,36),(0x2b9422979e6c5d46,16,47),(0x4fb1bbdff89c4d8,16,67),(0x41d426808ca95b20,17,44),(0x1bb0de2d38d16eaa,17,66),(0xb10662d54b60cee,18,61),(0x7157c259775721d0,20,36),(0x42aa2b7a2d20f610,24,35),(0x5d5d3f49fe98bca4,24,61),(0x4891ee5030493e70,24,64),(0x20c13b82165bd0a0,24,66),(0x1202b9b9a26155ec,25,61),(0xd888eaf42be71e6,25,67),(0x5fad13357714f42,26,52),(0x428d829428da663c,26,56),(0x108c8f8363ea2668,26,66),(0x750ed05de668b95e,26,67),(0x41293540b2ea620c,29,36),(0x7481bb5f24d1dcee,29,59),(0x33061c85c27f9df4,31,64),(0x5af43b873689bf64,32,67),(0xd389faee3e6a840e,33,44),(0x492e5a8563273de,33,52),(0x2747da53eba7994a,33,56),(0xddcd54fe00c069cc,35,51),(0x18c5213173da03ba,35,53),(0x31ddfb53422fa99a,35,66),(0x164bd3790ea774f4,36,40),(0x221aacb0c7b863b54,36,50),(0x7b2445dce3c31f68,36,54),(0x5b5d1f60219b019,39,50),(0x6075a36bdda7832,39,61),(0x37c5cd830325fe4,40,50),(0x2fa2b1f56cdca45,40,61),(0x176f312be7eef50,41,67),(0x33faafb3b2d8fc2,42,61),(0xe91a5c921eb8fe14,44,53),(0x201ad9b7338b6dd,44,56),(0x1fc4def8103ac340,44,60),(0x7fc761b54bd217d5,44,67),(0x140e70cdfcef40b8,45,48),(0x163b9496dddfcb135,45,51),(0x3c911704dc8f172,46,61),(0x322fc8d7049ab2fc,46,67),(0x8bf86958b5116ed4,47,47),(0x1263bd7449465a9b,47,55),(0xa1e5c03068dd00a,47,57),(0x6cc4a57584745cf9,47,59),(0x284e8a03931aa0c1,47,64),(0xdf53e181995cde94,48,52),(0x34b8a638ed8d4b4,50,54),(0x39d2440e87e63369,50,66),(0x75637e0c4bbc015c,52,52),(0x2bdd3ef4de01e35a,53,57),(0x5a709b8043c431f8,54,54),(0x21f5f8f0f0033490,55,55),(0x48ef61d098d8c351,56,64),(0x172fd9505820d38e,57,66),(0x21dfa01eb82fab16,59,61),(0xf18174fd57b2277,61,61),(0x30a72dc28693a5af,66,66)]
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
theorem conclusion : AffineWireTree.Solves t16480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16480

namespace W113Vega13.C00.N16481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4590426d6961b24,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1628b66f3562129c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13e0201300224020b020308]⟩,⟨2,0x8dfe1d378b6636da,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13e020c0401330224020b020308]⟩,⟨2,0x1ec5cac32c4503a40,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0x1bcd36fa7df039a2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13e020c04012d020304]⟩,⟨2,0x75d6c6e35f4252a8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13e020c020306012d02]⟩,⟨2,0x4e3342b5cd0254da,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x142022840283c193a0f36192e01290a1f1a1e0a141610040f01aa17]⟩,⟨2,0xff93641eca5366,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x1420201330224020b020308]⟩,⟨2,0x3cbf3c23962b4320,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x248452faa32fb4e8,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x252846b41e7fad56,0x120100111100,[.raw 2 0x37df55f 21 0x24301410140013a01380136022302030311012b02]⟩,⟨2,0x1f685de28f5711e3e,0x21011000011,[.raw 2 0x3f75ff5 23 0x13702024301410140013a013801360223060c02030313]⟩,⟨2,0x11251c7252f6896e,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0xd1bbfb9b10f37a4a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3099ea7c8086108a,0x110101020100,[.raw 2 0x35ddfdf 10 0x1430201340222020306]⟩,⟨2,0x1055f1ebecd6a767e,0x110101021100,[.raw 2 0x35ddf5f 10 0x1430203040134022204]⟩,⟨2,0x3e97a58ef46700f6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x300c78a31adfb02e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x6d419f4edf40db0,0x1001010120011,[.raw 2 0x1f777f5 10 0x1340222040143020304]⟩,⟨2,0x470f998277a051e0,0x1001010101211,[.raw 2 0x1f77775 10 0x12e020c020306014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16481.length) := [(0x135cb010ead05c30,3,13),(0xb15a9ae2a0bdbc6,3,41),(0x3a46f196debaf7880,12,17),(0x127edc7ecfb6d012a,14,45),(0x19b88804153c50d0c,14,52),(0x65a2734d93bddf254,15,36),(0x573fadc03ea814f00,16,36),(0x4bb5fd1e5d4979b8,19,52),(0x4af16402f5972ec4,19,56),(0x1c0178725481d57f4,20,35),(0x7a358d17b84b6f60,22,60),(0x2d28f2a4b356b5d0,24,26),(0x4ea6dad5b9508ee54,24,35),(0x930e5e6e3da944124,25,36),(0x27c8e63383893a73e,25,56),(0x53f0eecc8008d4868,25,60),(0x1b2bd3ab34c9ef376,25,61),(0x13b6f578d90739e40,26,36),(0xd2f22e89231ce4c2,26,56),(0x758d8a6468063e2,28,60),(0x15283fcdffd396e6,28,61),(0x7f18ecb021ca9404,29,57),(0x2a2b629a6dc93f852,30,61),(0x8cbbae94d89d4680,32,36),(0x19302bd01d2fecf4,32,61),(0x7cb7ca148b4784b58,33,36),(0xc3369543034246ce,33,44),(0x156b27fdedf73f8,33,45),(0x41086421dbdc8836,33,47),(0x4a3f21f6feb22172,33,57),(0x19c713fccbb02f810,33,67),(0x4be66023647bfb82,35,39),(0x8266df9aeac33aad6,35,46),(0x5a84236126179b1e0,35,48),(0x7764d49308e2e9f5a,35,53),(0x1151ea5d0df901dd6,35,56),(0xb06a108ec70cf52f2,35,65),(0xc5815bee2eba4ac52,36,50),(0x9957284acf19d1a64,36,54),(0xc1bc0cd3ea318143c,36,65),(0x9cb315256b43680e,39,50),(0x4ab5b1ff72c88f3,39,61),(0x1e30a1e3b94b5e47,40,61),(0x21a680c31640863c,42,61),(0x190120518d144b64a,44,67),(0x4d1b397a8ccf38d97,45,48),(0x78836b1dc290ceae5,45,50),(0x239fe8f749404a21d,45,64),(0x6fa6aee559555cdab,46,59),(0xe82d3055700dae10,46,61),(0x4afdfb514510347c,46,64),(0x1d87e47e7ca577045,47,47),(0x2b338e4d81a06c28,47,50),(0x614a30eabf7bc565a,50,57),(0xe7fb48805524d68af,50,66),(0x106d05a86931dbcc0,51,54),(0x23e45df89e8dea54e,51,57),(0x9e195bb981addda80,52,52),(0xb7747a7868e12dbe,54,61),(0x26ce86a5bc861284,55,55),(0x98520fa8332b9f1f4,56,64),(0x32eebc78bdcf5d01e,56,66),(0xaa51b929ac357187,57,58),(0x6b3e17bbe2a6127e,57,63),(0x290f92c397b8c016e,57,64),(0x38474509c02b420a9,58,67),(0x38e839b0a94737342,59,63),(0x3f7a781c4fa7d73df,61,62),(0x618c9632c9cacc51,62,66),(0x19d32fe74c0ff14aa,64,64),(0x1f90279f8b845b460,66,66)]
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
theorem conclusion : AffineWireTree.Solves t16481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16481

namespace W113Vega13.C00.N16482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29f6802,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x25aa7d8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e020c020306]⟩,⟨2,0xa3fb563,0x21011000011,[.raw 2 0x3f75ff5 16 0x1370201420135012f0223020c02030c]⟩,⟨2,0x59ae4b,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19ba751,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13e020130020b020306]⟩,⟨2,0xef69c44,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0x29d1c0d,0x110210001111,[.raw 2 0x35f7f55 19 0x342023f01390134012f012e030d013e020c04]⟩,⟨2,0x20b4a5e,0x120100111100,[.raw 2 0x37df55f 14 0x1420135012f022302030a012b02]⟩,⟨2,0x3b9bcd3,0x1120100111100,[.raw 2 0x17df55f 16 0x1420135012f0223020c02030c013702]⟩,⟨2,0x625093,0x120101010001,[.raw 2 0x37dddfd 14 0x12f0201420135012b022302030a]⟩,⟨2,0x33760be,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa998dda,0x110101020001,[.raw 2 0x35ddffd 14 0x12f02014201350134022302030a]⟩,⟨2,0x1b07f73,0x110210001110,[.raw 2 0x35f7f57 10 0x14202013f013e013406]⟩,⟨2,0x32f3106,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16482.length) := [(0x2ab3e,0,0),(0x554f0,0,1),(0x5584e,0,2),(0x55666,0,3),(0x556fc,0,4),(0x55631,0,5),(0x55549,0,6),(0x55830,0,7),(0x55648,0,8),(0x555f7,0,9),(0x554c4,0,10),(0x55672,0,11),(0x556c1,0,12),(0x2ac8f,1,1),(0x556a6,1,2),(0x5565e,1,3),(0x555fe,1,4),(0x555f3,1,5),(0x558a7,1,6),(0x5540a,1,7),(0x55626,1,8),(0x55759,1,9),(0x55604,1,10),(0x5564e,1,11),(0x555d7,1,12),(0x4858371c,1,44),(0x2a841,2,2),(0x55652,2,3),(0x5541a,2,4),(0x55693,2,5),(0x55505,2,6),(0x5550a,2,7),(0x556ba,2,8),(0x55619,2,9),(0x55c1e,2,10),(0x55638,2,11),(0x554e1,2,12),(0x2ab24,3,3),(0x5566e,3,4),(0x55661,3,5),(0x55649,3,6),(0x5563e,3,7),(0x5565e,3,8),(0x55659,3,9),(0x5564c,3,10),(0x55648,3,11),(0x5564d,3,12),(0x7cff24a,3,32),(0x1f58e33c,3,44),(0x8de7747,3,60),(0x3c172846,3,64),(0xa3196e72,3,66),(0x2aa98,4,4),(0x556a5,4,5),(0x5552d,4,6),(0x5566c,4,7),(0x55676,4,8),(0x55631,4,9),(0x558b2,4,10),(0x55650,4,11),(0x555df,4,12),(0x2abcf,5,5),(0x5569c,5,6),(0x55584,5,7),(0x5579a,5,8),(0x5542a,5,9),(0x55650,5,10),(0x5566f,5,11),(0x55770,5,12),(0x2ac23,6,6),(0x553e7,6,7),(0x5567a,6,8),(0x556e1,6,9),(0x5574d,6,10),(0x55651,6,11),(0x5560c,6,12),(0x2ac7c,7,7),(0x55590,7,8),(0x5572a,7,9),(0x5576e,7,10),(0x55622,7,11),(0x5559b,7,12),(0x2abb5,8,8),(0x5544c,8,9),(0x5563e,8,10),(0x55667,8,11),(0x55784,8,12),(0x2ad56,9,9),(0x555b8,9,10),(0x55624,9,11),(0x55497,9,12),(0x2a87f,10,10),(0x5566c,10,11),(0x557df,10,12),(0x2ab23,11,11),(0xde6f908d,11,12),(0x4a3e97f1,11,64),(0x4545f0f4,11,66),(0x2ab7d,12,12),(0x5a1f3a82,12,33),(0xc79c390,12,52),(0xb66fdda9,12,66),(0x356d8e1a,15,36),(0x2872a36,15,61),(0xcdc3127,17,35),(0x1232590e,18,35),(0x68e01fb,18,50),(0x28fe7a2d,24,35),(0x4b04488b,24,36),(0x751ed5a,24,61),(0x1d93eb02,25,61),(0x1ec2c5b3,26,35),(0x1dc4af40,26,52),(0x402740f,26,59),(0xae8cd3d,32,36),(0xd3887ff,32,60),(0x108063e6,33,35),(0x19b515,33,40),(0xd986a11,33,52),(0x2191b07a,35,44),(0x5bf80974,35,46),(0x59fd5c10,35,51),(0x42b2892e,35,53),(0x2e50a603,35,63),(0x8a4dcc90,35,65),(0x5de39318,36,36),(0xf7a9eedc,36,50),(0xd37328c,36,53),(0xa34555f,36,54),(0x605abdad,36,60),(0x177b09e4,36,61),(0x107ce325,36,64),(0x652a3e50,36,66),(0x794b98,38,58),(0x105dec0,39,50),(0x964fcf,40,50),(0xf63a8,40,64),(0xd856c8e,44,56),(0x37e84ec6,44,58),(0xaaccca9,44,60),(0x42817aac,45,47),(0x63e6aa70,45,50),(0x15f93b8f,45,66),(0x10f9355d,46,59),(0x863e456e,46,66),(0xc9461a3,47,47),(0x46437fe,47,50),(0x1648aa42,47,58),(0x1708a25,47,61),(0x1d198af1,50,55),(0x566e998c,50,60),(0xddf04f6,53,59),(0x5173d6b,53,61),(0xcedc56f,54,58),(0xdd5fbb8,54,61),(0xf3e7d36,56,56),(0xce2c8ac,56,64),(0x6687bd7,57,64),(0xa26888a,58,59),(0x18afc606,59,63),(0x12c1630b,60,60),(0x52ec774,60,64),(0x6f086da,61,65),(0x1f34f7f6,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x78a11,![23,-37,2,0,8,-5,-36,40,-5,-5,2,0,-1]),(0x137bb5,![11,2,-40,0,-17,2,-8,-8,2,1,38,-1,-9]),(0x2c6943,![0,8,-3,0,-1,-21,2,10,-21,40,-5,-2,-18])]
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
theorem conclusion : AffineWireTree.Solves t16482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16482

namespace W113Vega13.C00.N16483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1213f8e98c6e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3db6c9d3818,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb365a6f555a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012d020c020306]⟩,⟨2,0x20bbc685bde,0x1001102110000,[.raw 2 0x1f5f5ff 27 0x1440053e053805350a340532022102200219040f1e15012d020304]⟩,⟨2,0x6809ba10906,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x56ee9258504,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020138020204]⟩,⟨2,0x39d2415ea26,0x20110101100,[.raw 2 0x3fd775f 14 0x13602030401380132012d020c08]⟩,⟨2,0x71476af9dc,0x1020110100100,[.raw 2 0x1fd77df 14 0x136020c0401380132012d020308]⟩,⟨2,0x230d6cec8aa,0x1020110101100,[.raw 2 0x1fd775f 14 0x136020c02030601380132012d06]⟩,⟨2,0x36ab1e659a0,0x1001210101110,[.raw 2 0x1f77757 27 0xf400a3b0a3a053905380a30041f041a0418021106101917012f02]⟩,⟨2,0xa12a1203c4,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x6889b9d33aa,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x21173f2fad0,0x1021010011,[.raw 2 0x3f7ddf5 14 0x13b0201380136012d020c02030a]⟩,⟨2,0xb23fbb5f764,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1340201380136012d020308]⟩,⟨2,0x1240b114f66,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x20415c1a8e0,0x1001010210011,[.raw 2 0x1f77df5 25 0x1340222040f40053f053c053a05360f2d0820020e28031e13]⟩,⟨2,0x3f90bc0f748,0x110101201100,[.raw 2 0x35ddf5f 25 0xf40053f053c053a05360f2d0820020e28031e130134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16483.length) := [(0x517232785b4,3,15),(0x1d3d0949740c,3,16),(0x2cb83405a028,3,32),(0x2ed2670952f0,12,17),(0x3c64dd27a8c,12,24),(0x334422055d4,12,33),(0x21cb3082a92,13,45),(0x7080cb7718e,13,64),(0x863dd218c36,14,59),(0xbb4ea7b3b4e,15,60),(0xe998b84def0,15,63),(0xa94d87afa9a,15,64),(0x2048b4babb6c,16,45),(0xbc87c86291e,16,48),(0x14fa10532676,16,51),(0xab46d423e62,16,56),(0x20c28cd94f94,16,64),(0xd1345288a42,17,52),(0x26c812ec3d98,18,35),(0x2617aabd0d2,23,61),(0xaaad292f040,24,26),(0x6066e19eea64,24,35),(0x26f94294ad4c,24,36),(0x1d7182a23846,24,61),(0x8a3c1f1da5c,25,60),(0xb07b1e3d384,25,64),(0x3170dbc6c6b8,26,35),(0x67b74a82afa,26,44),(0xaacee80d59a,26,52),(0x4dc6395e0cc,26,59),(0x41125554be8,32,36),(0x21cde692fc4,32,45),(0xf286e4a8968,32,46),(0xe433cef5262,32,60),(0x2c0bd19fd1d0,32,64),(0x294499f43790,33,44),(0x1858e26cec9e,33,52),(0xe61c2563542,33,56),(0x585f2537f65e,35,46),(0x7738d1879f48,35,51),(0xf12e5ed3800,35,57),(0x310bbb50594,35,63),(0x55341906f3ae,35,64),(0xb8ed2221a750,36,36),(0x1d331709bde0,36,47),(0x47e1e80330f6,36,50),(0x55f18a444586,36,54),(0x20d474b1d08c,36,60),(0xe4c265cce9,39,45),(0x138f302d91d,41,61),(0xa738cd3be6,42,61),(0x7de8de12f12,44,44),(0x9ad8cf497e4,44,61),(0x32c267248dd3,45,50),(0x2ab5afbf6050,47,47),(0x247fdccc2d58,47,50),(0x189724db07b2,47,55),(0x18de9e04446d,47,57),(0xba13ec7e8eb,47,59),(0x221695507bb1,48,50),(0x450cdcd7ae,50,56),(0x1f007dfaccf5,50,57),(0x11c7ef891f70,50,60),(0x66cb26c45dee,50,64),(0x49e9e9626179,52,52),(0x364e97911867,52,53),(0x20420bcc91d9,52,56),(0x1a81a58d11c5,54,64),(0xb1fd00de350,55,55),(0x1c8c3882d62f,59,64),(0x1734de86cfd9,61,61),(0x122d9c33dfc,61,62),(0x31353fd4dd7a,61,64),(0xaf9c04ed94f,64,64)]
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
theorem conclusion : AffineWireTree.Solves t16483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16483

namespace W113Vega13.C00.N16486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4e3554d96a0822f26,0x12011000011,[.raw 2 0x3df5ff5 21 0x13702053d0f3805350533052e02210611020f1911]⟩,⟨2,0xb7a3be82b30db8e2,0x11012000011,[.raw 2 0x3d77ff5 14 0x13702013c013b01380134012c0a]⟩,⟨2,0x137cffaec02d83e04,0x21011000011,[.raw 2 0x3f75ff5 23 0x13702053d0a3b053805350532022102200219040f1413]⟩,⟨2,0x565dbb881c7d449c,0x11021000011,[.raw 2 0x3d7dff5 36 0x1370202f73d7d390293380196367d3402932c01280127032602ac240196233c18039019]⟩,⟨2,0x22bd7d78146dae43a,0x20110101100,[.raw 2 0x3fd775f 18 0x13c0138013606013b013801340132012d0a]⟩,⟨2,0x40b888cb8c7865ee8,0x1110010001211,[.raw 2 0x15f7f75 10 0x13d02013c0135013106]⟩,⟨2,0x1b0e1515bee97d32c,0x1210010001111,[.raw 2 0x1df7f55 6 0x13d02013102]⟩,⟨2,0x84a738653e95fd16,0x1121110000,[.raw 2 0x3f5d5ff 17 0x13901380236013401310206020d013d02]⟩,⟨2,0x2ab3c92d2cf9633dc,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013d02]⟩,⟨2,0x3a1715205f62d81de,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013c013b01380134012e0a]⟩,⟨2,0x70a2b1b53cf67bda,0x1001010101112,[.raw 2 0x1f77757 14 0x13c013b01380134012e0a012f02]⟩,⟨2,0x3c3f2d2309b7e5d34,0x10120101100,[.raw 2 0x3ddf75f 14 0x13c013801360601380134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16486.length) := [(0xa1ad2ab606ccca190,1,52),(0x257b423c439340a88,1,53),(0xb552b92d322243d94,3,35),(0xbd58525477db48b9c,13,46),(0x28e825e3a75dc9f1c,13,57),(0xa6c5e01875b91cc70,15,36),(0x4264183928f6bd170,15,57),(0x7d2dd59811d06fe14,16,36),(0x46d2485a96aa97fac,16,46),(0x9a3c298a20089f2ba,16,60),(0x1b2329496d08c500,17,39),(0x7ca5c5e974edf3e24,17,44),(0xcbf777d0b6e0d914,18,44),(0x14041aa7b80f6d6ae,19,44),(0xecf31601b75e03d78,22,36),(0x255f10c1799ad7d10,24,35),(0x73755d295a56b9710,24,58),(0xaf7e00fffe97116c4,25,36),(0x535722017365ec8,25,46),(0x103d9f2fc103b50a,25,60),(0xc60f1983b18494c34,26,36),(0x1c4e0a8d9c489934,26,57),(0x4729da5d94745ea68,27,58),(0x352103cbe3722fa3c,29,58),(0x9c58ac46117582c80,31,50),(0x248686e003e3b7dec,32,57),(0x42ca354c75b828f2,32,60),(0x221d3aa5844834f30,33,36),(0x2286a84df181b3224,33,44),(0x3bdb01de95e560b9a,33,52),(0x391d898d80ff58585c,35,46),(0x1a9eecd3d23880b04a,35,51),(0x17fac483648cecc61a,35,56),(0x1b4b52e97ffe6aea8e,35,57),(0x6610631d0445a2ea,36,41),(0x32d909ad8323b87068,36,47),(0x1afdbd2bdadd29bba2,36,54),(0x1b89e7d58c51bf5974,36,58),(0x14e4869aa18db124d,38,57),(0xd2845d6edd8ddb,39,39),(0x126819a09ad8b3d88,39,50),(0xd900fb90e39fd86f,39,53),(0xa0e018c6a9a65ef5,39,59),(0x10a7ed40f70aa5d83,39,60),(0x6168a0bd40e36f9f,40,57),(0x3e87ae52fa4dafca8,44,50),(0x156c9ad1ec18b6ca8b,44,53),(0xf1f45ed5920d7fe7b,44,58),(0xe7ca69edef9597ab0,44,61),(0xfe8d585b296b91d96,45,50),(0x29faba4520cd07901,45,56),(0x4d5d10e3a1c508952,46,46),(0x7e5718a138c190842,46,52),(0x13cb0babd546ca31c,46,54),(0xdd3496858822eb842,46,56),(0x80376160b17ae9c87,46,57),(0x56dc87e5418d8e610,46,61),(0x87cd05454d7920236,47,47),(0x8733eda453a7646f7,47,50),(0x1c1b3e4bc8fe1d2341,47,55),(0x34049db59e8e6d30e,47,56),(0xa7ec57c70827955e1,47,58),(0xbf5682bffac0c7114,47,61),(0x44f5e7c8666203940,49,56),(0x2094b54300e251a6e5,49,58),(0x15017ab1405e858ded,50,52),(0x9504372932527d789,50,55),(0x1b325a0f90e6a57d77,51,54),(0x12775fa850851d93b5,51,57),(0x6ae72684711bf5616,51,58),(0x1fb7770ad74cc56814,52,53),(0x2b3700b729bb04b51,52,58),(0x9840fecc741d0ac4,52,60),(0x105bd17ecf66254b98,52,61),(0x12e0ac548709d143ca,53,57),(0x9d0a3b43c35a96570,54,54),(0xa38f04614fd29fc6c,54,56),(0x1375bda1a1f3dd5e,54,58),(0xf0c44d677d5b2470f,54,59),(0x212770894501d901b0,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16486

namespace W113Vega13.C00.N16489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x119ab84e6e96357bafde8f6,0x21011000011,[.raw 2 0x3f75ff5 17 0x13702053f0a3b053202210211060f140d]⟩,⟨2,0x3d74459418833fb9a82270,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053b0f380533052c0221021a02180211020e1413]⟩,⟨2,0xc7b629e39037da4703aeda,0x112011000011,[.raw 2 0x35f5ff5 12 0x1380137012d060135020304]⟩,⟨2,0x124699fa152d239a868fe0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x44199e4c22ad32051bce00,0x1100120111100,[.raw 2 0x17df55f 12 0x13e0138012d022408013702]⟩,⟨2,0x2b7fc8619b9fee26920654,0x1102100111100,[.raw 2 0x17df55f 23 0x53b0f380533052c0221021a02180211020e1413013702]⟩,⟨2,0x3d6aefb577e22d0eb9dfe8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e02240401380137012d06]⟩,⟨2,0x5dc8d80455c6dd2894b3e2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x4f2663210aa87b2b3a366,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d020c020306]⟩,⟨2,0x25cbb56665b828d71fa9fe,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13d020c04012d020304]⟩,⟨2,0x185290ddd9a90516034b06,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x33406426805f5a123df280,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0xb5624f5cbf1ff75ed73bb0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x123a7bb50a04d4e7b37d8ac,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13d02012d020c020306]⟩,⟨2,0xebbb4d75f2e9b718763ec,0x1112010001111,[.raw 2 0x15f7f55 12 0x1380130012d020308013d02]⟩,⟨2,0xe9b1b9ffde829ea47ba514,0x10110201100,[.raw 2 0x3dd7f5f 29 0x136020304233f143814340a2f1e2d052c01271e230421061202112d17]⟩,⟨2,0x347e2eaf0004ec8c71a3a4,0x120100111100,[.raw 2 0x37df55f 10 0x13e013a012f06012b02]⟩,⟨2,0x5f7b4edd82629fbee80450,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x57c0247d6d0683fe49f8f6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x704d4b22fe8fff756a6978,0x1101021010011,[.raw 2 0x177ddf5 12 0x1380134012d060136020304]⟩,⟨2,0x1f916a6872c4e298d93e,0x1001010210011,[.raw 2 0x1f77df5 12 0x13f020704013c013b013106]⟩,⟨2,0x8a8019389bb158e785d848,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13402013e013a012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16489.length) := [(0x9e2a9cb2ce75012b4fa0f4,3,38),(0xa8dfaef13c793db3fc1c,14,14),(0x217702a166b47310e99f7b2,14,45),(0x9ddc15e1380ed5035d35640,15,36),(0x3fe9877899d235f6f67bd8c,15,56),(0x356745b22634b4c6eade58,16,46),(0x2cf93b3ab4e31df614ff170,16,51),(0x2da0931a216aadb6d046fe6,17,44),(0x13757962f61904728f2704a,17,60),(0x10c71a6c9d1904971e950c8,17,63),(0x1dbf5d487e3c242db91ad68,18,44),(0x3070529952e9bbe53ecdbd8,18,58),(0x2a003f08f6a7ec0cff98ab8,20,60),(0x6fea64adbe3ad946cbfbe4,23,60),(0x33fe280ad6dd89926b4967e,23,63),(0x178b6a61876f6659b004350,24,57),(0x7d3da7a409796799c394b8,24,62),(0x31b50046aa5a0d20e0db25a,24,63),(0x19206e922f6e5dad3eebd9a,25,51),(0x21b95ad237ed60c72c7403c,25,56),(0x1f42de9bbf33727c782ec26,25,59),(0x2b723b3e0fe75bddff44a74,25,63),(0x39b99374155c09bc1c8a554,26,36),(0xb4a53fa1f445501f975e20,26,57),(0x6a0a8ec15069794d515d20,26,63),(0xc3a12ca4e7d48fe6efb14,27,35),(0xb5322223c9069c6cfdaf92,27,57),(0x5cc351bfe988f5c6f5d59c,28,57),(0x140ff1f85842769623ed64c,29,35),(0x216d1c27a79abf1b62e0c08,30,63),(0x20d5c76ff9363813fbe54e4,31,44),(0x1a6b7c15f9a1b3028faabe8,32,36),(0x13ba8cb361e1ebeb352d6a,32,60),(0x6192cf8eb2890e8b523ce68,33,36),(0x6f29f6ddefc307f7f69468,33,44),(0x1e06c8703ef50f4c71cb242,33,60),(0x1d96ddc992b16b554063d62,33,63),(0x92a86f5f75b61142407c99c,35,51),(0x50e04d30506600d62d3afde,36,58),(0xd83571d83c2db726a7c9a,38,56),(0x39f24f5374a208eb3606be,38,59),(0x4b1a9a93a603273e7b9bbf,38,63),(0x3539ceb5195088c1e7a9,39,39),(0x18e4ca765479fdd8f206ab,39,44),(0x5514990148580b29cb731,39,50),(0x14a7e0918765c87bfe34aa,39,59),(0x1b8caf4852338ce3b5acbb,39,60),(0x1c8a87baea76f1c4f89e08,39,61),(0x484ddef8d5304f470e767b,40,47),(0x1ac14edd26b36647d25d59,40,51),(0x7877c1a20fbd560bcbd5e,40,54),(0x1c96d23de3c44e2709fc8d,40,57),(0x432617ed16b5e779e9f381,40,60),(0x160ebf575f2f319fa39f31,40,62),(0x22fcc0c95d0c4019fafb31,41,56),(0x1cd478c0e93ec38c337825,41,57),(0x11a85bc0d3d1b9aece31ed,41,63),(0x131e55715858f1031d5a38,42,57),(0x1fd40398d99ff63053da66,42,60),(0x34df0c97af1b02a51224f9,42,63),(0x645d6f6bbf87cdf3233ed5,44,44),(0x730c2985c74ed7bdec8473,44,58),(0x5644fd4f1e65a4944571df6,44,63),(0x10cf26aba3f8a8b497e9037,46,46),(0x3806dec4cf6c1f70b1255d5,46,56),(0x1a7c4871aa80dd1f7b9ddd9,48,62),(0x9a714c8a600a89d2c41f83d,54,54),(0x59908214d74e0623bb2ee1,54,59),(0x53e49aaa429401df7515e7d,61,61),(0x4d62a03d2deb9cc95d45c4e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16489

namespace W113Vega13.C00.N16490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x465796d,0x110121001100,[.raw 2 0x35ddf5f 8 0x13f020134022204]⟩,⟨2,0x46f8a23,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013e013a013406]⟩,⟨2,0x73d5dd,0x120101010001,[.raw 2 0x37dddfd 10 0x12f02013e013a012b06]⟩,⟨2,0x7d26a67,0x20110101100,[.raw 2 0x3fd775f 14 0x13602030401380132012d020c08]⟩,⟨2,0x6e67f2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x22c411a,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13d0201380130012d020308]⟩,⟨2,0xd24efb8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13d02012d020c020306]⟩,⟨2,0x3f6bf75,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053b0f380533052c0221021a02180211020e1413]⟩,⟨2,0xab4445c,0x21011000011,[.raw 2 0x3f75ff5 21 0x137020f3b05380a32052c0221021a060f0a0c1911]⟩,⟨2,0x49d1d8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e02240401380137012d06]⟩,⟨2,0xf5d50,0x1110210001111,[.raw 2 0x15f7f55 14 0x1380130012d022402030a013d02]⟩,⟨2,0x2bf5fe7,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x23a1fe8,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0134012f06013e02]⟩,⟨2,0x475600b,0x1001010121110,[.raw 2 0x1f77757 10 0x13e013a013406012f02]⟩,⟨2,0x24cda95,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013c013b013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16490.length) := [(0x71e79,0,0),(0xe3e7f,0,1),(0xe3e3d,0,2),(0xe3b5d,0,3),(0xe3cea,0,4),(0xe3e2b,0,5),(0xe3ee9,0,6),(0xe3c8b,0,7),(0xe3ddd,0,8),(0xe3ebc,0,9),(0xe3d33,0,10),(0xe3bcb,0,11),(0xe3f13,0,12),(0x71b6a,1,1),(0xe392e,1,2),(0xe4586,1,3),(0xe4231,1,4),(0xe433e,1,5),(0xe442a,1,6),(0xe3b52,1,7),(0xe37d6,1,8),(0xe3b75,1,9),(0xe3e54,1,10),(0xe3d3e,1,11),(0xe3990,1,12),(0x71a20,2,2),(0xe42c8,2,3),(0xe3d73,2,4),(0xe458f,2,5),(0xe40fa,2,6),(0xe397e,2,7),(0xe3b97,2,8),(0xe3a23,2,9),(0xe440c,2,10),(0xe3ab6,2,11),(0xe36f2,2,12),(0x71b32,3,3),(0xe37f3,3,4),(0xe3747,3,5),(0xe3a58,3,6),(0xe3f88,3,7),(0xe41a3,3,8),(0xe4239,3,9),(0xe3dd4,3,10),(0xe3f84,3,11),(0xe4024,3,12),(0x71cc9,4,4),(0xe38d6,4,5),(0xe3c9b,4,6),(0xe3d6f,4,7),(0xe3eee,4,8),(0xe4266,4,9),(0xe40fd,4,10),(0xe3e8d,4,11),(0xe3e81,4,12),(0x71ade,5,5),(0xe3466,5,6),(0xe450f,5,7),(0xe4162,5,8),(0xe3e12,5,9),(0xe3ef2,5,10),(0xe42c4,5,11),(0xe4289,5,12),(0x71bc4,6,6),(0xe4188,6,7),(0xe4103,6,8),(0xe418a,6,9),(0xe3d9e,6,10),(0xe4298,6,11),(0xe41c2,6,12),(0x71d7b,7,7),(0xe3b76,7,8),(0xe3d1a,7,9),(0xe3dd8,7,10),(0xe3862,7,11),(0xe3980,7,12),(0x71e03,8,8),(0xe38b1,8,9),(0xe41d8,8,10),(0xe3df0,8,11),(0xe3bbe,8,12),(0x720b2,9,9),(0xe3b91,9,10),(0xe3c7d,9,11),(0xe3cb2,9,12),(0x71a5e,10,10),(0xe3db2,10,11),(0xe40cc,10,12),(0x71bb1,11,11),(0xe3e46,11,12),(0x4a5922a8,11,60),(0x71be0,12,12),(0x9587a37,12,56),(0x2b8b2c25,12,58),(0x4bae0db,15,59),(0xe895e02,16,46),(0x26b1218,16,57),(0x2204041,16,60),(0x277515d,18,44),(0x5e268c8,18,50),(0x64a86a,18,58),(0x3d545b19,24,35),(0x2933dd3,32,56),(0x15a6281,33,36),(0x7cdb132,33,52),(0x3e0bb5b,34,36),(0x1c2c7cc4,35,44),(0x2e28d2df,35,46),(0x25962889,35,47),(0xa0819c99,35,51),(0x3f6eff09,35,53),(0x934e0eb0,35,56),(0x3bf00ee5,35,57),(0x2bb9b61e,35,59),(0xdb4d87b,35,63),(0xc634cecf,36,36),(0x31eff3ba,36,44),(0x25d77b67,36,47),(0x99f22de3,36,50),(0x2a7f72ac,36,53),(0xe19d48b,36,56),(0x589a0381,36,58),(0x9799a193,36,59),(0xdd3595ac,36,62),(0x5ad040,44,46),(0x12942897,44,56),(0x1594e4d9,44,59),(0x317d6903,45,50),(0x5c406c9,45,58),(0x136031f6,45,59),(0xa253313,45,60),(0x9cbc807,46,58),(0x4464231e,46,62),(0x35fdee7,47,59),(0x388d3b,47,63),(0xfd74bbb,48,57),(0x98bef01,50,52),(0x6a1c17e,50,55),(0x3ad0809,50,63),(0x2f46de2a,51,52),(0x93eb652,51,57),(0x7696479,51,60),(0x1fa1b3ac,52,56),(0x5c8f464,52,58),(0x21147898,53,57),(0x12c32108,54,59),(0x7b977b,54,60),(0x936b7ed,56,61),(0xa851c83,56,62),(0x1178664d,56,63),(0x129447ae,57,59),(0x1353b5ba,58,63),(0xce97da6,59,62),(0x60ce01f,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d696a,![2,-4,-2,0,1,0,-3,3,-1,-1,2,-1,-1]),(0x249a9,![8,-8,40,9,18,-29,-9,25,-11,-4,-17,32,24]),(0x86769,![21,6,-22,5,3,-2,-40,16,-2,-5,20,-3,6]),(0x16fb89,![4,16,19,18,8,-27,6,5,-14,-1,-1,25,40]),(0xc9b26,![12,-22,-27,-17,6,-15,24,-36,-3,-1,40,9,11]),(0x1e51765,![2,-1,-1,3,1,-2,-3,4,-1,-1,1,2,1]),(0x6268f,![20,-7,-7,27,11,-16,-30,40,-11,-11,7,24,10]),(0xb4dc5,![5,-16,-18,3,-4,4,10,-11,-1,-1,17,28,-40]),(0x9c1cd,![6,-20,-11,36,34,39,11,-2,-10,-10,-40,-20,-11]),(0x470f2,![22,-8,-10,3,8,26,-40,29,-10,-18,-4,-23,19]),(0x62b15,![4,-40,-36,25,11,24,35,-24,-31,-16,37,-13,-10]),(0x120ac0,![2,-2,21,40,7,-31,10,15,-5,-19,7,7,30]),(0x5875a,![6,6,-14,10,23,-10,10,7,-26,40,-26,-11,3])]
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
theorem conclusion : AffineWireTree.Solves t16490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16490

namespace W113Vega13.C00.N16491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xf9795c8f09431a1dc,0x21011000011,[.raw 2 0x3f75ff5 21 0x137020f3b05380a32052c0221021a060f0a0c1911]⟩,⟨2,0xebc23940e32bd40ec,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053b0f380533052c0221021a02180211020e1413]⟩,⟨2,0x49343eb2eaef4c6d2,0x112011000011,[.raw 2 0x35f5ff5 14 0x1380137012d06013b0139013506]⟩,⟨2,0x1e043f8a6be14eddc,0x100102111100,[.raw 2 0x37df55f 10 0x13b0139012c06012b02]⟩,⟨2,0x16a971361e6ae434,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13502013b013901380137012d0a]⟩,⟨2,0x94c8c8bcf66b8a9c8,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13b013901350601380137012d06]⟩,⟨2,0x57590dc2ed210314c,0x1001210110100,[.raw 2 0x1f775df 36 0x4b3601c83564344b2e4b2c032a02293224141b019618280f320d04a619013e013b013906]⟩,⟨2,0x1b28cf244a737a256,0x110011001211,[.raw 2 0x35f5f75 10 0x13b0139012d06013502]⟩,⟨2,0x19c5b8e03edafd468c,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x6829f7119c022bf5e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0139013506]⟩,⟨2,0x31ccb82465dac6688,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013d013b0139020c08]⟩,⟨2,0x7fef4c2ab44ebf64,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13502013b0139012d06]⟩,⟨2,0xceee553d347988a48,0x20110101100,[.raw 2 0x3fd775f 16 0x13b013901360601380132012d020c08]⟩,⟨2,0x11cd9db9caf30e3ca,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b01390136020c0801380132012d06]⟩,⟨2,0x595a6c5174b759e52,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b0139012e020c08]⟩,⟨2,0x16318329271bc4638,0x110101011002,[.raw 2 0x35ddd7f 12 0x13b0139012f06012e020c04]⟩,⟨2,0x6f796846d5676e0b0,0x121001010011,[.raw 2 0x377ddf5 16 0x1380132012d06013b01390136020c08]⟩,⟨2,0x194169b3bc5651aa6,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d020c04013b0139012d06]⟩,⟨2,0x7040b66ac6634eee,0x120110101100,[.raw 2 0x37d775f 16 0x13b013901380136012d0a0132020c04]⟩,⟨2,0x622f7602d6dcd6e0,0x1101021010011,[.raw 2 0x177ddf5 14 0x1380134012d06013b0139013606]⟩,⟨2,0x14629948a00484c38,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x13402013b013901380136012d0a]⟩,⟨2,0x45d374a9486baf8a2,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013c013b013106]⟩,⟨2,0x8b76e13dabaa277d0,0x110101201100,[.raw 2 0x35ddf5f 12 0x13c013b0131060134022204]⟩,⟨2,0x37b96048f457f3f20,0x10120101100,[.raw 2 0x3ddf75f 14 0x13b013901360601380134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16491.length) := [(0x3051501c9ec203c7e0,11,26),(0x949285b858c642c78,12,33),(0x2f962c2a11d61db38,13,14),(0xd9ba139ad881c1524,13,45),(0xf6ec5c70ca0fc3eb2,13,47),(0xd82b16dc3e2d83b32,13,52),(0x31b81a915ef9e2160,14,14),(0x117b15ec94dd5d1c76,14,52),(0x16ad133504715bb522,15,47),(0xe64c74881d2e9d3de,15,56),(0x478c0a468d99c0d5a,16,46),(0x2f6e408f7668dd4d7e,16,59),(0xf13bdddb4c08087b8,17,17),(0x15a45a7af393549492,17,44),(0x7e86008c9bde9e0e6,17,50),(0x6ca33c9129cde8958,18,33),(0xb5e5c84a8a37fce34,18,35),(0x199ff83e50561f8fec,18,50),(0xca596ca0b461570ca,18,58),(0x806b4b135c6e4b8d8,19,62),(0x83c85a126c8801efc,20,60),(0xe2f37564cf0d08326,21,62),(0xa4f96364d6d20789a,22,57),(0x261db1735993b41374,23,35),(0x13cf071d4af2dcadf4,24,24),(0x5c017f685e3f9e5a24,25,59),(0x3743bdbe9c32783550,26,35),(0x39de04e5ec0d3a2b6c,26,36),(0x2af384ac49aaf23eea,26,45),(0x84b594ba86566c6fe,26,57),(0x478c0a468d99c0d5a,28,62),(0x30610ae6563cf8e20,29,45),(0x2cd15b4131f6b4c9aa,29,57),(0x4a257e8e66836f005c,31,35),(0x1ec7ebf37888b3a152,31,56),(0x3c1292da4b627e0cac,31,59),(0x274307d4d83da4e12c,32,60),(0x2cd17df5edb8022d04,32,62),(0x63af5dcb185a281b4,33,45),(0x251ae579bf2286ba70,33,59),(0x28e5c25fb0996af37c,33,60),(0x5090caa9517aa4293e,33,62),(0x2c36a2c20e6f8b66,35,40),(0x292e93d604d3ffb22,35,41),(0x4b06f741de2347394,35,42),(0x5b5c76f68f8c97709,38,59),(0x3b4463171747691a1,39,50),(0x31f51144ab6158b23,39,51),(0x80467c9af16d5575,39,59),(0x11168cc6e5854bd7,39,60),(0x1bc137d7ead84ab04,40,51),(0x51fbbd0efbda2bf6,40,60),(0x3e91c4701ad680cd7,41,57),(0xed98b3d303bf84fd,41,60),(0x14c5db04ae3d5bd76,41,62),(0x76e7df037f1cc8db4,42,62),(0x6d97fc4266535a228,44,53),(0x29883d5b13d9f4e85e,44,56),(0x2ddee554f2f62c0468,44,58),(0x524ad573d295038bc3,45,51),(0x91d51f603101aa16d,46,46),(0x20f35b9115b6a8c3cb,46,57),(0x1f9df8f91c2f3599f9,47,47),(0x3dd0fe894fdba9bbb5,50,52),(0x113dab8aa25602e464,51,54),(0x4d4476a18bbfaf67d,51,57),(0x2d1c6ed9f4616ee5a0,54,54),(0x1d9034206c31780afb,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16491

namespace W113Vega13.C00.N16493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x16127dd1708d28ac901cc2fa,0x12011000011,[.raw 2 0x3df5ff5 27 0x137020a3d193c0f3b14380f330621021b081a04181211020f4b17]⟩,⟨2,0x10074a50ca80f3bf53e8f90a,0x120010001111,[.raw 2 0x37f7f55 21 0x13d020f3805360a350532192b0a24082002191411]⟩,⟨2,0x274fee7f48f8b8cdecb9624,0x210010001111,[.raw 2 0x3df7f55 10 0x13d020138012c012b06]⟩,⟨2,0x1e87fb59c84e877f4dcbce4,0x110020001111,[.raw 2 0x35fff55 12 0x13d02013801360134020608]⟩,⟨2,0x5af22f9c1f3224ec7264fe4,0x1110010001211,[.raw 2 0x15f7f75 16 0x13d013b01340601370135012c020308]⟩,⟨2,0x98f4d2af63deb9186e496,0x1100102111100,[.raw 2 0x17df55f 12 0x13b0134012c020308013702]⟩,⟨2,0x210e7bb8442a314d3ab4c5a,0x1120100111100,[.raw 2 0x17df55f 21 0x53c0f3b0534053202210220021a040f1411013702]⟩,⟨2,0x8224b1b196ee6d5a0b86332,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x138012c012b06013d02]⟩,⟨2,0x1a9fbe85072146f7b9ded50,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x640797cb39f5ffff27a21be,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4407ecef3d82d46f1aec32e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x4f677b0a864920d21998b4e,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b0134012e020308]⟩,⟨2,0x50c65da1e2b2ee9c1f09fb4,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013b0134012e06]⟩,⟨2,0x3b7660d47ab7c336d8ad782,0x20110101100,[.raw 2 0x3fd775f 16 0x136020304013b013801340132012d0a]⟩,⟨2,0x9f5efc59b2503863dded28,0x1020110101100,[.raw 2 0x1fd775f 16 0x13b0136013402030801380132012d06]⟩,⟨2,0x4d6255d59e3d761313a8220,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134012d06]⟩,⟨2,0x111724c0c9c746fab239840,0x1001010210011,[.raw 2 0x1f77df5 31 0xa3d0a3c05380536053405320a24021a061902161415013b0137012c020308]⟩,⟨2,0x62221096a85d9f46a64eb70,0x1121001010011,[.raw 2 0x177ddf5 16 0x13b013801340132012d0a0136020304]⟩,⟨2,0x1dd564c205a8323e8249a7e,0x110101201100,[.raw 2 0x35ddf5f 31 0x13b0137012c0203080a3d0a3c05380536053405320a24021a061902161415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16493.length) := [(0x1132a0e90fa4622cd2a44006,3,38),(0x44c0a2128abdd1fd53e3f9c,13,59),(0x1e87c70743582d4e0ef032,14,39),(0xef65cd8836132e73cff72ea,14,43),(0x1933034c8008e14aec85aa7e,14,52),(0x1d3a3dbb730fcce37503769c,14,60),(0x9dc76c093de2b13da4e78f4,14,61),(0x2c443d04d0a16d8b9d49c7e8,15,36),(0x11511b8c5e2922b0e4158b70,15,46),(0x35948b100ff8a0b8c8faac,16,26),(0x17824f2d3fbb8db856bb66bc,16,46),(0x4d9379c94b1f321f7ee6c4,16,59),(0xd9355111e41b9ea158958e,17,39),(0x19bd954ad10e2fbd96d97e38,17,44),(0x61dcaa65bc511aae2bb62ce,17,60),(0x33e0e69863097a4ba3089a94,18,60),(0xf56d38ba326477795267e46,19,44),(0x27fd2c2ba9cf16560500264,19,50),(0xcd38f7f0ac0a7872a8837aa,19,52),(0x18aa519a63a05e6bdfff5e4,20,25),(0x26e81b6fa843b87cb8fa56e0,20,36),(0x6c4b435a59de9b9025aafa8,21,60),(0x11587a7ec7af0c5caef2a418,22,25),(0x3fc4322097640660938ae0c,22,36),(0xb1f2f6b10c9be475392224e,22,61),(0x133482184b7d9ba0cbbc9bb8,23,35),(0xa1a1b15bfee0a36b72166a,23,58),(0x6beac453285cd33ceda690,24,24),(0x399858e2432d2d9b5b471de,24,57),(0x56de4b202bf6394472dedc,25,26),(0xb110bc9affb8188d2e49fe8,25,46),(0x28c57d91974bd769a4d53ec6,25,53),(0x1475f7fdd3f4c0f5d814cd0,25,56),(0xe0e429bbbef04f03ed42230,26,36),(0xa4f9f2d455f6c61a6888fda,26,52),(0xc1469b3bd41b124b1175d90,26,57),(0x37ed9a2c938d0f9d830a113e,26,60),(0x7fffae69c50a3a792f19d1c,28,57),(0x41a4d79e88b9595d525cd26,29,50),(0x121101c41d72ff6f2b4e743e,31,50),(0x308336795eace15dee5c3ba8,31,58),(0x184deba865a8c98c0ef898c,33,33),(0xf0ee5a5cbfeee1475720f74,33,44),(0x1ce7bf17157c229d540c39c6,33,52),(0x903f1eff0eb775c720fee,35,40),(0x3f33c9ba4f5a3d22d2c850,36,38),(0xc6cd86c57dba12c91ca9072,36,40),(0x830bdeb1563f0823eed0196,36,41),(0x276607ace5d2eaf27938cf6,36,42),(0x2cf0ee7a8de39c9553577ce,38,57),(0xa582c1e76b6501742b19,39,39),(0x1fe453a19893d1a0b503aa0,39,44),(0x98ee6a7fa535d17699760b,39,46),(0x28116deafaed47c0b46f6a3,39,50),(0x5b25c9b50fa49ae00bf2735,39,53),(0x1ea0cc3094beaee2ea6b6d0,39,55),(0x3e16aa0b13deab719c893b8,39,59),(0xd8a5fb7c8c86382d8f7478,40,46),(0x260c354d07bdac1c2968bc1,40,50),(0x3072b3dd71074d5a8ea817d,40,55),(0x22bcd4d9df5f3ff4904d8eb,40,59),(0xab741e33ed0a803c110b1d,40,61),(0x3e4bde80979b09f38edc332,41,50),(0x705a1608b3d1dd91276cd9,41,57),(0x42838b989c29bf9ef183b58,42,50),(0x192ad77c7f9fd06f785b80,42,57),(0x1cf1614f3177ced16907537,42,61),(0x15272cc38b31532ef28ba43b,44,53),(0x374c591936d71d848e437293,44,58),(0xd2c52295e928ac1d7178427,46,54),(0x4fffaf857a3b65bea72a9bc,49,50),(0x2064eb935abe0a2d9503ea5a,54,54),(0x2cca912eda67c3eba24d276d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16493

namespace W113Vega13.C00.N16495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x87ec3cbfa5474bd5e22bf0,0x12011000011,[.raw 2 0x3df5ff5 27 0x13702053e053c053b14380a33052e0421021a02180a11020f2817]⟩,⟨2,0x3bf90e6599ebee0d066970,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013b0139012c020c08]⟩,⟨2,0x20f169ae81dba33c916a38,0x21011000011,[.raw 2 0x3f75ff5 21 0x13702053c0a3b053202210220021a040f0a0c1411]⟩,⟨2,0x65c47da992d8c616d5220a,0x11021000011,[.raw 2 0x3d7dff5 36 0x1370201fa3e7d3b01fa39019638193601962c01280127032602ac240196233c18029319]⟩,⟨2,0x20a870bfa9d12e99edece8,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13e02023b023901370135012c0a]⟩,⟨2,0x69cc0712b08339b9e04220,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d013b013906]⟩,⟨2,0x20b4aaf69a8427d2c4e02,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0139012d06013d02]⟩,⟨2,0x11db07e6473fce0ed3e45e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e02013b0139013106]⟩,⟨2,0x7a2d14a63c0ec59e02ef20,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13e02013d013a013906]⟩,⟨2,0xf49bdd9dee21ccddec02e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013b0139012c06]⟩,⟨2,0x1063400dc05ca9e7272d3c,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13d02013e013b013906]⟩,⟨2,0x5b3dc2afb66e29dd52d64,0x1101111200,[.raw 2 0x3f5d57f 14 0x23b023901370135012c0a013e02]⟩,⟨2,0x4bf8400b4bbdf76b9ea3e4,0x1101110002,[.raw 2 0x3f5d5ff 18 0x13d013b0139012f012e0a013e013b013906]⟩,⟨2,0xd8be8bcda3add7f05f248,0x21101111000,[.raw 2 0x3f5d57f 29 0x503d6e3b018739373837373736503201282a200a1c141401b917013e02]⟩,⟨2,0x10cfd74db572d7669751ce,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13d02013b0139012d06]⟩,⟨2,0x1c15ee4fc9f0700f6cb732,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c04013b0139012f06]⟩,⟨2,0x29227d05f56450f5ff3b88,0x1001010101112,[.raw 2 0x1f77757 12 0x13b0139012e020c08012f02]⟩,⟨2,0xb5f8212f6bdfb0d52dcc1c,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b0139012e020c08]⟩,⟨2,0x17127c9b8be7f99db40806,0x1002101110000,[.raw 2 0x1fdd5ff 14 0x13d02013b013901380133012d0a]⟩,⟨2,0x14a4e32660da8d5de2c5d2,0x20110101100,[.raw 2 0x3fd775f 35 0x13b01390136064b3e0a39323819345a32232f02273223062106120a11020d320c691b]⟩,⟨2,0x43e4bdf996ea548694c230,0x10120101100,[.raw 2 0x3ddf75f 14 0x13b013901360601380134012d06]⟩,⟨2,0x50ba251de2ccd4785dd9ba,0x1001010210011,[.raw 2 0x1f77df5 33 0xa3e0a3c0a390538053605320a240a22021a061902161917023b01390137012c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16495.length) := [(0xa703b081a929b149895ac6,13,46),(0x61999b14748ec56278110,13,50),(0x121701e5b289a9f542f6e,14,39),(0x1dcff178c9c2659fc845f4,14,50),(0x126b926957e1008d7de1132,14,62),(0x1035613939515559b6b2fc8,15,46),(0xfaadcbcd3e6288f2d12226,16,46),(0x124a1b4258342c12361517a,16,59),(0x184a9e1a054a75d6d732f2,17,39),(0x335d590dc51454be7be60f0,18,35),(0x21b35df2e781751c9da9ac,18,36),(0x6ba000e6ee3efba10a3b98,18,50),(0x15f445a936d58ab9308f1dc,18,60),(0xec8d2680f459fdefd8cc48,19,50),(0x3eae540e10e431a79067a54,20,36),(0xe0a33e7223e6f1cf33e392,20,62),(0x2a573898b492d23a8246d38,22,35),(0x409fae2a480c3911c474ec,22,36),(0x12b5dd067e147791e0c9144,22,57),(0x46444db7d6bc57495587aa,23,58),(0x594a1cd3ce5cd008056774,24,35),(0x93af0336a3dbd21740e1b6,25,46),(0x10715613d0e0061b7e78c44,25,50),(0x118ccc38f58b2a849bcbd40,25,53),(0x18960c7ca8f9f8c0bc3e0bc,25,59),(0x332e10c63928351828ab4f0,26,57),(0xcdcf84e9e8ca6f5f6805cc,26,60),(0x17c5f73483d1d8fe218e6a0,26,62),(0x1a55f5be28acdc9f3715ac,27,62),(0xebadcbed0142a90ae276ca,28,57),(0xee815f1535df19481d008c,28,60),(0x2c7981ba214732f66a8812,29,47),(0x1eda0f0f1a76a7c1a5a71a,29,57),(0xa252afd581218566aa5876,30,51),(0x25bc06e4cf3ecdb60296b16,31,50),(0xe82988885747b5317a2094,31,58),(0x15ea91a210c0809c1b07dcc,33,36),(0xa156d7e361819e690f7960,33,44),(0x770c13c063d9d402ff13ae,33,52),(0x1b28416162b0fa0e289536,33,57),(0x7010c33710c60276a041b2,33,60),(0x11f3c3b7f85db4327e0a50a,35,46),(0x7096af27688ce45cabfee2e,35,51),(0x75be5f52c08cd9e94b2df4,36,40),(0x56735c878d7dc9a8bfb2f8,36,41),(0x1a4a54a98610b01091174d,38,57),(0x1ba3fd8798ffe7678a2e2f,38,58),(0xcfa10df5024f70050f9fc,39,44),(0x27c9789075f4c5f5e069a4,39,46),(0x4489287fe725bb88c7fab2,39,50),(0x319de6b89fa44d6eda066,39,53),(0x216b3822e0c772d319919d,39,59),(0xcfda987737c55c95aa51,39,61),(0x30f2dfebaf2cc9f633b374,40,55),(0x5d0e0c81d9fc5681d4ee8,40,58),(0x1d2a9200dbdd6d87206321,40,59),(0xe7589058985a518250c59,41,57),(0x3b7b5784426daf25091638,42,57),(0xa0fcbff8396bce2a0dbd0,42,62),(0x5275979c76ba5f4d8ccc5e,44,46),(0x1cfb74eb5ddf0c52ce3c04a,44,53),(0x27a260384367a40d790b1d9,44,58),(0x4f136d8f8bd4a997847c66b,46,60),(0x14110b5d67d7121623287d1,47,47),(0xb8d56196742860e3388e0e,47,60),(0x362328790b8001eaf31e35,49,50),(0x22650587f996baa6a013e29,51,54),(0x1a4b397d20b8dbfa7130bb4,54,54),(0x2fc6e2f961da28ec60b309a,55,55),(0x2299dd4464dbd5b0638c057,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16495

namespace W113Vega13.C00.N16497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x10742b088759f4b0e02,0x21011000011,[.raw 2 0x3f75ff5 23 0x13702053f053d053c0a3b053202210220021a040f1413]⟩,⟨2,0x8837814abc3cbaabf0,0x12011000011,[.raw 2 0x3df5ff5 27 0x13702053f0a3c053b0f380a33052e0421021a02180a11020f2817]⟩,⟨2,0x492d9a71ea01c3f50e,0x11021000011,[.raw 2 0x3d7dff5 34 0x1370201fa3f7d3c7d391938193601962c01280127032602ac240196233c18029319]⟩,⟨2,0xf9536a0d7ff721a0da,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013f013d012c020308]⟩,⟨2,0xb6557fde48bedf18ea,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013d020304]⟩,⟨2,0x6d6bee11ee8b8c53cc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13f02013d02]⟩,⟨2,0x38c3119c92361b08fa,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13f02013e02]⟩,⟨2,0xc9451299c01b0b9ae4,0x1110010001211,[.raw 2 0x15f7f75 10 0x13f02013e0130012c06]⟩,⟨2,0x3e0e321fd3bd2bf6cc,0x1101110002,[.raw 2 0x3f5d5ff 15 0x13e013d012f012e0200020b013f02]⟩,⟨2,0x9df45747b27fb59314,0x1121110000,[.raw 2 0x3f5d5ff 34 0x4b3d01c8390293360196340293310328012701263224141e0a191e1803c219013f02]⟩,⟨2,0xcb963430a4140b52e6,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013f02]⟩,⟨2,0x4397e573e3aa9669fa,0x21101110000,[.raw 2 0x3f5d5ff 37 0x48d3e05d53d02c53c089a360ca732102905280d27102601d22001a01c501413c419013f02]⟩,⟨2,0x1d02c7c68de3da145ec,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013f013d012e020308]⟩,⟨2,0x59dce1523f06814274,0x1102100111100,[.raw 2 0x17df55f 27 0x53f0a3c053b0f380a33052e0421021a02180a11020f2817013702]⟩,⟨2,0x8a8d86c4ca62f9bd48,0x1001010101112,[.raw 2 0x1f77757 12 0x13f013d012e020308012f02]⟩,⟨2,0x925ffdb90b46bdb804,0x10120101100,[.raw 2 0x3ddf75f 12 0x136020304013f0134013106]⟩,⟨2,0xcb966c1e720a40cf98,0x20110101100,[.raw 2 0x3fd775f 31 0x1360203043c3f0f3d193c0a343c320a2f0f2c01270a2306120211040d3c19]⟩,⟨2,0x904e8b297fd61a83a2,0x1001010210011,[.raw 2 0x1f77df5 29 0xa3f0f3c05390537053605320a240a22041a06191915013e013b012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16497.length) := [(0x2251858fa8017a09f86,13,46),(0x380f9c3b273dcdca98,14,57),(0x167dad7339467685fa2,14,58),(0x751a9e3736909f1324c,15,36),(0xcfc3e41717fe47a3c4,15,57),(0x655db54c995b1af2318,16,46),(0x2aa4dc306fa8c4a188e,16,59),(0x1e4a00442568bfadb2,17,39),(0x4773258e50bdea243bc,17,44),(0x207b99c01bedf5eb2e,17,58),(0x5b3c5bfcf38a1e9a114,18,35),(0xba8e1060e7b61575e,18,60),(0x1173e043cf8992ad91e,19,50),(0xe2aa884251b4363194,20,36),(0x736c4bfb026ab2df0c,21,57),(0x3cd6c34fb3661e340b8,22,35),(0x59b403d3075167deb8,22,36),(0x12bdd5cb58f5e3bff2e,22,57),(0x308d260b6acccc62c8,23,36),(0x3f51d21fc5a43f512f8,24,35),(0x2f017db23d36c5fbf4c,24,58),(0x35e53c7f365d156d2d4,25,50),(0x90898ab6470bdbef2c,25,63),(0x343763eacd2de45dcc,26,57),(0x1dc88a20fbfde0561a6,28,57),(0x25a47bab7ac1d9eab30,28,60),(0xa3fa7efae2048afb02,29,60),(0x66507fd1e3ac8620a02,31,50),(0x7804155b52cec89a9d0,33,36),(0x104a3e9efda3be79616,33,44),(0x15961ef3a56aac74782,33,60),(0xa6da24fc4dd7df8015e,35,46),(0x13a9a1bd9baa3fb6ae26,35,51),(0x98c113d779a99e64d00,35,56),(0x34afcacc3fb820ab5a,36,40),(0x117bfb9fdd7f2feecf2,36,41),(0x650648c306137685a5,38,57),(0xca7e895784eaac55a,38,58),(0x192fc7026510f7392,39,39),(0x86ebc5b1d74e736094,39,50),(0x5dc2c9aab3bd2d3f6,39,53),(0x211a2fb3bdab0003b1,41,57),(0x1fee924fefa884cf41f,44,46),(0x31b57c76288d4ec7348,44,50),(0x2ae5dd98b50a8dd5cd1,44,53),(0x19ce24668a844db38a2,44,56),(0x908235942982c749f48,44,58),(0xafe766823d2b4b14f21,45,51),(0x8c502b81d217cdab301,45,63),(0x5257ec9c2cd5dd8502b,46,52),(0x72cb1dd7c8578b6c40b,46,54),(0xb2848e109b28ec8d415,46,57),(0xc0b98e27e19c1e398c4,46,60),(0x8eb3ad272762f74702,47,47),(0x31d6f8f70321f75bf8,47,50),(0x960ccf058c243ff43fa,47,55),(0x4668dfaf4b349b06e74,47,58),(0x7252d7fdd6c50597e4b,47,60),(0x25813d09cb428463f77,49,50),(0x25e1e1ba3f3f5b070f3,50,52),(0xaad9e6e517e8508ffb,51,54),(0x4cf6aaa7eb7f758c8b3,51,57),(0x4d2802e815f8abe32e1,51,60),(0xd21602db040d0b3236,52,52),(0xcee8afa38218d1e858b,52,53),(0x99ebf5231cc1f95b01,53,57),(0x5da864fd9e2beb1853d,54,54),(0x4533efbf2cffb73d3ef,54,55),(0x6b941eefc67ec45bee7,54,59),(0x542c0c61ad8ac855d81,54,62),(0x4d6017dd1a06ef02c3,55,55),(0x23268884b667a488c7a,57,60),(0x2116d9b26e5c6d08dd0,61,61),(0x4e23c2058c3426dc9cc,63,63)]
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
theorem conclusion : AffineWireTree.Solves t16497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16497

namespace W113Vega13.C00.N16500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x3f73a09a12864e42306f5c,0x110101001120,[.raw 2 0x35ddf5f 8 0x141020134022204]⟩,⟨2,0x140892216239512d8988c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f02012d020c020306]⟩,⟨2,0xc3efa9ee94d19f1413cfe,0x1102111000,[.raw 2 0x3f5f57f 8 0x13e02012d020c04]⟩,⟨2,0x233f42160e9aaed81f284,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13e020c04012d02]⟩,⟨2,0x947711c090228c17ef4cc,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x2f038d37557d438b26cae4,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a4105380533053205300a2b1e23061804100a031415]⟩,⟨2,0x2334b164df20ec16f2102,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x21d1ab79b41f74d28d18b2,0x120101001110,[.raw 2 0x37ddf57 18 0x141020139013801360130012f0223020c0e]⟩,⟨2,0xde1059d19bf34c1611f9e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350203040137020b04]⟩,⟨2,0xf9dad99a2f292c911d210,0x1001210110001,[.raw 2 0x1f775fd 12 0x13801360134020008014102]⟩,⟨2,0x26f9a59af611f70bd099a,0x1001210111000,[.raw 2 0x1f7757f 18 0x13901380136020c080141012f012e020c08]⟩,⟨2,0x2dc7f78b1f8b6a4eb3cca0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0xb8b8021eaaca7117c1a66,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014102]⟩,⟨2,0x1187c82d4e17f8ca574f92,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x318068a570d57f3f21252e,0x21011000011,[.raw 2 0x3f75ff5 19 0x1370205400f3b0a32052f021a0211060f190f]⟩,⟨2,0x19214385411ccb4584d826,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053c053b053805330221021a021804110a0b1413]⟩,⟨2,0x1925539a37e35b9bdfdc6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x10dae21b202c2d8b67ca7a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013e020c04]⟩,⟨2,0x7e3bc733e94a4e001c99e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0xbd03e314a17f697fabe3c,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x32fe2d10fe8aaff89af132,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x885e2be97c55892080654,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1360203040141013c0134022302000a]⟩,⟨2,0x948d57a6bb87b9f9f500,0x1101201010011,[.raw 2 0x177ddf5 14 0x141013c01340200080136020304]⟩,⟨2,0x12104211ddfede0fbc1c62,0x1001210101110,[.raw 2 0x1f77757 25 0xf410a380f2e0a2b0a240219061802100a0c0a031415012f02]⟩,⟨2,0xdecfc9c5f02a617bd2658,0x110101201100,[.raw 2 0x35ddf5f 12 0x13e013b012d060134022204]⟩,⟨2,0x9df0727bdb962b60f4378,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x3d37567a2f7e44f73d16e,0x110120101100,[.raw 2 0x35df75f 10 0x136020b020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16500.length) := [(0x81384a7facd90803e5ab2c,0,15),(0xd6f72e52d9254926aaeaa,3,38),(0x1f74f109fbd7360c777c94,13,14),(0xd655925d331874d45c8f4,13,52),(0x24547d6aefdc4a788c886e,14,50),(0x5cc5e777e0db2acbc9521e,14,60),(0x205e49e1956673a7a8d27c,15,26),(0x489bf01518d2042c79ad74,15,46),(0x4f48971551e024c86a7ada,15,59),(0xb5af881237ca2858a1e28,16,36),(0x1ac5e55d8816dcdb85e4e8,17,50),(0x3e00984ddc87f45c3695a,17,56),(0x8d25c3c298d95a8e1ae692,17,60),(0x2c9094ff197b10f79818ac,18,50),(0x24aadae1a950fc018387da,19,65),(0x6f82829320219fad05b400,23,59),(0xf72f85976f8bda401051f8,24,34),(0x71166ea9eb0ed36114a842,24,56),(0xccd30bcd0042155e2f924,25,25),(0x4ba7baa6725d0c0d3c0482,25,52),(0xf8698a10d5e5b3fbb6356,25,54),(0x9b7fe9ba1cad02a3b781ec,25,60),(0x2999a5d36dbc42daffc2d0,26,26),(0x33d57e8211cb44bcb1dfcc,26,35),(0x656c8c309d54769ac7572c,26,45),(0x4fec7dfd516b3a07a29f30,28,57),(0x71a20a4db63dad71d7b3a,29,44),(0x2a9a94ba603cdeb8c46bf0,30,59),(0x2597d2984eb7ed68aa761e,31,51),(0x8d1466a8c2c587bd56993c,31,59),(0x28271fa56aa763a99e2612,31,60),(0x6641bf04934a73f59af3a,31,64),(0x2280ca36173e99a1eeacda0,32,36),(0x7a0e4d99911d27db5b4480,32,56),(0x59a24df535a3089718f06c,33,36),(0x756e314c97c2ac2ad53634,33,47),(0xe535bb9fddc7c6a1f0c10,33,60),(0x14946ec85c64256008088,34,38),(0x93cbbe7219418d924215c,35,39),(0x1c25a04e07186fc273af48,35,40),(0x161c716e5428285f6d1762,35,42),(0x1c3ac675e8c352afe495fa,36,38),(0x10a0756aa14d93b8aeae0,36,39),(0x5491917a91273b3ddfffa,38,51),(0x603e82d6058c65388c924,38,56),(0xd8b2759108494f3390b6,38,59),(0x56ea69f53d00d22393311,39,51),(0xe0b0c064df99fef40af59,39,55),(0xb3fd3807b535cb51276aa,39,59),(0xbfde1740c3ed7f309d10a,40,47),(0x45849ba5698feca933c1f,40,51),(0x3b252223d64290613f610,40,57),(0x5c299d55fb37826c97145,41,45),(0x3eb070f38250c6366f9c,41,52),(0x278ae46b3039a7f74ca56,42,52),(0x297ed0385a43150ed685f,42,65),(0xaf2ea74870c2e47dc12c04,44,58),(0x1b7db4508d841557267471,45,46),(0xa02c59dce6a09d6bdd67c7,46,46),(0x578d264164d667a7e4f91c,50,61),(0x1408976a684cf2896ca215,54,54),(0xf3eba2316867b7ed00899d,54,55),(0x437747fe2baae1d532bfc5,57,60),(0xe3e82f1bd540eb6963b3cf,63,63),(0x79332f8a99a6ebda18ba97,65,65)]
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
theorem conclusion : AffineWireTree.Solves t16500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16500

namespace W113Vega13.C00.N16501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4074f,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f02012d020c020306]⟩,⟨2,37320,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13e020c04012d02]⟩,⟨2,66972,0x1001010210001,[.raw 2 0x1f77dfd 8 0x14102013a020604]⟩,⟨2,43509,0x1120100111100,[.raw 2 0x17df55f 19 0x5400f3b0a32052f021a0211060f190f013702]⟩,⟨2,0x3a65a,0x21011000011,[.raw 2 0x3f75ff5 19 0x1370205400f3b0a32052f021a0211060f190f]⟩,⟨2,11730,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013e020c04]⟩,⟨2,11599,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,98973,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,36584,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,87627,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,6490,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013e013b012d06]⟩,⟨2,39524,0x110101201110,[.raw 2 0x35ddf57 8 0x13a020604014102]⟩,⟨2,56462,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16501.length) := [(627,0,0),(1703,0,1),(1212,0,2),(1380,0,3),(1267,0,4),(1567,0,5),(625,0,6),(1886,0,7),(1429,0,8),(1512,0,9),(1519,0,10),(1580,0,11),(1013,0,12),(450,1,1),(1485,1,2),(1585,1,3),(1656,1,4),(1354,1,5),(1880,1,6),(1081,1,7),(1564,1,8),(1055,1,9),(1306,1,10),(1001,1,11),(1804,1,12),(0x7aa6b,1,44),(483,2,2),(1491,2,3),(1303,2,4),(1796,2,5),(1097,2,6),(1594,2,7),(1836,2,8),(1210,2,9),(1487,2,10),(1104,2,11),(849,2,12),(682,3,3),(1398,3,4),(1275,3,5),(1373,3,6),(1473,3,7),(1261,3,8),(1600,3,9),(1426,3,10),(1685,3,11),(1384,3,12),(55,3,15),(0x233aa1,3,54),(0x361111,3,64),(0x3f527,3,65),(650,4,4),(1605,4,5),(938,4,6),(1775,4,7),(1313,4,8),(1563,4,9),(1426,4,10),(1381,4,11),(1218,4,12),(411,5,5),(2244,5,6),(798,5,7),(1242,5,8),(1562,5,9),(1452,5,10),(2093,5,11),(1749,5,12),(488,6,6),(1735,6,7),(1594,6,8),(1613,6,9),(1344,6,10),(703,6,11),(766,6,12),(571,7,7),(1358,7,8),(1260,7,9),(1471,7,10),(2008,7,11),(1795,7,12),(483,8,8),(1788,8,9),(1336,8,10),(1691,8,11),(1863,8,12),(491,9,9),(1393,9,10),(960,9,11),(1321,9,12),(682,10,10),(1273,10,11),(1616,10,12),(127,11,11),(1513,11,12),(0x6d5db,11,51),(59302,11,57),(210,12,12),(0xdb804,12,51),(0x2f184c,12,64),(0x44f2d,16,59),(97363,17,57),(85545,18,57),(63012,19,50),(0x53de2,22,57),(59319,24,35),(0xd2c3a,24,36),(78180,24,46),(5782,24,52),(0x5a340,24,64),(0x18a4a,26,57),(47471,28,57),(0xa0fe6,32,36),(0x44b77,33,52),(55869,33,64),(0x130417,35,46),(63769,35,51),(0x40d683,35,53),(0x336c61,35,56),(0x109fdb,35,57),(0x2105f,35,59),(0x62afb,35,62),(26817,35,65),(0x214e4,36,44),(0x188f06,36,47),(0x1fac70,36,50),(0x17b1e4,36,54),(0x3155ed,36,60),(0x23b389,36,64),(0x3d790,36,65),(24892,39,50),(4556,42,57),(50236,44,46),(0x42892,44,50),(0x18d93,44,55),(0x29d62,44,57),(0xc03ef,44,58),(0x4f167,44,60),(29495,45,50),(0x6ea91,45,51),(0x14135b,45,64),(70348,46,50),(0x1df71,46,51),(0x13b94a,46,54),(0x72857,46,57),(0xb9810,46,60),(49232,46,65),(0x2253c,47,52),(0x1db53,47,55),(0x32cb5,47,60),(0x6dd7d,50,58),(88846,50,60),(14687,50,63),(0xfd203,51,52),(89190,52,53),(0x301fa,52,59),(0x78107,53,60),(0xc466e,54,59),(0x4c06d,56,65),(31568,57,58),(0xce460,57,60),(0xa4703,60,61),(9679,60,63),(7338,64,64),(45418,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(948,![30,-11,-3,5,12,-16,-40,27,-4,-11,6,21,8]),(482,![21,-13,25,-3,15,-36,40,-28,-16,4,-1,31,34]),(1218,![18,-31,-3,13,11,10,8,-3,12,-25,-7,-40,19]),(324,![4,-7,-27,5,15,-15,15,-18,35,-26,14,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t16501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16501

namespace W113Vega13.C00.N16506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,29597,0x1001010121100,[.raw 2 0x1f7775f 10 0x14402013a0134012f06]⟩,⟨2,0x4530b,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f0201430138012d06]⟩,⟨2,14947,0x1000120111100,[.raw 2 0x1fdf55f 12 0x14402240401380137012d06]⟩,⟨2,18298,0x1001010121110,[.raw 2 0x1f77757 10 0x144013a013406012f02]⟩,⟨2,0x18ed4,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020144013a013406]⟩,⟨2,0x1d488,0x12011000011,[.raw 2 0x3df5ff5 27 0x137020542053c0a3b14380533052e0621021a04180611020e2817]⟩,⟨2,53912,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013e013b012d06]⟩,⟨2,0x18828,0x20110101100,[.raw 2 0x3fd775f 16 0x1360203040143013c01380132012d0a]⟩,⟨2,84935,0x1001010101112,[.raw 2 0x1f77757 10 0x1430138012e06012f02]⟩,⟨2,0x190ab,0x21011000011,[.raw 2 0x3f75ff5 19 0x137020544053c0f3b053204210219040f140f]⟩,⟨2,5622,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201430138012e06]⟩,⟨2,10045,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1340201380136012d020308]⟩,⟨2,3216,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,71020,0x110101201100,[.raw 2 0x35ddf5f 12 0x13e013b012d060134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16506.length) := [(1554,0,0),(4724,0,1),(4236,0,2),(2668,0,3),(2960,0,4),(4567,0,5),(5780,0,6),(2909,0,7),(4738,0,8),(4742,0,9),(5145,0,10),(3177,0,11),(3821,0,12),(2145,1,1),(4370,1,2),(5626,1,3),(5138,1,4),(3851,1,5),(3460,1,6),(5171,1,7),(3986,1,8),(4018,1,9),(3731,1,10),(5157,1,11),(5057,1,12),(2312,2,2),(5238,2,3),(4784,2,4),(4343,2,5),(3912,2,6),(4915,2,7),(4176,2,8),(4190,2,9),(3405,2,10),(4201,2,11),(4949,2,12),(2212,3,3),(3796,3,4),(4710,3,5),(5532,3,6),(3473,3,7),(4759,3,8),(4746,3,9),(3401,3,10),(2673,3,11),(5725,3,12),(0x4bc63b,3,35),(0x275cb4,3,68),(1733,4,4),(4685,4,5),(5404,4,6),(3475,4,7),(4728,4,8),(4750,4,9),(4005,4,10),(2919,4,11),(4845,4,12),(2236,5,5),(3907,5,6),(4868,5,7),(4145,5,8),(4135,5,9),(3678,5,10),(4160,5,11),(4148,5,12),(1197,6,6),(6023,6,7),(3743,6,8),(3741,6,9),(3753,6,10),(5699,6,11),(4111,6,12),(1371,7,7),(4723,7,8),(4781,7,9),(4100,7,10),(2468,7,11),(4766,7,12),(2047,8,8),(4087,8,9),(4081,8,10),(4749,8,11),(4283,8,12),(2040,9,9),(4089,9,10),(4751,9,11),(4301,9,12),(2913,10,10),(5684,10,11),(3224,10,12),(1928,11,11),(4240,11,12),(0x5bc5f,11,44),(82486,11,68),(2916,12,12),(0x35653,16,46),(10553,18,65),(0x51b3b,26,52),(0x3c946,33,52),(0x3549f9,34,36),(0x3dd451,35,36),(0x213b8d,35,44),(0x1aa930,35,46),(16735,35,47),(0x1cd600,35,51),(0x307bff,35,53),(0x330a2c,35,56),(0x42ee1,35,57),(0x3d5d9d,35,64),(0x1908df,35,65),(0x133288,35,68),(0x200bb5,36,47),(0xc2425,36,50),(0x1a2da5,36,53),(0xbeb1f,36,54),(0x198dec,36,59),(0x336b0,36,61),(0xbf243,36,62),(24218,36,64),(0x25c961,36,65),(0x128555,36,67),(0x200548,36,68),(71,39,60),(5543,39,65),(30329,44,56),(0x7a12a,44,58),(0x6dc8f,44,60),(99528,44,64),(0x249db,44,65),(36885,45,45),(8870,45,47),(0x34cb4,45,50),(38169,45,51),(0xa7190,45,59),(0x487a1,45,64),(0x9794b,45,67),(29964,46,46),(0x2e173,46,51),(0x29a2d,46,52),(0x41c9e,46,60),(0xd2952,46,65),(0xe06e4,46,68),(69650,47,67),(0xb876b,50,64),(0x8f916,51,52),(0x2a5d0,52,59),(0xb6c23,52,60),(0x92f0f,53,57),(0x55db9,53,60),(0x72321,54,59),(0x6050a,54,64),(0x28339,56,68),(67961,57,67),(0x1d451,59,65),(0xb734a,59,68),(0x993cf,60,63),(0x66a7e,60,64),(0x24727,60,65),(0x5ceda,60,67),(0x18901,64,64),(0x4fc04,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6213,![4,-2,-1,3,3,-1,-4,4,-1,-1,-1,4,0]),(160,![36,-20,-9,33,31,-13,-40,35,-14,-14,-7,40,-2]),(90,![29,31,11,6,21,-4,0,-40,-4,-4,-2,3,22]),(0x2d002,![0,0,4,-1,0,0,-1,2,0,0,-3,-1,1]),(1362,![11,5,-3,-3,-12,4,-40,36,1,1,-8,6,-3]),(718,![5,21,-2,16,7,-25,-9,-8,-3,-3,21,40,26]),(379,![15,-18,-22,-36,-15,-7,-2,-11,-2,-2,40,20,-38])]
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
theorem conclusion : AffineWireTree.Solves t16506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16506

namespace W113Vega13.C00.N16507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3091d0fa0c82f89497f2c964,0x12011000011,[.raw 2 0x3df5ff5 27 0x137020542053c0a3b14380533052e0621021a04180611020e2817]⟩,⟨2,0x5d864a53005677078787434,0x21011000011,[.raw 2 0x3f75ff5 21 0x1370205430a3c0a3b053202210220021a040f1411]⟩,⟨2,0x14f466387259da15f178d0a,0x112011000011,[.raw 2 0x35f5ff5 34 0x37440a415a40193a2d3969380f33232e6e2d022714230210200d01be1b0135020304]⟩,⟨2,0xcad169db524ce20f886b00c,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b0201380133012c020308]⟩,⟨2,0x375ee90c3989d042ecb24e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f75ffe3de396eb6b9ece1f2,0x1002100111100,[.raw 2 0x1fdf55f 34 0x13502030437440a415a40193a2d3969380f33232e6e2d022714230210200d01be1b]⟩,⟨2,0x71b55f891d3b8e07433a760,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x12b300fbebf20a5e5e318c18,0x1001010110102,[.raw 2 0x1f775df 29 0x24302420340023c013b0135022f012e012c0224021a05170144020304]⟩,⟨2,0x2349233eb73b118865e88650,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201430138012e06]⟩,⟨2,0x1d831c4dd8618516416b2384,0x110201000011,[.raw 2 0x35fdff5 22 0x14402012a01290128012701261421141a461801af11]⟩,⟨2,0x32bce66be143d361a0b0f6f2,0x110101000012,[.raw 2 0x35ddff7 27 0x144020a4314422340193b192f0a2c021f221a081806121e034b17]⟩,⟨2,0x1749f916c0dc75999677f988,0x110101001012,[.raw 2 0x35ddf77 29 0x144020304024302420340023c013b0135022f012e012c0224021a0517]⟩,⟨2,0xd6db72a625169f24aace616,0x20110101100,[.raw 2 0x3fd775f 16 0x1360203040143013c01380132012d0a]⟩,⟨2,0x13c1aa2b6b80629c66186fd6,0x1020110101100,[.raw 2 0x1fd775f 29 0xa4305410a400f3b05360a24021904180210020f191501380132012d06]⟩,⟨2,0x3c067d0118b6ab90044c5fa,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1340201380136012d020308]⟩,⟨2,0x25a5f71ba85d5c08ba27fb72,0x1001012010011,[.raw 2 0x1f77df5 32 0x13402194419434b402d3e5f3b323a372c01275a2312201a1f1211140301d71b]⟩,⟨2,0xb8adbb36ad517c74f5dc5a,0x1021010110100,[.raw 2 0x1f775df 25 0x54314420a3b0a3619320a2b0a230618040f1e130144020304]⟩,⟨2,0x5b8533fafde69dd963b8e2c,0x1021010111100,[.raw 2 0x1f7755f 29 0x3243414223412340233b4b3201261e2312180a16180f3c037819014402]⟩,⟨2,0x1541ab2cd0cb4855254899c8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x4d7c9ec92abf261e3c1fcea,0x1011210011,[.raw 2 0x3f75df5 28 0x541553905360531052f502e052d03290a231e20241901af17013b02]⟩,⟨2,0xc1407186f97c05ea6a855ce,0x1001010101112,[.raw 2 0x1f77757 10 0x1430138012e06012f02]⟩,⟨2,0x60caedc6bcff772afae8368,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1a965e02fc94b36ffee2c838,0x121001010011,[.raw 2 0x377ddf5 29 0x1380132012d060a4305410a400f3b05360a24021904180210020f1915]⟩,⟨2,0x619c9047f95496b109fdd62,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x9340e24e36657cf7d93d586,0x1001011210001,[.raw 2 0x1f75dfd 27 0x54305420f40053b052f052c021a0a1902180412020f1e17013a02]⟩,⟨2,0x443a931d68c67c46dc59d6e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x10512a36abf5163f252f3f4a,0x110101200100,[.raw 2 0x35ddfdf 50 0x4d84404d840089a3b02ac3602ac3201962e0ac62c012a182702ac230182203c153c0e10cd1b01430139013801340422020b]⟩,⟨2,0x1adb7bb33dbe145b5e96d63e,0x110101201100,[.raw 2 0x35ddf5f 34 0x194419434b402d3e5f3b323a372c01275a2312201a1f1211140301d71b0134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16507.length) := [(0x287a1688f5656fbdd9077360,13,14),(0x1e6580b44bb12cd1cce1b9a0,13,18),(0xa24c4c467512eb3ced57c96,13,52),(0x888f840bd6aa3beee0eda30,14,14),(0x173f409a365a0e9f9e271f4c,14,45),(0xe524ca6c24de23c1f572d66,15,56),(0x38410ea0e4c1d4233cc36132,15,59),(0x24552512a817e8b16b4106c4,15,64),(0x19a456658c5b43e2d1aae80e,16,46),(0x1aaa7e9c3659d6ae5be9f108,17,17),(0xcc51519f224797faecfc5f8,17,32),(0x3aba632b064c8df89c8b350a,17,44),(0x5f99c3c7b015239c8f665b18,17,50),(0x6608fae50ac7dbd2ee0b930,18,33),(0xaaca08f7942c5d490a649b0,18,66),(0x947153215db7bae7b5d7978,20,64),(0x1f0e281e3778052c910671ac,22,45),(0x67e0bacc8e4f7b29be2fe534,22,67),(0x4d28f40a64e8c993e58edece,23,59),(0x7d1fe104e20dc33155220800,24,60),(0xc40a6b9bcaca032b9dece82,25,48),(0x1fa8875af793f7762ef51a8c,25,50),(0x476a1b68f4f54743c10074,26,26),(0x13a61765444476376581f0a84,26,35),(0x894f5dc70cafd1e8566e0878,26,66),(0x199988055c24d1f532554f0a,27,60),(0x4534f0c17fbf4cad837ec2b2,28,57),(0x2cf22ee60965552d194bb0de,29,57),(0x268ac5a5002cc5edaa34de78,29,64),(0x6b212e188b7966a81f30c4aa,29,68),(0x1fe945d3cf7d9dd78c66da0c,30,51),(0x7380da1685c8f52ef94fe43e,30,59),(0x306f100bfdd18541ca259fc4,30,64),(0x581bf2a9a2d9adc70960ecb6,31,59),(0x2458bf0f1c743aa6df0071b0,32,32),(0xc662a46b2ab596d8f2162c6,32,44),(0xac42c6db3ebdca02a3a32e8,32,64),(0x6ccea481edac32cd44392f02,32,68),(0x922654246383f176bc9b108,33,35),(0x2ce141ee244c1763d41bba4,33,67),(0xb64614dcec97a0e3d639284e,33,68),(0x1d087812ad11912ad38dd13e,35,42),(0x870c85523252b35ce967360,38,59),(0xe5e961d6190ec6f7078bf00,38,68),(0x2062212141323070b5527c,39,39),(0x67cea0408c73ae310be234a,39,44),(0x3a523d13c336f217941e940,39,51),(0x754702f1f4bcb6eecf400b,39,53),(0x8952dbd788ba793b3e5cf6a,39,65),(0x4759fa1d8c0a77286686baf,39,68),(0x3d9cde68d543a2e5463cd3a,40,57),(0x27c5d6fa3be31fc5cd5824c,40,66),(0x801f23a95b72c5f8efbb952,41,64),(0xe5102243955c28db0a0973b,41,68),(0x36672a27e0860369f562e1d,42,45),(0x7001bb91df8cf9665010a0,42,66),(0x7b81ba5a8eb30576434f873,42,68),(0x711b6cf2bd8021b7bba55b81,44,53),(0xdf3014a6827b6a09ac9512b0,50,64),(0x17e276971d55323b422468ad,54,54),(0xb59eef56d9a61c8fab959454,54,64),(0x154e39f7305949b70ee5cf9f,63,63),(0x224efc7aaa1f19b56c9ff5f5,64,65),(0x620581780472cc876f225f1,67,67)]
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
theorem conclusion : AffineWireTree.Solves t16507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16507

namespace W113Vega13.C00.N16508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b012,0x1001010101112,[.raw 2 0x1f77757 12 0x23b01390134012e08012f02]⟩,⟨2,34692,0x100102111100,[.raw 2 0x37df55f 10 0x13b0139012c06012b02]⟩,⟨2,0x4f6d6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13f02023b01390134012d08]⟩,⟨2,6373,0x12011000011,[.raw 2 0x3df5ff5 21 0x137020543053b05380221021a02180211020e0f11]⟩,⟨2,0x3e8c6,0x21011000011,[.raw 2 0x3f75ff5 21 0x13702053c0f3b0534053202210220021a040f1411]⟩,⟨2,12204,0x20110101100,[.raw 2 0x3fd775f 16 0x13b0139013606013b01340132020b08]⟩,⟨2,74578,0x110101010002,[.raw 2 0x35dddff 12 0x12f02023b01390134012e08]⟩,⟨2,86376,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013e013b012d06]⟩,⟨2,93635,0x110101201100,[.raw 2 0x35ddf5f 12 0x13e013b012d060134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16508.length) := [(1526,0,0),(2376,0,1),(2599,0,2),(2682,0,3),(2770,0,4),(2412,0,5),(1682,0,6),(3349,0,7),(2513,0,8),(2553,0,9),(2622,0,10),(2891,0,11),(2593,0,12),(1358,1,1),(2507,1,2),(2784,1,3),(2522,1,4),(2870,1,5),(2988,1,6),(2247,1,7),(2669,1,8),(2655,1,9),(2454,1,10),(2189,1,11),(2671,1,12),(1236,2,2),(2911,2,3),(2749,2,4),(2765,2,5),(2669,2,6),(2518,2,7),(2586,2,8),(2544,2,9),(2533,2,10),(2452,2,11),(2712,2,12),(984,3,3),(2252,3,4),(2414,3,5),(2094,3,6),(2961,3,7),(2753,3,8),(2709,3,9),(2618,3,10),(2601,3,11),(2385,3,12),(0x4c5832,3,35),(0x7b5ef,3,54),(0x12a9ee,3,65),(0x1efc98,3,66),(1333,4,4),(2224,4,5),(2388,4,6),(2809,4,7),(2527,4,8),(2555,4,9),(2866,4,10),(2989,4,11),(2475,4,12),(1469,5,5),(2411,5,6),(2573,5,7),(2852,5,8),(2765,5,9),(2349,5,10),(1928,5,11),(2551,5,12),(2451,6,6),(885,6,7),(2610,6,8),(2643,6,9),(2958,6,10),(2739,6,11),(2449,6,12),(1987,7,7),(2504,7,8),(2518,7,9),(2417,7,10),(2844,7,11),(2680,7,12),(1325,8,8),(2645,8,9),(2449,8,10),(2298,8,11),(2670,8,12),(1328,9,9),(2460,9,10),(2305,9,11),(2624,9,12),(1397,10,10),(3097,10,11),(2595,10,12),(1991,11,11),(2528,11,12),(0xe744e,11,50),(1264,12,12),(0xad069,15,36),(88554,15,46),(0x37e14,18,52),(12388,18,65),(5741,18,67),(1138,19,52),(35787,21,67),(0x305e0,24,35),(0x386ff,24,36),(922,24,67),(0x5b9b1,25,67),(39931,26,26),(0x26a8d,26,35),(0x49df0,26,36),(17071,27,67),(31073,28,67),(0x2fa34,29,52),(34959,33,52),(48857,34,67),(0x1de288,35,36),(0xaace8,35,46),(0x20c44,35,51),(0x4acbd4,35,53),(0x1b40b,35,57),(0x28726d,35,64),(0x1b5b82,35,65),(0x13922b,35,67),(0x308eaa,36,47),(0x9feca,36,50),(0x1df4f1,36,52),(0x24bfb5,36,53),(0x90409,36,54),(0x14c188,36,59),(0x5b34f,36,64),(0x2a0ef4,36,65),(3917,39,45),(3030,39,47),(6528,39,50),(5621,39,67),(1452,40,67),(4272,44,50),(0x321ff,44,59),(72275,44,65),(32979,45,50),(0x28249,45,59),(0x3aaa0,45,64),(96108,46,50),(0x2b8f8,46,51),(0xb34c9,46,52),(0x5c8a2,46,54),(0xb3693,46,65),(0x63c15,46,66),(27562,47,52),(0x14182b,48,52),(0x5cf88,48,57),(0x69090,50,60),(0x6cdbc,50,64),(17970,51,57),(0x3cf03,52,53),(0x2c4e4,52,65),(0x5c854,53,57),(0xeae1e,54,59),(0x4788d,54,60),(0x30c76,57,59),(15126,57,65),(0x77b8a,59,66),(0xdaa99,63,67),(0x6bcc9,64,64),(0x954d4,64,65),(0x38716,64,67),(0x240c8,66,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(288,![21,-13,1,5,13,-8,-40,31,-5,-5,2,14,1]),(1266,![15,0,-5,6,-11,2,-40,38,2,2,-10,8,-1]),(20555,![0,1,-1,-1,0,-4,0,0,1,1,2,4,0]),(459,![21,13,24,12,26,-6,-40,20,-9,-9,-19,29,1]),(1155,![1,-8,-4,-5,9,-21,24,-8,-8,-8,17,40,-4]),(1348,![3,-13,-19,40,22,14,10,-8,-7,-7,-6,-4,13])]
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
theorem conclusion : AffineWireTree.Solves t16508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16508

namespace W113Vega13.C00.N16509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x101909cd36198e3b795ee63a,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053c053b053805330221021a021804110a0b1413]⟩,⟨2,0x40579fba4e2a86fb6157bec,0x21011000011,[.raw 2 0x3f75ff5 21 0x13702053c0f3b0534053202210220021a040f1411]⟩,⟨2,0x137a02639a4e2a8a40ffcc2,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af110142013c012d06]⟩,⟨2,0xd0b2980e6d08444397e57c,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b02013b013901380133012c0a]⟩,⟨2,0x1c94528afa532e13d27b8e0,0x1001010111102,[.raw 2 0x1f7755f 27 0xa400f3b05390534052f052c081a02180a0b0f130142013c012d06]⟩,⟨2,0x16dbfac5db6ddc1be2e10e0,0x1001210111000,[.raw 2 0x1f7757f 42 0x5420540053c05390538021904180210020f0f1314420f3c053b0a35052e142d052c0421021f040e1e15]⟩,⟨2,0x57d5488b36aa9f708510d8c,0x100102111100,[.raw 2 0x37df55f 10 0x13b0139012c06012b02]⟩,⟨2,0xb89911580a775229dea6544,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13b01390135060137020b04]⟩,⟨2,0x18db3a7e95d08be672444fc,0x100102110100,[.raw 2 0x37df5df 10 0x12c02013b0139012b06]⟩,⟨2,0x564314e9ab79c0aca74028,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c02013b0139013006]⟩,⟨2,0xa3d4f4ba62bdd7c054d6c30,0x110101010002,[.raw 2 0x35dddff 12 0x12f02023b01390134012e08]⟩,⟨2,0xc7bd21082efd141c8933ea,0x100101210100,[.raw 2 0x37ddddf 30 0x12c0273425a401939733801283c236e220e1a16194c162e10220d029819]⟩,⟨2,0xa1b29401a0d5efd4ebc7e4,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13502013b0139012d06]⟩,⟨2,0x12cef4d4b28fff515ea0d938,0x110101000012,[.raw 2 0x35ddff7 27 0x142013c012d060a400f3b05390534052f052c081a02180a0b0f13]⟩,⟨2,0x5041b68095a541d65fad0fa,0x21001010011,[.raw 2 0x3f7ddf5 19 0x132020540053b052d021802120410020f0f0f]⟩,⟨2,0x480204943fd9bed102e1340,0x1011210011,[.raw 2 0x3f75df5 28 0x541553905360531052f502e052d03290a231e20241901af17013b02]⟩,⟨2,0x572fd549f8eb9cde412d246,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13402013b01390136020b08]⟩,⟨2,0x8928f88fdd1f8ec818d16ca,0x1001012010011,[.raw 2 0x1f77df5 31 0x1340214422340053e2d3b0f3a052e192c0127322310200e1f02120a11731b]⟩,⟨2,0x5402f85a9c33f5e7172d06,0x20110101100,[.raw 2 0x3fd775f 16 0x13b0139013606013b01340132020b08]⟩,⟨2,0xd510fe70933e76c25fca7f2,0x110201000011,[.raw 2 0x35fdff5 26 0x142013c012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x1109c8d0253956ad1f6c648,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013d020304]⟩,⟨2,0x11f802c012b7d3e5cf71f2a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0139013506]⟩,⟨2,0x24c21d1f9c4a6fc3969dea2,0x1001011210001,[.raw 2 0x1f75dfd 21 0xa40053b0534052c021a04190212020f0f11013a02]⟩,⟨2,0x401cbe502e0db744711acf0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13002013b0139012c06]⟩,⟨2,0x1b038fe8547945440d0e366,0x1011010001211,[.raw 2 0x1d77f75 10 0x13b0139013006012c02]⟩,⟨2,0x80e88d96d6423e5cb6622,0x1011010200011,[.raw 2 0x1d77ff5 32 0x3c423c403c3c3c3001293c2378221819161618100c0d01af17013b0139012c06]⟩,⟨2,0x6adb716929fe0c0ba0ec61c,0x12010000111,[.raw 2 0x3df7fd5 32 0x133020a420a40143b0a395f385a340f2c03270a231c201a1202110a0b01a51b]⟩,⟨2,0xc3f99d22095e7268923f7e4,0x110101201100,[.raw 2 0x35ddf5f 33 0x14422340053e2d3b0f3a052e192c0127322310200e1f02120a11731b0134022204]⟩,⟨2,0x897d2c1e01678f7b7404ff6,0x120110101100,[.raw 2 0x37d775f 16 0x13b01390136020b08013b0134013206]⟩,⟨2,0x5ec558dd3a269f26b88bd8,0x1120110101100,[.raw 2 0x17d775f 19 0x540053b052d021802120410020f0f0f013202]⟩,⟨2,0x1ecdf976afd150e6b4b5434,0x1121010110100,[.raw 2 0x17775df 21 0x53c05330a2302200218020f020e020d0a11014202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16509.length) := [(0x23dc5747e1738ae26a7a6f0,13,13),(0xed0f163a6be4fe4261e6fd4,13,14),(0x135f728c176bf03843f1ec48,13,47),(0x80850547079673d0465a882,13,57),(0xe0174966a706d5bb0a43b16,14,52),(0x10621efba61f95c0b106b1c,15,15),(0xdf08f99f9e406020236b958,15,26),(0x3cb0793056768d4b656b38d8,15,59),(0x22b0b3c8b6cacce4e609cc52,15,64),(0xac2e9b7a2f5b8486082c244,17,17),(0x42aa6d75d3559c2c82f7c58,17,44),(0x12d3bc61db8047496308932e,17,60),(0x646e52d94bdc59060d84860,18,33),(0x14aea52fece8e7d4c280222a,18,50),(0x44aa750eaf6f930dc6aa67e,19,60),(0x15a5529b280a9a3b73cdbf12,20,64),(0x1577c0612e2a205a7c3cfe94,21,66),(0xe0954fd4d9b4c854e3db1d0,22,35),(0x2357016d2eccf551d94911c8,22,45),(0x8ddaf9109a61e425e6f8386,22,57),(0x171d4c0345395c3a491b49a,23,60),(0xccc9f3a9525fae67b9278,24,24),(0x25f0bedb4df428e20a9a049a,24,60),(0x71f1b8283d0190be1dab8ec,26,26),(0x53975aeaec2590e07c6107f8,26,35),(0xf8b93821d9929d1412b0e5a,27,60),(0xca59aad9e2498075eae8c64,28,35),(0x82d126b1ed2c83af8eee004,28,45),(0x11de38687f6fb315c00f20f4,29,44),(0x2e718badd0197422eb1164c2,29,45),(0x25cb215f0d6e1ca1a9331888,29,66),(0xe77c4dd92dc50992e0361b4,30,59),(0x1490f8113c9d18f94b282da6,31,58),(0x2f6d88a8b217f3256e68618a,31,59),(0x2ccb0b78802a96b49766f216,32,44),(0x1d92917b451d48d9f0f1be2c,32,66),(0x13c33b6d17cc288baa6f392c,33,66),(0x809c674d620663a474a8a2,35,40),(0x4424b382befbaab943e1b10,35,42),(0x2f02e4563d323a9b33822a2,38,66),(0x2177e2c41966b36ed6bc355,39,44),(0x142b5bac2d5097cce1fe433,39,50),(0x1e987622767f83da790fbf5,39,51),(0x1f6d49f1e4a6ccff76768d6,39,58),(0x13884e38f0233464f56ebcb,39,60),(0x27f84f1a4149f9b5ed08f5,39,65),(0x3373ac5cd32445c438b0b3,39,66),(0x3a26733458949b973a10c37,40,57),(0x20722d25646cd61a937d9a9,40,60),(0x952e6a8fd2e64c0914d1f3,41,57),(0x453fb57ba7fab01fd5a7ed2,41,60),(0x11fb2913d7a0a3acada282c,41,64),(0x5a61097ee8e17b2834d29f2,41,66),(0x2b94d483e7dd560b167b381,42,45),(0x3cb6a17271d75108476f7f,42,57),(0x1eb17435f039a923421f6307,47,47),(0x1fa20a4681ca44f91c102e45,50,64),(0xdb2201c11cb6140e2f37700,51,64),(0x254b9fe2b3d2753e3597901b,54,54),(0x1edde97e232ea629d829650e,54,64),(0xde8234dfa9d9efc030c344,64,65)]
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
theorem conclusion : AffineWireTree.Solves t16509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16509

namespace W113Vega13.C00.N16511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,36697,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13f02013b013901300224020b0a]⟩,⟨2,0x2e2d4,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13f020141013b0139020108]⟩,⟨2,0x1878a,0x110101020001,[.raw 2 0x35ddffd 12 0x12f020142013b0139020108]⟩,⟨2,89719,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13d020141013a013906]⟩,⟨2,936,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d013b013906012d02]⟩,⟨2,45588,0x1001010101112,[.raw 2 0x1f77757 12 0x23b01390134012e08012f02]⟩,⟨2,73437,0x1001010121110,[.raw 2 0x1f77757 12 0x142013b0139020108012f02]⟩,⟨2,23649,0x110101010002,[.raw 2 0x35dddff 12 0x12f02023b01390134012e08]⟩,⟨2,63832,0x20110101100,[.raw 2 0x3fd775f 16 0x13b0139013606013b01340132020b08]⟩,⟨2,0x29b56,0x21011000011,[.raw 2 0x3f75ff5 19 0x1370205420f3b0538053204210219040f140f]⟩,⟨2,49635,0x12011000011,[.raw 2 0x3df5ff5 29 0x1370205420541053c053b19380a33052e0621021a0218081102102819]⟩,⟨2,98133,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340222040141013e013a06]⟩,⟨2,51155,0x110101201100,[.raw 2 0x35ddf5f 12 0x141013e013a060134022204]⟩,⟨2,7007,0x10120101100,[.raw 2 0x3ddf75f 12 0x13b01390136060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16511.length) := [(1744,0,0),(3785,0,1),(3541,0,2),(3525,0,3),(3653,0,4),(3647,0,5),(4057,0,6),(3106,0,7),(3626,0,8),(3714,0,9),(3838,0,10),(3518,0,11),(3541,0,12),(2729,1,1),(3702,1,2),(2368,1,3),(3142,1,4),(3552,1,5),(3092,1,6),(2833,1,7),(3809,1,8),(4463,1,9),(3893,1,10),(3091,1,11),(3476,1,12),(2286,2,2),(3750,2,3),(3738,2,4),(3806,2,5),(3088,2,6),(4301,2,7),(3670,2,8),(3576,2,9),(2735,2,10),(3031,2,11),(4308,2,12),(2277,3,3),(3998,3,4),(3684,3,5),(4040,3,6),(4139,3,7),(3452,3,8),(3100,3,9),(3361,3,10),(3969,3,11),(3850,3,12),(0x28809e,3,36),(0xc86be,3,65),(0x10cdde,3,66),(1913,4,4),(3718,4,5),(3824,4,6),(3715,4,7),(3562,4,8),(3378,4,9),(3443,4,10),(3705,4,11),(3720,4,12),(1895,5,5),(3452,5,6),(3943,5,7),(3577,5,8),(3419,5,9),(3401,5,10),(3487,5,11),(3737,5,12),(1898,6,6),(3631,6,7),(3433,6,8),(3289,6,9),(4061,6,10),(4637,6,11),(3456,6,12),(2237,7,7),(3747,7,8),(3393,7,9),(2776,7,10),(2812,7,11),(4040,7,12),(1872,8,8),(3749,8,9),(3586,8,10),(3504,8,11),(3642,8,12),(2012,9,9),(3862,9,10),(3644,9,11),(3545,9,12),(2313,10,10),(4372,10,11),(3001,10,12),(2099,11,11),(3211,11,12),(2024,12,12),(16083,12,33),(0x535b3,16,46),(0x41bfa,16,59),(45209,16,65),(32798,17,57),(0x2d4cf,18,50),(98344,18,57),(6485,18,60),(0x1dcd6,18,66),(0x2224d,19,60),(66373,21,60),(0x297b0,22,57),(84231,22,60),(0x4d227,24,36),(0x1a362,24,57),(0x1b2d2,25,60),(0x2c274,26,52),(0x27fee,26,57),(0x30808,32,36),(39941,33,59),(0x43859a,34,36),(0x17d681,35,36),(0xc9f99,35,46),(0x340aa9,35,51),(0x2e2b38,35,53),(0x3c4a97,35,56),(0x1224f1,35,59),(0x1f7963,35,62),(0x106243,35,64),(0x251711,36,36),(0x50f69,36,47),(0x1e549c,36,50),(0x125584,36,53),(0x115f57,36,56),(0x291174,36,59),(0x4c477,36,62),(0x141aa1,36,66),(0x2f169,44,58),(68792,44,63),(0x2400e,44,64),(50743,45,64),(0xd78d7,46,57),(23354,46,60),(0x11c542,46,66),(0x232cb,47,50),(25730,47,64),(39768,48,52),(0x906d5,50,64),(0x88b18,50,65),(0x98234,51,52),(0x8498d,52,52),(0x36e55,53,60),(0x496ec,56,66),(0x5a18a,57,58),(0xaa096,57,59),(0xbfccb,58,64),(0x7d01a,59,65),(0xf8a2a,59,66),(35885,60,61),(0xbcd97,60,62),(0x7bb37,60,64),(0x58fba,64,64),(0x3cf49,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(377,![40,-8,-7,0,9,-3,-40,7,-5,-10,6,11,-4]),(32895,![1,2,3,1,2,-2,1,-2,-2,0,-1,3,4]),(122,![12,22,33,13,23,-22,10,-22,-16,2,-9,33,40]),(118,![21,-4,9,-5,28,20,12,-40,7,-28,-8,-38,-6]),(140,![9,25,-31,-20,-6,-9,14,-40,-3,12,38,22,-22]),(1546,![1,40,14,-27,-11,2,-24,0,6,16,-9,-22,5]),(5814,![2,2,0,0,0,-1,-4,4,-1,-1,-1,4,2]),(609,![24,18,2,-1,0,-12,-40,36,-6,-6,-8,39,16]),(206,![10,-21,-2,-6,-38,34,-37,30,13,13,-23,-40,-31]),(39859,![4,-3,-4,-1,-1,0,0,0,-1,-1,3,0,1]),(485,![8,-10,10,10,21,40,9,5,-30,-30,-20,-5,16])]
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
theorem conclusion : AffineWireTree.Solves t16511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16511

namespace W113Vega13.C00.N16512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3ef0fc9e1cb26c8f3c34f8,0x21011000011,[.raw 2 0x3f75ff5 21 0x13702053c0f3b0534053202210220021a040f1411]⟩,⟨2,0x3f022fa1fb55494354dba6,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702053c053b053805330221021a021804110a0b1413]⟩,⟨2,0x43c7ab0a635592fbdf751e,0x112011000011,[.raw 2 0x35f5ff5 36 0x37425a40413c233a37390f33232e3c2d022714230210200d500b01be1b013b0139013506]⟩,⟨2,0xa6cdd8c4f3ce16260a4f6,0x1012011000011,[.raw 2 0x1df5ff5 14 0x12b02013b013901380133012c0a]⟩,⟨2,0xa05a6aa1a88704156f08,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0139012c06]⟩,⟨2,0x1307903ed74d89457fac14,0x121001010011,[.raw 2 0x377ddf5 14 0x132020b04023b01390136013408]⟩,⟨2,0x373a5a0212c3674f406caa,0x1001012010011,[.raw 2 0x1f77df5 31 0x134020f420a410f400f3e2d3b0f3905360a2e142c0127142306210620411b]⟩,⟨2,0x14c51c49d949fbfa750280,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13402013b01390136020b08]⟩,⟨2,0x14c159f6484e42fe1b4aae,0x1101021010011,[.raw 2 0x177ddf5 12 0x134020b04013b0139013606]⟩,⟨2,0x9eeb9894404a5a85ba0536,0x110101010002,[.raw 2 0x35dddff 12 0x12f02023b01390134012e08]⟩,⟨2,0x45ab7138e910e694be42fa,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4141414019350f2f192c03281e230a20141a4e1916181012028419013a02]⟩,⟨2,0x30f0eb9d8f092116e61972,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d013b013906]⟩,⟨2,0x126b1b6381392ef9fb380e,0x100102111100,[.raw 2 0x37df55f 10 0x13b0139012c06012b02]⟩,⟨2,0x43dbb949a4a93d310b636,0x1001010100112,[.raw 2 0x1f777d7 14 0x13b0134012e06013b0139012f06]⟩,⟨2,0x25dfe67fa0d7e8bcdd4794,0x1001010101112,[.raw 2 0x1f77757 12 0x23b01390134012e08012f02]⟩,⟨2,0x206eaf2f2254735eeeb1be,0x1001010110102,[.raw 2 0x1f775df 34 0x18741018740553c0536018235502f4b2e372c0128018e1a0a191e0f02f719014202]⟩,⟨2,0x35f932aaaf51d84bea30a,0x1101001210001,[.raw 2 0x177ddfd 22 0x1420141013c0139013502230c013b01390136020108]⟩,⟨2,0x228c1b9ced8d43c7e9ef0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0139013506012d02]⟩,⟨2,0x37b20cc634d221a916830e,0x1002100111100,[.raw 2 0x1fdf55f 36 0x13b013901350637425a40413c233a37390f33232e3c2d022714230210200d500b01be1b]⟩,⟨2,0x3c3a23970f22e67ed293e4,0x20110101100,[.raw 2 0x3fd775f 16 0x13b0139013606014101380132020108]⟩,⟨2,0x820576a1218f4fcd24882,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13b01390136061942193c05351934052c46230421041a04130211060e2d17]⟩,⟨2,0x1367d51cff28db2f22e12a,0x100101111200,[.raw 2 0x37dd57f 10 0x13b0139012c06013002]⟩,⟨2,0x76db8f9ef70fcb2d97ed12,0x110201001011,[.raw 2 0x35fdf75 19 0x14202053c053637350534372d02292c18730f]⟩,⟨2,0x31388992ff38f8e58aadf4,0x110101001012,[.raw 2 0x35ddf77 34 0x14202018741018740553c0536018235502f4b2e372c0128018e1a0a191e0f02f719]⟩,⟨2,0xaf4caab70229ebac57878,0x110201000111,[.raw 2 0x35fdfd5 27 0x1420135012d060a4005390f380534053214240a23061804101413]⟩,⟨2,0x3e05f361253b96296a321a,0x110101201100,[.raw 2 0x35ddf5f 33 0xf420a410f400f3e2d3b0f3905360a2e142c0127142306210620411b0134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16512.length) := [(0xa8470b268a437beba5e0fa,13,46),(0x58f6d0a7d40a5c700ebe92,13,60),(0xe6492c0f4b1c1017b924e6,13,65),(0x8bfa78edb9a81241a124a6,13,66),(0x5b0afacecfd60551d1648e,14,45),(0x843e79e18ef1c5d432be62,14,52),(0x40edf43b25e3b8167d0c72,16,59),(0x10409227f1d7744fe509ba,16,65),(0x16cd1af3ddae69fd66a843e,17,44),(0xbc614d3f2cf2e3e56010c4,17,50),(0x2304ef471b685127ac2272,19,44),(0x54b09fc1674475f0ab176,19,50),(0x5a266d1e55d8ba4c30de64,20,65),(0x8cc49dc79a45ba457413b4,21,65),(0x7135f0c7c5d33463e04198,22,57),(0x30490fb530db12d5398bae,23,59),(0x388f9233fd0e319b6b79a8,24,24),(0xa3606719444e003f98cf0,24,56),(0x4e5bf6705f14fbd8c39480,24,59),(0x6b99a6173eb72ce764278,26,26),(0x2d0db9b97abf8c0b149f770,26,35),(0xe5a41d96d0aaa274382b62,26,56),(0x800f703b1d04e9ea1cafc6,26,65),(0x352011339293290b217afc,27,60),(0x1ed24d590a4db0f4a0175a4,29,52),(0xac53fade1586d377e24b2,29,64),(0x14d5e64531979aa8adb3acc,29,66),(0x156f5b390d3d79636c09180,30,51),(0x28610d426afc7200dd83f0,31,50),(0x36f97af7174f06b08df1ac,31,51),(0x7ba7ae10c393ea250bbaa,31,58),(0x104d57a721a301697af8b6e,31,59),(0x1530948c9430ade4d9345fc,31,60),(0x71d88dab322acaceaf8646,32,44),(0x289408dd6bcbc9cd6b4ad8,32,63),(0x1b88b51746171794acc7a94,32,66),(0x109c94935e22b759a635a72,33,65),(0x111eab969376ad274f7a3f6,33,66),(0x3083fb1516b1143684b724,35,42),(0xab39ce819d8fa221761ac6,35,46),(0x51ab52b49ad0939190e95,38,59),(0x267af43dc6f013a0323414,38,60),(0x6bf248c4abf894f2304a7,38,64),(0x17ee428b53f5b1d82fdd09,38,66),(0x427afe1e92af12b1c56a,39,39),(0x92da0c8cadce1db070e5b,39,50),(0x8e18b446549cf69e67a02,39,51),(0x18221750e3450519faecee,39,58),(0xeb56c1fd82594b2d07add,39,59),(0xb441ecf1156b41f2943a7,40,64),(0xf80ea55d78e8712750787,41,60),(0xbba9e7485f7a611dca782,41,65),(0x2e854a3b3f778abc45a4fd,41,66),(0x54798fcfaa6b00efa193a,42,45),(0x1bdc2d53643178af368197,42,50),(0x7e8c0f53b2f9d1815b53d4,44,44),(0xc027371e988f219d7c0933,44,53),(0xe7fda9e6d6b463b92f5f84,45,46),(0x182bfa5d3d264f9ab928d0f,50,63),(0x1612bf0bcf36443bd55f43,51,57),(0x11d8ae061143358f38ee788,52,53),(0x1bd4e4ff3d16a7bb7aecf4e,54,54),(0x66164687bd4c61bdc94604,55,64),(0x13c33faffecc2363e3197e3,61,61),(0x981720b33635bca7066e6f,63,63),(0x83c1a584e631248c444926,64,64)]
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
theorem conclusion : AffineWireTree.Solves t16512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16512

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16512 : AffineWireTree.Solves t16512 goal := N16512.conclusion
theorem solve16511 : AffineWireTree.Solves t16511 goal := N16511.conclusion
theorem solve16510 : AffineWireTree.Solves t16510 goal := AffineWireTree.combine t16510 l16510 goal solve16511 solve16512
theorem solve16509 : AffineWireTree.Solves t16509 goal := N16509.conclusion
theorem solve16508 : AffineWireTree.Solves t16508 goal := N16508.conclusion
theorem solve16507 : AffineWireTree.Solves t16507 goal := N16507.conclusion
theorem solve16506 : AffineWireTree.Solves t16506 goal := N16506.conclusion
theorem solve16505 : AffineWireTree.Solves t16505 goal := AffineWireTree.combine t16505 l16505 goal solve16506 solve16507
theorem solve16504 : AffineWireTree.Solves t16504 goal := AffineWireTree.combine t16504 l16504 goal solve16505 solve16508
theorem solve16503 : AffineWireTree.Solves t16503 goal := AffineWireTree.combine t16503 l16503 goal solve16504 solve16509
theorem solve16502 : AffineWireTree.Solves t16502 goal := AffineWireTree.combine t16502 l16502 goal solve16503 solve16510
theorem solve16501 : AffineWireTree.Solves t16501 goal := N16501.conclusion
theorem solve16500 : AffineWireTree.Solves t16500 goal := N16500.conclusion
theorem solve16499 : AffineWireTree.Solves t16499 goal := AffineWireTree.combine t16499 l16499 goal solve16500 solve16501
theorem solve16498 : AffineWireTree.Solves t16498 goal := AffineWireTree.combine t16498 l16498 goal solve16499 solve16502
theorem solve16497 : AffineWireTree.Solves t16497 goal := N16497.conclusion
theorem solve16496 : AffineWireTree.Solves t16496 goal := AffineWireTree.combine t16496 l16496 goal solve16497 solve16498
theorem solve16495 : AffineWireTree.Solves t16495 goal := N16495.conclusion
theorem solve16494 : AffineWireTree.Solves t16494 goal := AffineWireTree.combine t16494 l16494 goal solve16495 solve16496
theorem solve16493 : AffineWireTree.Solves t16493 goal := N16493.conclusion
theorem solve16492 : AffineWireTree.Solves t16492 goal := AffineWireTree.combine t16492 l16492 goal solve16493 solve16494
theorem solve16491 : AffineWireTree.Solves t16491 goal := N16491.conclusion
theorem solve16490 : AffineWireTree.Solves t16490 goal := N16490.conclusion
theorem solve16489 : AffineWireTree.Solves t16489 goal := N16489.conclusion
theorem solve16488 : AffineWireTree.Solves t16488 goal := AffineWireTree.combine t16488 l16488 goal solve16489 solve16490
theorem solve16487 : AffineWireTree.Solves t16487 goal := AffineWireTree.combine t16487 l16487 goal solve16488 solve16491
theorem solve16486 : AffineWireTree.Solves t16486 goal := N16486.conclusion
theorem solve16485 : AffineWireTree.Solves t16485 goal := AffineWireTree.combine t16485 l16485 goal solve16486 solve16487
theorem solve16484 : AffineWireTree.Solves t16484 goal := AffineWireTree.combine t16484 l16484 goal solve16485 solve16492
theorem solve16483 : AffineWireTree.Solves t16483 goal := N16483.conclusion
theorem solve16482 : AffineWireTree.Solves t16482 goal := N16482.conclusion
theorem solve16481 : AffineWireTree.Solves t16481 goal := N16481.conclusion
theorem solve16480 : AffineWireTree.Solves t16480 goal := N16480.conclusion
theorem solve16479 : AffineWireTree.Solves t16479 goal := AffineWireTree.combine t16479 l16479 goal solve16480 solve16481
theorem solve16478 : AffineWireTree.Solves t16478 goal := AffineWireTree.combine t16478 l16478 goal solve16479 solve16482
theorem solve16477 : AffineWireTree.Solves t16477 goal := N16477.conclusion
theorem solve16476 : AffineWireTree.Solves t16476 goal := AffineWireTree.combine t16476 l16476 goal solve16477 solve16478
theorem solve16475 : AffineWireTree.Solves t16475 goal := AffineWireTree.combine t16475 l16475 goal solve16476 solve16483
theorem solve16474 : AffineWireTree.Solves t16474 goal := N16474.conclusion
theorem solve16473 : AffineWireTree.Solves t16473 goal := AffineWireTree.combine t16473 l16473 goal solve16474 solve16475
theorem solve16472 : AffineWireTree.Solves t16472 goal := N16472.conclusion
theorem solve16471 : AffineWireTree.Solves t16471 goal := AffineWireTree.combine t16471 l16471 goal solve16472 solve16473
theorem solve16470 : AffineWireTree.Solves t16470 goal := N16470.conclusion
theorem solve16469 : AffineWireTree.Solves t16469 goal := N16469.conclusion
theorem solve16468 : AffineWireTree.Solves t16468 goal := N16468.conclusion
theorem solve16467 : AffineWireTree.Solves t16467 goal := AffineWireTree.combine t16467 l16467 goal solve16468 solve16469
theorem solve16466 : AffineWireTree.Solves t16466 goal := N16466.conclusion
theorem solve16465 : AffineWireTree.Solves t16465 goal := AffineWireTree.combine t16465 l16465 goal solve16466 solve16467
theorem solve16464 : AffineWireTree.Solves t16464 goal := N16464.conclusion
theorem solve16463 : AffineWireTree.Solves t16463 goal := N16463.conclusion
theorem solve16462 : AffineWireTree.Solves t16462 goal := AffineWireTree.combine t16462 l16462 goal solve16463 solve16464
theorem solve16461 : AffineWireTree.Solves t16461 goal := N16461.conclusion
theorem solve16460 : AffineWireTree.Solves t16460 goal := AffineWireTree.combine t16460 l16460 goal solve16461 solve16462
theorem solve16459 : AffineWireTree.Solves t16459 goal := N16459.conclusion
theorem solve16458 : AffineWireTree.Solves t16458 goal := AffineWireTree.combine t16458 l16458 goal solve16459 solve16460
theorem solve16457 : AffineWireTree.Solves t16457 goal := N16457.conclusion
theorem solve16456 : AffineWireTree.Solves t16456 goal := AffineWireTree.combine t16456 l16456 goal solve16457 solve16458
theorem solve16455 : AffineWireTree.Solves t16455 goal := AffineWireTree.combine t16455 l16455 goal solve16456 solve16465
theorem solve16454 : AffineWireTree.Solves t16454 goal := AffineWireTree.combine t16454 l16454 goal solve16455 solve16470
theorem solve16453 : AffineWireTree.Solves t16453 goal := AffineWireTree.combine t16453 l16453 goal solve16454 solve16471
theorem solve16452 : AffineWireTree.Solves t16452 goal := N16452.conclusion
theorem solve16451 : AffineWireTree.Solves t16451 goal := N16451.conclusion
theorem solve16450 : AffineWireTree.Solves t16450 goal := AffineWireTree.combine t16450 l16450 goal solve16451 solve16452
theorem solve16449 : AffineWireTree.Solves t16449 goal := N16449.conclusion
theorem solve16448 : AffineWireTree.Solves t16448 goal := N16448.conclusion
theorem solve16447 : AffineWireTree.Solves t16447 goal := N16447.conclusion
theorem solve16446 : AffineWireTree.Solves t16446 goal := AffineWireTree.combine t16446 l16446 goal solve16447 solve16448
theorem solve16445 : AffineWireTree.Solves t16445 goal := N16445.conclusion
theorem solve16444 : AffineWireTree.Solves t16444 goal := AffineWireTree.combine t16444 l16444 goal solve16445 solve16446
theorem solve16443 : AffineWireTree.Solves t16443 goal := N16443.conclusion
theorem solve16442 : AffineWireTree.Solves t16442 goal := AffineWireTree.combine t16442 l16442 goal solve16443 solve16444
theorem solve16441 : AffineWireTree.Solves t16441 goal := AffineWireTree.combine t16441 l16441 goal solve16442 solve16449
theorem solve16440 : AffineWireTree.Solves t16440 goal := AffineWireTree.combine t16440 l16440 goal solve16441 solve16450
theorem solve16439 : AffineWireTree.Solves t16439 goal := N16439.conclusion
theorem solve16438 : AffineWireTree.Solves t16438 goal := N16438.conclusion
theorem solve16437 : AffineWireTree.Solves t16437 goal := N16437.conclusion
theorem solve16436 : AffineWireTree.Solves t16436 goal := AffineWireTree.combine t16436 l16436 goal solve16437 solve16438
theorem solve16435 : AffineWireTree.Solves t16435 goal := AffineWireTree.combine t16435 l16435 goal solve16436 solve16439
theorem solve16434 : AffineWireTree.Solves t16434 goal := N16434.conclusion
theorem solve16433 : AffineWireTree.Solves t16433 goal := AffineWireTree.combine t16433 l16433 goal solve16434 solve16435
theorem solve16432 : AffineWireTree.Solves t16432 goal := N16432.conclusion
theorem solve16431 : AffineWireTree.Solves t16431 goal := N16431.conclusion
theorem solve16430 : AffineWireTree.Solves t16430 goal := N16430.conclusion
theorem solve16429 : AffineWireTree.Solves t16429 goal := AffineWireTree.combine t16429 l16429 goal solve16430 solve16431
theorem solve16428 : AffineWireTree.Solves t16428 goal := AffineWireTree.combine t16428 l16428 goal solve16429 solve16432
theorem solve16427 : AffineWireTree.Solves t16427 goal := N16427.conclusion
theorem solve16426 : AffineWireTree.Solves t16426 goal := AffineWireTree.combine t16426 l16426 goal solve16427 solve16428
theorem solve16425 : AffineWireTree.Solves t16425 goal := AffineWireTree.combine t16425 l16425 goal solve16426 solve16433
theorem solve16424 : AffineWireTree.Solves t16424 goal := N16424.conclusion
theorem solve16423 : AffineWireTree.Solves t16423 goal := AffineWireTree.combine t16423 l16423 goal solve16424 solve16425
theorem solve16422 : AffineWireTree.Solves t16422 goal := N16422.conclusion
theorem solve16421 : AffineWireTree.Solves t16421 goal := N16421.conclusion
theorem solve16420 : AffineWireTree.Solves t16420 goal := N16420.conclusion
theorem solve16419 : AffineWireTree.Solves t16419 goal := N16419.conclusion
theorem solve16418 : AffineWireTree.Solves t16418 goal := AffineWireTree.combine t16418 l16418 goal solve16419 solve16420
theorem solve16417 : AffineWireTree.Solves t16417 goal := AffineWireTree.combine t16417 l16417 goal solve16418 solve16421
theorem solve16416 : AffineWireTree.Solves t16416 goal := N16416.conclusion
theorem solve16415 : AffineWireTree.Solves t16415 goal := AffineWireTree.combine t16415 l16415 goal solve16416 solve16417
theorem solve16414 : AffineWireTree.Solves t16414 goal := AffineWireTree.combine t16414 l16414 goal solve16415 solve16422
theorem solve16413 : AffineWireTree.Solves t16413 goal := N16413.conclusion
theorem solve16412 : AffineWireTree.Solves t16412 goal := N16412.conclusion
theorem solve16411 : AffineWireTree.Solves t16411 goal := AffineWireTree.combine t16411 l16411 goal solve16412 solve16413
theorem solve16410 : AffineWireTree.Solves t16410 goal := AffineWireTree.combine t16410 l16410 goal solve16411 solve16414
theorem solve16409 : AffineWireTree.Solves t16409 goal := AffineWireTree.combine t16409 l16409 goal solve16410 solve16423
theorem solve16408 : AffineWireTree.Solves t16408 goal := AffineWireTree.combine t16408 l16408 goal solve16409 solve16440
theorem solve16407 : AffineWireTree.Solves t16407 goal := AffineWireTree.combine t16407 l16407 goal solve16408 solve16453
theorem solve16406 : AffineWireTree.Solves t16406 goal := AffineWireTree.combine t16406 l16406 goal solve16407 solve16484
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v16283 : Valid t16283 x := by
      refine push_valid 38 t16282 ⟨l16282, false⟩ x v16282 ?_
      change 0 ≤ evalLinear l16282 x
      rw [e16282]
      exact hpos 1619 (by decide)
    have e16283 : evalLinear l16283 x = signedMass w 1671 := eval_mask w 1671 l16283 (by decide +kernel)
    have v16284 : Valid t16284 x := by
      refine push_valid 38 t16283 ⟨l16283, false⟩ x v16283 ?_
      change 0 ≤ evalLinear l16283 x
      rw [e16283]
      exact hpos 1671 (by decide)
    have e16284 : evalLinear l16284 x = signedMass w 4819 := eval_mask w 4819 l16284 (by decide +kernel)
    have v16285 : Valid t16285 x := by
      refine push_valid 38 t16284 ⟨l16284, false⟩ x v16284 ?_
      change 0 ≤ evalLinear l16284 x
      rw [e16284]
      exact hpos 4819 (by decide)
    have e16285 : evalLinear l16285 x = signedMass w 3275 := eval_mask w 3275 l16285 (by decide +kernel)
    have v16305 : Valid t16305 x := by
      refine push_valid 38 t16285 ⟨negLinear l16285, true⟩ x v16285 ?_
      change 0 < evalLinear (negLinear l16285) x
      rw [evalLinear_neg, e16285]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e16305 : evalLinear l16305 x = signedMass w 1444 := eval_mask w 1444 l16305 (by decide +kernel)
    have v16306 : Valid t16306 x := by
      refine push_valid 38 t16305 ⟨l16305, false⟩ x v16305 ?_
      change 0 ≤ evalLinear l16305 x
      rw [e16305]
      exact hpos 1444 (by decide)
    have e16306 : evalLinear l16306 x = signedMass w 1731 := eval_mask w 1731 l16306 (by decide +kernel)
    have v16307 : Valid t16307 x := by
      refine push_valid 38 t16306 ⟨l16306, false⟩ x v16306 ?_
      change 0 ≤ evalLinear l16306 x
      rw [e16306]
      exact hpos 1731 (by decide)
    have e16307 : evalLinear l16307 x = signedMass w 1223 := eval_mask w 1223 l16307 (by decide +kernel)
    have v16395 : Valid t16395 x := by
      refine push_valid 38 t16307 ⟨negLinear l16307, true⟩ x v16307 ?_
      change 0 < evalLinear (negLinear l16307) x
      rw [evalLinear_neg, e16307]
      exact neg_pos.mpr (hneg 1223 (by decide))
    have e16395 : evalLinear l16395 x = signedMass w 731 := eval_mask w 731 l16395 (by decide +kernel)
    have v16396 : Valid t16396 x := by
      refine push_valid 38 t16395 ⟨l16395, false⟩ x v16395 ?_
      change 0 ≤ evalLinear l16395 x
      rw [e16395]
      exact hpos 731 (by decide)
    have e16396 : evalLinear l16396 x = signedMass w 4817 := eval_mask w 4817 l16396 (by decide +kernel)
    have v16406 : Valid t16406 x := by
      refine push_valid 38 t16396 ⟨negLinear l16396, true⟩ x v16396 ?_
      change 0 < evalLinear (negLinear l16396) x
      rw [evalLinear_neg, e16396]
      exact neg_pos.mpr (hneg 4817 (by decide))
    exact solve16406 x (fun j => hw.nonneg _) (weights_mass w hw) v16406
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
