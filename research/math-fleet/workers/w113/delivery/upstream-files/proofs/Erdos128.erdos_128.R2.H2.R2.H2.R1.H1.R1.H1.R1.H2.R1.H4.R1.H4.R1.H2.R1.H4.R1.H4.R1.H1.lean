import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3261 := AffineClosure.negative t2887 l2887
def l3261 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3517 := AffineClosure.negative t3261 l3261
def l3517 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3675 := AffineClosure.negative t3517 l3517
def l3675 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3719 := AffineClosure.negative t3675 l3675
def l3719 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,-1,1,1]
def t3720 := AffineClosure.positive t3719 l3719
def l3720 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3721 := AffineClosure.positive t3720 l3720
def l3721 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t3722 := AffineClosure.positive t3721 l3721
def l3722 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3723 := AffineClosure.positive t3722 l3722
def t3724 := AffineClosure.negative t3722 l3722
def l3724 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3725 := AffineClosure.positive t3724 l3724
def l3725 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3726 := AffineClosure.positive t3725 l3725
def l3726 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3727 := AffineClosure.positive t3726 l3726
def t3728 := AffineClosure.negative t3726 l3726
def l3728 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3729 := AffineClosure.positive t3728 l3728
def l3729 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3730 := AffineClosure.positive t3729 l3729
def l3730 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3731 := AffineClosure.positive t3730 l3730
def l3731 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t3732 := AffineClosure.positive t3731 l3731
def t3733 := AffineClosure.negative t3731 l3731
def t3734 := AffineClosure.negative t3730 l3730
def t3735 := AffineClosure.negative t3729 l3729
def t3736 := AffineClosure.negative t3728 l3728
def l3736 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3737 := AffineClosure.positive t3736 l3736
def l3737 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3738 := AffineClosure.positive t3737 l3737
def t3739 := AffineClosure.negative t3737 l3737
def l3739 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3740 := AffineClosure.positive t3739 l3739
def l3740 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3741 := AffineClosure.positive t3740 l3740
def t3742 := AffineClosure.negative t3740 l3740
def l3742 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3743 := AffineClosure.positive t3742 l3742
def t3744 := AffineClosure.negative t3742 l3742
def t3745 := AffineClosure.negative t3739 l3739
def t3746 := AffineClosure.negative t3736 l3736
def l3746 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3747 := AffineClosure.positive t3746 l3746
def t3748 := AffineClosure.negative t3746 l3746
def t3749 := AffineClosure.negative t3725 l3725
def l3749 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3750 := AffineClosure.positive t3749 l3749
def l3750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3751 := AffineClosure.positive t3750 l3750
def t3752 := AffineClosure.negative t3750 l3750
def l3752 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3753 := AffineClosure.positive t3752 l3752
def l3753 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3754 := AffineClosure.positive t3753 l3753
def t3755 := AffineClosure.negative t3753 l3753
def t3756 := AffineClosure.negative t3752 l3752
def t3757 := AffineClosure.negative t3749 l3749
def l3757 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3758 := AffineClosure.positive t3757 l3757
def t3759 := AffineClosure.negative t3757 l3757
def t3760 := AffineClosure.negative t3724 l3724
def t3761 := AffineClosure.negative t3721 l3721
def t3762 := AffineClosure.negative t3720 l3720
end W113Vega13.C04

namespace W113Vega13.C04.N3723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,23319,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,92656,0x1210010000111,[.raw 2 0x1df7fd5 33 0x1370206a03105d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e17]⟩,⟨2,0x5a255,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x1f904,0x1210010001111,[.raw 2 0x1df7f55 21 0x13702030405340f33052d021d021c041802160f0f]⟩,⟨2,0x19c93,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901370131012806]⟩,⟨2,8018,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,27723,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1f7c0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,67160,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,27289,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,20734,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3723.length) := [(5648,0,0),(11268,0,1),(11025,0,2),(11452,0,3),(11054,0,4),(11558,0,5),(11632,0,6),(11537,0,7),(11315,0,8),(11271,0,9),(11939,0,10),(11608,0,11),(10910,0,12),(0x71c462,0,34),(0x7271d,0,47),(0x653fcd,0,48),(0x3def12,0,49),(0x342711,0,50),(4903,1,1),(10653,1,2),(11706,1,3),(12210,1,4),(11818,1,5),(11674,1,6),(11657,1,7),(11635,1,8),(11731,1,9),(11659,1,10),(11432,1,11),(11598,1,12),(5757,2,2),(0x515e9,2,3),(11912,2,4),(11581,2,5),(11418,2,6),(11376,2,7),(11386,2,8),(11537,2,9),(11350,2,10),(11181,2,11),(11426,2,12),(5649,3,3),(11165,3,4),(11280,3,5),(11319,3,6),(11343,3,7),(11311,3,8),(11284,3,9),(11369,3,10),(11394,3,11),(11321,3,12),(0x48280,3,21),(0x1402fc,3,23),(0xbfe42,3,24),(0xdd0d8,3,28),(0x3f144,3,32),(0x2af80,3,33),(59909,3,38),(0x107277,3,53),(0x4faf2,3,54),(5702,4,4),(11241,4,5),(11306,4,6),(11692,4,7),(10814,4,8),(10816,4,9),(0x416c09,4,10),(11080,4,11),(10207,4,12),(76780,4,22),(0x341fa0,4,34),(5577,5,5),(11179,5,6),(11195,5,7),(11401,5,8),(11384,5,9),(10936,5,10),(11312,5,11),(11677,5,12),(5618,6,6),(11232,6,7),(11476,6,8),(11438,6,9),(10982,6,10),(11380,6,11),(11731,6,12),(5705,7,7),(11326,7,8),(11279,7,9),(11394,7,10),(11233,7,11),(11262,7,12),(0x2de48a,7,36),(0x95c1d,7,48),(5658,8,8),(11317,8,9),(11455,8,10),(11520,8,11),(11229,8,12),(5633,9,9),(11395,9,10),(11486,9,11),(11190,9,12),(30253,10,10),(11103,10,11),(11861,10,12),(0x5e6129,10,34),(0xeedcb3,10,36),(0xc3a70,10,40),(0x256a5d,10,44),(0x49d248,10,45),(0x45e769,10,46),(0x389062,10,53),(5782,11,11),(11730,11,12),(5330,12,12),(127,12,43),(55338,13,43),(29017,14,43),(0x20101,14,55),(36487,16,43),(0x1b583,18,49),(0x4ec9e,18,51),(64148,18,55),(14006,20,43),(109,21,43),(0x257cf,22,36),(72530,22,45),(1328,22,55),(0x192ade,23,48),(0xba276,24,34),(0x58e8a,24,35),(0x159190,24,36),(0x52dc0,24,53),(17341,25,43),(29005,25,48),(0x23a34,26,48),(0x86ad0,28,45),(42275,29,31),(6979,29,34),(0xa81f6,29,40),(19899,29,44),(282,30,43),(0x764dd,31,55),(0x3630a,34,34),(0x3201df,34,40),(0x645c2,34,48),(0x370e8,34,54),(0x34962c,36,36),(0x2e4f4c,36,40),(65409,36,43),(0x2cb2e,36,46),(0x11941f,36,48),(0x3758b1,36,53),(8129,37,43),(2286,38,43),(2602,39,43),(0x1bcf29,40,45),(0x61993,40,49),(0x168e84,40,50),(8872,42,55),(0x5e41c,45,54),(0x2ad26,48,48),(0x1c9c8b,48,53),(0x799e3,49,52),(0xb1517,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(587,![4,4,0,0,40,-7,-7,16,-9,-9,20,-16,-18]),(1201,![23,4,3,0,31,-17,-18,-7,10,10,-37,-11,40])]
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
theorem conclusion : AffineWireTree.Solves t3723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3723

namespace W113Vega13.C04.N3727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x38644,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x32043,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x263e4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,29589,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,79513,0x1011012000011,[.raw 2 0x1d77ff5 21 0x1300219351e33012b0c200c1f021a0a1202113c11]⟩,⟨2,96184,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x20c71,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13a01380134022402220a0131020a04]⟩,⟨2,24883,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,43084,0x1101201010001,[.raw 2 0x177ddfd 31 0x139021e3a053805330f2d012b502432220820021f061806160414020f321b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3727.length) := [(9099,0,0),(17685,0,1),(17864,0,2),(17916,0,3),(17734,0,4),(18732,0,5),(18729,0,6),(17785,0,7),(18072,0,8),(18167,0,9),(0x7cda40,0,10),(17725,0,11),(0x78ebd5,0,12),(0x3802d,0,24),(0x3bbb8a,0,36),(0x21c953,0,45),(0xde2d4,0,54),(9026,1,1),(18110,1,2),(18214,1,3),(18320,1,4),(17826,1,5),(17858,1,6),(18369,1,7),(18390,1,8),(18233,1,9),(18119,1,10),(18276,1,11),(17791,1,12),(9167,2,2),(18120,2,3),(17796,2,4),(18282,2,5),(18328,2,6),(17897,2,7),(18157,2,8),(17980,2,9),(17920,2,10),(18040,2,11),(17821,2,12),(8987,3,3),(18188,3,4),(18006,3,5),(18000,3,6),(18177,3,7),(18168,3,8),(18207,3,9),(17926,3,10),(17996,3,11),(17793,3,12),(9490,4,4),(17391,4,5),(17395,4,6),(18771,4,7),(18391,4,8),(18426,4,9),(18337,4,10),(17974,4,11),(18465,4,12),(9415,5,5),(18800,5,6),(17368,5,7),(17675,5,8),(17686,5,9),(18062,5,10),(18285,5,11),(17946,5,12),(9379,6,6),(17386,6,7),(17672,6,8),(17697,6,9),(18028,6,10),(18259,6,11),(17926,6,12),(9391,7,7),(18338,7,8),(18443,7,9),(18350,7,10),(18121,7,11),(18388,7,12),(0x95275f,7,34),(0x326ca2,7,57),(9054,8,8),(18114,8,9),(18382,8,10),(18259,8,11),(18457,8,12),(9121,9,9),(18424,9,10),(18248,9,11),(18552,9,12),(8777,10,10),(17530,10,11),(17610,10,12),(0x4141c,10,13),(0xcbadd,10,25),(0x1c538e,10,35),(0x1b11db,10,48),(8614,11,11),(18275,11,12),(8297,12,12),(0x61bb0,13,58),(0x207bc,14,58),(0x153e04,15,36),(0x4db00,15,58),(19600,16,43),(13618,17,43),(7926,18,43),(5721,19,43),(0x92b66,19,58),(19879,20,51),(10949,21,43),(0x2b14a,21,58),(67405,22,36),(0x1a11d,22,50),(85794,22,53),(0xaa114,23,34),(25639,23,43),(0x1bf732,23,58),(0xb0b18,24,34),(40483,24,36),(14507,24,50),(30216,25,43),(0x233917,26,34),(6587,26,43),(0x8df9c,26,57),(0x3a781,27,36),(0x9324a,27,58),(0x3f3e6,28,36),(21998,28,51),(3507,28,58),(0x192a5,29,48),(0x56dd1,29,52),(7754,30,43),(0xbc917,31,34),(42229,31,43),(3898,32,43),(10656,32,51),(0x23d3e,33,58),(0x823d26,34,36),(24141,34,49),(0x39e124,34,51),(0x1fb129,34,52),(0x1e2412,34,53),(0x4f9ca4,34,57),(10777,36,43),(0x3d0c57,36,54),(0x112b97,36,56),(0x667551,36,57),(0x34e15,40,50),(2920,45,51),(0x7b6d5,46,58),(0x210e71,48,56),(0x4461d,49,55),(0x1d8b5,50,51),(0x9b9b9,50,55),(0xca8b3,50,57),(0x3e064a,51,54),(0xb88fe,51,55),(0x660a7,52,55),(0x3701d7,52,57),(0x3a35cc,53,57),(0x1d814e,54,58),(0x116daf,57,57),(0x11413b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72062,![0,1,0,0,2,-3,-3,4,0,0,0,3,0]),(341,![9,-5,7,1,-30,4,2,-6,1,0,2,40,-17]),(624,![25,-15,7,-5,-36,40,40,-36,-18,-18,-9,-3,-9]),(6119,![1,0,1,0,0,-1,-1,0,0,0,1,4,-3]),(1877,![10,-4,7,-1,-3,-8,-8,-2,-3,-3,13,40,-26]),(2899,![18,9,8,9,-3,-5,-5,-4,-12,-12,23,10,40])]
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
theorem conclusion : AffineWireTree.Solves t3727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3727

namespace W113Vega13.C04.N3732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xfc5267069fc536a54b02,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x1ce3f18102fa78a919180,0x2001011000011,[.raw 2 0x3f75ff5 32 0x13e02373d5a3c5a3a0a342d32232d042b1620161c241604102c0f040d01ff1b]⟩,⟨2,0x317b5b78a8e01d5ffe46c,0x1001012000011,[.raw 2 0x1f77ff5 24 0x13e02012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x9651e665c57cc28cac74,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x4b97a4f332eb1459dbae,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c02193b012b01261907]⟩,⟨2,0x12502b4fababd91d354a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1d6d3da4a72621f31d94e,0x1001010201110,[.raw 2 0x1f77f57 31 0x143e05350f321431142d012b08181016021202102d15013d013b0133022e08]⟩,⟨2,0x13e0544a77b9311b83e0e,0x1001012000111,[.raw 2 0x1f77fd5 33 0x2d3e053c0f390534192e012b052806200c1806160215020e3719013d0131012e06]⟩,⟨2,0xa77158874f922227f40,0x1011012000111,[.raw 2 0x1d77fd5 29 0xa3e053c0f361e30142e012b052806200a1806160215040e3219013102]⟩,⟨2,0x6d9163ba40571d7ef2da,0x1011012001111,[.raw 2 0x1d77f55 27 0x193e193c193719351930012b01260a210a1f14160a0e4b17013302]⟩,⟨2,0x279517b91b26ce1643b8a,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13802012c0224020306]⟩,⟨2,0xfc395a1c0224371120f6,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,0x1706860608fd65d2b07ec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x30c17916e4220209204c,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0xb98f1d4af2f7f1714610,0x100102111100,[.raw 2 0x37df55f 25 0x5331931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0xa1e724024f0dee4e188,0x110101010120,[.raw 2 0x35ddddf 27 0xd2b0129072602ac240a213c203c1d3c0d02c511013e0222020306]⟩,⟨2,0xbb5f14aa35b4a0d4ce02,0x1001010100021,[.raw 2 0x1f777fd 24 0x13e02220419377d2f7d2d062b012778213c0f0a0d02ac11]⟩,⟨2,0x4067027c5fd1f76aa438,0x1001010101021,[.raw 2 0x1f7777d 27 0x13e02220203060d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x79f259216bd45d0dc10c,0x2001011001011,[.raw 2 0x3f75f75 12 0x13e020304013d013a012e06]⟩,⟨2,0x1171015f2fe7df27f9bae,0x1001011000021,[.raw 2 0x1f75ffd 34 0x13e02193d03a931192d162b0229142101a01d281c141a01a016141001be0f048d19]⟩,⟨2,0x3d2ffc0c2807f1f2afa8,0x1002100111001,[.raw 2 0x1fdf57d 11 0x13b02192c012b01261907]⟩,⟨2,0x12842920a6e8853618134,0x1001200111001,[.raw 2 0x1f7f57d 30 0x13b0201963301963001962d0d2b0129072602ac24461f3c1b3c0f03db15]⟩,⟨2,0x7c7fa963465ea0019ca0,0x1102111000,[.raw 2 0x3f5f57f 33 0x1370201913e019b3c2d3a0a3401d22e042b5a230419161516102c0f280e02ed19]⟩,⟨2,0xe4613415ef92de2eef8c,0x110101210001,[.raw 2 0x35dddfd 31 0x13d013b0133022e08143e05350f321431142d012b08181016021202102d15]⟩,⟨2,0x144ec4807ff3833b43286,0x2001010100011,[.raw 2 0x3f777f5 13 0x13e022204193c012b01261907]⟩,⟨2,0x72c12893b27f6df3b62a,0x100102110000,[.raw 2 0x37df5ff 27 0x13302193e193c193719351930012b01260a210a1f14160a0e4b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3732.length) := [(0x101c28b55293bac482be4,0,39),(0x2cb8246f6cd880649372c,13,13),(0x1879a2b2425aace41ddc0,13,15),(0x21c9b7c2dfb57eafa04,13,26),(0x29349d7625cfb8bdc576,13,43),(0x185b30c18b84a3324ba96,13,45),(0x4e132a112e491ef63cc84,14,60),(0x46baa7b5ea037c34d7904,15,15),(0x863b59325f0410036cac,15,16),(0x93c8ea2af9864c34f8f8,15,22),(0x1e3dc8f544d1376b2cd6c,15,26),(0x53f00c7887189fd1ce52,15,43),(0x7eec399941c9e9f85fa4c,15,59),(0x218a55e2b30b5f8d6754,16,22),(0x13ad50a5cfda82da9b848,16,24),(0x4cc520c72802a0982578,16,31),(0x146ddf7389166e813fb6,16,43),(0x687cd4215c4116d647c88,18,60),(0x184fc75d5d8fe76c7d500,20,31),(0xf3c75d7274aa0a2da17c,21,61),(0x23328d91e1d1b2ae2e976,22,60),(0x2b9177d94a4163793923a,23,61),(0x49e7d4da0a0f5714f7a84,24,36),(0x2330ea6eebfe44b15b76,24,43),(0x140bd281a0619cf794354,24,61),(0xa777b87150b9a5ef7a2e,25,43),(0x10140729dca62591b235c,25,56),(0x4fbee255b1e6f3209b350,25,59),(0x326b514c663cc548055c8,26,34),(0x1c99d0be18285ef866ed6,26,45),(0xba60252557d163ce93e34,26,59),(0x838b3872d5cee2a28df20,26,62),(0x8413ef965c3f7b92cb328,27,36),(0x6c87f22ae509f22c20c0,27,45),(0x6b9a1b116c2ff09fa2ea,27,51),(0x57ddcb245004489e6648,28,32),(0x969808f32b4c573ddb0f6,28,51),(0x700539592d303c6fe90,29,32),(0x6e239a06a1d85c89009b4,30,45),(0x3e286c2b27ab3f75f4f8,31,31),(0x4af90f3ad63fa5d111ca4,32,32),(0x1a04f01e49a4ab8d96006,32,55),(0x3297bc90e21cb0847cb96,32,57),(0x83e57ef492f9a39a3e97a,32,61),(0x48d02ad7c6cb0a1afa9a2,34,38),(0xc9b066aaf1ce95b00f5e,34,41),(0x1209bf2879319080c86bd,38,45),(0xc14de67d94db0daaf492,38,51),(0xfcbdc42de0bf62a8111e,38,59),(0x3f37e2aae046558824c8,38,61),(0x2f9535c29612191cc1a62,38,62),(0xfe578c0c28e7ba7933c,39,43),(0xb42d44a534ccdf5b7663,39,59),(0x9a5dac516d773978b36,41,43),(0x183d546f68aa01d9e807e,41,45),(0x3fbcdd0c0a033f51e640,41,56),(0x3331a92b9e07d480bff8e,41,59),(0x8f56fca6f566a2e8c50f,41,62),(0x14077f5f243d3f6d6df99,42,46),(0x55dd8126b8bbc658bf4,42,62),(0x98a1b25bd3a6d1762b,43,43),(0x3f2dff18804b1d60bdfb,43,47),(0xfc05d905cc7a9073ac90,43,50),(0x6cf76909365bc428f0d7,43,51),(0xad58de5bd3b8ee61885,43,58),(0x515547d380f1b224971c,43,61)]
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
theorem conclusion : AffineWireTree.Solves t3732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3732

namespace W113Vega13.C04.N3733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,95533,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,51971,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x2e7a2,0x120100111100,[.raw 2 0x37df55f 6 0x13e02013002]⟩,⟨2,51485,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,48309,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,9182,0x1002100111100,[.raw 2 0x1fdf55f 11 0x193b012b01261907012c02]⟩,⟨2,42577,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13002013e02]⟩,⟨2,60525,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,86607,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e02013b0135012d022408]⟩,⟨2,30974,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,68559,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,26137,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,87754,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,4675,0x1011012000111,[.raw 2 0x1d77fd5 29 0x53c0a3905362830142e012b052806200a1806160215040e3219013102]⟩,⟨2,15437,0x1011012001111,[.raw 2 0x1d77f55 25 0x193c1937323519344b30012b01260a21141f14166415013302]⟩,⟨2,58867,0x1011010200111,[.raw 2 0x1d77fd5 31 0x4b3a01963819304b2e032a022901962432223c1d01aa161e1503c217013102]⟩,⟨2,71040,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3733.length) := [(1514,0,0),(2261,0,1),(3079,0,2),(2712,0,3),(1904,0,4),(3356,0,5),(3909,0,6),(2925,0,7),(2537,0,8),(3137,0,9),(2150,0,10),(2167,0,11),(2776,0,12),(0x375d1d,0,34),(0x830968,0,36),(1971,1,1),(1722,1,2),(2949,1,3),(4183,1,4),(1484,1,5),(1135,1,6),(2426,1,7),(3206,1,8),(2310,1,9),(3853,1,10),(3796,1,11),(2865,1,12),(1723,2,2),(2993,2,3),(1515,2,4),(3854,2,5),(4567,2,6),(3146,2,7),(2291,2,8),(3095,2,9),(1811,2,10),(1540,2,11),(2159,2,12),(1337,3,3),(2712,3,4),(2765,3,5),(2706,3,6),(2723,3,7),(2758,3,8),(2702,3,9),(2706,3,10),(2735,3,11),(2740,3,12),(0x5c844,3,26),(0x12786c,3,28),(0xacffa,3,32),(0x2a8147,3,56),(2100,4,4),(1997,4,5),(1509,4,6),(3041,4,7),(3310,4,8),(2345,4,9),(3674,4,10),(2669,4,11),(2982,4,12),(1829,5,5),(3764,5,6),(2627,5,7),(2195,5,8),(2796,5,9),(2135,5,10),(2688,5,11),(3196,5,12),(1646,6,6),(2712,6,7),(2405,6,8),(3246,6,9),(2042,6,10),(3252,6,11),(2131,6,12),(1069,7,7),(2275,7,8),(2255,7,9),(2927,7,10),(3552,7,11),(4075,7,12),(1409,8,8),(2459,8,9),(3092,8,10),(3402,8,11),(3723,8,12),(1407,9,9),(2494,9,10),(3313,9,11),(3533,9,12),(1696,10,10),(2713,10,11),(3042,10,12),(704,11,11),(1973,11,12),(1084,11,43),(461,12,12),(0x5edb1,13,59),(0x4f88b,15,36),(10531,15,43),(0x25170,16,59),(1714,17,43),(18729,18,43),(0x20993,18,59),(0x34b8f,21,36),(0x188b1,22,34),(0x239a9,22,35),(0xff5ef,22,36),(0x899e2,23,36),(0x5f242,24,34),(0x55f60,24,36),(0x6a2be,24,49),(70193,24,51),(10922,25,43),(0x52f03,25,59),(0x946fa,26,36),(0x2b591,26,60),(0x269b3,27,36),(29133,30,43),(0x39750,32,34),(1420,32,43),(0x10cee7,33,34),(0x51f85,34,36),(0x244d35,34,40),(0xf1de8,34,48),(0x255e2b,34,53),(0x3e4eaf,34,56),(0x2cb977,34,62),(31036,35,35),(17315,35,43),(0x32ad3,35,62),(0xac59a,36,46),(0x5396cf,36,62),(1497,42,43),(6339,43,45),(24992,43,50),(9852,43,51),(54662,44,59),(0x472d96,45,46),(0x116a90,45,49),(0x29abe,45,51),(0x9300e,45,53),(0x1c2bc9,45,59),(0x24344,45,62),(0x5aaa3,46,59),(0x18adc8,46,60),(0x107b2f,48,59),(0xe299a,48,62),(0x130c23,49,59),(0x188735,49,60),(0x5b307,49,61),(0x157e86,49,62),(0x13b109,51,51),(0x860f8,51,55),(0x4856a,51,57),(0x3dd8a,53,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22993,![2,2,-1,0,1,-2,-1,0,-1,-1,-3,4,2]),(396,![16,-9,12,0,-3,0,-33,6,18,17,5,25,-40]),(130,![2,3,-5,0,3,11,7,20,14,3,11,-40,-39]),(631,![23,-38,38,0,-40,26,35,-4,-14,12,-27,-3,-7]),(79626,![4,2,-1,0,0,0,0,-2,0,0,0,2,-3]),(29113,![2,-2,2,0,-4,2,2,-3,1,1,2,-1,-2]),(1037,![13,-17,23,0,4,-8,-8,-29,-16,-16,4,40,35]),(241,![9,18,-17,0,-10,-28,-28,-13,29,29,3,40,-26])]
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
theorem conclusion : AffineWireTree.Solves t3733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3733

namespace W113Vega13.C04.N3734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x38f0968c8fa5a4418356,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x2bfb078da4d066e3a09bc,0x1011012000011,[.raw 2 0x1d77ff5 26 0x13002193d1e331931012b20200c1f0c1a0a180a120c11018715]⟩,⟨2,0x1beaedf9d89e167ba773c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x1aeb3f07e2c0f5350e40,0x1011012001011,[.raw 2 0x1d77f75 42 0x13002030403db3d04a63a01c83903db3807b633262b082a048820501c018c1b1e1901be171e1211ca1b]⟩,⟨2,0x47bb132d41e1f5abb010,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0xd9414a4a6dc2eaed732e,0x1001010200111,[.raw 2 0x1f77fd5 30 0x643d7d3b4b381930192d032b032a32220a191e160a1001c8170131020a04]⟩,⟨2,0x149a354a0efa5ada652ea,0x1001010201111,[.raw 2 0x1f77f55 33 0x2f73d03903b3235192d022b0c27641a0a190196160a10320305bc170133020a04]⟩,⟨2,0x5fff05b55a5c6b9d35e6,0x100102111100,[.raw 2 0x37df55f 26 0x193d1e331931012b20200c1f0c1a0a180a120c11018715013002]⟩,⟨2,0xd3e9c7be6a81d1abaa98,0x100101010120,[.raw 2 0x37ddddf 41 0x1c83c01e13904f13301e1313c2b012909260a2101aa1f501d01aa1801aa0d08b31901300222020306]⟩,⟨2,0x1904019e95ad07c44e9be,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x5c46cac41646558c3848,0x1011011000021,[.raw 2 0x1d75ffd 31 0x130020f3b1e323731142d032b32220a1f0e1d021c0e1a02180410080f551b]⟩,⟨2,0x8b5ca2a0c311ec05f4dc,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13802012c0224020306]⟩,⟨2,0x8ce57750bce213cd9dde,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x57656258725b23a282cc,0x100100111120,[.raw 2 0x37df55f 31 0xf3b1e323731142d032b32220a1f0e1d021c0e1a02180410080f551b013002]⟩,⟨2,0x96c04d34414033b60282,0x100101210001,[.raw 2 0x37dddfd 29 0x13b0133012e060535192f192d012b0220161602140210080f020d3c15]⟩,⟨2,0x53a1decd92e9928572a2,0x100101211001,[.raw 2 0x37ddd7d 37 0x13b0131012e0601963a0196387d3301963001962d062b01290a2078163c1401fa0a03c217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3734.length) := [(0x9b7267ce1f55fda028bc,13,13),(0x76ab4404b37d4e890c080,13,34),(0x164d3fd00fb931182fe1a,13,45),(0x3dca91c3540cf4ac7e63a,13,48),(0x40334c594e1fe83811466,13,53),(0x2b5b7c8cfc65c9fe5f31a,13,59),(0x5170e7047080d0b22c8e0,13,60),(0x7fcb00287ad7af2646aa,13,61),(0x7d81c558d23dc154ef04,14,45),(0x756d22bfdb5d04c6f6144,14,61),(0x97794a8b1024e98070f0,15,15),(0x9eb5908eb09a04f5958f4,15,36),(0x21d51c1d25b967b428e8,15,43),(0x1e100d26bc1c5bca8425a,15,53),(0xc85b393939767631fd78,16,22),(0x1eaeaf90d509898c93416,16,60),(0x3b8744b7a197a307a1d18,16,61),(0x18c3b15a3dc4b197e1f4,17,43),(0xabb1617d7762bebe5a8a,17,45),(0x2f3b04949b352d5966c9c,17,59),(0x8f40716fd3c46bb13f0,18,43),(0x339fbafec85982dc44c88,18,60),(0x705d7eb293ecf92489c2c,18,61),(0x4f5e09947e18e62df44c,19,43),(0x638420b733d7aee6691b2,19,45),(0xa9d0669fdcae4aea6e65e,19,59),(0x399719af6d23d63aa092,19,61),(0x108ab16456f49b9e0e6a6,21,48),(0x17a2f9efde03117fc9750,22,31),(0xa07c317653d3960730758,22,36),(0xc4a75a48b51eb3ab5cc,22,42),(0x131ce384c46e686851144,22,48),(0x46eb34453a84f0f28982,22,51),(0x21bb7f27aeb27d72b6074,22,61),(0x5073b6af2b8ce47a78a0,23,45),(0x10a68ada3c39265fbeab74,24,36),(0x1b3e5646c8f22263ab86,24,43),(0x7eea633b7db291ef143c,25,56),(0x667b4ffbc4aa64dccd054,26,34),(0x71cc7875916058fe05b98,26,36),(0x43e46cb4b6470c0371ec,26,43),(0x5a0314f8cecbbb23b1c40,26,45),(0x2032842c22a8e0ad36d60,26,53),(0xabc0d347be1591ef31db2,26,59),(0x1f8f2889f8bda1abae9c,27,36),(0x6aa48ca16a5f0fe21e70,27,48),(0xa6fe8eb9daef5577d1a8,27,49),(0x345bf18d8a6298ddcdde4,27,51),(0xf945abf32589dca9b324,27,59),(0xf57af102b561109430,28,43),(0x490dcc6631a60a9508506,28,49),(0x1f77f90f6798816d7835a,28,59),(0x12bbe0656b68b7b56aeb18,29,36),(0x162f7a509e9e4e982efc,29,43),(0x913a716fade16f7c407f4,29,61),(0x2a0a1c6cbaf228acd68f0,32,32),(0x3df6d8c0fc8ab47b42682,32,51),(0x62c44d28bd5dac8c64e4c,33,36),(0xcf0821cbfbe31b0f41e,33,43),(0x26eb8020d6a6196fdab5c,33,45),(0x1a2a7e235ee5c562350a,33,59),(0xa2236c1d0f144b0371b4,34,38),(0x386c949b3a34c57c80fe,34,41),(0x570c0ac686f6b58bce48,36,38),(0x91c625cb464faa38b5146,36,56),(0x8c7c721ffa09c32e859,38,43),(0x1a60724da6009e9868f02,38,45),(0x2d63d3a8983900503753,38,51),(0x20f7b9392d2376318e9ec,38,59),(0x2a57ceb2db29f35f864,39,43),(0x2372dd91228d275a30da,39,61),(0x30deae0c63db75b3bc3e,41,48),(0x502c5f94a0076d113f8e,43,49),(0x339a363a060b17737de72,48,56),(0x9cb1ff1015e3909c50fe9,49,54),(0x2ae1aa5c67f661852ccdd,58,60)]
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
theorem conclusion : AffineWireTree.Solves t3734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3734

namespace W113Vega13.C04.N3735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x38176,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x1b574,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,93636,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,30368,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,23987,0x1011012000011,[.raw 2 0x1d77ff5 23 0x13002193805331931012b0c200c1f021a0a1202113c13]⟩,⟨2,60169,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,4917,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0x1b2ac,0x100102111100,[.raw 2 0x37df55f 23 0x193805331931012b0c200c1f021a0a1202113c13013002]⟩,⟨2,22124,0x100102110100,[.raw 2 0x37df5df 32 0x283a28380f345033192e022b0f281a20061f0a1b0a1704120191190130020304]⟩,⟨2,40383,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13c013b012e020c080131020a04]⟩,⟨2,0x1ba07,0x1001010201110,[.raw 2 0x1f77f57 16 0x13c020c020306013b0133012e020a08]⟩,⟨2,54788,0x1001010201111,[.raw 2 0x1f77f55 16 0x13c013b012e020c02030a0133020a04]⟩,⟨2,59796,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0137013006012e020304]⟩,⟨2,18736,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,18253,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,6670,0x110101210000,[.raw 2 0x35dddff 16 0x133020a04013c013b012e020c02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3735.length) := [(22159,0,0),(44739,0,1),(44775,0,2),(44096,0,3),(43525,0,4),(44039,0,5),(43970,0,6),(44143,0,7),(44491,0,8),(44505,0,9),(43906,0,10),(44313,0,11),(43285,0,12),(0x1beee,0,31),(0x269be6,0,36),(0x995ce,0,45),(0x10d881,0,52),(22146,1,1),(43638,1,2),(44111,1,3),(45332,1,4),(43932,1,5),(43701,1,6),(44690,1,7),(44008,1,8),(44006,1,9),(43783,1,10),(44024,1,11),(44074,1,12),(22075,2,2),(44094,2,3),(44392,2,4),(44346,2,5),(44291,2,6),(43794,2,7),(44101,2,8),(44067,2,9),(44335,2,10),(43856,2,11),(44226,2,12),(22112,3,3),(44046,3,4),(44236,3,5),(44330,3,6),(44296,3,7),(44239,3,8),(44260,3,9),(44321,3,10),(44316,3,11),(44274,3,12),(0x5953b,3,15),(0x30c12,3,33),(22425,4,4),(43770,4,5),(43759,4,6),(44646,4,7),(43649,4,8),(43671,4,9),(43837,4,10),(44200,4,11),(44746,4,12),(0x28eddc,4,48),(0x66a67,4,59),(22187,5,5),(44537,5,6),(43923,5,7),(44206,5,8),(44238,5,9),(44507,5,10),(44204,5,11),(44463,5,12),(22347,6,6),(43747,6,7),(44195,6,8),(44213,6,9),(44624,6,10),(44181,6,11),(44739,6,12),(22454,7,7),(44266,7,8),(44265,7,9),(43805,7,10),(44630,7,11),(44054,7,12),(1437,7,43),(22332,8,8),(44725,8,9),(44149,8,10),(44517,8,11),(43552,8,12),(22348,9,9),(44147,9,10),(44523,9,11),(43511,9,12),(22295,10,10),(44183,10,11),(44775,10,12),(0x1cdbe,10,35),(0x7b5373,10,36),(0x3d3f6,10,48),(0x70cac,10,51),(0x2268f,10,60),(22136,11,11),(43710,11,12),(0x2c243,11,43),(0x21ea93,11,59),(22875,12,12),(0x6d59f,13,45),(10086,16,43),(0x26227,16,59),(3373,18,43),(2848,22,43),(64796,24,35),(0x6354c,24,36),(10122,24,43),(19423,25,43),(60325,25,45),(0xdceed,25,59),(0x1cf56,26,45),(0x4d2af,30,59),(0x57d37,31,46),(73021,31,49),(0x18d78,31,51),(0xa5f04,32,35),(0x60eb9,32,36),(79761,32,49),(0x34564,32,60),(0x5e60f,33,35),(0x1c13b7,33,36),(0x36eb3,33,59),(0x630d5d,34,36),(0x1265a6,34,46),(0x2f251f,34,53),(0x2b858d,34,56),(0x320ba,34,57),(69376,35,54),(0x2451a8,36,36),(0x1080a4,36,53),(0x19c4e1,36,56),(0x3de084,36,60),(37077,38,49),(3506,38,51),(1246,39,43),(11061,41,59),(20104,43,45),(29641,43,52),(4468,43,53),(6942,43,56),(33143,43,60),(0x1c3d81,45,46),(0x830f1,45,49),(0x8b02e,45,51),(0x83ad0,46,52),(0xf6041,48,48),(0x126dbe,48,56),(0x8ef60,48,60),(0xfc012,49,54),(0x3389f,51,52),(0x9d519,51,54),(0x2ad4d,51,59),(0x16994c,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(709,![4,-26,23,0,-40,17,23,-37,7,7,19,-9,-1]),(282,![6,7,-3,0,-15,-3,-10,-14,-1,-1,-11,40,23]),(62021,![2,0,0,0,-1,-1,-1,1,2,2,-1,1,-4]),(836,![20,1,-2,0,-15,-5,-10,7,19,19,-11,12,-40]),(13252,![2,-3,4,0,0,2,-4,3,-1,-1,2,1,1])]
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
theorem conclusion : AffineWireTree.Solves t3735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3735

namespace W113Vega13.C04.N3738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x533ed3bb9bed73cc6,0x1210010001111,[.raw 2 0x1df7f55 32 0x13d0264394b38323702933301c82d082b032a64220a1d501c3c18281203db19]⟩,⟨2,0x9730ea1bb93699d14,0x1110012000111,[.raw 2 0x15f7fd5 27 0xf3d053b0a3a05340f300a2e0a24042002190217020e1e17013702]⟩,⟨2,0x1e949c1dfe9acb6a,0x1110020001111,[.raw 2 0x15fff55 12 0x13d0201380137012c022408]⟩,⟨2,0xa16f3859861796830,0x2110010001111,[.raw 2 0x35f7f55 10 0x13d02013a0137013006]⟩,⟨2,0x1b4929b9bc3f4d6b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x404867615bb8a3a92,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,0x1e7ea336fe980289c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x5e62ec56bfe48ce8,0x110012000110,[.raw 2 0x35f7fd7 10 0x13b0201320130012806]⟩,⟨2,0x2fe3826ea128b3eac,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x69f518b6d76fe07c,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13802012c0224020306]⟩,⟨2,0x8e4e8e9312effeea6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x55fbcb2e210d5c87c,0x1011010200110,[.raw 2 0x1d77fd7 32 0x4b3c323b4b3819331930192d032b022a012928160a1001af17013d0133012806]⟩,⟨2,0x2cdf96c9fb992f1a,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13702013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3738.length) := [(0x4c80d66eefbf1e5c,0,16),(0x30981b2e08f97b2f8c,0,25),(0x38e575a5e592c7752,0,41),(0x834741e1edd867a46c,0,45),(0x144fd95faeb9e8bcdc,0,49),(0x64ff789d06c2a34ab0,4,60),(0x3654dc243adf61272c,10,45),(0x8e4aaa5add640d28,13,43),(0x81806cf5decedb738,13,61),(0x977e0c0c715984730,15,34),(0x424740d277a1da5e20,15,36),(0x25de89cddf11063adc,18,51),(0x733c832c6335b7b72,21,61),(0xfa5fba09d2d37d18,22,24),(0x11e0c1429f2491e538,22,31),(0x4119a7f0ce2d125798,22,34),(0x4f1ebc205bdcc64e2c,22,36),(0x27e64219c2035c74,22,39),(0xb9ed829cc307bc7c8,22,45),(0x8e5b2384add5e8f7a,22,51),(0x1071783500feddd5b4,22,52),(0x257e4b9df82dee6b98,23,36),(0x90b0ae75eae7f5c2,23,43),(0x7ade157c12e36cca6,23,48),(0xb39c3cc85c70bc4e,23,51),(0x157192379fde9d23c,24,43),(0x25dfc7dcefa2f046aa,24,48),(0x3aa59dbcda6fff94,25,43),(0x288d72a67e263c4e98,25,48),(0x66f2d98c176647c7e,25,61),(0xa7aed6086f328b214,26,35),(0xad5661ff45a02909a,26,48),(0xeb3c092fc14c4045c,26,56),(0x175cc6305dd86b0030,26,60),(0x18889150b9e896897e,26,61),(0x2f3c6e711817a3258,28,45),(0x48e4a0d9d611ba6640,29,34),(0x297149ae0b061f88,29,43),(0x3a70cc9aee8e9b98,31,31),(0x288e6a181374a7bfc8,32,34),(0x4beca5d335b0e39a8,32,36),(0x1ca1b64f10a8b470b8,32,45),(0x278691f976e1deaaa8,32,55),(0x36386466388931dd6e,32,61),(0x3fd3abb198d35031b0,33,36),(0x7e49df26c079ba466,33,61),(0x1945049844810558f0,34,46),(0x29d953eaf251f838d0,34,56),(0x78402f9bf6c8ce354,34,59),(0x6659d0ce02902082b6,35,56),(0xa94500e2e9e5d58044,36,36),(0x172956a528bffc544e,36,46),(0x134871036d651591656,36,56),(0x36def2f08f8745ce,38,43),(0xe9030d26e9d7f68,39,43),(0x77b5cc1449a3e9ed3c,40,51),(0x370b807ec7ce27af,41,43),(0x438e4aca895a35a4,43,43),(0x54cc83f0555d49b9,43,45),(0x1607f337aa55508cd,43,47),(0x6c133acaecc207a1a,43,51),(0x150a23e7cd3edba75,43,57),(0xcef1193b577c92c96,45,60),(0x9ba1d76110ed4fd845,46,59),(0x6d2b4b84d3f934fce3,46,60),(0xbdc7db9c1d4cbabf,48,57),(0x26e855b6a2cb8f9bc3,49,56),(0x2ccacdc42ca080d904,49,57),(0xd1e6afb245cb81160,52,52),(0x2c423ad02f6d7c1cc9,52,61),(0x1958179c786157f7fc,53,53),(0x278a05314cfc2d0dfd,53,56),(0x2b3b8ec450f4639067,53,60),(0xdaa2504f5428ae774,55,56),(0x40000b129e45a7350f,55,60),(0x26373499ff5bd89367,56,61),(0x24e01be70cec40f127,58,61),(0x60d93d1c9e58f9be8,59,60),(0xfec58c48e996cab2e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3738

namespace W113Vega13.C04.N3741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x63dc256d6e8d9a546,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0xa798231889bb58836,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0x1effa5737e17b42106,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x434d5e6df54af85546,0x101001020011,[.raw 2 0x377dff5 10 0x13f0201350224020a06]⟩,⟨2,0xddfe9c75618ab1d2e,0x101001010021,[.raw 2 0x377ddfd 27 0x13f02053c0f311430012b2824021e0217081606140210080f2d17]⟩,⟨2,0x189c052c1e906df590,0x110012000110,[.raw 2 0x35f7fd7 10 0x13b0201320130012806]⟩,⟨2,0x347cb7cb10c1c26c4,0x1110012001110,[.raw 2 0x15f7f57 12 0x13e013b013506013d020004]⟩,⟨2,0x2be218f69df139764,0x110101020011,[.raw 2 0x35ddff5 10 0x13f0224020a06013502]⟩,⟨2,0x5310993042583f370,0x110012001110,[.raw 2 0x35f7f57 12 0x13b020304013a0130012806]⟩,⟨2,0x57afc2fe1a55b2fbc,0x110012001111,[.raw 2 0x35f7f55 15 0x12e020304013d013a0130012f0209]⟩,⟨2,0x121224926b398c7034,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x3fc4178935651ee8e,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1350224020006012d02]⟩,⟨2,0x853e9fb487bdab988,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13d020004013e013b0135022208]⟩,⟨2,0x3d12531a2daf18e18,0x1011010200110,[.raw 2 0x1d77fd7 30 0x4b3c323b4b3819331930192d032b022a012928160a1001af170131020004]⟩,⟨2,0x4739dc9d7e258733e,0x1011010200111,[.raw 2 0x1d77fd5 31 0x4b3a01963819304b2e032a022901962432223c1d01aa161e1503c217013102]⟩,⟨2,0x1634811c191a493240,0x1011010201110,[.raw 2 0x1d77f57 38 0x7d3e06873c01fa3b06873501fa2d1a2b152701a01e321904ba1632106e0d1198190133020004]⟩,⟨2,0x62d5f870e341a091e,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13b01320130022208012802]⟩,⟨2,0x94da4e88fe4d70dd6,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x38b8016306daaa234,0x100101210001,[.raw 2 0x37dddfd 38 0x1330200047d3e06873c01fa3b06873501fa2d1a2b152701a01e321904ba1632106e0d119819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3741.length) := [(0x1aefea85329e0d3978,0,15),(0x9351e02413ef1e4b4,0,38),(0x806f3def9563afa7c,0,42),(0x3a30adc6ca114f8ae8,3,29),(0x19735bf62c4559c9b4,3,31),(0x31a9b21115b7df058,3,39),(0x7a8a69bbee30f47f8,3,42),(0x341838912b75b17fe0,18,51),(0x2294002eb68135794,22,32),(0x52082fc9e6e63d970,22,35),(0x3ad36cd28e0ff0b366,22,40),(0x14704e4c8f0f7e384,22,46),(0xaf4c43cc79fab13782,22,48),(0x1aa6114e61ed674a66,22,61),(0x154bd849b2c73560a4,23,63),(0x38d0c41e6eaacb316c,24,36),(0x614d076c4b4f9cfc8,24,43),(0x79612ab8a6fb013e6,24,51),(0x98ec46072b6d4158,24,63),(0xeef26f280d7e90a38,26,34),(0x36a7825038ca5090c,26,63),(0xa45836588362af35b8,27,36),(0x4db7593bf29f39ca5c,28,36),(0x40e0801564cb031f4c,29,34),(0x170997f99db396fde4,31,32),(0x1a66936e6bd1b667b8,31,34),(0x2338fecafb08955b2,31,43),(0x5ef72d9961fcb8026,31,46),(0x2afda2d52447cd84ce,31,59),(0x130d7a06f061a86c66,32,62),(0x1de400f5c984624008,33,34),(0x280345081a0317f42c,34,40),(0x3451ebc1c5d003b29e,34,43),(0xf860939e592c796132,34,51),(0x928f58bc3c18249ea2,35,45),(0x349b0c30dad96c6d4c,35,52),(0x1ca4f2f16a3faf9278,35,57),(0x632068f69fe909a076,35,62),(0xfd58f35a3d73071c,36,43),(0x9543bcefb7db371f7c,36,45),(0x12b2217fc598643a4da,36,52),(0xd5eb3eaa7b83c85998,36,63),(0x7ecbc68c512fcfa,43,43),(0xad42a5d67d9af3175,43,44),(0xfe1c328aa3b5fcea7,43,45),(0x148b1a828aadc9bbd3,43,52),(0x317ab4f6d9fe95238,43,57),(0x84bef3143e8139fa7,43,61),(0xdcc7312ad130bde5a,43,62),(0x4327ac76c3e2800500,45,60),(0xd3c84861afbc167977,48,48),(0x65f9ed017890114435,48,52),(0x5c18838760d0fa9d20,48,55),(0x2b156cc71a26917585,48,60),(0x81f7324de4b0f762d0,48,61),(0x1611e7ae30ab0a1ade4,48,63),(0x3a312cde37c858b6cf,49,52),(0xd944dc35db5158026b,49,57),(0x1fc9f38bfcdb60c043,49,62),(0x61b91058a467c0ef10,50,62),(0x4e918ebeb5a08bf217,51,57),(0x117525df96a092240e,51,60),(0x1992d80a71f415dceb,53,62),(0x33d35f4dc8d4e4f033,55,55),(0x1e47f1c18388401d46,57,58),(0x43e391752b68f9d924,57,62),(0x190747fc38c662d785,58,58),(0xd3d12a8b9219b90bc0,59,59),(0x3b1b51a33a48b74d41,59,60),(0xc39ca79c46465b24e,60,62),(0xd109836f258257fd80,61,61),(0x9e3f3b7b166992706b,62,63),(0x12bce61469d2d749d58,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3741

namespace W113Vega13.C04.N3743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc3bf30a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x34725a9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2eca4ff,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x6bd9203,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x37783ff,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x8db52ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x5cd9f38,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13e0138012e06013702]⟩,⟨2,0x2c69716,0x1110012001111,[.raw 2 0x15f7f55 10 0x13e0135012e06013d02]⟩,⟨2,0xe06e0c,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0x642c468,0x101001210011,[.raw 2 0x377ddf5 25 0x2d332d2c022b50230e1d041c121a02131012020d5a15013f02]⟩,⟨2,0x6633aa0,0x1011010200111,[.raw 2 0x1d77fd5 35 0x4b3f4b3a01963819304b2e032b032a052932223c1d01aa161e15019600048d1b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3743.length) := [(32685,0,0),(65708,0,1),(65716,0,2),(65616,0,3),(65773,0,4),(65428,0,5),(65434,0,6),(65348,0,7),(65453,0,8),(65457,0,9),(65233,0,10),(65345,0,11),(65432,0,12),(0x525b98810,0,34),(0x1cf7c0ae4,0,36),(0x65850483,0,44),(0x1a1c8463c,0,45),(0x1e0cdb61d,0,48),(0xe75fe8f3,0,57),(0x55fe91dc,0,62),(0xc31c1c7a,0,64),(33650,1,1),(65102,1,2),(64780,1,3),(64131,1,4),(65243,1,5),(65355,1,6),(66540,1,7),(66072,1,8),(64624,1,9),(67759,1,10),(66125,1,11),(64724,1,12),(33309,2,2),(64832,2,3),(65217,2,4),(66026,2,5),(66102,2,6),(64624,2,7),(65211,2,8),(67079,2,9),(63343,2,10),(64865,2,11),(66596,2,12),(32969,3,3),(65969,3,4),(65641,3,5),(65620,3,6),(65636,3,7),(65631,3,8),(65626,3,9),(65646,3,10),(65652,3,11),(65648,3,12),(0x30f650ef,3,26),(0x588193aa,3,40),(0x412e4bb,3,42),(0xa28359fd,3,46),(0x1397c530,3,54),(0x145c7790,3,56),(0x10c0e4e1,3,57),(33091,4,4),(65700,4,5),(65700,4,6),(66755,4,7),(65437,4,8),(64621,4,9),(66240,4,10),(66144,4,11),(65641,4,12),(32736,5,5),(65448,5,6),(65420,5,7),(65046,5,8),(65315,5,9),(65357,5,10),(65897,5,11),(65648,5,12),(32730,6,6),(65382,6,7),(65048,6,8),(65303,6,9),(65323,6,10),(65911,6,11),(65626,6,12),(32526,7,7),(65980,7,8),(66146,7,9),(64093,7,10),(63487,7,11),(65664,7,12),(0x863a6e8,7,43),(33472,8,8),(65077,8,9),(65965,8,10),(64609,8,11),(64748,8,12),(32140,9,9),(66889,9,10),(67375,9,11),(65122,9,12),(32363,10,10),(63886,10,11),(65373,10,12),(32334,11,11),(65973,11,12),(32816,12,12),(0x67f366,15,43),(0xba6d6e,16,43),(0xe2e391,18,43),(0x22d3f4,22,43),(0x226f9313,23,34),(0x4c90e9,23,64),(0x6d8f44d0,24,34),(0x1621ce2f,24,64),(0x1ad48b8e,26,34),(0x7e548f,26,43),(0xd8c9010,26,64),(0x10627f05,28,36),(0x26ba444,28,48),(0x150fe7f5,28,49),(0xba6f9d2,29,51),(0x1341c27,31,43),(0x54cc601b,32,34),(0xa65136f,32,36),(0x262cd3,32,48),(0xe32270c,32,62),(0x1ad6226,32,63),(0x10bfa3ee,33,34),(0x13ac16f8,33,36),(0x16bbc117d,34,36),(0x259e9d47,34,40),(0x4839c77,34,43),(0x2b74895b,34,49),(0xf105c321,34,56),(0xcdeb2a1,34,58),(0x26302ab7,34,64),(0xf38c32a,35,35),(0x203f3b83,35,45),(0x4e9939da,35,48),(0x512ba12e,35,52),(0x12a40ef,36,43),(0x4e506535,36,53),(0xa022770a,36,56),(0xd1bf63dd,36,64),(0x47e9d4,42,43),(0x12af4c9,43,46),(0x2a0f508,43,57),(0x11fc2eb,43,58),(0x1bfa2b53,44,44),(0x6a84325,45,51),(0x3bfb032d,45,63),(0x8ebd7365,48,56),(0x1efb8b6c,48,64),(0x67190ef2,49,57),(0x11c3c68a,51,51),(0x1a0819a8,51,60),(0x19463f99,51,61),(0x1119331,51,62),(0x16a21a79,52,64),(0x3fe7d3ca,53,64),(0x6b467bc,60,63),(0x3be97e4,61,62),(0xbac7937,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(99899,![0,20,-17,0,40,-3,-3,37,-9,-34,-1,-21,6]),(0x15ad0c,![0,3,-7,0,-15,5,5,8,30,0,29,-36,-40]),(0x1508e8,![2,-20,29,0,-17,-5,-5,30,-6,-38,40,40,-8]),(0x1a83d7,![2,-40,38,0,6,2,2,17,23,-6,-35,-23,4]),(0x6a574b9,![0,1,-1,0,2,1,1,2,-1,-3,-1,-4,3]),(0x74c83,![0,26,-28,0,-7,-8,-8,11,40,-5,24,-28,-26]),(0xebce2,![0,23,-26,0,21,-3,-3,-40,-13,31,-4,-13,14])]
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
theorem conclusion : AffineWireTree.Solves t3743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3743

namespace W113Vega13.C04.N3744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,25669,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x34a16,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,27753,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,16260,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0x1c4a2,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,56395,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,50267,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,12191,0x1000120110101,[.raw 2 0x1fdf5dd 12 0x1380224020006012d020304]⟩,⟨2,65578,0x101201010011,[.raw 2 0x377ddf5 29 0x2340053e41392331052d142c012b3224041f1c1d101a28036419013f02]⟩,⟨2,54579,0x110012000110,[.raw 2 0x35f7fd7 31 0x13b020f3f1e3e193c2d390f350a30022b2d283c230420141702121400691b]⟩,⟨2,21783,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,27023,0x110012001110,[.raw 2 0x35f7f57 12 0x13b020304013a0130012806]⟩,⟨2,74932,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13e0138012e06013702]⟩,⟨2,67758,0x1001010200110,[.raw 2 0x1f77fd7 16 0x140013e013806013c0131012e020008]⟩,⟨2,0x291ad,0x1001010201110,[.raw 2 0x1f77f57 16 0x140013e013506013c0133012e020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3744.length) := [(8666,0,0),(17248,0,1),(17199,0,2),(17296,0,3),(17344,0,4),(17300,0,5),(17333,0,6),(17314,0,7),(17350,0,8),(17317,0,9),(17325,0,10),(17338,0,11),(17342,0,12),(0x320e7,0,25),(0x20ed50,0,34),(0x311a97,0,36),(4632,0,41),(0x3a8e14,0,44),(0x2a5ce8,0,51),(0x1c470f,0,62),(0x88ae6,0,64),(8768,1,1),(16960,1,2),(17318,1,3),(16596,1,4),(17388,1,5),(18091,1,6),(16110,1,7),(17134,1,8),(18472,1,9),(16950,1,10),(17049,1,11),(16962,1,12),(9160,2,2),(17324,2,3),(17920,2,4),(17213,2,5),(16490,2,6),(18554,2,7),(16927,2,8),(15773,2,9),(17810,2,10),(18101,2,11),(17976,2,12),(8655,3,3),(17271,3,4),(17280,3,5),(17307,3,6),(17289,3,7),(17274,3,8),(17268,3,9),(17314,3,10),(17309,3,11),(17303,3,12),(91025,3,23),(0x17faec,3,48),(0x23ef9,3,63),(8490,4,4),(17957,4,5),(18216,4,6),(15990,4,7),(16221,4,8),(17031,4,9),(17700,4,10),(17049,4,11),(18456,4,12),(8816,5,5),(16685,5,6),(17896,5,7),(17730,5,8),(16681,5,9),(17454,5,10),(16137,5,11),(17410,5,12),(8517,6,6),(17479,6,7),(17157,6,8),(17784,6,9),(16843,6,10),(17670,6,11),(17523,6,12),(8776,7,7),(17668,7,8),(16440,7,9),(18030,7,10),(17465,7,11),(16862,7,12),(0x21851,7,43),(9505,8,8),(17743,8,9),(17331,8,10),(15954,8,11),(15480,8,12),(9682,9,9),(16347,9,10),(17182,9,11),(16222,9,12),(8836,10,10),(17327,10,11),(17700,10,12),(10471,11,11),(17981,11,12),(0x2de2d,11,43),(9844,12,12),(0x255c2,13,64),(0xd3d1d,24,34),(0xd671c,24,36),(0x47adb,26,48),(0x2ba60,26,57),(42324,29,51),(0x9e617,32,36),(0xc92ab,33,34),(0x64dd0,33,62),(0x1e91c,33,63),(77725,33,64),(52047,34,40),(5223,34,43),(0xf24c9,34,48),(0x246343,34,53),(0x683f9,34,56),(0x1a16b9,34,57),(0x128213,34,60),(0x10a015,34,63),(0xcbab3,35,63),(0x1c531c,35,64),(67562,36,43),(0x16f08e,36,50),(0x2093de,36,56),(79626,36,57),(0x1bd63e,36,60),(0xc1edd,36,63),(0x2019ca,36,64),(82470,40,48),(0x1ca65,40,51),(36540,43,48),(6164,43,51),(14541,43,56),(67597,43,57),(76312,43,62),(10504,43,63),(0x2ad5e,43,64),(0x1c752a,44,51),(0x2f962,46,46),(0x88416,46,62),(0xf387f,46,63),(0x1d7c96,48,48),(0xf5307,48,53),(0xc47f6,48,60),(0x53613,48,64),(0x1f100,49,57),(0xb2bdf,49,60),(0x5b5d3,49,62),(0x28b4e,49,63),(0x727a8,49,64),(0xdfea5,51,57),(0xc18fd,51,60),(0x5584e,51,61),(0x5ddd8,53,62),(0x6f384,57,60),(0xd0161,58,62),(0x3effd,59,59),(0x32727,59,63),(0x100757,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(756,![0,26,-19,0,40,-19,-30,35,8,-5,-10,3,2]),(710,![0,14,-26,0,-15,4,1,-6,34,31,-12,-38,-40]),(1652,![0,9,-11,0,25,13,6,-24,-18,1,-2,-40,31]),(612,![0,23,-21,0,1,-25,19,-27,-23,40,-20,38,4])]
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
theorem conclusion : AffineWireTree.Solves t3744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3744

namespace W113Vega13.C04.N3745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30f03c1,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0xcb4ad2c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x71436b0,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0x195ae70,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xae42c7d,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x681022d,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,0x91fa690,0x1001010200111,[.raw 2 0x1f77fd5 20 0x13e013401300224022202030c013c0131012e06]⟩,⟨2,0x5be8b0f,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x1048428,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013d02]⟩,⟨2,0x1e54f81,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3745.length) := [(0x3b811,0,0),(0x76fcf,0,1),(0x76c16,0,2),(0x2c49a697,0,3),(0x77029,0,4),(0x76e75,0,5),(0x76eb2,0,6),(0x76d3e,0,7),(0x77080,0,8),(0x770ac,0,9),(0x76a1d,0,10),(0x76e07,0,11),(0x76aa6,0,12),(0x228533c,0,24),(0x384b7b8c8,0,34),(0x26dd62ff6,0,36),(0xe249ca,0,43),(0x12eebb5cf,0,45),(0x2281b704c,0,48),(0xeb7b123,0,49),(0x4180358,0,52),(0x19b304f,0,55),(0xee9b158a,0,57),(0x3b6e1,1,1),(0x76cef,1,2),(0x76fa7,1,3),(0x76e6c,1,4),(0x76e44,1,5),(0x76f31,1,6),(0x76c49,1,7),(0x76f51,1,8),(0x76f07,1,9),(0x76e5e,1,10),(0x76ecc,1,11),(0x76adb,1,12),(0x3b731,2,2),(0x76fb4,2,3),(0x76fbf,2,4),(0x76ccf,2,5),(0x76e18,2,6),(0x76fac,2,7),(0x76d96,2,8),(0x76d12,2,9),(0x76ff3,2,10),(0x76e07,2,11),(0x77086,2,12),(0x3b6ec,3,3),(0x76dd3,3,4),(0x76e50,3,5),(0x76e18,3,6),(0x76e54,3,7),(0x76e2c,3,8),(0x76e31,3,9),(0x76e1e,3,10),(0x76e21,3,11),(0x76e4a,3,12),(0x596e4d53,3,22),(0x2053a74c,3,26),(0x1971c517,3,28),(0x2417761d,3,46),(0xb06a53a5,3,54),(0x83687357,3,56),(0x213f3811,3,62),(0x3b72c,4,4),(0x77040,4,5),(0x76f97,4,6),(0x769f3,4,7),(0x76ef9,4,8),(0x76f1b,4,9),(0x76b92,4,10),(0x76e56,4,11),(0x76c11,4,12),(0x3b72d,5,5),(0x76e91,5,6),(0x76ee5,5,7),(0x76eea,5,8),(0x76f0e,5,9),(0x76c8e,5,10),(0x76f62,5,11),(0x76dcd,5,12),(0x3b6ec,6,6),(0x76ea8,6,7),(0x76e2c,6,8),(0x76e20,6,9),(0x76cb9,6,10),(0x76f13,6,11),(0x76f3c,6,12),(0x3b9a8,7,7),(0x76e60,7,8),(0x76e7e,7,9),(0x772a7,7,10),(0x76a2b,7,11),(0x7721e,7,12),(0x3b74c,8,8),(0x76eaf,8,9),(0x76c77,8,10),(0x76ee0,8,11),(0x76e62,8,12),(0x3b769,9,9),(0x76cb9,9,10),(0x76efe,9,11),(0x76e84,9,12),(0x3bba1,10,10),(0x76f64,10,11),(0x77245,10,12),(0x7d0f025c,10,36),(0x3b812,11,11),(0x76d15,11,12),(0x3b79b,12,12),(51804,13,43),(0x1f338f75,13,48),(0x15c27d9,14,43),(0x3ee51700,15,36),(0xe36380,16,43),(0x7f55840d,22,36),(0xd2a644,23,43),(0x22b50efd,24,36),(0x2f09cc,24,43),(0x8aa0fb,25,43),(0x2684d774,26,36),(66885,26,43),(0x324ca443,29,36),(0xded99e3,29,45),(0x1c55ba70,31,51),(0x197e203c,32,34),(0x17319de8,33,34),(0x69bbf18,33,45),(0x1ac9739b,34,36),(0xe111a27,34,40),(0x876773f,34,43),(0x283a6416,34,49),(0x29cb9718,34,50),(0xfea75ebc,34,53),(0x43b174b7,34,57),(0xf8f2d6e0,34,60),(0x10725dcf3,34,62),(0x69597dd9,35,48),(0x2a60d6d4,35,57),(0x1e989bb8,35,60),(0x29973e0,36,41),(0x14fe42e9,36,58),(0x71f6de44,36,60),(0x296de5,42,43),(0x50cbdf,43,44),(0x30efbef,43,48),(0x83ebe0,43,56),(0x26aa442,45,46),(0x266cb748,48,48),(0x26e0b00d,48,53),(0x16f508c8,48,56),(0xc5c3b99c,48,60),(0x9ab9c19c,48,62),(0x48d7f54,49,57),(0xa79759cb,49,60),(0x15390132,51,57),(0x27de9af9,51,61),(0x261bcba0,52,60),(0xddce3ff,52,62),(0xc120edf,56,60),(0x25ca0ce4,57,62),(0x4be35742,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa90a9,![2,-23,17,0,-40,19,20,-18,8,8,19,-14,-22]),(0xbb66f,![35,18,-20,0,-2,6,4,-4,17,17,-40,-7,-35]),(0x15fa8d,![11,-3,8,0,-7,-9,-5,27,-10,-10,13,40,-32]),(0x70262,![21,22,-21,0,40,-19,-18,7,12,12,-20,-9,-19]),(0xb1cb3,![11,-13,12,0,6,12,2,8,-3,-3,-40,-33,39]),(0x476e4b2,![2,1,1,0,0,-2,-2,-2,0,0,1,3,4]),(0xb4b6a,![25,9,5,0,1,-16,-18,-21,1,1,11,29,40]),(0x321e3,![17,21,-16,0,23,2,-4,-7,-8,-8,-25,-13,40]),(0x16f355,![22,-3,9,0,-4,15,-2,-5,-11,-11,-14,-9,40]),(0x12ea3e,![11,4,-8,0,26,8,5,-40,3,3,-34,18,-15])]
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
theorem conclusion : AffineWireTree.Solves t3745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3745

namespace W113Vega13.C04.N3747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,55270,0x1011010200111,[.raw 2 0x1d77fd5 31 0x4b3a01963819304b2e032a022901962432223c1d01aa161e1503c217013102]⟩,⟨2,0x19cdc,0x101001021011,[.raw 2 0x377df75 10 0x13d0201380224020a06]⟩,⟨2,95503,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1963a0196387d3301963001962d062b01290a2078163c1401fa0a03c2170131020004]⟩,⟨2,0x2fdde,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x1affe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,56926,0x101001011021,[.raw 2 0x377dd7d 36 0x13d024b3b4b3a64387d3301e130062b012a04d82401c82228165014140f01c80a03a91b]⟩,⟨2,42246,0x100102111100,[.raw 2 0x37df55f 26 0x193c1e331931012b20200c1f0c1a0a180a120c11018715013002]⟩,⟨2,0x1dd19,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1e749,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1963c0196397d337d30062b012a02ac220a193c18781602c5150131020a04]⟩,⟨2,16122,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,7023,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,67683,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320130012e06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3747.length) := [(4399,0,0),(10058,0,1),(9730,0,2),(9351,0,3),(10353,0,4),(9788,0,5),(9861,0,6),(9234,0,7),(9923,0,8),(10211,0,9),(9596,0,10),(9286,0,11),(10188,0,12),(0x7c42b6,0,34),(0x3c8014,0,36),(0x374ff5,0,45),(0x24aae,0,57),(0xf33e3,0,60),(0x11c8af,0,61),(4792,1,1),(9910,1,2),(9755,1,3),(9787,1,4),(9962,1,5),(9841,1,6),(9724,1,7),(9807,1,8),(9783,1,9),(9884,1,10),(9600,1,11),(9776,1,12),(4797,2,2),(9693,2,3),(10421,2,4),(9651,2,5),(9550,2,6),(9770,2,7),(9793,2,8),(9853,2,9),(9782,2,10),(9536,2,11),(9980,2,12),(4781,3,3),(9969,3,4),(9901,3,5),(10016,3,6),(9561,3,7),(9909,3,8),(10141,3,9),(9841,3,10),(9567,3,11),(10027,3,12),(0x62a3a,3,13),(0x5d289,3,24),(0x421eb,3,29),(0x5b41bd,3,34),(0x25450,3,60),(0xeb912,3,61),(4465,4,4),(10058,4,5),(10089,4,6),(9939,4,7),(9747,4,8),(9613,4,9),(9951,4,10),(10055,4,11),(9441,4,12),(0x1cbb1e,4,34),(4828,5,5),(9716,5,6),(10017,5,7),(9838,5,8),(9830,5,9),(9804,5,10),(9998,5,11),(9947,5,12),(4856,6,6),(10094,6,7),(9866,6,8),(9830,6,9),(9851,6,10),(10045,6,11),(9922,6,12),(4648,7,7),(9973,7,8),(10169,7,9),(9670,7,10),(9496,7,11),(10140,7,12),(4922,8,8),(9821,8,9),(9879,8,10),(10018,8,11),(9793,8,12),(4815,9,9),(9967,9,10),(10206,9,11),(9579,9,12),(0x4671d,9,48),(4830,10,10),(9766,10,11),(10060,10,12),(0xff2ec,10,60),(4781,11,11),(10162,11,12),(4683,12,12),(0x171855,12,60),(0x37b39,14,48),(0x867da,15,36),(89132,15,60),(4943,16,43),(11369,18,43),(12581,19,43),(29728,20,43),(0x218143,22,36),(0x102433,22,48),(0x73d49,22,56),(0x2a4db,22,58),(81297,22,61),(0xd6009,24,34),(0x44c7c,24,36),(0x1b08e,24,55),(0x2a33a,24,61),(0x88732,26,48),(0xc7f00,27,36),(12270,27,48),(34866,28,45),(25045,29,45),(0xb1622,29,48),(0x1d07b5,34,34),(0x7f900,34,36),(0x1e5cb5,34,40),(0x2304f,34,43),(0x1cd952,34,53),(0xfe35a,34,54),(0x1f5f90,34,57),(12163,36,43),(0xddc77,36,44),(0x273461,36,54),(0x195748,36,56),(0x2365b3,36,57),(118,39,43),(0xe83d4,40,48),(0x8bea1,40,57),(25757,42,51),(37745,43,44),(11185,43,45),(2384,43,48),(3416,43,52),(80717,43,60),(23665,43,61),(0xd8757,44,45),(0x7390c,44,61),(0x4697b,45,51),(87274,46,60),(86183,48,48),(29297,48,52),(0x165d13,48,56),(0xf0709,48,57),(0x3fe4d,51,55),(0x9eecc,51,57),(30864,53,57),(0xc50e8,54,60),(0x4dd22,55,55),(0xf8a8b,56,57),(0x18b832,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(544,![2,26,-20,15,40,-30,-32,27,-6,-9,-4,16,5]),(0x1b7c7,![1,0,-1,0,0,0,0,2,2,2,-4,-3,-3]),(1582,![21,-1,11,20,-6,-6,0,-12,2,6,-31,3,40]),(766,![40,-2,14,20,-28,2,-1,24,-6,-20,9,24,-23])]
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
theorem conclusion : AffineWireTree.Solves t3747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3747

namespace W113Vega13.C04.N3748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x68bb26a7c586e5a8dbc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x7196f6166f22f7f5f41c,0x101201010011,[.raw 2 0x377ddf5 33 0x233c3c391431232d032b1e2450222a1d061a06181017041250037d1b013d020304]⟩,⟨2,0x2ed1918a81f3dfb1df84,0x1010210101100,[.raw 2 0x1df775f 33 0x13d020304233c3c391431232d032b1e2450222a1d061a06181017041250037d1b]⟩,⟨2,0x7594554407d3ec4744cc,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x179b9a15dee3d763e65e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1039bb0554a62d5bb5bc,0x2011011001011,[.raw 2 0x3d75f75 8 0x130020304013a02]⟩,⟨2,0x1309770999030b4c11d6,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013a02]⟩,⟨2,0x36044416b476516f3310,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x310309e5dff7230d98,0x100102111100,[.raw 2 0x37df55f 26 0x193c1e331931012b20200c1f0c1a0a180a120c11018715013002]⟩,⟨2,0x2b8310d1b0ef7c068260,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1320130012e022208013702]⟩,⟨2,0x5913d5e65bf72ad3b9f8,0x1001010200111,[.raw 2 0x1f77fd5 39 0x7d3d03a93c01af3901fa3402f7300c2b022a7d280ac622461901aa18018c160881190131020a04]⟩,⟨2,0xb79a8a9a0a9f5bafde4,0x1011010200110,[.raw 2 0x1d77fd7 41 0x4a63d02c53a02c53802c52f058a2d1a2b062902de2328205a1d03ae165a146e0d0bf51b0131020004]⟩,⟨2,0xaa199c8ab5088cbcb4e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xbafdbedf37fefad664,0x110012001111,[.raw 2 0x35f7f55 12 0x12e020304013a0137013006]⟩,⟨2,0x1d62774a3142d1a6a7ee,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320130012e06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3748.length) := [(0x62bb5e1976d2a4457198,0,24),(0x7ee29da6e31f5c0255d0,0,26),(0x12815849ed0c6e426aeea8,0,34),(0x10d73f2ef7d7c346786fe8,0,36),(0x7bd14c1cb2f4626357454,0,45),(0xfb6befdc03eb707d96f76,0,48),(0x705dcdb77eb270c861de2,0,57),(0x16e2130bde616de34e360,3,13),(0x1e14f6456317ba7c31f54,3,14),(0x191731cda097ef01bb898,3,26),(0x2533ec815d8631c1a9b8,3,33),(0x183708e4019b913f4dcc,3,42),(0x1198ecaac967cee2d9fd4,3,54),(0x15305c7cbf58682ef13d4,3,57),(0x1f258db68da385d2aaf52,11,60),(0x3d4ad29f8897312ca1e6,13,60),(0xabe85a6f891e470dc558,15,36),(0x80b529a98ea0b8b82234,15,61),(0x4a31e1c6341dd3f8950,16,43),(0x7c6adc8bfbcb7da38704,16,60),(0xb0e45530b0445793ba4,18,43),(0x706f707a0ab19197f5b4,18,60),(0x6ca4efafdd54327fe58,20,43),(0x3d07786cc67d7b6e5b5c,22,48),(0x12c5455da6d895d09a17c,22,49),(0x1dfaa67ecf871bcd0ba4,22,60),(0x86b0a9cb5edc6979634,23,43),(0x11b7889bf15659c205040,24,34),(0x8963c116c756ac5cb888,25,57),(0x3407d3cbf23ff11a1ab58,26,34),(0x746275eb9e029cdd45d0,26,57),(0x80c96bf117feedce675a,26,60),(0x68ab2177b7c11dfaa7b0,28,36),(0x409331ac892d97d9e90,28,51),(0xde29f99ea5bb4632358c,28,60),(0x4ab600c02a769ec38e70,29,29),(0x248bfe56e5eee05130e88,29,34),(0x6df22048e64900797eb4,29,45),(0x3bfc957c5392f8113de2,29,57),(0x39d4cbb826f270a6f60a,29,60),(0x7177c50d31dc462dfaf4,33,60),(0x1c7728aebbafd5647c8d4,34,40),(0x4411b344aaa06a084e74,34,43),(0x11506b956214e3bd8aeb0,34,53),(0x506634dcd7017a5c5f9d4,34,57),(0xe40477ac3fd56cb782fa,34,60),(0x41b85184920b96e9d9a2e,35,48),(0xa9ff4c563cfd110a518,36,43),(0x558f7db7b5f3108c6bd54,36,53),(0x1a4b9651b7b909cb5f2ec,36,57),(0x1c0d875fa666ae3ee1578,36,61),(0x1d417abcd55a1476ec6da,40,48),(0x91338fa7d406ea12662f,40,57),(0x12ef7e417a5d94fea72,42,43),(0x20d4c04836374d7f1b6,43,43),(0x1289639a246ac3d6106e,43,44),(0x68673c0feab8a70eae,43,45),(0x3d190159761a5c9ac02a,43,48),(0x2fac310c9d042cd13e09,43,57),(0x23e3b27631cff2a59d75,43,60),(0x30d9cf728c08df030b22,45,51),(0x4c05baffa4551631a8feb,48,48),(0x2051f58484beb9136265f,48,53),(0x4534c284194148a1e9a34,48,56),(0x8bb13bcbf110c9340412,49,52),(0x41a61a8a67d830fd959c,49,56),(0x26cc3ba591591c40cea75,49,57),(0x2fe74e8c953ca6af5e762,49,61),(0x10cb8b6deb66d27745526,50,50),(0x11bc515adc02e9c78903,50,60),(0xb43771e3dccc7c626684,51,55),(0xc2bf476e36f645c7a3bc,53,56),(0x25f7537560d57bcfd05e,53,58),(0x3121c56b315e6ac4d916a,55,55),(0x1ebe81ff68ef3c024c9f1,57,57),(0x1cb24d3ecdda68c2edcc8,59,61),(0x109506b52456ccca4b032,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3748

namespace W113Vega13.C04.N3751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5b30953cc90f033c166,0x1210010001111,[.raw 2 0x1df7f55 31 0x13b021938193732340196334b2d012b012a3222141d1e1c28180a1201e119]⟩,⟨2,0x3f7b19869640c75c618,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013702]⟩,⟨2,0x452f50b163aff17f30c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x534fcd514b2162e71a4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4d68a6891e7cc83b1de,0x1110020001111,[.raw 2 0x15fff55 27 0x13b02143a053914380f370f330a30052e052d0a28021d08172317]⟩,⟨2,0x8ef4f7e82f875d7fd1e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x8c58771258030c9c178,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13b021937012b01291907]⟩,⟨2,0xdb2a791b22123fc8146,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x13e97ed1ba57c1a8e3e8,0x1011010200110,[.raw 2 0x1d77fd7 23 0x1939193819361930012b01273222320f013b0133012806]⟩,⟨2,0x6b36f156b3a21265322,0x1011010201110,[.raw 2 0x1d77f57 25 0x19391932192f192d012b01261e160a140a0d64130133020004]⟩,⟨2,0x162b5f003b2f1cff4ac,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a0223020c06012802]⟩,⟨2,0x59de81fe48b771bbe70,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,0x6fbe65ea42496a9c2f6,0x100100111120,[.raw 2 0x37df55f 28 0xf3b233a23326431042b1e22141d0e1c1c1a06180e10018717013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3751.length) := [(0x10edeb0b8c0a8483e978,0,16),(0x39c408963c81771baae,0,41),(0xca418e563511773364,0,42),(0x38dd628212113994ab4,10,13),(0x387b324c1d88f94b694c,12,26),(0x10b5cc4aba69d43568c8,13,24),(0x101304da8fb4800bdbc,13,29),(0x141638781ce2be694b0,13,43),(0x45d62762200883320586,13,48),(0xd5a85162e3256422ac0,13,56),(0xc4a61a316c10466c9ca,13,57),(0x714f2036bdc02ae61c6,13,59),(0x80c57c0781bfcc549e8,15,29),(0x276bb526f5d5a8245170,15,36),(0x1408934cf69906804a4,15,43),(0x3b6909c3475ff931436,15,57),(0x1f1e41baec05b7a240b2,15,59),(0x37472fe4e91bbe10a8a,16,43),(0x5466d93ccf843568416,20,48),(0x55b4331bdf727439f6ec,21,36),(0x10eef1cb594e8612c93e,21,57),(0x5e788b9ffaf9b0e88bc,22,29),(0x296e6157efaa24dfb416,22,48),(0xd6e464021d21da743f2,22,51),(0x23bc7c1007f3f02373de,22,58),(0x18630cdbd6a811c82b4,24,24),(0x2d19902f9b9b9b7c80c,24,25),(0x3699e21e46d012013d18,24,34),(0x6dd5fb029b66e8b4ed2c,24,36),(0x2e48f2a3bc268161db56,24,47),(0x4814a9620a5d4c70de8,24,48),(0x1bcfc1187912a6c39636,25,54),(0x1d81a7553bdcf015d34,25,56),(0x5da86a41e582d59a1510,26,34),(0x105d5bb299a18ba8858,26,36),(0x4212c11cbd0e5744f5c,26,48),(0x20e67aa33965398c283a,27,48),(0x27d3ff8f04b54cbaea6,27,58),(0x18c180173344701fcea4,28,45),(0x429ea87914461997e69c,28,51),(0x462828813a1dc8369ec,28,58),(0xfbb1b529f8f9584969c,29,29),(0xf92bbf05c9a4f7eb0a,29,33),(0x85ae29b4ae9484420e,29,38),(0x5b86c7cc6efef56cfd7,29,48),(0x1aa68392c1e4cd87c5fd,29,56),(0xf8103e497ca71649b59,29,57),(0x2ded6510832e872f74d3,29,58),(0x11c64ac524f7e32e4cc,31,32),(0xfd1dac0f4dfc47c9866,31,58),(0x5ffe382896bdc562dda,32,51),(0x90d0f31098301684da2,32,57),(0xd15471a9a726c94f7a8,32,58),(0x29c319a5971532cfbce8,33,57),(0x28f7ee509fea8a3fb1ae,33,59),(0x5ff51bcd3bf1e9e2d6,35,43),(0x296cecc14995d14b4de,36,42),(0x594893d7cce27038c6e2,36,56),(0x2250ce2e7edd0454e,38,48),(0x70563175de0d5b2284e,38,57),(0x1f4bc3dbabd7deb1bcc,38,59),(0x9ce51174896a0739,39,43),(0x29edbf09020d406d5f,41,43),(0xd3ce0a83eb374b3342,41,48),(0x1ac2d7fa6275de5f3f,41,56),(0x3badd1b927bfe4b2b7,43,43),(0x3c4d9e49ddbd48cdde3,43,45),(0x4767ab00f3d25130111,43,47),(0x590d21a162d3ad7b00e,43,48),(0x45a2224946c73dddc77,43,51),(0x2d86cf826638a54ae4e,43,54),(0x4337af1c94402de8c9a,43,56),(0x28694ba9c18f40e3fc3e,47,53),(0xc5c229503023dca6153,47,56),(0x4c23f45bc86a726e1f76,49,52),(0xd00326fd129c483941d2,49,54),(0x4938295887a1673ace68,52,52),(0x47d32a28cb2f38b75b0b,56,57),(0x39c7cdeba346afe0e873,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3751

namespace W113Vega13.C04.N3754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,31170,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x18e4f,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x1b705,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2e7db,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,68698,0x101001021011,[.raw 2 0x377df75 12 0x13d02013901380136022408]⟩,⟨2,16464,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,73205,0x1110012001111,[.raw 2 0x15f7f55 12 0x1320130012e020308013b02]⟩,⟨2,42627,0x110101001211,[.raw 2 0x35ddf75 12 0x13c01390134022408013802]⟩,⟨2,1136,0x1001010120100,[.raw 2 0x1f777df 12 0x13802013d01390136022408]⟩,⟨2,0x262d4,0x1011010200110,[.raw 2 0x1d77fd7 21 0x1939193819361930012b01273222320f0131020004]⟩,⟨2,45059,0x1011010200111,[.raw 2 0x1d77fd5 23 0x193a19381936012b012932221e16141532007d13013102]⟩,⟨2,19434,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b0201320130012e022202030a]⟩,⟨2,36510,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13b0201320130012e020308]⟩,⟨2,8049,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,5088,0x1010110120100,[.raw 2 0x1dd77df 12 0x13901380136022408013d02]⟩,⟨2,4104,0x101101010021,[.raw 2 0x375ddfd 33 0x193d1e3a053414330f30012b0e1d0219081804170a1228003c1901390132013006]⟩,⟨2,28149,0x101101210001,[.raw 2 0x375ddfd 31 0x53c0a3805341433052c0a281422021d041b04121400231701390132013006]⟩,⟨2,59152,0x110101021011,[.raw 2 0x35ddf75 12 0x13d01390136022408013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3754.length) := [(0x1c634f,0,0),(14232,0,1),(14256,0,2),(14418,0,3),(14417,0,4),(14397,0,5),(14390,0,6),(14433,0,7),(14370,0,8),(14439,0,9),(0x506af,0,10),(14364,0,11),(14415,0,12),(0x3c988,0,36),(0x48f8dc,0,48),(0x2c73ce,0,51),(0x1fb44b,0,52),(0x8e585,0,57),(0x1c762,0,58),(0x1ded05,0,60),(7530,1,1),(13838,1,2),(14250,1,3),(15081,1,4),(14427,1,5),(13612,1,6),(14283,1,7),(14359,1,8),(14310,1,9),(14675,1,10),(14094,1,11),(14395,1,12),(7594,2,2),(14626,2,3),(13779,2,4),(13907,2,5),(14880,2,6),(14589,2,7),(14330,2,8),(14221,2,9),(14221,2,10),(15086,2,11),(14463,2,12),(7346,3,3),(14359,3,4),(13945,3,5),(14216,3,6),(14765,3,7),(14488,3,8),(14527,3,9),(14101,3,10),(14662,3,11),(14395,3,12),(0x5c610,3,13),(0x19359b,3,56),(7993,4,4),(13814,4,5),(13455,4,6),(14390,4,7),(14061,4,8),(14058,4,9),(14938,4,10),(14673,4,11),(14880,4,12),(7809,5,5),(14577,5,6),(13798,5,7),(14360,5,8),(14375,5,9),(14646,5,10),(13463,5,11),(13704,5,12),(7600,6,6),(14383,6,7),(14405,6,8),(14428,6,9),(14255,6,10),(14544,6,11),(13933,6,12),(7325,7,7),(14481,7,8),(14534,7,9),(13956,7,10),(14643,7,11),(14796,7,12),(4482,7,43),(7375,8,8),(14712,8,9),(13763,8,10),(14066,8,11),(14267,8,12),(7395,9,9),(13808,9,10),(14061,9,11),(14290,9,12),(7579,10,10),(14329,10,11),(14686,10,12),(0x5db0f,10,36),(0x51c57,10,57),(7594,11,11),(15129,11,12),(7009,12,12),(69308,13,36),(0x2bfbc,13,48),(0x25f8e,13,61),(0xf6bf1,15,36),(20967,16,43),(0x59ef9,21,36),(0xe068e,22,36),(12096,23,43),(1018,24,43),(61459,24,61),(0x56e2d,28,36),(0x8a7ed,29,48),(91939,33,48),(0x89050,33,58),(0x584db1,34,36),(90011,34,43),(0x545709,34,56),(0xf2041,34,57),(0x171912,34,60),(0x1d94a0,34,61),(0x48a11,35,36),(22788,35,43),(0x692e7,36,46),(0x201b91,36,54),(0x180b24,36,56),(0x605aa,40,51),(17094,43,45),(67026,43,48),(13123,43,49),(29272,43,51),(67749,43,52),(79917,43,57),(0x425d1,46,58),(0x10c213,48,48),(0x4472e,48,51),(0x2e8814,48,56),(0x2f7d48,48,57),(0x122b97,48,60),(0x2854d,48,61),(0x435d6,51,52),(0xa0818,51,58),(0x817e2,51,59),(0xffba6,51,60),(0x76c3a,52,54),(0x27254,52,60),(0xa91a0,54,57),(0x1263c5,54,61),(0x7bebb,57,58),(0x165cd1,57,60),(0x48c77,58,60),(99217,58,61),(0x5dba7,59,59),(0x39878,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(484,![0,20,-14,0,40,-13,-25,0,-9,-9,16,7,13]),(591,![0,15,-16,16,1,-13,-24,17,30,30,-40,-19,-3]),(945,![0,16,-28,-16,-1,40,-6,-21,1,1,11,-36,-17]),(22485,![0,0,0,1,0,0,1,-1,0,0,-1,-2,4]),(1709,![0,3,1,8,0,5,12,-13,-4,-4,-12,-16,40]),(2883,![0,7,-16,-40,9,-25,30,-13,8,8,-13,6,-1])]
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
theorem conclusion : AffineWireTree.Solves t3754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3754

namespace W113Vega13.C04.N3755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60851,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,81316,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x209e8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,75700,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,22307,0x100120111100,[.raw 2 0x37df55f 12 0x13a01350131020008013002]⟩,⟨2,15013,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13b0201320130012e020308]⟩,⟨2,50058,0x1102111000,[.raw 2 0x3f5f57f 10 0x1370201320130012e06]⟩,⟨2,28657,0x1001010110200,[.raw 2 0x1f775ff 12 0x13802013c01390134022408]⟩,⟨2,81666,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1b673,0x110101001211,[.raw 2 0x35ddf75 12 0x13c01390134022408013802]⟩,⟨2,66454,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13d0203042d332d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,4914,0x1110010201110,[.raw 2 0x15f7f57 14 0x1390132012c020c08013b020004]⟩,⟨2,41005,0x1011010200110,[.raw 2 0x1d77fd7 41 0x7843d02ac3802ac3604d82f07842d432b0d29132602ac2309b02204a61601b40d11e3190131020004]⟩,⟨2,88929,0x1011010200111,[.raw 2 0x1d77fd5 35 0x7d3d01fa387d367d2e0e2b052a0e2932220a1d281c02ac160a1501fa0007841b013102]⟩,⟨2,79309,0x1010010201110,[.raw 2 0x1df7f57 31 0x1390132013006053c0a3805341433052c0a281422021d041b041214002317]⟩,⟨2,19710,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a01320130020302000a013b02]⟩,⟨2,38258,0x101001210011,[.raw 2 0x377ddf5 27 0x2d332d2c022b50230e1d041c121a02131012020d5a15013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3755.length) := [(2433,0,0),(5419,0,1),(5796,0,2),(5053,0,3),(5043,0,4),(5143,0,5),(5125,0,6),(4887,0,7),(5083,0,8),(4590,0,9),(5039,0,10),(5089,0,11),(5396,0,12),(0x3f213,0,29),(0x455d22,0,34),(0x25571,0,45),(0x62089b,0,48),(0x23a690,0,49),(0x57679,0,51),(0x1ae3dc,0,52),(0x21776d,0,58),(2316,1,1),(3926,1,2),(5269,1,3),(5634,1,4),(5433,1,5),(5166,1,6),(5703,1,7),(5160,1,8),(5777,1,9),(5360,1,10),(5260,1,11),(5304,1,12),(2244,2,2),(5309,2,3),(4970,2,4),(5427,2,5),(5938,2,6),(5169,2,7),(5432,2,8),(5333,2,9),(5446,2,10),(5344,2,11),(5718,2,12),(2564,3,3),(5133,3,4),(5100,3,5),(5081,3,6),(5116,3,7),(5151,3,8),(5082,3,9),(5085,3,10),(5119,3,11),(5085,3,12),(0x97055,3,50),(0x25f4b1,3,52),(0x5a9088,3,56),(0x3b5973,3,57),(0x2c6682,3,60),(2703,4,4),(5185,4,5),(4858,4,6),(5193,4,7),(5411,4,8),(5322,4,9),(4682,4,10),(4646,4,11),(4818,4,12),(2497,5,5),(5122,5,6),(5075,5,7),(4982,5,8),(4832,5,9),(5193,5,10),(5251,5,11),(5254,5,12),(2763,6,6),(4654,6,7),(5200,6,8),(4362,6,9),(4992,6,10),(5136,6,11),(5639,6,12),(2650,7,7),(5131,7,8),(5534,7,9),(4929,7,10),(4943,7,11),(4541,7,12),(2503,8,8),(4598,8,9),(5120,8,10),(5357,8,11),(5678,8,12),(2819,9,9),(5497,9,10),(5510,9,11),(4449,9,12),(2634,10,10),(5106,10,11),(4482,10,12),(2440,11,11),(4512,11,12),(2774,12,12),(6646,13,43),(7744,14,43),(20774,16,43),(1560,21,43),(0x21747,22,36),(1647,22,43),(34225,22,51),(43264,24,29),(0x39e5b,24,51),(9122,25,43),(62288,29,57),(71175,33,34),(0x348d1,33,48),(57704,33,52),(0x13f201,34,36),(75956,34,43),(0xcec03,34,51),(0x4d2f67,34,53),(0xab1e7,34,56),(0x52691,34,60),(50934,35,43),(0x3ee26f,36,50),(0x1a583,36,54),(0xabda0,36,56),(0x4599fa,36,57),(0x391ae7,36,60),(0x3a436,40,51),(1607,43,43),(37271,43,45),(23412,43,52),(8686,43,56),(65256,43,61),(0x3bb9c,45,57),(0xe8f18,46,58),(0x10b020,48,48),(0x1e57d4,48,56),(0x1d31e0,48,57),(0xf2e84,49,52),(36306,49,57),(0x3353b,49,60),(0x345e2,49,61),(0x2c1cc,50,52),(0xada4c,51,59),(0x19b7b,51,61),(71261,52,60),(2442,53,58),(14050,55,57),(0x894c9,56,58),(0x712d1,57,57),(0x1c4069,57,60),(0xe2f2e,57,61),(0x66f0b,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(394,![5,-25,22,0,-40,1,19,-17,9,9,11,5,-15]),(100,![13,2,8,0,3,5,15,-20,-25,-40,30,20,36]),(10372,![4,1,0,0,0,1,-2,-1,-1,0,0,4,-4]),(29806,![1,-1,0,0,-4,1,1,-2,4,3,-2,-4,-4]),(99,![9,-13,0,0,-40,11,14,-15,40,34,-22,-35,-40]),(66682,![0,3,-3,0,2,2,-1,-1,0,-1,0,-4,1]),(595,![13,-14,16,0,-3,4,29,-19,19,-39,-23,-13,40]),(55491,![3,-1,2,0,-2,3,-4,2,2,-4,4,-1,-2]),(3265,![40,17,-9,0,-3,-14,13,-6,-8,2,2,8,-5])]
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
theorem conclusion : AffineWireTree.Solves t3755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3755

namespace W113Vega13.C04.N3756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,6070,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,16850,0x100102110100,[.raw 2 0x37df5df 27 0x323819346433012b012a0a2114200a1f0a1832007d150130020304]⟩,⟨2,0x2cd8b,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x30837,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,2161,0x100120111100,[.raw 2 0x37df55f 12 0x13a01350131020008013002]⟩,⟨2,0x4a98a,0x1001010200110,[.raw 2 0x1f77fd7 38 0x2b13c463b1938018c3401be2d022b012a018c22121d68184c16141304a1190131020a020006]⟩,⟨2,94831,0x1001010200111,[.raw 2 0x1f77fd5 34 0x1873c0f383c343c2c012a1e283c22121d041a2418181601d20001cd190131020a04]⟩,⟨2,49047,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,4245,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,48103,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,29402,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,7043,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,3274,0x1110010201110,[.raw 2 0x15f7f57 14 0x1390132012c020c08013b020004]⟩,⟨2,17057,0x1110210000111,[.raw 2 0x15f7fd5 10 0x13a020c020006013702]⟩,⟨2,32096,0x1110210001111,[.raw 2 0x15f7f55 12 0x13a020c0203020008013b02]⟩,⟨2,256,0x111101210001,[.raw 2 0x355ddfd 34 0x643819361933192e032a0229322432221420281d5a1c0a15640002ac1b013c020304]⟩,⟨2,1617,0x110120000110,[.raw 2 0x35dffd7 12 0x13a02013501310130020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3756.length) := [(0x334c81,0,0),(17973,0,1),(17969,0,2),(17850,0,3),(17849,0,4),(17844,0,5),(17858,0,6),(17899,0,7),(17835,0,8),(17847,0,9),(17928,0,10),(17899,0,11),(0x1dd8c3,0,12),(0x1f374d,0,34),(0x1474e2,0,52),(0x1b8a4a,0,58),(0xa8c2c,0,60),(9424,1,1),(17030,1,2),(17893,1,3),(18864,1,4),(17276,1,5),(16972,1,6),(18250,1,7),(18032,1,8),(18102,1,9),(17253,1,10),(18592,1,11),(17988,1,12),(9334,2,2),(17920,2,3),(16990,2,4),(18229,2,5),(18859,2,6),(17296,2,7),(17699,2,8),(17623,2,9),(18653,2,10),(17844,2,11),(17822,2,12),(8938,3,3),(17832,3,4),(17890,3,5),(17860,3,6),(17918,3,7),(17848,3,8),(17865,3,9),(17873,3,10),(17867,3,11),(17866,3,12),(0x1408b1,3,14),(95510,3,15),(0x9c9dd,3,22),(0x30c765,3,24),(0x5d027,3,26),(0x27b00,3,43),(0x252fdc,3,52),(0x6cfc0,3,54),(0x196ed,3,56),(9899,4,4),(17275,4,5),(16517,4,6),(18720,4,7),(17906,4,8),(18124,4,9),(17303,4,10),(17742,4,11),(18306,4,12),(9173,5,5),(18483,5,6),(17595,5,7),(17942,5,8),(17906,5,9),(18033,5,10),(17354,5,11),(17767,5,12),(9488,6,6),(17247,6,7),(17880,6,8),(17594,6,9),(18457,6,10),(17512,6,11),(17575,6,12),(9173,7,7),(17937,7,8),(18007,7,9),(17639,7,10),(18070,7,11),(18122,7,12),(8911,8,8),(18156,8,9),(17647,8,10),(17594,8,11),(17907,8,12),(8982,9,9),(17437,9,10),(17704,9,11),(17795,9,12),(9364,10,10),(17949,10,11),(17863,10,12),(0x383ad,10,36),(9500,11,11),(17866,11,12),(9001,12,12),(0x2d96e,13,22),(15472,13,48),(0x4912b,13,52),(0x1fc20,13,54),(0x2ce7b,13,58),(0x5fbb4,14,36),(10064,14,60),(0xc6a9b,15,36),(88696,18,29),(39651,18,43),(0x168359,22,36),(0x42b0c,22,60),(69227,24,24),(0x71e0e,24,29),(0x136015,24,34),(0x65b30,24,36),(0xfd402,24,60),(0x53629,25,48),(0x8b52a,26,48),(0x35bec,28,60),(20581,29,43),(0x2d2d5,29,48),(0x49022,29,52),(66324,31,36),(0x24470,33,58),(0x10798b,34,53),(31535,36,43),(0x1f75b1,36,53),(0x11ccbb,36,54),(93049,36,56),(0x31ede,36,58),(4515,43,45),(40248,43,48),(4272,43,52),(894,43,55),(0x1c7b4,43,58),(0x2efb3,43,60),(0x2e10e,44,60),(0x86eea,46,58),(0x543c2,48,48),(0x9a0e3,48,56),(0x636f9,48,57),(0xb45d7,48,58),(99313,48,60),(0x22a10,49,52),(0xc0b3a,49,54),(0x27586,49,58),(0x308a1,50,53),(0x2cc53,50,54),(0x91409,51,58),(0xb9e96,52,60),(0xe45c3,53,60),(0x120cc2,54,60),(0x240be,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1108,![0,29,-28,0,40,-17,-34,19,3,8,-20,9,7]),(530,![0,14,-25,0,-38,9,8,-10,17,21,-40,12,-17]),(2230,![0,15,9,0,-14,-15,-4,0,-11,-12,12,40,-2]),(2293,![0,14,-9,0,-8,-9,14,0,-40,35,11,-10,14])]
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
theorem conclusion : AffineWireTree.Solves t3756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3756

namespace W113Vega13.C04.N3758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26570,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x238e8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x3a652,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,26214,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0x1e99d,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,28155,0x1001102110000,[.raw 2 0x1f5f5ff 21 0x13b013801370134013301300224020f012e020304]⟩,⟨2,71829,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,79237,0x1011010200111,[.raw 2 0x1d77fd5 36 0x2ac38019636193001962e062b062a052902ac2402de223c1d02a2163c15078419013102]⟩,⟨2,18101,0x1010010201110,[.raw 2 0x1df7f57 31 0x139020c04053805340f33052c05280a22021d021c021b0218021214001919]⟩,⟨2,51856,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013702]⟩,⟨2,57402,0x101101210001,[.raw 2 0x375ddfd 31 0x53805340f33052c05280a22021d021c021b02180212140019190139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3758.length) := [(6376,0,0),(15096,0,1),(14200,0,2),(14485,0,3),(14762,0,4),(14619,0,5),(13877,0,6),(13895,0,7),(15112,0,8),(15336,0,9),(15000,0,10),(13452,0,11),(14951,0,12),(0x186c0,0,13),(0x534a57,0,34),(0x12f02ea,0,36),(49136,0,43),(0x262fa4,0,45),(0x4c1bb8,0,48),(0xaa4b2,0,50),(0x2969f2,0,52),(7005,1,1),(14808,1,2),(14513,1,3),(14272,1,4),(14614,1,5),(14714,1,6),(15181,1,7),(14246,1,8),(15004,1,9),(13728,1,10),(14354,1,11),(14667,1,12),(6785,2,2),(14565,2,3),(14988,2,4),(14453,2,5),(14769,2,6),(13829,2,7),(14854,2,8),(14756,2,9),(15332,2,10),(14334,2,11),(14105,2,12),(7272,3,3),(14521,3,4),(14554,3,5),(14513,3,6),(14576,3,7),(14582,3,8),(14537,3,9),(14548,3,10),(14570,3,11),(14568,3,12),(0xee1fc,3,15),(0x1e299,3,26),(0x5e8b0,3,33),(0x2b17a,3,53),(0x16c3b6,3,54),(0x3b08c3,3,58),(7015,4,4),(15140,4,5),(13998,4,6),(15003,4,7),(15747,4,8),(13685,4,9),(14018,4,10),(14584,4,11),(13767,4,12),(0x1e4018,4,34),(0x376d6f,4,36),(7343,5,5),(14652,5,6),(13534,5,7),(14279,5,8),(14887,5,9),(13940,5,10),(14716,5,11),(14928,5,12),(6754,6,6),(15714,6,7),(15321,6,8),(13337,6,9),(15790,6,10),(14456,6,11),(14726,6,12),(6809,7,7),(12965,7,8),(16201,7,9),(15245,7,10),(14165,7,11),(14922,7,12),(7177,8,8),(13658,8,9),(13304,8,10),(15828,8,11),(15563,8,12),(6666,9,9),(16468,9,10),(15138,9,11),(14941,9,12),(6352,10,10),(13980,10,11),(14707,10,12),(6854,11,11),(13997,11,12),(5945,12,12),(33402,12,43),(0x2d754,12,58),(0x1be91,13,34),(10573,13,43),(0x465c0,13,48),(0x6d681,13,58),(21545,14,43),(29117,16,43),(10467,20,43),(6911,22,43),(5351,23,43),(0x78f7a,24,36),(27817,24,43),(0x333fa,24,57),(0x1106e5,24,58),(73391,24,59),(0x4a1c1,25,59),(9845,26,59),(0x79c90,29,36),(0x1aade,29,57),(80483,29,58),(0x6a59d,33,34),(0x2bbd6,33,36),(7647,33,48),(0x283c54,34,50),(0x3c3d77,34,53),(0x3cafa,34,56),(0x240273,34,58),(0x1242cb,34,59),(0x1b153,36,43),(0x239a8d,36,49),(0x22a3b0,36,51),(0x56b882,36,53),(0x2d8b53,36,57),(0x5bed77,36,59),(17649,43,48),(25090,43,59),(0x4fbad,45,57),(0x30c5c,45,58),(0x11d7ae,48,50),(0x19ca7,48,53),(0x7b0b7,48,56),(0xbb9d8,48,57),(0xb5f8a,48,58),(0x55579,49,52),(0xdd744,49,59),(0x24189,51,51),(0x14952c,51,52),(0x9256d,51,55),(0x1152b3,52,57),(0xc663f,52,58),(0x627a6,53,59),(0xb5b59,55,57),(0xb997b,56,59),(0x81dfa,57,59),(0xdfd17,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![7,-19,15,0,-40,9,17,-24,10,10,13,3,-19]),(1400,![0,1,-8,0,5,1,-1,18,19,19,-24,-23,-40]),(289,![21,2,-3,0,20,22,-7,-40,1,1,-32,13,-1]),(404,![5,23,-11,0,37,-9,-15,-7,-29,-31,25,25,40]),(2309,![25,15,-14,0,-2,3,14,-23,-5,-5,18,15,-40]),(352,![40,-14,22,0,-11,5,2,23,-14,-18,-23,21,2]),(2462,![6,-3,1,0,21,-11,30,-37,-26,33,-40,2,13]),(1985,![9,9,-5,0,-16,1,-6,22,-40,33,21,-13,2])]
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
theorem conclusion : AffineWireTree.Solves t3758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3758

namespace W113Vega13.C04.N3759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b304,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0x24472,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1a566,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,15253,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,67811,0x1011010200111,[.raw 2 0x1d77fd5 36 0x2ac38019636193001962e062b062a052902ac2402de223c1d02a2163c15078419013102]⟩,⟨2,5931,0x1011010200110,[.raw 2 0x1d77fd7 21 0x1939193819361930012b01273222320f0131020004]⟩,⟨2,87041,0x1001010200111,[.raw 2 0x1f77fd5 38 0x1c83b4b3a19387d3402ac30092b042a06d2226e1814170a1601c80004a61901390136013106]⟩,⟨2,38574,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,43831,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x1c6c3,0x1010010201110,[.raw 2 0x1df7f57 35 0x139020c04143b193828346933282c012a1e283c22161d181c1c18081201960001b91b]⟩,⟨2,0x1c657,0x101101210001,[.raw 2 0x375ddfd 35 0x143b193828346933282c012a1e283c22161d181c1c18081201960001b91b0139020c04]⟩,⟨2,9920,0x1121101010001,[.raw 2 0x175ddfd 6 0x13602013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3759.length) := [(1647,0,0),(3436,0,1),(3184,0,2),(0x498316,0,3),(5610,0,4),(2517,0,5),(5675,0,6),(2772,0,7),(4808,0,8),(4811,0,9),(2134,0,10),(3183,0,11),(4860,0,12),(0x5456cf,0,36),(0x9858c,0,45),(0x46a762,0,48),(1875,1,1),(3876,1,2),(3956,1,3),(3496,1,4),(4293,1,5),(3477,1,6),(4362,1,7),(3793,1,8),(3714,1,9),(4564,1,10),(3863,1,11),(3842,1,12),(1800,2,2),(3944,2,3),(3614,2,4),(4185,2,5),(3573,2,6),(4640,2,7),(4068,2,8),(4057,2,9),(4068,2,10),(3461,2,11),(3414,2,12),(1914,3,3),(3927,3,4),(3761,3,5),(3997,3,6),(3725,3,7),(3848,3,8),(3905,3,9),(3737,3,10),(3902,3,11),(3893,3,12),(0x2d2d1,3,13),(0x3f9d5,3,15),(0x6814a,3,21),(8276,3,26),(0x3a08a,3,33),(9503,3,43),(45714,3,46),(0x152952,3,56),(0x22b64e,3,57),(1976,4,4),(3711,4,5),(5261,4,6),(1564,4,7),(3873,4,8),(3916,4,9),(3810,4,10),(5031,4,11),(4480,4,12),(0xe36c7,4,36),(1938,5,5),(3242,5,6),(5001,5,7),(3895,5,8),(3884,5,9),(3865,5,10),(3094,5,11),(3483,5,12),(1957,6,6),(3749,6,7),(3970,6,8),(3955,6,9),(2727,6,10),(4354,6,11),(4699,6,12),(1811,7,7),(3278,7,8),(3279,7,9),(5708,7,10),(4067,7,11),(2708,7,12),(1778,8,8),(3615,8,9),(4097,8,10),(4528,8,11),(4230,8,12),(1799,9,9),(4114,9,10),(4529,9,11),(4243,9,12),(1775,10,10),(2647,10,11),(3158,10,12),(0x750736,10,36),(27330,10,43),(1485,11,11),(4069,11,12),(1970,12,12),(76696,12,43),(0x3e9a3a,12,58),(0x6edf9,13,48),(0x7b648,15,36),(21354,15,43),(0x5549e,15,48),(43076,15,57),(23187,20,43),(89431,24,24),(26198,24,29),(0x62eb4,24,34),(0x149b8f,24,36),(19990,24,43),(0x9db78,24,48),(0xe75ad,24,58),(0x240ea,26,36),(0x53c46,27,36),(0xb503c,29,36),(18653,29,40),(0x1e1b9,29,48),(49254,29,52),(53477,29,55),(0xc337c,29,58),(0x6e4df,29,59),(0x204c9,31,45),(13983,32,45),(0x88f72,33,34),(31124,33,45),(0x367106,34,36),(0x18ce1,34,43),(0xa3bb3,34,48),(0xd3c00,34,53),(19111,34,54),(0x2e8e1c,34,56),(0x17868c,34,58),(0x56355,34,59),(7207,36,41),(0x1d84e,36,43),(0x296d90,36,50),(0x13c3a0,36,56),(2560,43,43),(44981,43,45),(95931,43,48),(25059,43,54),(0xe5253,45,54),(0x5e8bf,48,48),(0x133142,48,57),(0x5d360,49,54),(32587,50,58),(0x10f7ad,52,58),(0x16deed,52,59),(56448,54,55),(0x2a27b,54,57),(0x63f18,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(769,![5,10,-17,-1,-1,0,-11,19,22,22,-40,-18,-20]),(487,![40,3,-2,1,-5,12,-15,3,-8,-8,7,13,-18]),(312,![37,-13,-15,3,29,-19,34,-40,10,10,-27,14,21]),(1936,![2,-12,0,0,-29,5,36,0,-1,-1,-12,-1,-40]),(17497,![3,0,0,0,2,-2,-3,2,4,4,-2,-3,-3]),(22540,![4,1,0,0,-1,0,-1,-1,0,0,-1,3,0]),(689,![40,8,-1,0,-8,-1,-7,-13,-3,-3,-10,32,2]),(277,![19,-4,7,0,-31,15,19,-40,-10,-10,26,25,-2]),(561,![23,-3,17,0,3,7,-40,26,-19,-19,15,18,25])]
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
theorem conclusion : AffineWireTree.Solves t3759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3759

namespace W113Vega13.C04.N3760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,87096,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x3005c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,17826,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x212e9,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,24067,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,31567,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,23255,0x1011012000011,[.raw 2 0x1d77ff5 21 0x1300219351e33012b0c200c1f021a0a1202113c11]⟩,⟨2,31683,0x100102111100,[.raw 2 0x37df55f 21 0x19351e33012b0c200c1f021a0a1202113c11013002]⟩,⟨2,94061,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,98077,0x110101002011,[.raw 2 0x35ddff5 6 0x13802013502]⟩,⟨2,88679,0x110101001021,[.raw 2 0x35ddf7d 11 0x138021935012b01291907]⟩,⟨2,4369,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012c022404]⟩,⟨2,37154,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x1fa11,0x1011010200111,[.raw 2 0x1d77fd5 27 0x196367d3001962e062b012904a6223c1846163c1503c213013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3760.length) := [(9410,0,0),(18101,0,1),(18049,0,2),(18649,0,3),(18821,0,4),(18722,0,5),(18670,0,6),(18683,0,7),(18696,0,8),(18686,0,9),(18720,0,10),(18657,0,11),(0x52c79d,0,12),(0x2cd56,0,15),(0x6585fe,0,34),(0xb02ac,0,45),(0x4eb31e,0,48),(9231,1,1),(19060,1,2),(18656,1,3),(18406,1,4),(18599,1,5),(18581,1,6),(18778,1,7),(18289,1,8),(17999,1,9),(19215,1,10),(19056,1,11),(19032,1,12),(9309,2,2),(18612,2,3),(17903,2,4),(18930,2,5),(18684,2,6),(18308,2,7),(18851,2,8),(18969,2,9),(18241,2,10),(18025,2,11),(18248,2,12),(8977,3,3),(18697,3,4),(18984,3,5),(18550,3,6),(18510,3,7),(18433,3,8),(17609,3,9),(19227,3,10),(18199,3,11),(18764,3,12),(0x59d9f,3,51),(0x120b05,3,54),(9681,4,4),(18540,4,5),(18482,4,6),(18516,4,7),(18450,4,8),(18233,4,9),(18926,4,10),(18554,4,11),(19222,4,12),(0x10331d,4,34),(8945,5,5),(18569,5,6),(18636,5,7),(18587,5,8),(19249,5,9),(17834,5,10),(19015,5,11),(18566,5,12),(9228,6,6),(18752,6,7),(18554,6,8),(18910,6,9),(18481,6,10),(18625,6,11),(17992,6,12),(9080,7,7),(18854,7,8),(18716,7,9),(18079,7,10),(18106,7,11),(18648,7,12),(9254,8,8),(18496,8,9),(18740,8,10),(18833,8,11),(18356,8,12),(8528,9,9),(19625,9,10),(18500,9,11),(19036,9,12),(8645,10,10),(18342,10,11),(18707,10,12),(0x21827f,10,35),(0xc097e6,10,36),(0x248887,10,46),(0x15b7ed,10,48),(0x7d3f9,10,53),(8788,11,11),(18478,11,12),(0xbab38,11,56),(8759,12,12),(35765,12,43),(3522,13,43),(0x56c92,13,48),(43721,13,52),(27211,13,56),(20883,14,43),(71361,15,36),(10979,15,43),(863,17,43),(4387,19,43),(6968,20,43),(13925,21,43),(88085,22,32),(4188,23,43),(14712,24,24),(0x30ef3,24,36),(0x45a9f,24,55),(0x5e35e,24,56),(43063,26,56),(2473,27,43),(0x3dcd9,27,56),(0x51e19,28,51),(0x69b44,28,56),(69968,29,45),(0x78cdc,29,48),(0x2e904,29,49),(0x1ec04,29,51),(93502,29,56),(0x18e49,32,35),(0x24191,32,51),(0x1127d5,33,34),(17617,33,36),(8468,33,48),(0x71028,33,56),(0x125bb1,34,34),(0x2668e9,34,36),(0x47c88b,34,53),(68402,35,35),(0x9b271,35,45),(0x27b4d6,35,48),(0x110490,35,52),(0x4adc3,35,54),(6161,37,43),(68,39,43),(19632,45,46),(0x2053b,46,46),(0xd5891,46,56),(0x11f4a6,48,53),(0x3f30e,48,54),(0x5ff68,49,54),(0x66a98,50,50),(0x76013,50,51),(0x9e3e9,51,52),(0x24c4f,52,52),(0x128f1f,52,56),(0xf6002,53,54),(0x83fd0,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71959,![0,2,-2,1,4,-1,-2,-1,-2,-1,1,0,2]),(518,![0,20,-16,11,40,-13,-17,-7,-16,-13,13,-1,18]),(349,![1,12,-11,22,6,-17,-4,-6,6,40,-33,-1,-10]),(1582,![1,-14,26,13,2,-24,-4,18,-13,3,4,40,3]),(792,![3,-3,5,1,-8,-10,16,-13,7,-9,-18,-2,40]),(0x290f1,![2,-1,0,-4,2,-1,1,-1,1,0,-2,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3760

namespace W113Vega13.C04.N3761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7520e8190cd4498a680ba28276c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135022404]⟩,⟨2,0xf945ef59b2793346c44f872588,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x14aa0103d2a19baaac696c69edc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4976b556ca35606b155ea045122,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x6e108f87d94e873783ef375a41a,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x4300d143d1eea4726c13f6d77fe,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1930012b6422021d0a1802160c15020f0a0e280a32005017013102]⟩,⟨2,0xa3b85d989b22cfdda40da82468,0x1011010201110,[.raw 2 0x1d77f57 27 0x535192f192d012b0220161602140210080f020d3c150133020004]⟩,⟨2,0x27d5b965eda2b4bbd5f90c2b8d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa9e74c37db2b0fb4544e243370,0x1001010200111,[.raw 2 0x1f77fd5 35 0x196360196347d33029330062b012a04d8220a1978183c0e04d80003db170131020a04]⟩,⟨2,0x8928935912d96ad6be935ae9e08,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404012c02]⟩,⟨2,0x286e5f60a661a3239d24e008d5e,0x100102111100,[.raw 2 0x37df55f 21 0x19351e33012b0c200c1f021a0a1202113c11013002]⟩,⟨2,0x60ec2a8415051f56a016976d258,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a1202981301360132013006]⟩,⟨2,0x5aec0b18213961e7d47d735076c,0x1001010201110,[.raw 2 0x1f77f57 33 0x1e36053414321430052f192d012b0c180c160a120210020d3c190133020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3761.length) := [(0x106826e8a1f2d95945972c3a478,0,15),(0xc50d5966761f524863ce7dd1f34,0,16),(0x1539dcc66e05c62459d6b5a8f5a8,0,18),(0x97c85d70b8076f5ce0fa8e74c74,0,22),(0x166966ab103d6ba6db4b07b60624,0,24),(0x6d2f0a2c00f396538fa542e51c8,0,31),(0xb258a6274afaf398f52d6064f4,0,42),(0x221a2093c7f8694f466b02f6dbb0,3,13),(0xe8e82c6734ead33f05b721c45c0,3,14),(0x1dbbd9d4a017904d684a99b3880,3,38),(0xe09a7c8783efda5f066b020b18,3,45),(0x23dde35f5a7533de7e0955a5609c,3,51),(0x72c53d82e55c60e4fe2039d503b8,3,53),(0x11c62db28346f865992ae9365de8,10,36),(0x23d9067a029b6c8b73e2e895018,10,43),(0x8de97baf596f1cda2e79aa2b1038,10,54),(0x196800d3f48981dc2ec15bbb5288,12,29),(0x1de7ecb8f11a8ab367397960860,12,43),(0x5c1ba31eb14791ba365c3a280758,12,53),(0x10ce8d09253562e0e6ff5d14fd0,13,29),(0x98643b4cc74b09284e08578e118,13,34),(0x169380dc957fcde20ff7a5d1f10e,13,48),(0x71401d28658a60672d11b606524,13,50),(0xda1ad19ff8cb45620e926bee938,13,52),(0x31f74dd9ba70e1a17e33bdb36654,14,36),(0x31c9f4b7c3b0d38bcc986054600,14,54),(0x3bdaa0dfd2718c4f461d1f2b53d4,15,36),(0xd4d036043fe7a8e0ebade4655c,16,43),(0x543f135d2563e201575a3206a8,18,18),(0x6412e9a7e6d3af8de323101bd8,18,24),(0x5f62b4a6ff59e1d42b9877222dc,18,50),(0xc2b8899f35c0bd53cab97eb634,20,43),(0x28563cbc96a81c76e10c01649aa,21,48),(0x4da5900c74418d8eea405da5951c,22,36),(0x20ad5acba0e9c6c6940931af7f3c,22,48),(0xf2dd27ccaf036f36746281fd5b4,22,54),(0x9dd8c11761dcd4d4fdb5975d6b8,24,29),(0x138263ddc75c1362f08919779ecc,24,36),(0x105a1759370e070b83735108f3d4,24,40),(0x216c59344afc068a3dc667c8a2f4,24,48),(0x3efdc0507c56db189426ebd29a0,24,49),(0x34a00e2ab22a25fa17277796bb0c,24,50),(0x21f121463b9d787cf6db24bbdb10,24,51),(0x3325ec2448df29c138232b035360,24,54),(0x3aa835860bff96c6c44e951d010,27,48),(0x279047b2e21743da91e26679b9b4,29,36),(0x1b043ecb94ae188c6efb40052b0,29,46),(0x141c229e315d8a461eecf3191942,29,48),(0x16c2b77b2fd1d5cc1dda0e35fbdc,29,51),(0x1027bffd196e38e92b50d066e8c,29,52),(0x7ec7a230ea9416697310a70b37c,29,53),(0x66e9c68842b6a6db404fc9733c4,29,54),(0x3c7fb1b26e166320a00d89b5c4f8,32,36),(0x14039a6a6760d4a745c1f56b6428,33,34),(0x16e6f0666e05e85c7e7a99d35b18,33,36),(0x145079a1f45c03fcfd0b215c83d4,34,46),(0x970601762fd42814652b12547318,34,53),(0x19b2eb5612c81f1d326caf8813c8,35,52),(0x1420b2b969d21c980d30ed2023a,36,43),(0x1fb418ae01f90755ba068bf6ebd4,36,53),(0xe81ddf96fe82f542f788ad8b53,38,48),(0x156e06fb3a434146188d76581d9,41,48),(0xb79ffd38fab033f61814343a34,43,45),(0x20437c2ece42f39e967ce3439f5,43,48),(0x16ae412b7e1081aa6daa43d3a58,43,52),(0x1c996e62f951f8425a60113ccc,45,52),(0xd22e6e6e7fd539b600f6a909024,45,54),(0x4fd79778c8ad774f73b3840bd761,48,53),(0x1c61b8a3f34ccb50a1abc509b868,49,52),(0xd13c0603a69263e38ec98792e6,50,50),(0x1242e12a92748a401664fd836b5c,52,52),(0x382def961ff7d1ab7c564f1666ae,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x678548942233fabbe6a09815f68,![1,1,-3,-1,3,0,-2,-1,3,3,-4,-4,1]),(0x14e5f3930b85fb1ffdaf11aa9b0,![2,-4,1,2,1,2,1,-1,0,0,2,-4,1]),(0xb5bb0f974097a9f68e26faad8,![21,-4,-14,9,0,-9,40,-40,3,3,-16,34,19]),(0xc5195b964a8e1443c9f8f09b0,![6,18,19,3,35,-26,-40,7,0,6,19,5,21]),(0x277ef7cbdc5b596eeb8608ca0b0,![1,0,2,-1,-3,3,-1,0,-4,-4,3,3,1]),(0x4943f92db3862364b24ce4308,![28,21,18,30,-15,-33,7,22,-11,-3,-24,22,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3761

namespace W113Vega13.C04.N3762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,22354,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,39526,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x464cb,0x110201000011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x21dea,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x24c76,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x19d69,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205331931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,56221,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,6906,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,9613,0x1001010111120,[.raw 2 0x1f7755f 24 0x19317d2f7d2d062b0126781a0a14320f0a0d02ac13013502]⟩,⟨2,14502,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110135020304]⟩,⟨2,73215,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1930012b6422021d0a1802160c15020f0a0e280a32005017013102]⟩,⟨2,82771,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,11736,0x1011012001011,[.raw 2 0x1d77f75 28 0x13002030404d8330b2b012a0a2178200a1a7818780e04a60004d813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3762.length) := [(11168,0,0),(22227,0,1),(22443,0,2),(22560,0,3),(21770,0,4),(22235,0,5),(22670,0,6),(22524,0,7),(23099,0,8),(23288,0,9),(0x13e761,0,10),(23188,0,11),(21960,0,12),(0x2051f,0,13),(0x424e96,0,35),(0x579ca,0,45),(0xd62ec,0,48),(0x59715d,0,53),(11280,1,1),(23501,1,2),(22456,1,3),(21469,1,4),(22503,1,5),(22229,1,6),(22577,1,7),(23254,1,8),(22046,1,9),(22414,1,10),(23503,1,11),(21761,1,12),(11616,2,2),(22389,2,3),(22592,2,4),(22633,2,5),(22521,2,6),(21874,2,7),(21935,2,8),(21603,2,9),(22765,2,10),(22198,2,11),(22736,2,12),(11267,3,3),(22580,3,4),(22444,3,5),(22571,3,6),(22513,3,7),(22482,3,8),(22541,3,9),(0x146a52,3,10),(22516,3,11),(22513,3,12),(0x4682c,3,14),(0x2b180,3,15),(0x82ae4,3,21),(70769,3,22),(81202,3,24),(0x324fc,3,28),(0x8c92a,3,33),(9919,3,38),(0x3deb6,3,47),(0x6a9a8,3,52),(10727,4,4),(22503,4,5),(22672,4,6),(22957,4,7),(23633,4,8),(23489,4,9),(21677,4,10),(23163,4,11),(21551,4,12),(0x32496,4,22),(11446,4,45),(0x1b0486,4,53),(11207,5,5),(22719,5,6),(22563,5,7),(22381,5,8),(22867,5,9),(22353,5,10),(21931,5,11),(22569,5,12),(11355,6,6),(22204,6,7),(22439,6,8),(22406,6,9),(22328,6,10),(22421,6,11),(22866,6,12),(11507,7,7),(22356,7,8),(22583,7,9),(0x36d8f9,7,10),(22485,7,11),(22330,7,12),(10754,8,8),(22199,8,9),(23138,8,10),(21746,8,11),(23362,8,12),(11274,9,9),(22869,9,10),(22259,9,11),(23497,9,12),(11186,10,10),(23037,10,11),(21195,10,12),(8254,10,26),(0x48515f,10,35),(0x73bb0c,10,36),(0x14d6a5,10,46),(0xd04d6,10,49),(11149,11,11),(22957,11,12),(10992,12,12),(16582,12,43),(4465,13,22),(2191,13,43),(0x4de6c,13,48),(21811,14,43),(6335,15,43),(595,18,43),(18951,22,24),(20441,22,43),(0x2774e,22,46),(0x4b213,22,48),(4378,22,49),(11252,24,32),(0x899c6,24,34),(0xb6824,24,35),(0x355d8,24,45),(0x459fd,24,49),(0x51fc5,24,50),(0x296e2,24,53),(0x2368d,28,36),(0x34b29,28,49),(0x1db1f,28,53),(0x3779a,29,45),(72688,29,48),(0x8d15d,32,34),(0x213dd,32,49),(0x342d8,32,53),(0x3688b,33,34),(0x41bf9,33,45),(0x4b396,34,52),(21567,35,43),(0xff3ab,35,48),(59061,35,52),(0xcd181,35,53),(30702,37,43),(10,42,43),(14075,43,44),(9084,43,48),(0x18f0e,43,53),(0x153b13,49,52),(0x6d760,50,50),(0x18931,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5674,![1,2,-1,0,4,-1,-2,0,-1,0,2,0,0]),(45363,![1,4,-4,0,4,2,-1,-3,-4,-1,0,-1,2]),(447,![9,36,-40,0,40,16,-5,-30,-39,-7,-3,-11,19]),(120,![3,26,-20,0,9,-16,-40,34,8,-3,23,27,-23]),(230,![17,-11,17,0,6,19,-14,-16,7,-40,3,28,9]),(0x3322a,![2,0,1,0,-1,0,-1,2,-2,1,1,-1,4]),(57,![28,19,-12,0,40,-3,-2,-2,-33,-22,34,-27,37]),(1148,![26,1,1,0,1,0,4,-32,1,6,-40,16,30]),(2330,![30,13,-19,0,-4,-27,-4,16,0,6,13,40,-13]),(1746,![3,-29,-39,0,11,8,4,20,6,40,-4,-14,13])]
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
theorem conclusion : AffineWireTree.Solves t3762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3762

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3762 : AffineWireTree.Solves t3762 goal := N3762.conclusion
theorem solve3761 : AffineWireTree.Solves t3761 goal := N3761.conclusion
theorem solve3760 : AffineWireTree.Solves t3760 goal := N3760.conclusion
theorem solve3759 : AffineWireTree.Solves t3759 goal := N3759.conclusion
theorem solve3758 : AffineWireTree.Solves t3758 goal := N3758.conclusion
theorem solve3757 : AffineWireTree.Solves t3757 goal := AffineWireTree.combine t3757 l3757 goal solve3758 solve3759
theorem solve3756 : AffineWireTree.Solves t3756 goal := N3756.conclusion
theorem solve3755 : AffineWireTree.Solves t3755 goal := N3755.conclusion
theorem solve3754 : AffineWireTree.Solves t3754 goal := N3754.conclusion
theorem solve3753 : AffineWireTree.Solves t3753 goal := AffineWireTree.combine t3753 l3753 goal solve3754 solve3755
theorem solve3752 : AffineWireTree.Solves t3752 goal := AffineWireTree.combine t3752 l3752 goal solve3753 solve3756
theorem solve3751 : AffineWireTree.Solves t3751 goal := N3751.conclusion
theorem solve3750 : AffineWireTree.Solves t3750 goal := AffineWireTree.combine t3750 l3750 goal solve3751 solve3752
theorem solve3749 : AffineWireTree.Solves t3749 goal := AffineWireTree.combine t3749 l3749 goal solve3750 solve3757
theorem solve3748 : AffineWireTree.Solves t3748 goal := N3748.conclusion
theorem solve3747 : AffineWireTree.Solves t3747 goal := N3747.conclusion
theorem solve3746 : AffineWireTree.Solves t3746 goal := AffineWireTree.combine t3746 l3746 goal solve3747 solve3748
theorem solve3745 : AffineWireTree.Solves t3745 goal := N3745.conclusion
theorem solve3744 : AffineWireTree.Solves t3744 goal := N3744.conclusion
theorem solve3743 : AffineWireTree.Solves t3743 goal := N3743.conclusion
theorem solve3742 : AffineWireTree.Solves t3742 goal := AffineWireTree.combine t3742 l3742 goal solve3743 solve3744
theorem solve3741 : AffineWireTree.Solves t3741 goal := N3741.conclusion
theorem solve3740 : AffineWireTree.Solves t3740 goal := AffineWireTree.combine t3740 l3740 goal solve3741 solve3742
theorem solve3739 : AffineWireTree.Solves t3739 goal := AffineWireTree.combine t3739 l3739 goal solve3740 solve3745
theorem solve3738 : AffineWireTree.Solves t3738 goal := N3738.conclusion
theorem solve3737 : AffineWireTree.Solves t3737 goal := AffineWireTree.combine t3737 l3737 goal solve3738 solve3739
theorem solve3736 : AffineWireTree.Solves t3736 goal := AffineWireTree.combine t3736 l3736 goal solve3737 solve3746
theorem solve3735 : AffineWireTree.Solves t3735 goal := N3735.conclusion
theorem solve3734 : AffineWireTree.Solves t3734 goal := N3734.conclusion
theorem solve3733 : AffineWireTree.Solves t3733 goal := N3733.conclusion
theorem solve3732 : AffineWireTree.Solves t3732 goal := N3732.conclusion
theorem solve3731 : AffineWireTree.Solves t3731 goal := AffineWireTree.combine t3731 l3731 goal solve3732 solve3733
theorem solve3730 : AffineWireTree.Solves t3730 goal := AffineWireTree.combine t3730 l3730 goal solve3731 solve3734
theorem solve3729 : AffineWireTree.Solves t3729 goal := AffineWireTree.combine t3729 l3729 goal solve3730 solve3735
theorem solve3728 : AffineWireTree.Solves t3728 goal := AffineWireTree.combine t3728 l3728 goal solve3729 solve3736
theorem solve3727 : AffineWireTree.Solves t3727 goal := N3727.conclusion
theorem solve3726 : AffineWireTree.Solves t3726 goal := AffineWireTree.combine t3726 l3726 goal solve3727 solve3728
theorem solve3725 : AffineWireTree.Solves t3725 goal := AffineWireTree.combine t3725 l3725 goal solve3726 solve3749
theorem solve3724 : AffineWireTree.Solves t3724 goal := AffineWireTree.combine t3724 l3724 goal solve3725 solve3760
theorem solve3723 : AffineWireTree.Solves t3723 goal := N3723.conclusion
theorem solve3722 : AffineWireTree.Solves t3722 goal := AffineWireTree.combine t3722 l3722 goal solve3723 solve3724
theorem solve3721 : AffineWireTree.Solves t3721 goal := AffineWireTree.combine t3721 l3721 goal solve3722 solve3761
theorem solve3720 : AffineWireTree.Solves t3720 goal := AffineWireTree.combine t3720 l3720 goal solve3721 solve3762
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v3261 : Valid t3261 x := by
      refine push_valid 38 t2887 ⟨negLinear l2887, true⟩ x v2887 ?_
      change 0 < evalLinear (negLinear l2887) x
      rw [evalLinear_neg, e2887]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e3261 : evalLinear l3261 x = signedMass w 5767 := eval_mask w 5767 l3261 (by decide +kernel)
    have v3517 : Valid t3517 x := by
      refine push_valid 38 t3261 ⟨negLinear l3261, true⟩ x v3261 ?_
      change 0 < evalLinear (negLinear l3261) x
      rw [evalLinear_neg, e3261]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e3517 : evalLinear l3517 x = signedMass w 1731 := eval_mask w 1731 l3517 (by decide +kernel)
    have v3675 : Valid t3675 x := by
      refine push_valid 38 t3517 ⟨negLinear l3517, true⟩ x v3517 ?_
      change 0 < evalLinear (negLinear l3517) x
      rw [evalLinear_neg, e3517]
      exact neg_pos.mpr (hneg 1731 (by decide))
    have e3675 : evalLinear l3675 x = signedMass w 5775 := eval_mask w 5775 l3675 (by decide +kernel)
    have v3719 : Valid t3719 x := by
      refine push_valid 38 t3675 ⟨negLinear l3675, true⟩ x v3675 ?_
      change 0 < evalLinear (negLinear l3675) x
      rw [evalLinear_neg, e3675]
      exact neg_pos.mpr (hneg 5775 (by decide))
    have e3719 : evalLinear l3719 x = signedMass w 6727 := eval_mask w 6727 l3719 (by decide +kernel)
    have v3720 : Valid t3720 x := by
      refine push_valid 38 t3719 ⟨l3719, false⟩ x v3719 ?_
      change 0 ≤ evalLinear l3719 x
      rw [e3719]
      exact hpos 6727 (by decide)
    exact solve3720 x (fun j => hw.nonneg _) (weights_mass w hw) v3720
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
