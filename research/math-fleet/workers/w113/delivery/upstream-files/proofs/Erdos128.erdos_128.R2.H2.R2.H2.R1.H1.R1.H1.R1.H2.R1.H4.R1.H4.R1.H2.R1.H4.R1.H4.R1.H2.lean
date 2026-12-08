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
def t3763 := AffineClosure.negative t3719 l3719
def l3763 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3764 := AffineClosure.positive t3763 l3763
def l3764 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3765 := AffineClosure.positive t3764 l3764
def l3765 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,1,-1,-1,-1]
def t3766 := AffineClosure.positive t3765 l3765
def l3766 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,1,-1,-1]
def t3767 := AffineClosure.positive t3766 l3766
def l3767 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3768 := AffineClosure.positive t3767 l3767
def l3768 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3769 := AffineClosure.positive t3768 l3768
def l3769 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3770 := AffineClosure.positive t3769 l3769
def l3770 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3771 := AffineClosure.positive t3770 l3770
def l3771 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3772 := AffineClosure.positive t3771 l3771
def l3772 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3773 := AffineClosure.positive t3772 l3772
def l3773 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3774 := AffineClosure.positive t3773 l3773
def t3775 := AffineClosure.negative t3773 l3773
def l3775 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t3776 := AffineClosure.positive t3775 l3775
def t3777 := AffineClosure.negative t3775 l3775
def l3777 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3778 := AffineClosure.positive t3777 l3777
def l3778 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3779 := AffineClosure.positive t3778 l3778
def t3780 := AffineClosure.negative t3778 l3778
def l3780 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3781 := AffineClosure.positive t3780 l3780
def t3782 := AffineClosure.negative t3780 l3780
def t3783 := AffineClosure.negative t3777 l3777
def t3784 := AffineClosure.negative t3772 l3772
def t3785 := AffineClosure.negative t3771 l3771
def l3785 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t3786 := AffineClosure.positive t3785 l3785
def t3787 := AffineClosure.negative t3785 l3785
def l3787 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t3788 := AffineClosure.positive t3787 l3787
def t3789 := AffineClosure.negative t3787 l3787
def t3790 := AffineClosure.negative t3770 l3770
def t3791 := AffineClosure.negative t3769 l3769
def t3792 := AffineClosure.negative t3768 l3768
def l3792 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3793 := AffineClosure.positive t3792 l3792
def l3793 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3794 := AffineClosure.positive t3793 l3793
def t3795 := AffineClosure.negative t3793 l3793
def l3795 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t3796 := AffineClosure.positive t3795 l3795
def l3796 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t3797 := AffineClosure.positive t3796 l3796
def l3797 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t3798 := AffineClosure.positive t3797 l3797
def l3798 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t3799 := AffineClosure.positive t3798 l3798
def t3800 := AffineClosure.negative t3798 l3798
def t3801 := AffineClosure.negative t3797 l3797
def t3802 := AffineClosure.negative t3796 l3796
def l3802 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3803 := AffineClosure.positive t3802 l3802
def t3804 := AffineClosure.negative t3802 l3802
def t3805 := AffineClosure.negative t3795 l3795
def l3805 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t3806 := AffineClosure.positive t3805 l3805
def l3806 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t3807 := AffineClosure.positive t3806 l3806
def l3807 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3808 := AffineClosure.positive t3807 l3807
def l3808 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3809 := AffineClosure.positive t3808 l3808
def t3810 := AffineClosure.negative t3808 l3808
def l3810 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3811 := AffineClosure.positive t3810 l3810
def t3812 := AffineClosure.negative t3810 l3810
def l3812 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t3813 := AffineClosure.positive t3812 l3812
def t3814 := AffineClosure.negative t3812 l3812
def l3814 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,-1,-1]
def t3815 := AffineClosure.positive t3814 l3814
def t3816 := AffineClosure.negative t3814 l3814
def t3817 := AffineClosure.negative t3807 l3807
def t3818 := AffineClosure.negative t3806 l3806
def l3818 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3819 := AffineClosure.positive t3818 l3818
def l3819 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3820 := AffineClosure.positive t3819 l3819
def t3821 := AffineClosure.negative t3819 l3819
def t3822 := AffineClosure.negative t3818 l3818
def t3823 := AffineClosure.negative t3805 l3805
def t3824 := AffineClosure.negative t3792 l3792
def t3825 := AffineClosure.negative t3767 l3767
def l3825 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t3826 := AffineClosure.positive t3825 l3825
def t3827 := AffineClosure.negative t3825 l3825
def l3827 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t3828 := AffineClosure.positive t3827 l3827
def l3828 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3829 := AffineClosure.positive t3828 l3828
def t3830 := AffineClosure.negative t3828 l3828
def t3831 := AffineClosure.negative t3827 l3827
def l3831 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,-1]
def t3832 := AffineClosure.positive t3831 l3831
def t3833 := AffineClosure.negative t3831 l3831
def l3833 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3834 := AffineClosure.positive t3833 l3833
def t3835 := AffineClosure.negative t3833 l3833
def l3835 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3836 := AffineClosure.positive t3835 l3835
def t3837 := AffineClosure.negative t3835 l3835
def t3838 := AffineClosure.negative t3766 l3766
def t3839 := AffineClosure.negative t3765 l3765
def t3840 := AffineClosure.negative t3764 l3764
def l3840 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3841 := AffineClosure.positive t3840 l3840
def l3841 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t3842 := AffineClosure.positive t3841 l3841
def l3842 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3843 := AffineClosure.positive t3842 l3842
def t3844 := AffineClosure.negative t3842 l3842
def t3845 := AffineClosure.negative t3841 l3841
def l3845 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3846 := AffineClosure.positive t3845 l3845
def t3847 := AffineClosure.negative t3845 l3845
def t3848 := AffineClosure.negative t3840 l3840
def l3848 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3849 := AffineClosure.positive t3848 l3848
def t3850 := AffineClosure.negative t3848 l3848
def l3850 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3851 := AffineClosure.positive t3850 l3850
def t3852 := AffineClosure.negative t3850 l3850
def l3852 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,-1,1]
def t3853 := AffineClosure.positive t3852 l3852
def l3853 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3854 := AffineClosure.positive t3853 l3853
def l3854 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3855 := AffineClosure.positive t3854 l3854
def t3856 := AffineClosure.negative t3854 l3854
def t3857 := AffineClosure.negative t3853 l3853
def t3858 := AffineClosure.negative t3852 l3852
def t3859 := AffineClosure.negative t3763 l3763
end W113Vega13.C04

namespace W113Vega13.C04.N3774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x61297595fef1ef59c720c,0x1112010000110,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,0x19336bfdabae853949c306,0x1210010001111,[.raw 2 0x1df7f55 28 0x13f027d3b643802933301962d062b012a321d141c1418641203a915]⟩,⟨2,0x82f8707a93c706b61c218,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6d9587a7ed381f5735e0c,0x1110010001121,[.raw 2 0x15f7f5d 32 0x13f020537143478333c2f282d062b41280a222a1d021c26190618281401dc1b]⟩,⟨2,0x2024691a50b5fbf594e8e0,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1963b01963a029333019630062b01290a2078163c1401fa0a03c21501390131013006]⟩,⟨2,0xe03a74d1cad078573da28,0x110102000110,[.raw 2 0x35dffd7 10 0x13c0201350131013006]⟩,⟨2,0x6e7db736ce69c882dbfe4,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,0x173a49b8679f996f43932,0x100100111102,[.raw 2 0x37df55f 6 0x13902013002]⟩,⟨2,0x92ccf14b936659142154e,0x100100111120,[.raw 2 0x37df55f 33 0xa3d69392334733201e631462d0c2b14224a1d0e1c4a1a0e184610039f1b013002]⟩,⟨2,0x8d66595ac1337c262c148,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1fb8e4d770bf748d23e4b8,0x111021000011,[.raw 2 0x357dff5 33 0x12c0202c53f02c53b64377d3419326431642f062b012606d22450183c1705a319]⟩,⟨2,0x1328c1ccaf1f9cb99dd318,0x1001010121100,[.raw 2 0x1f7775f 34 0x13b02030401963f01963901963402ac3301963203c230062b01294621781d03db15]⟩,⟨2,0x385fc0492c9f0e7576854,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xf8e31852a2674206ed1fe,0x11010201110,[.raw 2 0x3d77f57 39 0x4b3932387d3701c83402c52d0d2b0327321c141a1e1801a016141004bf19013901330132023008]⟩,⟨2,0x13b6fc2fdf4aec5c40ae7a,0x110101020011,[.raw 2 0x35ddff5 34 0x1963f01963901963402ac3301963203c230062b01294621781d03db15013b020304]⟩,⟨2,0x939469f8567fedcddfd6,0x1102111001,[.raw 2 0x3f5f57d 10 0x12802013e0132013006]⟩,⟨2,0x14c611b72be977786c8aba,0x100102111000,[.raw 2 0x37df57f 21 0x1310219395030012b02210a200c1802150c0e3c11]⟩,⟨2,0x426c9fcbae2d3f42bc1ca,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053b05360a240a22021d04160415140f]⟩,⟨2,0x2ce8c56b9a2299f833c3a,0x100101211001,[.raw 2 0x37ddd7d 35 0x139013101300601963b01963a029333019630062b01290a2078163c1401fa0a03c215]⟩,⟨2,0x9a4af9f9ed46c914796c2,0x101101210000,[.raw 2 0x375ddff 53 0x7d3b643802933301962d062b012a321d141c1418641203a915373f19391937193419324b30012b01a0246423022002192216018719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3774.length) := [(0x7e78420faa05298acb682,0,42),(0xf72a036d72a3f253752a8,10,31),(0x3d4fe24a822031f8e4508,10,41),(0x10afdf5c05692470df4824,13,22),(0x7b8d92cc9003b5ca06140,13,29),(0x5565e035ca6f5ee66478b4,13,63),(0xcf58e16a4d64de21c7846,14,63),(0x51c5b1de172dfab84b313e,15,52),(0x119e5c0875674d876061d2,15,57),(0x69d346df018b7eb3e3d1a,15,63),(0x9f69e504bce7f14e28f1e,16,57),(0x1522c291147b8554c04ece,16,59),(0x1dff47ff41c6020c33e224,18,18),(0x1bbd572b6410f84b09e52a,18,50),(0xc4e1433215b2b7abcf8c2,20,52),(0x2b00a93b034cb8e875bba,21,43),(0x1e489a61c38a1f8c714ef2,21,52),(0x265949e21cc703f8304ae,22,43),(0xb02ce91e59a7fab629abfc,22,52),(0x5657216ca50908ae0f6f0e,23,59),(0xdb173087861a039312174,24,24),(0x14fda367f2ed56cae0960,24,39),(0x2cf1f4dc522b1127fad598,24,51),(0x2c144adf55d3f8bb88f476,24,52),(0x14a7dd55eb09d681347f10,25,29),(0x3d53a07d1a2e9bb72f3ce,25,50),(0x1f5647252c7a3a5ce01536,26,50),(0x26137539ad8fc119b07e58,27,48),(0xc71b89ee09912f3de8a0c8,28,51),(0x5980087c258b36e11afa0,29,29),(0x12bcaf2b0e18bb9ad14a90,29,32),(0x13aee1f5ca33f3f36ef6c,29,35),(0x1776e9206483a71b336de,29,41),(0x1fdcb9421a0ac3a20d9ee,29,43),(0x67b3fdedd5fd08b31bc18c,29,45),(0xe7b8fbe575ec878c85888,29,51),(0x2b5a8c97718a25ac4b5e84,29,52),(0x20ec3014888d798e6d9d58,30,63),(0x17762efdeea1aaa7d84fe0,31,58),(0x26e29622c25e16ef0df604,31,60),(0x44af6adbcce6e83f40112,32,43),(0x160fa0a0d88ac49abee172,32,52),(0x409be704b89496dd1a115a,32,60),(0x1a824f79c15ef0fc5f2a4e,32,61),(0xb6cbbb7ab9dc2c16696e,32,63),(0x3b0ccce3a90a6795dbbc46,33,52),(0x36d30b1416071c940a1df0,33,63),(0xcbc0dce01b9a11044bb12,34,43),(0xb0e28e71a7ac6769d43ba,36,38),(0xc2f889d589c6f60f8d6a,36,42),(0x7ee0e7828d092364a99bf,38,48),(0x6c7b48e7dd8114084c11,38,49),(0xc35edd41e64db901e2623,38,51),(0x5946d8d9a4cdf4c76735,38,52),(0xd07cbab15783c040b550a,38,63),(0x2d6b3ebb28c6eb9e22ad6,39,48),(0x30f5ebeec1af5d0c3fe04,39,55),(0x2791c6cbf2530763d9903,39,58),(0x98f85604f12ffe4c2f0e,41,43),(0xb62726da6dbf48ef9f526,41,48),(0x15992302cf6a3ace94f45,41,59),(0x1870d383f10472a5e82,42,43),(0x13aa92659fbd7e0d4df05,42,52),(0xe78085098c36f9814030,42,56),(0x368670e895a658dca3cd7,42,63),(0x1169a3a66ad891dada7b7b,43,48),(0x1175c349c4742ab25a3edb,43,50),(0x2ea5b34591034b4570403,43,51),(0x9256c063372086918ae45,43,58),(0x8d21e393986de8f6b1e8e,43,59),(0x72148dd2b980694107d3e,43,60),(0x72b9ba7bdb14f74e1cef88,45,55)]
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
theorem conclusion : AffineWireTree.Solves t3774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3774

namespace W113Vega13.C04.N3776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,17095,0x100120111100,[.raw 2 0x37df55f 15 0x13d013b013901310207020b013002]⟩,⟨2,0x2115a,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x36e76,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x21fee,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,20267,0x1102111000,[.raw 2 0x3f5f57f 12 0x13f02030401320130012e06]⟩,⟨2,0x1a623,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1963f193b01963a7d33019630062b01290a2078160a10320f02c51701390131013006]⟩,⟨2,62668,0x1110010201110,[.raw 2 0x15f7f57 16 0x13d01320130022308013f0139013006]⟩,⟨2,57,0x1010010201111,[.raw 2 0x1df7f55 36 0x14001320130022308283f193b143a14395f33462d022b012a0a1d141c14181c1201b919]⟩,⟨2,19139,0x110210001111,[.raw 2 0x35f7f55 23 0x140013d01390136012c02240203030f013f0132013006]⟩,⟨2,758,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,43348,0x110012001111,[.raw 2 0x35f7f55 12 0x12e020304013f0132013006]⟩,⟨2,82864,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1320130012e06013f020304]⟩,⟨2,46531,0x1110012001111,[.raw 2 0x15f7f55 12 0x1320130012e020308013f02]⟩,⟨2,99559,0x101101210000,[.raw 2 0x375ddff 36 0x283f193b143a14395f33462d022b012a0a1d141c14181c1201b919014001320130022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3776.length) := [(13060,0,0),(26048,0,1),(26131,0,2),(26504,0,3),(26491,0,4),(26059,0,5),(26303,0,6),(26342,0,7),(26091,0,8),(26265,0,9),(26457,0,10),(26575,0,11),(26272,0,12),(0x3740b9,0,48),(13750,1,1),(27199,1,2),(25976,1,3),(25883,1,4),(25993,1,5),(25921,1,6),(25990,1,7),(25859,1,8),(26113,1,9),(26005,1,10),(25953,1,11),(26040,1,12),(42310,1,52),(13583,2,2),(25765,2,3),(25792,2,4),(26215,2,5),(26058,2,6),(25905,2,7),(26099,2,8),(26042,2,9),(26004,2,10),(25864,2,11),(26023,2,12),(13580,3,3),(26381,3,4),(26716,3,5),(26381,3,6),(26076,3,7),(26062,3,8),(26671,3,9),(0x7328f,3,10),(26013,3,11),(26330,3,12),(0x2c8f14,3,50),(0xc5349,3,53),(79942,3,55),(0x1e407f,3,57),(0x2a7479,3,58),(0x1db985,3,59),(13217,4,4),(26422,4,5),(26282,4,6),(26365,4,7),(26494,4,8),(26416,4,9),(26098,4,10),(26178,4,11),(26373,4,12),(13065,5,5),(26350,5,6),(26424,5,7),(25941,5,8),(26262,5,9),(26562,5,10),(26606,5,11),(26304,5,12),(13186,6,6),(26311,6,7),(26324,6,8),(26298,6,9),(26318,6,10),(26268,6,11),(26321,6,12),(13054,7,7),(26616,7,8),(26333,7,9),(26057,7,10),(26185,7,11),(26260,7,12),(13164,8,8),(26096,8,9),(26594,8,10),(26742,8,11),(26332,8,12),(13186,9,9),(26288,9,10),(26348,9,11),(26313,9,12),(13047,10,10),(25910,10,11),(26275,10,12),(81125,10,43),(0x23737d,10,49),(12920,11,11),(26327,11,12),(0x1b37aa,11,50),(0x7d58b,11,64),(13122,12,12),(0x2bdbc,12,43),(0x5a026e,12,48),(0x12615c,12,57),(0x1976e,13,29),(0x2ce39,13,50),(0x238de,13,52),(85943,13,58),(0x45549,15,64),(0x1d403,16,52),(9670,20,43),(9740,21,43),(4983,22,43),(0x30cfe,22,52),(5120,25,29),(0x62c23,25,48),(38554,25,52),(0x39e3d,26,48),(0x49efc,26,64),(0x395c2,28,64),(0xf7890,29,34),(0x4c7d1,29,35),(0x33f5b,29,48),(0x11ff09,29,49),(0x2f2c4,29,51),(0x6f444,29,64),(0x5d925,30,64),(0x3658d,32,64),(0xa348a,33,58),(0x202a4d,34,50),(0x1036c2,34,52),(0x23774b,34,55),(0x19a4f,34,57),(0x3b7396,34,59),(0x24ba8a,35,50),(0x13cf80,35,52),(0x1d745c,35,64),(0x5bd0ea,36,50),(0x198f78,36,52),(0x1751d4,36,57),(463,41,43),(1641,42,43),(642,43,43),(49697,43,48),(16735,43,52),(10177,43,58),(2926,43,63),(8837,45,55),(0x3b0db0,48,52),(0xce2a0,48,55),(66675,48,63),(0x2188fa,49,50),(0x2bbaad,49,55),(0xaff3b,49,64),(0x47217,50,50),(0x57cea,52,52),(0x239c9,52,64),(0xc30c1,57,64),(0x47be7,58,58),(0x7057c,58,62),(0x6504f,59,60),(0xa5fa6,61,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(719,![13,27,-24,0,40,-23,-28,16,7,11,-32,8,0]),(616,![23,0,-8,-12,-14,29,-2,-17,27,8,-31,-40,0]),(359,![3,9,-2,40,0,10,1,-8,-22,14,-4,-9,0])]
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
theorem conclusion : AffineWireTree.Solves t3776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3776

namespace W113Vega13.C04.N3779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2187487b777b87ee0fadc2,0x1110210001110,[.raw 2 0x15f7f57 14 0x13d0132013006013f0139013006]⟩,⟨2,0x6914843f457efff55ebab4,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,0x158c484ed7a2fee56ea46e,0x110101000211,[.raw 2 0x35ddff5 12 0x13c0139013006013b020304]⟩,⟨2,0x67e3035a638772fc899eb6,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x53c01fdce20190cc0de48a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1d216a8f80efe231d10c4c,0x1110012000110,[.raw 2 0x15f7fd7 10 0x13e0132013006012802]⟩,⟨2,0x6f35bee2a843207ccad8e2,0x110101020011,[.raw 2 0x35ddff5 31 0x1942323919341e3319325030012b3c240a220421161d0c0d5a19013b020304]⟩,⟨2,0xa7addbd5b957f9d41ab6e8,0x110210001110,[.raw 2 0x35f7f57 12 0x13d02013f01390132023008]⟩,⟨2,0x469911ee4b7d9ba043a474,0x120100111100,[.raw 2 0x37df55f 21 0x14201410140013c013a03390234040a0411013002]⟩,⟨2,0x183fee062fad811f47d7f8,0x1100100211100,[.raw 2 0x17dfd5f 36 0x13202194202c53404a63302933004d82c0c2b022a02ac280a1c141901e6167815079d19]⟩,⟨2,0x2857ff308b355351aab6a2,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14102012c02]⟩,⟨2,0x25875c0053f09486d0e18,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x35e5551bff827b75948dc,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13f0139013006013d01320130022308]⟩,⟨2,0x34d4c2e720399d713d8d82,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1410139013006013e02]⟩,⟨2,0x2e9c4b258812ebfa771462,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x2e662f0fe90649025d806e,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1410139013006012d02]⟩,⟨2,0x1649a86d16bd75d0dfc462,0x200100111101,[.raw 2 0x3fdf55d 10 0x13902013a0131013006]⟩,⟨2,0xaf2a423653321da799b00,0x110120001110,[.raw 2 0x35dff57 10 0x13d0201350133013006]⟩,⟨2,0x7958e27077065e5c8502c,0x100100121101,[.raw 2 0x37df75d 27 0x1390214420f41053c053b19340f3328300a2f012b0818140d3217]⟩,⟨2,0x1ed56159ac4ff438345d1e,0x11010200110,[.raw 2 0x3d77fd7 47 0x4d84202de3f06b93b02f73804bf34029330642d04d82c262b122a09e2225a1d01aa160cf21b013901320131023008]⟩,⟨2,0xa5094c89461263bd37ed50,0x1011010200110,[.raw 2 0x1d77fd7 36 0x3740283f053b323a37342d30042b022a021d261604150414120f01a01b01390131013006]⟩,⟨2,0x2517eb00ee3313b630762c,0x1121010000111,[.raw 2 0x1777fd5 16 0x136020142014101390134013302300c]⟩,⟨2,0x251dffdee25cd7200041c,0x1111010000121,[.raw 2 0x1577fdd 29 0x1360223342d312330052f032b0221021d0219021702160c1202102d19]⟩,⟨2,0x4b7a1a439fd7c0e05c4e46,0x101101210001,[.raw 2 0x375ddfd 43 0x6e3f373b01a53937330f306e2c032a1e1d081c081908172c12080e02bb1b0142013b01300224022202030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3779.length) := [(0x45d0f4767bf2072b8891b4,0,41),(0x3d217e5630d69b8d00ad6c,0,42),(0x6a9a6ef7b46afa07a434f4,13,13),(0x2c1c67f60dc009cb55ce24,13,22),(0x1ba5b6a0a30fb4f295604c,13,29),(0x1e187d0a627cf669585a14,13,43),(0x72e83ce5c3ee75db1af9ba,13,54),(0xc4bf67292ff70eaeb80bc,15,43),(0x78b9b578e075dde791a916,15,50),(0x9c582fb35f5c208812c1b8,15,52),(0x43d301cd0ab1c74f7fa3b0,15,57),(0x45504cfb6edc50d1ca862c,16,29),(0x25e2477f0464bc4ba11294,16,43),(0x92a92cb2dd1ecd85e6b6b6,16,52),(0x2bf1e81d25158a9ebc8424,16,57),(0x1ef40d0cdfc324838e9140,18,18),(0x2b6f0ae46edc9885623bb0,18,29),(0x795f19f4fd0c07e141ffe4,18,50),(0x1ac8d9d22c975d491a7800,18,57),(0x356331f27200b19af40ae18,18,64),(0xdb974a2ad9610d8afda650,19,57),(0x53290357ec88ac7dab49da,22,52),(0x8960355fe5f4d5429ad730,24,24),(0xcea25a896e9d117f53c4,25,29),(0x19584a42cf6cb3924946e64,25,58),(0x78b9ead6881241bc6940e2,26,50),(0x15bacfec0ddf4abadaabee2,26,52),(0x9c8265dc1dcb66d4080068,26,58),(0x129331be5a0748c70c4ce6a,27,66),(0xefa1c98cba81820b180e,29,41),(0x17ac678ea9a87ac10d9c450,29,51),(0x52ef599012c45f39771866,29,64),(0x786dcfb24bf5f9135d8480,30,52),(0xfb4d795f8ba5dd76dd328e,30,66),(0x2e3d698a1e6f88b5be4b8e,31,66),(0x682133424657a5d17e44b0,33,34),(0xfcdb7c28f52b98599168fc,33,36),(0x90a04a6fea8c8f8158ef8,33,50),(0x3b85939e665815538b06e,33,54),(0x4153ffb00cee97e58bdeaa,33,61),(0xd6a0cadfe20015f53173dc,33,66),(0xa2316ddde33c73a6a80684,34,38),(0x2246a1d3d1f8887b1930a,34,41),(0xc1b497836925fbc89263b6,34,43),(0x125911ddac3bb65d7917636,36,38),(0x23f91a44ad8141cbcecf22,36,42),(0x2472fb8d9f73cbb00ac206,36,43),(0x195c0e235881001b1a6774,38,48),(0x175d010376cef2bd059d08,38,61),(0x4eaa58bbfa5e1b4cf55bdb,38,66),(0x3664122275f2fab72b2da9,39,48),(0x22d2614d8ecd00ae5d3082,39,58),(0x2729d6ce9141ce7a93a74e,39,59),(0x13abce378dde0a66f57264,39,66),(0x435d2f08b30ff42b67dc,41,43),(0x3cc8a045f0c14fcc824114,41,48),(0x6e0e121bb65480c5c5e11c,41,52),(0x36b8a4173cb461f37841ff,41,54),(0x64c44a304c8614130fbcbe,41,66),(0x23b277dd551045f79c7930,42,51),(0x74686b1512fe324491a16,42,57),(0x19cef6f098835e7e7df18,43,43),(0x6205b6c7877e7af1809d75,43,48),(0xe57d4981289702879f19c,43,50),(0x22dc8c489d20139d737011,43,51),(0x2bb2304541d062dd9e0d6d,43,66),(0xeebb22845a4ed20b633d37,52,52),(0x392a2597e64f8fceabeb58b,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3779

namespace W113Vega13.C04.N3781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,70231,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,695,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,52175,0x100120111100,[.raw 2 0x37df55f 19 0x142013e023d013b013901350231030f013002]⟩,⟨2,0x1e89f,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x197a1,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x2fb83,0x1102111000,[.raw 2 0x3f5f57f 12 0x13f02030401320130012e06]⟩,⟨2,34520,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,54694,0x110201000110,[.raw 2 0x35fdfd7 8 0x13c020142020304]⟩,⟨2,28411,0x110101000211,[.raw 2 0x35ddff5 10 0x13c020004013b020304]⟩,⟨2,0x3e326,0x1001010200110,[.raw 2 0x1f77fd7 10 0x143020131020a020006]⟩,⟨2,9384,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,14667,0x110012001111,[.raw 2 0x35f7f55 12 0x12e020304013f0132013006]⟩,⟨2,55566,0x1110210001111,[.raw 2 0x15f7f55 12 0x13d01320130020008013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3781.length) := [(5905,0,0),(11412,0,1),(11620,0,2),(11510,0,3),(11509,0,4),(11430,0,5),(11248,0,6),(11605,0,7),(11451,0,8),(11431,0,9),(11781,0,10),(11752,0,11),(11500,0,12),(0x43e21f,0,48),(0x4cd47b,0,50),(0x2dd7a,0,52),(0x17a193,0,57),(5715,1,1),(11456,1,2),(11516,1,3),(11501,1,4),(11526,1,5),(11492,1,6),(11553,1,7),(11511,1,8),(11599,1,9),(11415,1,10),(11392,1,11),(11542,1,12),(5809,2,2),(11473,2,3),(11511,2,4),(11483,2,5),(11308,2,6),(11591,2,7),(11508,2,8),(11537,2,9),(11549,2,10),(11490,2,11),(11518,2,12),(5740,3,3),(11512,3,4),(11518,3,5),(11507,3,6),(11450,3,7),(11505,3,8),(11477,3,9),(11480,3,10),(11493,3,11),(11491,3,12),(0x2d703,3,24),(0xb4e07,3,26),(88157,3,43),(0x14f0fb,3,45),(0x90c81,3,55),(0x23907a,3,58),(0x117d86,3,64),(0x10d699,3,65),(5743,4,4),(11493,4,5),(11485,4,6),(11478,4,7),(11508,4,8),(11446,4,9),(11516,4,10),(11527,4,11),(11473,4,12),(5759,5,5),(11550,5,6),(11448,5,7),(11515,5,8),(11468,5,9),(11425,5,10),(11424,5,11),(11479,5,12),(5869,6,6),(11401,6,7),(11493,6,8),(11577,6,9),(11303,6,10),(11354,6,11),(11500,6,12),(5740,7,7),(11444,7,8),(11445,7,9),(11576,7,10),(11569,7,11),(11491,7,12),(5734,8,8),(11505,8,9),(11468,8,10),(11525,8,11),(11422,8,12),(5706,9,9),(11412,9,10),(11407,9,11),(11509,9,12),(5882,10,10),(11739,10,11),(11475,10,12),(5871,11,11),(11480,11,12),(5737,12,12),(0x96096,12,48),(5018,13,29),(0x871ce,13,58),(0x51ddb,14,36),(0x1e613,15,52),(0x54149,18,52),(0x393ce,18,57),(0x6d983,22,52),(0x4da99,23,52),(0x1069e4,24,34),(31648,24,36),(15490,24,43),(0x5d687,24,50),(32389,24,61),(18611,25,52),(64154,26,29),(0x73a2f,26,48),(0x721e5,29,35),(69886,29,49),(0x3a465,29,51),(83610,29,57),(0x2a87f,29,62),(52098,29,64),(0x42f7d,31,36),(59726,32,52),(0x76e99,33,36),(0x28a6e,33,61),(88582,34,43),(0xa5490,34,55),(0x1bdd1,34,57),(0xf4424,34,59),(0x14b553,34,65),(0x7ca9a,35,65),(0x182e2b,36,52),(0xc2512,36,54),(0x202fe3,36,55),(0x1cb84,36,56),(0x833f3,36,57),(0x317a9c,36,58),(40977,43,48),(15826,43,50),(46038,43,58),(5828,43,64),(3014,43,66),(60155,43,67),(0x51a5f,48,53),(0x8118e,48,59),(0x4780d,48,64),(0x166a5a,48,65),(0x16f711,49,65),(0xe93fc,50,50),(91170,50,52),(879,51,52),(0x53224,52,52),(37126,52,57),(0x29b22,52,65),(0x241e2,54,57),(0x25db5,57,57),(0xb79e5,57,61),(0x45238,59,61),(0x1c18b,61,62),(0x979ff,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60584,![0,3,-2,0,4,-2,-2,2,0,0,-3,1,0]),(7982,![4,-1,2,0,0,-1,-3,2,0,-1,4,3,0]),(124,![40,-7,21,0,2,-9,-34,15,-4,-9,35,29,-2]),(1919,![4,22,14,0,-9,-11,2,0,29,-40,-2,-16,20])]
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
theorem conclusion : AffineWireTree.Solves t3781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3781

namespace W113Vega13.C04.N3782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x3c843d71b43eff74539b1f2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x63f5e8e785a0ed9f2baef48,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1320130012e06013f020304]⟩,⟨2,0xe5a669310df34cbfc1c5b5c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x7281be654e73297557130e0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x1d59032a63c132a9c39991d0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13c020142020304]⟩,⟨2,0x15380843c3a3a349f002980a,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13f020004013d01320130022308]⟩,⟨2,0x14d90348e6cfcfc1ceb2ff2,0x110021000110,[.raw 2 0x35fdfd7 8 0x13e020142020304]⟩,⟨2,0x159364616427f09e632097a6,0x110101021001,[.raw 2 0x35ddf7d 26 0x143021940193b193a1934052b032902261e1a0a190a18019615]⟩,⟨2,0x142bc9fb8b742d6a7ffadc66,0x110210001110,[.raw 2 0x35f7f57 12 0x13d02013f01320130020008]⟩,⟨2,0x3084ec3103fd650ff4a0ef0,0x120100111100,[.raw 2 0x37df55f 25 0x28431441283a14391434012b50221820021c020f6915013002]⟩,⟨2,0x1be6dcdfb90b8b9905311de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xd7a4e41e6a16f82fbc17dc4,0x1100100111200,[.raw 2 0x17df57f 31 0x1320219430a3f0f3b19380f3705353230192e0f2c022b041b021828004b1b]⟩,⟨2,0x13666541cdfa2f5034a6dafa,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x5c4aa0bc89d1d6c76ef2ff0,0x1201110001,[.raw 2 0x3f7d5fd 12 0x13f020004013d0132013006]⟩,⟨2,0x8abf004714421ed1467f864,0x110120001110,[.raw 2 0x35dff57 10 0x13d0201350133013006]⟩,⟨2,0x916b226ec00504a2c5958a2,0x110110001120,[.raw 2 0x35d7f5f 29 0x13d025a431e423c401e3323301e2f052b0a22181922160a1302127819]⟩,⟨2,0x38f1c09439951bc436de1fc,0x110101020011,[.raw 2 0x35ddff5 13 0x1943012b01291907013b020304]⟩,⟨2,0x46570ace5f4fc05591ff402,0x1001120110001,[.raw 2 0x1f5f5fd 8 0x14202013e020304]⟩,⟨2,0x1952835369fa1ac3724196e,0x1001210111001,[.raw 2 0x1f7757d 8 0x142020304013c02]⟩,⟨2,0x357195d688b9a2260516454,0x1001100111200,[.raw 2 0x1f5f57f 6 0x14102012e02]⟩,⟨2,0x7e75f9f565d9c6fa5cdbaec,0x111001020011,[.raw 2 0x357dff5 29 0x19431440053b05340f2c012b081d021a0616020d2315013b0224020306]⟩,⟨2,0x2b08833eea582ff0ee0d43e,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x1350133013006013d02]⟩,⟨2,0x2afbc3450716d080b8048b6,0x1001100111201,[.raw 2 0x1f5f57d 8 0x141020004013e02]⟩,⟨2,0x2c157b7befc3e6a6d4a610a,0x1001010111201,[.raw 2 0x1f7757d 6 0x13502013c02]⟩,⟨2,0x7ef8249adb4aa34b9023678,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x849623af0d15e043f10b4b6,0x1001101010021,[.raw 2 0x1f5ddfd 25 0xa430542053a053405330f30012b021806120a13013d022304]⟩,⟨2,0xc0974b171eb6d340fb5a5b0,0x1000110121100,[.raw 2 0x1fd775f 29 0x13b022402030619431440053b05340f2c012b081d021a0616020d2315]⟩,⟨2,0x1b664cae2062d0a3515d36c,0x1011010200111,[.raw 2 0x1d77fd5 24 0x1964301963b1930062b062a052932226e1602ac11013102]⟩,⟨2,0xb6605aafe44158b640e98e0,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x671dca8c3dd63c4dc353b0,0x1111010000210,[.raw 2 0x1577ff7 10 0x13a0201370224020006]⟩,⟨2,0x12f07c4a76c19c6363309c,0x110201011001,[.raw 2 0x35fdd7d 11 0x143021942012b01271907]⟩,⟨2,0x163bc08ecf1ce7cb95bb3db8,0x110102011001,[.raw 2 0x35dfd7d 32 0x1430201964001963e4b3b323332300f2b032a07270a19781732160a15039019]⟩,⟨2,0x1339baa1087fb8f9311158d2,0x1011010200110,[.raw 2 0x1d77fd7 38 0x1fa4001fa3f02933a01fa3401e130142b092a012901c81614150a14640f06a0190131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3782.length) := [(0x175c6eec57f6526a734e2ef4,13,13),(0x90528f092731a38e12deebe,13,45),(0xe634d12e197988511f9d2f0,14,14),(0x11e4ae4f3d153f72af83cf0,14,43),(0x29d5249d22de2f2e9edcc3ec,15,16),(0x49ec200cf113e7a88033a86,15,43),(0x17ded17667636fa837bd0c10,15,57),(0x2cbc0c15cdbe83fd6b45578,16,43),(0x90528f092731a38e12deebe,17,51),(0x6d7230509345722ef10f5fc,18,29),(0x4139d558e84711473d0807a,18,38),(0x137cde9fcef139f92e4acde4,18,50),(0x4bf1b4d7502f74e877324c36,18,64),(0x55bea73b7d7d991c0388bbc,19,43),(0x3bd1393b225c6262d0310c96,19,64),(0xef7da4d82a01941dfaa6c44,22,22),(0x35494145a01fc04154df9d8,22,41),(0x1b92c31a19c453d7e06e29c,23,24),(0x405dbb3c0a76f748e2eca0a2,23,59),(0x2272d56d733383719b94017e,23,63),(0xfb07d356a2196686c0b9064,24,24),(0x3974f4b5167d45f2a981a79a,25,59),(0x1ce1005fefd9c1171b688b14,25,66),(0x62a4b46d087cc49c35e4d3c6,26,58),(0x7a31693ddb3782556213a0de,29,49),(0x3b31957e9c974d1489a6924,29,64),(0x90528f092731a38e12deebe,30,52),(0x5d2737a4b0ecf82aa7f87a,31,43),(0x270e98e0932900e36f08cf8c,33,67),(0xf10093ccd2949251de5a6f0,34,38),(0x8218dae0bd2e427b1eca3be,34,41),(0x59689d91df82cdb7caf58ea,34,42),(0x220490abd4de5a360059186,35,41),(0x27547f068dfc9f058ec7c5e0,36,38),(0x2490b87b0cb8fb6cfb1de0e,38,48),(0x3c65f7862b88e900a698c1,38,51),(0x3a4ff5867f185a78d94dc2,38,61),(0xb45d066e062fa1262b66c5,39,43),(0xd5c34ee749574b6c269fc4c,39,45),(0xa484bde91fbfa71980f9f1,39,48),(0x27fbf44c212593ac3e147a7,39,51),(0xa3261ffdd36c43512295a1e,39,52),(0xb0750af2ed776ba5bac4ea1,39,58),(0x1831493164b1802e1a9e163,39,63),(0xc27c23f22bfb3d7bc241ab7,39,67),(0x11e1947cece0921dfe06817,41,43),(0x80779f40c61b4e47cb4252,41,45),(0x63a36e1a1e7bab25afe44e0,41,48),(0x15f2008c2931636d49f979b,41,52),(0x16c5613ef32e2cad6cf0bcdc,41,67),(0x105b89863e0c6567de4833,42,43),(0x3116e8e0d1123d6fa3f312f,42,44),(0xd8e3bb276e7f97691d64545,42,48),(0x8c01caef89bff6deb34f48c,42,51),(0x4400b2068fe371715c041,42,56),(0x33cece9d1cb10224e3e7e1e,42,63),(0x5b8d529decf02eed0070ac,43,43),(0x1f00e4173d75402477550ba,43,51),(0x5a32b65f6abdcb49d77b17b,43,60)]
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
theorem conclusion : AffineWireTree.Solves t3782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3782

namespace W113Vega13.C04.N3783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xa74c6bd00f596fd9498e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x13602013f020304]⟩,⟨2,0x12eb9cf993d5568b38d26,0x1011010200110,[.raw 2 0x1d77fd7 59 0x1fa4001fa3f02933a01fa3401e130142b092a012901c81614150a14640f06a0193c412339193719340a31012b05283c240a230221021722126919]⟩,⟨2,0x83de4820788cb8c014e8,0x110012001111,[.raw 2 0x35f7f55 34 0x191413c3719351e32012b0c21241f021a0c160c0f180e01aa0301cd19013f020c04]⟩,⟨2,0x11a3a98aec874bded30e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2d836fd0180971683f2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013f020304]⟩,⟨2,0xe23f823aba511187929e,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,0x7219678fd81d0310fd80,0x110101000211,[.raw 2 0x35ddff5 10 0x13c020004013b020304]⟩,⟨2,0x67ffb7d5f100522e57d2,0x111021000011,[.raw 2 0x357dff5 27 0x12c0228411437143514341432012b502418180217020f500c5517]⟩,⟨2,0x1432ab2cade742005f6fe,0x1111021000011,[.raw 2 0x157dff5 36 0x1e41053a19361e3001270c120a0d550f284114390f371434012b1e240220181802173c13]⟩,⟨2,0x1a3eddc07d1c5b81ffcb8,0x110101020011,[.raw 2 0x35ddff5 31 0x19641019634019633062b01294621781d04d80c02ac0003db13013b020304]⟩,⟨2,0xb101eb1cace8ebf906f0,0x11010200110,[.raw 2 0x3d77fd7 63 0x2de41644002ac3f02933b01fa3a01c83802c5347d2d202b072a64226e1c01be1607841b374114391937053519340532012b46240a230221241201960c5a19]⟩,⟨2,0x51a6be95fa517c7c0e38,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xee8511b55fec07590e0,0x1111010000210,[.raw 2 0x1577ff7 10 0x13a0201370224020006]⟩,⟨2,0x561d8ef71ffeeda9a848,0x1111010000211,[.raw 2 0x1577ff5 8 0x136020137022404]⟩,⟨2,0xbe8471e2d0257bd4cea8,0x100100111120,[.raw 2 0x37df55f 33 0x2d3d46395032028931232d0c2b5a224a1d0e1c4a1a0e1838100e0f039f1b013002]⟩,⟨2,0x11ce7c981b200d05831de,0x1001010201111,[.raw 2 0x1f77f55 30 0x3a941112b012a01270a1f1e1a01aa1801b41601b41203f4130133020a04]⟩,⟨2,0x29f6eae080a78b2948bc,0x1102111000,[.raw 2 0x3f5f57f 10 0x13f020304012e020c04]⟩,⟨2,0xe873caf1824de0ae8016,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xc8de6161ab31f74caba,0x1001102110000,[.raw 2 0x1f5f5ff 34 0x13f020c040191413c3719351e32012b0c21241f021a0c160c0f180e01aa0301cd19]⟩,⟨2,0xb30281ea8904bdda7678,0x1001010121100,[.raw 2 0x1f7775f 31 0x13b020304019641019634019633062b01294621781d04d80c02ac0003db13]⟩,⟨2,0x962e77db81eb4d6bc42,0x110010200110,[.raw 2 0x35f7fd7 10 0x13e0222040128020c04]⟩,⟨2,0x2ea02883c3b03718b750,0x110010201110,[.raw 2 0x35f7f57 12 0x13d022304013f020c020006]⟩,⟨2,0x266d06c794eb8d09b702,0x120111100,[.raw 2 0x3fdf55f 36 0x284114390f371434012b1e240220181802173c131e41053a19361e3001270c120a0d550f]⟩,⟨2,0x7111a0e6ce25af4a36e,0x1110210000110,[.raw 2 0x15f7fd7 8 0x13a022404012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3783.length) := [(0xb48ef44e365693337b00,13,22),(0xe6abd60ff913aecba320,13,29),(0x64edc648d66540774dd2,13,43),(0x120f96655a54f12dd98,14,43),(0x6eab2111b3fd60575ee6a,14,65),(0x1638dc9f71cf9d90dae14,15,22),(0xd8514a6fcaef0d77802,15,52),(0x29a18d0029eb5aec9dec,16,43),(0x18e53fa291acb57d88b34,16,55),(0x3de311cb8ad543b96882a,16,57),(0xfde844425feea65a45a,17,43),(0x132cb984b7339c1e1cebc,18,18),(0x661e1596808f92b8b04,18,43),(0x5b15ecf827e324b5bbefa,18,64),(0x415314bdc4eafd1d268,19,43),(0xafeb5e91766a23c0fe2e,20,52),(0x35fb27175ecc5093ecee,21,52),(0x6d1ec014b2957c62c9f4,22,33),(0x1f701164b9abd9d8c0770,22,36),(0x1fe91a273999afca855a,22,41),(0x5f70b6dcde4948c6035a,22,43),(0x1471d4b784771d0d645ea,22,51),(0x100d23b2f5e737a59c42a,22,52),(0x8dc4b63f4700fcb0c9e4,22,57),(0x419d06ff410bd99013e2a,22,65),(0xfa6c55cc2013f4cc46a4,24,24),(0xbeadf940b238fc977bb8,25,54),(0xa504b080e5be5123085e,26,53),(0x7496bb0257c7c920a2d6,26,54),(0x67108cf98a080f999c2,28,48),(0x2ec17ee41d7d195d2c0d8,28,65),(0x384f35cfb9230b7c8f84,29,29),(0x76743133ebda87b6d01c,29,32),(0xea8fb1576688a23e8f0,29,41),(0xa310f7e4be4bc3d5152,29,43),(0x49929c22bc5bdb2acf36,29,52),(0x1b44b402224d3d462f950,29,64),(0x685b1b166658931c5e584,29,65),(0x87123ee3f224b6385c1e,30,48),(0xaf885154544215f4d10a,30,58),(0x16ecdd7acf45ec3e4754,32,36),(0x245ca38ce964737ecc4,32,43),(0x2912ca21af3bf7068cf36,32,52),(0x457e7d8bff777bc7c9126,32,60),(0x16b17dc9b1b301f198938,32,61),(0x2b2a88336b5554e1250,33,33),(0x3db19860e68d2bd10df8a,33,50),(0x165206279fe32100ed5aa,33,52),(0x63dc6eb78f97bb5fca8b6,33,65),(0x9ab1767851565ee12f9e,36,38),(0xb49387d98ee34bcca706,38,50),(0x3736015fa37bc3876d32,38,52),(0xe0fc406f68b5e77b0389,38,65),(0x98231526f5ca8802ce3a,39,48),(0x29799a26b96cce6e156a,39,55),(0x1ec3f9c0046a7b8d3ac5,39,58),(0x23857c645b6f21b3681e,41,48),(0x33defdb99a9de9ed57bf,41,52),(0x27d120fac0e0a51e74d,41,54),(0x473e2de780246f24ad70,41,58),(0xf901209e9e737e45d04,43,48),(0xcd67837da9abb99e292,43,50),(0x5c7ad841a0e96ed64e0a,43,60),(0x40498534b282473e57a5,43,64),(0x1872c4172875a976182df,52,52),(0x6542645eca040b985de71,60,60),(0x6fc6ba4761ab0b96cf8f5,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3783

namespace W113Vega13.C04.N3784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x2768389a48bc0f20e9688,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1f60c417f330adda738ce8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xcfef40f25f9f6a92120a4,0x1002100111100,[.raw 2 0x1fdf55f 11 0x193e012b01261907012c02]⟩,⟨2,0x1decb8d9385c37d7f88e38,0x100120111100,[.raw 2 0x37df55f 10 0x13d0135013306013002]⟩,⟨2,0x2aabefd25eea69c66fba0,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x20b6239686280128a70ab8,0x1102111000,[.raw 2 0x3f5f57f 14 0x13e0137012d022408012e020c04]⟩,⟨2,0xf56c0e554a12f32c96018,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13e013d013b013101300a012e02]⟩,⟨2,0x7c5d9671b9bb7fc61c823c,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x128012f0a63fd1166a29cc,0x1011011000021,[.raw 2 0x1d75ffd 33 0x130020a3d69392334733201e631462d0c2b14224a1d0e1c4a1a0e184610039f1b]⟩,⟨2,0x4698b23b26cf86c0c29c,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x13e013c013b01330130012f020d012e020304]⟩,⟨2,0x63a250b6a9887edfeaf68,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13e013c013b06012e020304]⟩,⟨2,0x3abeb31c2c23d52f949b94,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x13e013b012d022408012e020304]⟩,⟨2,0x443e13fd12ce14f9c35ce4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x28607a1c904bbf85df1408,0x2101111000,[.raw 2 0x3fdd57f 12 0x13e0137012d022408013602]⟩,⟨2,0x2904399f6041e5e1f49d58,0x1001200111001,[.raw 2 0x1f7f57d 30 0x13e024b3c0196330196304b2d072b01290126461f1e1b1e183c0f02c517]⟩,⟨2,0x1e15e611b9137645dd8354,0x110201000110,[.raw 2 0x35fdfd7 8 0x13c02013e020704]⟩,⟨2,0x98767e7fe1a038dc4d734,0x1001010110201,[.raw 2 0x1f775fd 12 0x13e013b012e06013c020304]⟩,⟨2,0x97ddcb77b6eb9a2deb294,0x1112010000111,[.raw 2 0x15f7fd5 12 0x13602013e0137012d022408]⟩,⟨2,0xe967a1ac1370af1e47acc,0x200101111000,[.raw 2 0x3fdd57f 6 0x13102013602]⟩,⟨2,0x2f2fed4a70cedf5f926430,0x1011010200110,[.raw 2 0x1d77fd7 39 0x7d3e7d3c03a93b04a63a7d3405a33304a630112b07297820038616781409fb19013e0131012e06]⟩,⟨2,0xb48bbca926e4f09fb5bc,0x1011010200111,[.raw 2 0x1d77fd5 37 0x2ac3e193b193904d83602ac340d2b012a022904a6220a1d281602f2150a0f0a941b013102]⟩,⟨2,0x1b6ad00bd603c8cafab418,0x100102110000,[.raw 2 0x37df5ff 23 0x1330205370a300221021f02180216020e0a0c0a030f13]⟩,⟨2,0x26605fe23fea67840cd92c,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0xfc8263697aef0e2534960,0x1011210001111,[.raw 2 0x1d77f55 27 0x6e3e323a19380a365530022b0e21221f0e1804140a0f7817013302]⟩,⟨2,0x598ea84163565f41f4750,0x110012001111,[.raw 2 0x35f7f55 19 0x12e020304013e013c013b01330130012f020d]⟩,⟨2,0x1d2b9c638fadfa336ff64,0x111201000011,[.raw 2 0x357dff5 14 0x13e013c012c06013b0224020306]⟩,⟨2,0x1fce216f4ddf656b9de050,0x110210001111,[.raw 2 0x35f7f55 21 0x13e013d012e06013e013c013b01330130012f020d]⟩,⟨2,0x346bc38ebe2a73151a76c,0x112101000011,[.raw 2 0x35ddff5 12 0x13e013c012c06013b020304]⟩,⟨2,0x18b479a1c7ad37d07bbd34,0x100101210001,[.raw 2 0x37dddfd 27 0x13e0133012e06193a19371934192f012b01271e160a100a0d6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3784.length) := [(0x5e79e5d45a5b59f80c2b88,13,13),(0x27102a305216cd740749a0,13,16),(0x130ecfcffc34071b89ae68,13,22),(0x1362bbc492215493e0b118,13,25),(0xaa440b2dd8095bee857f20,13,48),(0x1cd3a3c8005a912de68c08,14,14),(0xd7109b5db70d3c83f2c794,14,45),(0x541fb4f58069ae081680c8,14,58),(0x4266fbbc58571afb551898,15,15),(0x807c8a4f580ab24a82bf0,15,43),(0x2ae86445e3d5d3cb1e8258,16,33),(0x2b64082cdcd7b8ac287728,16,57),(0x2e4a3835056b3ea8f127b8,16,59),(0x3323c8ad6524cfce40acf0,17,49),(0x3765264ef3cd09de2779e0,18,18),(0x537a5e386587c36f23f58,18,43),(0xe338e37aece800c02111bc,18,50),(0x15e32d3755cb6502b368a8,19,43),(0x1024e51f4bdb2d4a20cda8,20,43),(0xf6b1ce836d6d667806d344,20,52),(0x35437034d74ffe77fde69c,21,52),(0x117db2feea143e2ec956c,23,43),(0xb925e27d1063d2111542a8,23,62),(0xcf644784d904f1444a9c,24,43),(0x5f567132b3d42d2709b5b0,25,62),(0x164fe0a6056a12aa80d7c,26,43),(0x4e4f213b12f2d2acb7e37c,26,52),(0x12ea20d3c02666ed64bea4c,26,58),(0x1672a252a6b535519ffe31c,26,62),(0x2011ef85675ce0bf2f6dd0,28,49),(0x6ea986fb63f47cf5147ca0,28,51),(0x143422b46f057f6f7fe4a0,28,52),(0x524ea9b894f9ee430f819c,28,57),(0x2498e50236c0b054aceab8,29,46),(0xb8b4497167dea484520ac0,29,49),(0x15217c13de72b6ba91bb390,29,51),(0xb2248e9de7c29ca399b874,29,57),(0xb8a768906efe4fc2faa400,30,52),(0xf2667c4e72da37a07fe74,32,43),(0x51c69052b0796ac6855a9c,32,52),(0x68d7871d7c54e62a34ed8,33,33),(0x28cdba043e533bd927988,33,43),(0xc13a8f4c5a09a96acae17c,33,52),(0x112dba3aa602b44d07631,38,43),(0x7f2b85155c3eebf0ed730,38,45),(0xf38c8bdda4d33b70e499a,38,48),(0x1b0d62bb9b61c375f70379,38,49),(0x28f0f67677fe08505f3552,38,51),(0x79ecbf61f9f25ba524ae3,38,52),(0x4910c97d6894c4222657fd,38,62),(0xe4b962045678bd431fa5c,39,45),(0xa67c143d5480cfdb46f6a,39,51),(0x120903cf859f5040bbdde,39,58),(0x65c2343369bcf6516c356,39,59),(0xe801fe540c42688263aa,41,43),(0x1e30bae6fb868d7d4b4510,41,52),(0xdb2e89d09b077e69ee05e,41,59),(0x3d113612f30a3a794055b8,41,62),(0x1770c0da9e10fececbf21a,42,46),(0x14ee2e7940e33a3a5aaee,42,59),(0xf90dc2129c445941226a8,43,47)]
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
theorem conclusion : AffineWireTree.Solves t3784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3784

namespace W113Vega13.C04.N3786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3140c60930c1cba59af05fc,0x1001100110200,[.raw 2 0x1f5f5ff 13 0x193e012b01261907012e020304]⟩,⟨2,0xfbfceab72b540de06cce6b0,0x1002100111100,[.raw 2 0x1fdf55f 13 0x193e012b012632031909012c02]⟩,⟨2,0x31ea61f34cfa92e68df2ef8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x86a94854418f760e1391d04,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x89c983117d006b5797ae85c,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404012c020304]⟩,⟨2,0xb794ff1c21165c33476676c,0x120100110100,[.raw 2 0x37df5df 16 0x13d013c013a013901340a0130020304]⟩,⟨2,0x11b01ea308a42e99111afeec,0x1021011000011,[.raw 2 0x1f75ff5 16 0x13002013d013c013a0139013402030c]⟩,⟨2,0x1153ff876e51e901fb38698,0x1012011000011,[.raw 2 0x1df5ff5 31 0x13002233e053c143a463919381e372d32462d012b0a1d0c1806124603691b]⟩,⟨2,0xe503487ddce3f720ac6654c,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x4f86377d778dccb07f8e08,0x1011011000021,[.raw 2 0x1d75ffd 30 0x130023739193437326431282d062b221d061c221a06180412221001c319]⟩,⟨2,0x30d0d45953b7d7fb005e6ec,0x1001012110001,[.raw 2 0x1f775fd 12 0x1350133013006013c020304]⟩,⟨2,0x91031101d245bdd51d4410,0x1101210000,[.raw 2 0x3f5ddff 18 0x13e0137012d022408013602240223020308]⟩,⟨2,0xeacccd090aaf6ddf88a5dd4,0x2101111000,[.raw 2 0x3fdd57f 14 0x13e0137012d022402030a013602]⟩,⟨2,0x1294191643cbb0f853312b80,0x1001200110001,[.raw 2 0x1f7f5fd 33 0x13e021934193101af2f01af2d092b032701260a2101b41f0a18460f140d03db19]⟩,⟨2,0xee3fc89436a8fc39ce22730,0x1002100110001,[.raw 2 0x1fdf5fd 30 0x13e02733a733701a52d012702261421381f141a0a160a1201b403029817]⟩,⟨2,0x5c11c7b7f3bdd979059dc8c,0x1101200110000,[.raw 2 0x177f5ff 33 0x13e013a0131060a3e0f3d0f341930052f012b02210420181f061802160a032d19]⟩,⟨2,0xfb7aed7a58c25420450f6c8,0x110201000110,[.raw 2 0x35fdfd7 10 0x13c02013e0207020306]⟩,⟨2,0x422f5bcdaf50a7a4e33faa0,0x1001010110201,[.raw 2 0x1f775fd 15 0x13e013b0135012e0209013c020304]⟩,⟨2,0x589c78dd3de81dfc943ff00,0x11211000011,[.raw 2 0x3d75ff5 29 0x1e3e0f380a340a332830142d012b0528101f061d021804173719013202]⟩,⟨2,0x717b49ff7bd2f34a11de750,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13d022d3914381934192d142c012b121e081d021c021b0a1a2610018c19]⟩,⟨2,0xa47fa615e27dd93e8a48674,0x200101110000,[.raw 2 0x3fdd5ff 8 0x133020136020304]⟩,⟨2,0x47cdc556b59b816d98a22ec,0x200101111000,[.raw 2 0x3fdd57f 6 0x13102013602]⟩,⟨2,0xdb039dfe69c677ddded4b4,0x1111010001210,[.raw 2 0x1577f77 27 0x13a0203040f3e463d1e3c143919340533142e012b101f0c183215]⟩,⟨2,0x5ede8194bc48c17a31a6368,0x1110210000111,[.raw 2 0x15f7fd5 16 0x136022404013e0137012d022402030a]⟩,⟨2,0x4e3a7ec9b770df4792cd34,0x1110010200111,[.raw 2 0x15f7fd5 18 0x12e0222020c06013e0137012d022402030a]⟩,⟨2,0x7f8d93c6081af4a932c2de4,0x1011010200110,[.raw 2 0x1d77fd7 29 0x2ac3d02ac3a02ac34112b062a0529062705266e1604bf130131020004]⟩,⟨2,0x95badaa1b35a49d33ebd2a0,0x1011010201110,[.raw 2 0x1d77f57 27 0x193a19371934192f012b01271e160a100a0d6413013e0131012e06]⟩,⟨2,0xc4a63265a83cd4dc748cdd0,0x110012001111,[.raw 2 0x35f7f55 19 0x12e020304193e19331930192f012b0126320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3786.length) := [(0xa9e41a9969797a3062346b6,3,38),(0x2e12f0bd0b52c3305a74f168,13,13),(0x7a14b6cdc7d6805413fc500,13,16),(0x2a18702c5ae43ff2e9491f8,13,18),(0x2409317f80fe77ac8ba41de0,13,22),(0xb777b1a95f1466a6b7d7a10,14,14),(0x28d13ee6b37332c483d62610,14,45),(0x16ef5f4e3f461beed8bcc4d0,15,16),(0xa6e1d236c7bca901be495c8,15,57),(0x18cf06f4f809b945fc6cb98,16,24),(0x2283f2ffb5b8caa34c96160,16,33),(0x50d282a180dbee4760b5830,16,43),(0x131b193008f83a7fee16b0b8,16,57),(0xfdfabe54d4a6bfb09bcf9e8,17,49),(0x14a9bf72849e80b2d4edd0f8,18,18),(0x4e936ff738fc13f233c714,18,43),(0x2143c18b03ee841fb3f3a0c,18,50),(0x52643d555374f94748dfba4,19,43),(0x4ff4aa63ce3474eb1fef61c,19,50),(0x3a683aeb18c3a652b4c36e6,20,43),(0x210e8fb43f23acf4c307d9e8,20,52),(0x6f59dec88cd42e98dd610c8,22,24),(0x2e337dd143ba1b7647c19a0,23,43),(0x5f841fee1857188e02c52ac4,23,62),(0x3a0933be4ddb0be6cb9592,24,43),(0x1f73ab0c3b327fe466716ccc,25,58),(0xc0d118672a2e26b0a436700,26,52),(0x32a6275c926cc9890909f148,26,58),(0x314c9b1269cc3b637dc0e108,26,62),(0xa89b4eb84363c729f8b0faa,27,52),(0x282e340e67ebad51d4d58d64,28,51),(0x17fd468aeb09a2e1d00e79de,28,52),(0x14107237c68b225bbe661c8,29,35),(0x1e551b4b424a67c89f11820,29,43),(0x66868b21bef1a3dd87dd6d48,29,51),(0xce7cf684a46a7d708fcef88,29,61),(0x70d8616b4ed2639cf862262e,30,52),(0x6f59dec88cd42e98dd610c8,31,31),(0xb4adada55591c0c08620dec,31,45),(0xc040e185ad7a6335269a9f8,31,60),(0x61a1a8b2a76faff600bcdd8,32,33),(0x73667966dbaba72e366fdc6,32,43),(0x2c11dc1b21165a10081ca032,33,52),(0xd3607b8577a82c4596844b0,34,38),(0xb20acad70078815086a2e38,36,38),(0xda337123b569696156fe415,38,49),(0x3f6ba7be47177ed01570372,38,52),(0xa6d8d4ff079a70eb726c731,38,62),(0x18cd07da384a4cd260baf9,39,43),(0xba306d8cfff26983e4309c2,39,45),(0x147256e7b0aae663c9d9812,39,58),(0xa7bf0f32fea194d24802fc8,39,61),(0x4e8c3c8ba5ecf57e81b685,41,43),(0x2e1eb75d9eaa4a0ffbab31a,41,49),(0x8f71987073bcf32948fd1a7,41,52),(0x16b061f244d42f3b92bbfe0,41,57),(0x42c04cd66ceac652f8a1ac4,41,61),(0xc39055bfeecbf6ca161d302,41,62),(0xff937a271859313dbbf68,42,43),(0x19f7868b31cc8db191f540,42,45),(0xacd08ff3d0813d2bba0d54,42,46),(0x3b611aa0ff2fd4b970b919c,42,58),(0x69ebbb000d8a8615d35f56,42,62),(0x2fe3b350860d55d23420083,43,51)]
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
theorem conclusion : AffineWireTree.Solves t3786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3786

namespace W113Vega13.C04.N3788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22e9c2fa3c8087a6,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x1dc24d8dcb1f7d14,0x1100100121100,[.raw 2 0x17df75f 29 0x132020a3f0a3d053905350f340a300a2c012b021f0217040d0a031419]⟩,⟨2,0x8bea23372105d06,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xafcab76e65c50a2,0x120100111100,[.raw 2 0x37df55f 16 0x13d013c013a0139013402030c013002]⟩,⟨2,0x327c007bf6fed6a4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x26613c307ecc93c8,0x1101211001,[.raw 2 0x3f5dd7d 10 0x12802013a0224022306]⟩,⟨2,0x12855883371a3150,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,0xa1204dc0f7f6528,0x110101001210,[.raw 2 0x35ddf77 12 0x13c020304013b0139013006]⟩,⟨2,0x68cd7fb67f0bd88,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x1b37982c9f70ffa6,0x1011010200111,[.raw 2 0x1d77fd5 32 0x2933d0293367d35029334102b102a0529321d01d2163215320f079d17013102]⟩,⟨2,0x126ed6045d1063f6,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x5a4d98e854ea092,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020304013302]⟩,⟨2,0x91e5574b85c0504,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a0224022306012802]⟩,⟨2,0x1ac14a8d7e0aa1e,0x1110210000110,[.raw 2 0x15f7fd7 8 0x13a022404012802]⟩,⟨2,0xa76c43ea190c890,0x110110200110,[.raw 2 0x35d7fd7 31 0x29339193602ac34193302932d112b112a05293c10320f04bf15013d020304]⟩,⟨2,0xfbafe3c8ee8a93e,0x110110201110,[.raw 2 0x35d7f57 30 0x2d3914381934192d142c012b121e081d021c021b0a1a2610018c19013d02]⟩,⟨2,0x29ab78d83fd06c8,0x2110110001110,[.raw 2 0x35d7f57 10 0x13a0224020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3788.length) := [(0x14fddc1262e4eed84,3,13),(0x2b324c1ec1695b84,3,16),(0x27e11e3b049010c38,3,49),(0x49ef387f18be0533a,3,50),(0x8e3903bed7b4544,13,13),(0x12e7afefa53e6054,13,29),(0x871007e50387d944,13,34),(0x257a0fc91ceecf6,13,43),(0xb971692fde7ea6ec,13,48),(0x46032a843a9cde7a,13,52),(0xa1e27c29007c41b8,13,54),(0x54c09e78120eaea,13,57),(0x4f52f33b7d2a97f,14,43),(0x836fbffaeab7845,15,43),(0x6d86d0492cef18cc,15,52),(0x31874e1561f2b,16,43),(0x3fb6048773d22c2,17,43),(0x266ccfcc659ad,18,43),(0x132398757762c12,18,45),(0xda591dab4719ce1a,18,58),(0x1ece647da73d4e0da,18,61),(0x6e6b47e9ffd2561,19,43),(0x57f3628d3886a3e4,19,52),(0xcb9900e3e53a050,20,52),(0x10c6dd6a500f2bba,21,48),(0x3ba1e158e57c222,22,43),(0xb2274bbf60c75700,22,52),(0x288e1789a450b60c,22,58),(0x3d27df5c8340774c,24,52),(0xbb911f17a8b1e91a,24,61),(0x2b36246ce76a00c,25,43),(0x9253d93f5a2ecee,26,48),(0x38410b0baef7fdd0,26,52),(0xca3b8e17df31d22,26,58),(0x64804a86b7119f0,29,45),(0x2c205aa5eb96f0c2,29,46),(0x41843e3b094df43e,29,51),(0x31e4517e08a2d3f0,29,52),(0x444a0a4897b7df2c,29,57),(0x185b16333b81c5fc,29,61),(0x5a9e36b9601f7ef0,32,34),(0xa06d4de9e7d90a94,32,36),(0x42c5e2d924d93d82,32,48),(0xb7a698a9913ffc8c,33,36),(0xd07e34049257a7a,34,38),(0x129bd63990e535492,34,58),(0x9c48e64213cf6c2,34,63),(0x1db1af683f2f591f,35,43),(0x4b2c107fc40aba74,36,46),(0x106789371bca47928,36,55),(0xd877f55687d540de,36,56),(0xa2d3893f4a2e71ae,36,57),(0x35de8d450c00652,41,52),(0xff83b0a6b40c40b,43,58),(0xaac46c9faec1cf8,43,61),(0xc8d6a567bfaaa8fe,44,57),(0x13c8d3d86b6e8563,45,63),(0x138a7302f36d4e268,46,63),(0x130e6fb312df2612,47,52),(0x10e9f9dd9b4af4b2,48,53),(0x6e1374b12040471a,48,59),(0xa3e24dc6fef6bbe,48,61),(0x14e3152a84678700a,50,50),(0x164bccdc9f2312868,50,52),(0xf12adac19d54c265,50,58),(0x195cc48a0539d374f,51,63),(0xe36ad10959c645fd,52,61),(0xa0ab932a12b7e0f,54,54),(0x292ba0c6fdb51b48,54,57),(0x3f7f90a4ac24761a,57,57),(0x3e9679c313331411,58,58),(0x39b08a9fb19f1e1d,58,59),(0x1b65a9a7b0c8ddd56,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3788

namespace W113Vega13.C04.N3789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3bfa2334f00d7b440,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x62198e01af93f916b0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x57797234b9ea5e74c0,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x18d5e6f94d0f8ea7d0,0x1001102110001,[.raw 2 0x1f5f5fd 36 0xadf3d4b3801c830032b122a7d280baa24322101d21d028418321401a0120da419013e02]⟩,⟨2,0x53e2dde1f37642e360,0x1011010200111,[.raw 2 0x1d77fd5 32 0x2933d0293367d35029334102b102a0529321d01d2163215320f079d17013102]⟩,⟨2,0xb1bd157aebf7e5abe0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x1a0945e72d9b0cdfa0,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,0x3a91c0307503831b40,0x110101001210,[.raw 2 0x35ddf77 12 0x13c020304013b0139013006]⟩,⟨2,0x8a326cef6900ae740,0x111101010020,[.raw 2 0x355ddff 23 0x19341932192f192d022b01270126281d0a0d6413013f02]⟩,⟨2,0x1569adca0cd8182f00,0x110110201110,[.raw 2 0x35d7f57 30 0x2d3914381934192d142c012b121e081d021c021b0a1a2610018c19013d02]⟩,⟨2,0x316bf8ae811a910660,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4d03675bfa15c445a0,0x101101210001,[.raw 2 0x375ddfd 45 0x643d01c83b02c539193802c53302de2c012b0b2a01e128781d28186e12078419013f013d013c013a013402030c]⟩,⟨2,0x2c82574d7eadac60a0,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13f013d013c013a01340a05390531052d0528021c021b021a04121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3789.length) := [(0x3d52b27e85faf41aaa0,3,18),(0xc1559e53570577b720,3,47),(0x380aaf4a55dd922f240,12,26),(0x55146979718130ff40,13,29),(0x758743ff3231c8b510,13,48),(0xfcb25b190370f82e50,13,50),(0x1141013821e44ed73e0,13,58),(0x3cdbec6dde571c11c0,13,61),(0x9b0cbb2e781ccde3a0,14,58),(0x1943e1cd1c089bceb00,15,36),(0x1d8e2ba989cc57bfda,15,43),(0xa0dfc70248e1343220,15,52),(0x1401914157cba0500,16,43),(0xab2bd2d066828e4820,16,61),(0xa0ed805f32815c1030,17,58),(0x114294a79a8f5aeb82,18,43),(0x2322b82321b26cc3cb0,18,50),(0x30e9074a3aa2fc9b290,18,61),(0x5d5b4f525e940b890,19,43),(0x7c2d82de814dc94710,19,61),(0x7aa39d8f544f89b78,20,43),(0x1c15b3e57d83666bd00,20,52),(0x87d983d97d82736a90,20,61),(0x3e6e03e4f6e2126a0,22,43),(0xaa10c7de4d7bc18cf0,22,52),(0x1681ada9234c2e1a6d0,22,58),(0xa529175cd29c4c1b00,22,63),(0x26fc740893b507d68,23,43),(0x9febcb5af375c121c0,24,34),(0x27f7b17e82bdc87140,24,36),(0x994d962c36c8660e60,24,50),(0x830e6e1a38c28c2930,24,51),(0x394f48c23bb198e290,24,52),(0x32f1ca9b736a56ea60,24,61),(0xd67ac749268d840c40,24,63),(0x21b97ee3b330ad8100,25,48),(0x104f2c5a05ba64182e0,26,48),(0x15feae371d610f52670,26,52),(0x9b5ae9d108bf459d30,26,58),(0xf607850776459d17a0,27,36),(0x8363bc3f4ac8892510,28,58),(0x6f78526a70a1df9ab0,29,46),(0x2e90106bcc0175acd0,29,50),(0x8bb51dd7f0d580f00,29,51),(0xdcbdab2ac5cef62c50,29,52),(0x649e3c5f804e65a000,29,57),(0x2f411ffd3898b0c80,29,59),(0xb96809fd7c10aacfc0,29,61),(0x14eac5d019d8f1014e0,29,63),(0x1c47169bd1f9ada3e60,32,36),(0x135cb72e1cb5e9572e0,33,36),(0x426e3934c60863d08,33,43),(0x15f8fdad6d197639bf0,33,52),(0x37554dadcd278fd320,33,58),(0x25cc937c9dd743e5f0,36,38),(0xbdcc4ca857630dcc50,36,57),(0x2f039402bb33d54c9,43,43),(0x17042845d3b5f39e10,43,47),(0x1169725f941dbae0e8,43,48),(0x1bf0b75e2595f75387,43,50),(0x25a864c501bac1759c,43,61),(0x25cee6d354b942490d0,44,57),(0xf9a8479636e0c13cd8,45,56),(0x1f8e130ed20b81dbe88,45,60),(0x113fd847b5331dc9718,45,61),(0x122414bbcd77c0f1368,47,50),(0x2e4ec8b790accb90,47,52),(0x18dd38ae96f7784c098,48,52),(0x14d0106412979b61668,48,61),(0x1f9aa8c3e7433655f28,50,50),(0x552746d4e92807f9258,50,52),(0xbbc4d03939b29beb70,51,56),(0x49d67248e14278bf00,51,57),(0x7ba8fc76934fc5aba0,52,52),(0x4186db0f1856faad0e0,52,61),(0x311fd3ae36a96b30a98,54,63),(0x3edc876a9aa8d3db28,57,57),(0x133de234cba5bb9b4d0,60,60),(0x697c4308c66ca7fc88,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3789

namespace W113Vega13.C04.N3790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25f2ff111d17eebce84,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53b05360a240a22021d04160415140f013102]⟩,⟨2,0xb5e37363c4f1469db4e,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xb0befa34f5667712940,0x111021000011,[.raw 2 0x357dff5 13 0x12c02193c012b012632241909]⟩,⟨2,0x5e051b184d114c896f2,0x1001010121001,[.raw 2 0x1f7777d 23 0x13c020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x18172e0854239d24caa,0x11011200011,[.raw 2 0x3d75ff5 37 0x48d3407cf3303f43008812c152b012a03f4280a1e141c141903901601d2150ca719013202]⟩,⟨2,0x435656d36202b6b0714,0x1011010200110,[.raw 2 0x1d77fd7 33 0x1963b01963a029333019630062b01290a2078163c1401fa0a03c2150131020004]⟩,⟨2,0x858d7cb09aa02e29406,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x28b95ebde57968ba2a,0x1100100121100,[.raw 2 0x17df75f 31 0x132022d3c193b233732340a334130192e022b02210c1f1c1d02170c0d691b]⟩,⟨2,0x118edb7619ca53afc02,0x100100111102,[.raw 2 0x37df55f 6 0x13902013002]⟩,⟨2,0x48cad696691df054acc,0x1001010200111,[.raw 2 0x1f77fd5 13 0x193c012b012a19070131020a04]⟩,⟨2,0xd32e459f679cce35052,0x1001010201110,[.raw 2 0x1f77f57 15 0x193c012b012719070133020a020006]⟩,⟨2,0x7e5efb1cfed686c9be8,0x100100111120,[.raw 2 0x37df55f 29 0xf3c14390a3232310a2d032b101d041c0a1a04181010040f5019013002]⟩,⟨2,0x7020c5b536a7ca6375e,0x1101211001,[.raw 2 0x3f5dd7d 10 0x12802013a0224022306]⟩,⟨2,0x4f799d67104c58a114e,0x110121000110,[.raw 2 0x35ddfd7 30 0x1963301963001962d0d2b0129072602ac24461f3c1b3c0f03db15013c02]⟩,⟨2,0x512625c46433217b93e,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3790.length) := [(0x1d236870a57130dacae,12,39),(0x9821e2f7c5a6181d6,13,50),(0x63a20487f9d746305ee,13,58),(0x109b0b3b37c9885f23fc,14,29),(0xfedd96c35311a00ebc8,15,52),(0x270c0fffa1bea1eea04,16,32),(0x1a591c6655f6d076b84,16,43),(0x1d7865ce9be3fce7232c,16,50),(0x85089b2b498b00bd140,16,59),(0x14e8f44a62b2a8dec2a,17,43),(0x79094d06ef8caf7f4c,17,50),(0xab58bf879380c311fee,17,51),(0x13ad30c3ebc88bf54c0,18,18),(0x6e8a9a56dc0a82f593a,18,50),(0xfcf2dfb250c0e94d86e,18,51),(0x44b98553da53a25b764,18,60),(0x3ad94d52a071d3c1a4,19,43),(0x759243c699a73e7cc36,19,50),(0x249d97de8b4064017288,19,60),(0x28f102f3d05514e3a86a,22,52),(0x67b3ee0fb5e2aec3f608,24,34),(0x39eb611ee0ad7c983fb4,24,36),(0x1df0f9ec4d0163e7e54,24,43),(0x1a97091a29ec92113dde,24,48),(0x63698be99e17c82fd58,24,51),(0x3f3bf2f1c474ecfefb8e,24,60),(0x9df9be79c12bc156d00,25,29),(0x27b066a475e1e156a24a,26,48),(0x210d0ce82e257b3f5376,26,58),(0xc5b2c369c6675dec78,27,29),(0x2deb97c40b197026bb8c,27,36),(0x10f01ce7f74a6fa20e3e,27,48),(0x401272c6e39d689a086,27,54),(0x2160f4d004d94e43abc,27,58),(0x208438ffa822d52b50fc,28,36),(0xc6927011a46a5d838a0,28,48),(0x284fee8a72d9f1f12a14,28,51),(0xb1570592ce52eec2668,28,58),(0xf7459787cea82f2320,29,31),(0x24d55a5d4bca02859c,29,41),(0x4952a5d9e4c0aae04a,29,43),(0x69c269f56d137f67062,29,44),(0xb9595aed60aceddbd5c,29,46),(0x1c808b7f3e2859f67be4,29,51),(0xe0649507628abc42d52,31,54),(0x5ba920f0c5762aab604,31,56),(0x496ce57145b52752c22,31,57),(0x679d608e3a61e3cdbf4,32,32),(0x6fdf9a0ca55007daf0,32,43),(0x276c26a6e31f6ab289a,32,50),(0x20230dd6ab7701e7932,32,52),(0x2c6d9c5bb38aa5e7c488,33,36),(0xd1e453e1c54fd7c0ac,33,43),(0x1d53b89f7d635a377202,33,50),(0x22389598c6a107dc23da,33,52),(0xa217e69e8d907613028,36,38),(0xe46f63918f49ccd0cc,36,42),(0x809bde94a228220fba,38,45),(0x17c68f00d9a222d4cf4,38,58),(0x1faf5abddeec6d350c,39,43),(0x19c7aab6d119adf089f,39,48),(0x29e95cb12a30997f264,39,58),(0x44801ca97844cb253d,41,43),(0x2c4d5334888e3673363,41,58),(0x3639e5501baff208bb6,42,48),(0x361cba510bb226bf39,43,43),(0x629d61af49e5df2b41,43,47),(0x5452d60023a09b9006,43,49),(0x304c89c6c2e4c7198d9,45,55),(0x1c2269ccacfd1318fb05,47,47),(0xecdde61d63757ad3ad7,47,49),(0x123b629c52cadff96edf,47,51),(0x8174a3a93c6bed725df2,51,56),(0x115ef175f9209db00ab6,52,56),(0x49c4e1ae1b7dd879f71,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3790

namespace W113Vega13.C04.N3791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x557ec,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,93319,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x2021d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x26459,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x28183,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193919363230012b6422021d0a1802161615020f280a6917013102]⟩,⟨2,55766,0x110201001011,[.raw 2 0x35fdf75 25 0x13b021939193632333230012b021d20180215020f280a3715]⟩,⟨2,1441,0x1101001200111,[.raw 2 0x177dfd5 29 0x472b242a0dd62314200a1e141a0a16141305d01202fc0e0ea115013402]⟩,⟨2,46685,0x110102001011,[.raw 2 0x35dff75 15 0x13b02193519331930012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3791.length) := [(6451,0,0),(12430,0,1),(12433,0,2),(11926,0,3),(12512,0,4),(12689,0,5),(12188,0,6),(11678,0,7),(12532,0,8),(11832,0,9),(11415,0,10),(11768,0,11),(11602,0,12),(0x576f8,0,22),(0x42d152,0,48),(0xf97f8,0,50),(0x3e68b2,0,52),(6543,1,1),(12005,1,2),(11376,1,3),(12098,1,4),(11989,1,5),(11988,1,6),(12456,1,7),(12144,1,8),(12568,1,9),(12231,1,10),(12398,1,11),(12548,1,12),(6337,2,2),(12046,2,3),(11357,2,4),(12779,2,5),(12725,2,6),(12015,2,7),(12308,2,8),(12525,2,9),(12203,2,10),(12102,2,11),(12581,2,12),(7212,3,3),(12328,3,4),(12459,3,5),(12382,3,6),(12021,3,7),(12507,3,8),(12992,3,9),(0x209c8c,3,10),(12433,3,11),(12571,3,12),(0x5211f,3,29),(0x759ad,3,56),(6473,4,4),(12190,4,5),(12049,4,6),(12408,4,7),(12485,4,8),(12367,4,9),(12073,4,10),(12412,4,11),(12202,4,12),(6299,5,5),(12271,5,6),(12018,5,7),(12339,5,8),(11950,5,9),(11918,5,10),(11986,5,11),(11856,5,12),(6181,6,6),(12316,6,7),(12134,6,8),(11994,6,9),(12558,6,10),(12238,6,11),(12130,6,12),(6127,7,7),(12211,7,8),(12188,7,9),(12462,7,10),(12223,7,11),(12296,7,12),(6130,8,8),(12079,8,9),(12135,8,10),(12245,8,11),(12093,8,12),(6184,9,9),(12075,9,10),(12271,9,11),(12278,9,12),(6519,10,10),(12363,10,11),(12360,10,12),(0x181743,10,34),(0x209f3e,10,35),(0xa82b3e,10,36),(0x19b6fc,10,45),(0x1178b7,10,49),(6166,11,11),(12293,11,12),(6126,12,12),(0x3f415,12,48),(7838,13,43),(0x7f9c1,13,48),(58370,13,58),(0x35572,13,59),(0x427da,14,59),(15775,15,43),(1138,17,43),(60431,17,59),(2641,19,43),(328,20,43),(11061,21,43),(0x3661b,22,36),(34988,22,43),(0x19273f,22,48),(0x86587,22,52),(0x3183f,24,24),(0x19f76f,24,34),(47470,24,45),(0x78a4b,24,51),(0x1a997,24,52),(68662,24,58),(0x7fe8f,24,59),(0x25f31,26,29),(2357,27,43),(3468,28,43),(0x44172,29,34),(0x3fd4e,29,36),(0x2150d,29,45),(0x7a00a,29,48),(0x789aa,29,49),(46697,29,59),(1528,30,43),(18466,31,43),(0x29ffa,31,58),(0x19bfd,32,59),(0x54e28,33,34),(0x195b6,33,58),(68347,33,59),(0x3fabe4,34,48),(0x1e4a02,34,50),(0x1c7622,34,55),(0x2c069f,34,57),(0x84f8e,36,52),(0x3d308,36,55),(13336,37,43),(1474,42,43),(0x192b9,45,55),(0xa1855,46,52),(0x66f20,46,56),(0xc3ee4,46,58),(0x1a456,48,48),(0x3ec55,48,52),(0x2dc45,48,53),(0x183f25,48,55),(0x6e4d1,49,56),(0x848c7,50,50),(0x7c14b,50,59),(0x95932,51,55),(0xe81c1,51,59),(0x739ae,52,52),(0x47cc6,52,53),(0x5724b,52,54),(0xd08c8,54,57),(0x139ab0,57,58),(0x1e1a7f,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(474,![4,40,-37,14,40,-24,-34,3,2,20,-30,9,3]),(392,![7,20,-14,15,20,26,9,-26,-40,-32,19,-17,39]),(452,![40,-6,24,17,4,-12,-28,35,-22,-9,22,19,0]),(1663,![40,-4,-2,-22,10,20,-3,-9,9,-14,-21,-12,-18]),(3495,![5,-9,15,40,-6,10,0,-13,3,9,-21,-4,-1])]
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
theorem conclusion : AffineWireTree.Solves t3791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3791

namespace W113Vega13.C04.N3794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x385bc0379c0d75d1bb9a,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xa4afe3aa9207908fe64,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0x3d7dbfd955fc15fd4d9e,0x1111010000112,[.raw 2 0x1577fd7 6 0x13602013a02]⟩,⟨2,0x1cf56f9cb55aa27a2d3c,0x111021000011,[.raw 2 0x357dff5 21 0x12c02143c143a012b2824081802170a0f080e2d11]⟩,⟨2,0x58cdc9444379b341fd94,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xe911792edb6d9ef345b4,0x1001010200110,[.raw 2 0x1f77fd7 22 0x193c012b012a1907013a01390131012c020c040a020d]⟩,⟨2,0x53e98fcbe2e4f36f3d4a,0x100100111120,[.raw 2 0x37df55f 30 0x1e13c03903904bf31202b072701e61d018c1a01a010460f07cf13013002]⟩,⟨2,0x322b0a870c45ae4980b0,0x11011200011,[.raw 2 0x3d75ff5 40 0x2de3a01963801af3403c2337d3001c82d03db2c062b012a461d4619028416018c1507e81b013202]⟩,⟨2,0x11c8600c5062bed589ac,0x1001010121001,[.raw 2 0x1f7777d 25 0x13c0200040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x6bccb12785610f2f423c,0x1001010121000,[.raw 2 0x1f7777f 25 0x13c02193b01af3a072b022a1e21461d460f3c0e0a0d01e113]⟩,⟨2,0x35d31923e034fbf20e30,0x110101020111,[.raw 2 0x35ddfd5 25 0x193b01af3a072b022a1e21461d460f3c0e0a0d01e113013c02]⟩,⟨2,0x1bfd6c0ff704c4654974,0x110121000111,[.raw 2 0x35ddfd5 26 0x502e012b012a01296e240a210a1f201b0a170a0f01b915013c02]⟩,⟨2,0x5559f7b5abf5e34a088,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x12f02012e022204]⟩,⟨2,0x6339a47a5a3e3c2f2b6,0x100101211001,[.raw 2 0x37ddd7d 26 0x13a01390131012c020c020b193b1930012b01273222320a320d]⟩,⟨2,0x4046091cfa7ca5b8d080,0x100101210001,[.raw 2 0x37dddfd 21 0x133020004193c012b01270a2014160a140a0d4b0f]⟩,⟨2,0xa6eea75a118cd172428,0x1110110000121,[.raw 2 0x15d7fdd 27 0x136022404193c19311430052f052d022b02210a1c021902161e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3794.length) := [(0x12d229ea605a205b248e,0,41),(0x6f8e9f2318e42613b3a,3,41),(0x4468a630bf2f1ca95fa4,12,25),(0x612fcda6888e06075a4,13,43),(0x63c0319ea797e9e6dd5a,13,54),(0x132c6cb5b078257d0ac8,14,54),(0x1da8043b2900bbb22688,15,22),(0x9b093b50553acefc9bf6,15,57),(0xd6bd9d3ccafc6b3814e4,16,24),(0x14e2f74ba193d2aeda02,16,43),(0x323c3c3d84b301af94f4,16,56),(0x265dab1fdbfe72c9400,16,57),(0x4e0064665131a1589214,17,50),(0x47d67adb078c8fccc47c,18,19),(0x6ac2e605204d0734d676,18,51),(0xb79819376aadffa728e0,18,60),(0x7a5c794d5c2cad9c4e0,19,43),(0xa2c33c6abf4ebf6c9172,19,50),(0x3b5b786ff5aae5ef29f0,19,60),(0x27203b6f85663c6d718e,20,58),(0x44a781cb4cedca22c0fc,21,48),(0xbe1f7f5b0df0667234,22,41),(0x129b4e258fc21cc23d1f6,22,52),(0x93859a6051922d59aa7c,23,36),(0x3ef924fd76c5f446f100,23,60),(0x1ba6c41568f93e79e9c54,24,34),(0x14e647698c86ccff917e,24,43),(0x570478e47b7a361b4cc2,24,45),(0x836e792df37cb37423d8,24,48),(0x64644e678958527dc2ee,24,51),(0x27d99151da60f872f91f2,24,60),(0x7fc6e478bb89feb3823c,25,29),(0x336cba3e6330be2ab526,25,48),(0x84b91f30f4fd88fecbc2,25,60),(0x109fea9ad68d11c2915ce,26,48),(0x73af7e297b6a967988b6,26,60),(0x29dc898778e1ec962360,27,29),(0x1df5f68a7b5df4066a30c,28,36),(0x7b097d9a684c2c67f9a8,28,51),(0xfa7a9ba8df0994c9086,28,52),(0x5484b1a6661bb05beba,29,38),(0x20268cf42bf7af28b14,29,42),(0x34a94b72d66d86f95e0,29,43),(0xb94498beb16dd26b8e0a,29,45),(0x2be4a5754e7857b1a2f8,29,46),(0x14f811adf9f28a62b298,29,51),(0xb33775a49c693e142fa,30,50),(0x7206258a57c5695deb26,30,54),(0xdf1d3e4631c84c27674,31,31),(0xa98e7d4a5963bb96e358,31,36),(0x1f1974968aa9d381b0a0,31,54),(0x6affafc5eefc87db46a8,32,32),(0x2ad56abdf02b103cfff6,32,50),(0x4db64c7914ad771b45d8,33,36),(0x294120186346fe85066,33,43),(0x12b87ba54a2fedf05c668,33,50),(0x769063dc507f99955942,33,52),(0x196391c97e0f523ffbee,34,38),(0x9c8c84b27eae86827c74,36,38),(0x2abeedca06c50404a80,36,42),(0x1eebba54cb6137a27c0e,36,43),(0x5292f8f4dff63b7c67a,38,45),(0x173f13a6716006c43d52,38,48),(0x16261ca24fdb9541f42,39,43),(0x1bfa1f8d6530903d9a8a,39,48),(0x17f3dd2ab9e966de152b,39,60),(0x150738acabe05b4d983,41,43),(0x30cba3087fa2f84f6f6,41,48),(0x4898a736c48bb7f463e,41,54),(0x82e7950933d46646024,41,56),(0x315bff66a29235f775,42,43),(0x11bffa3ed8ba1e6f5e1c,42,48),(0x2c39580395de9d9a541,43,43),(0x208fdf50c8fc3d7572da,43,48),(0xa11de80182d1d7db6b7,43,50),(0x2d5a94d4934d9453f5b9f,51,56)]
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
theorem conclusion : AffineWireTree.Solves t3794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3794

namespace W113Vega13.C04.N3799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xca4f5ff2948e92312f3c0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x5b66294ad150b7b64228c,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x73e98bfd4988e8d7a1e4a,0x100120111100,[.raw 2 0x37df55f 14 0x13d013b0131022402030a013002]⟩,⟨2,0x14a5e7fc32f83d744ca1a0,0x1100100121100,[.raw 2 0x17df75f 33 0x132021940283f323d018c3a3c37553469301e2d062b0a1f1e1d1e18620d01ff1b]⟩,⟨2,0xee51da67c515689e2ee0,0x100100111120,[.raw 2 0x37df55f 31 0x2d3e323d5f39323202ac310c2b501d021c3e1a14185010020f039019013002]⟩,⟨2,0x32c1dcf290fefc9b66af80,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x41beeb2aedf9fcdd199f46,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x10d13f98cbae4bd5b439da,0x100102110100,[.raw 2 0x37df5df 32 0x193c01963b01963a01963903c2330c2b052a0c2632213c0e04d8150130020304]⟩,⟨2,0x4677c11d1a31dbf6ea06e,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404012c020304]⟩,⟨2,0x2d4da3c2cb35373b9fee18,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x5d7a79538a6de23fdedfc8,0x10110200100,[.raw 2 0x3dd7fdf 36 0x1400206d231242b01270a210a200a1e0a1c141a0a1902de1602fc120a1002f20d079d1b]⟩,⟨2,0xeb15f966bf4468704aa2c,0x211010000111,[.raw 2 0x3d77fd5 10 0x13d0201320131013006]⟩,⟨2,0xbc5be6b8e9533d2df9858,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xa0ceefee1459ef5a95ffa,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193e012b012a1907013a020b04]⟩,⟨2,0x2b56c8e1ddbcf5c7a1f20a,0x1111010200110,[.raw 2 0x1577fd7 33 0x3903e02933d0293360390327d2d132b0d2a0e290e27032604a62307b617013a02]⟩,⟨2,0xfdf409a9d3ba520423ae8,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x12f02012e022204]⟩,⟨2,0x10061e020eb09b7f46b22e,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,0x1696811177e662d9a14094,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x22aae70e18025066303c0,0x1110120001111,[.raw 2 0x15dff55 14 0x1360224020306013b013a012d06]⟩,⟨2,0x9ab4b60f23972069e4ed6,0x110110001121,[.raw 2 0x35d7f5d 27 0x13d02240203062d3e2d332d30142f042b142304130e12040d4113]⟩,⟨2,0x4070caa0798af64a08f0,0x1110120000111,[.raw 2 0x15dffd5 14 0x136022404013b013a012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3799.length) := [(0x1470faa86384b5bbf783d0,13,13),(0xa7a1d83754cda4f2ea9d0,13,26),(0x4838c9adb50ec0a9a50ca0,13,34),(0x7aebe9e98bb2d80e51a18,13,43),(0x59267a9f3f36c413f30bf6,13,52),(0x741b736244505453cca1b8,14,45),(0x717561a3d5b7b1e138dda,15,43),(0xa3c125d5bc09e688b08994,15,50),(0xaf722fcf198b025f44c88,16,29),(0x94cfb94b8c21e8f6b684,16,43),(0x1ebb785b616f2220067f00,16,57),(0xaa458ab607ecbb54686e44,16,62),(0x28824018ba9b0be5e3e618,16,63),(0x7e818af4e06ef2e75dbf48,18,18),(0xb000f9f54659a0912c250,18,25),(0x3c5511176224cc18bf02c8,18,26),(0x637292a8965ae5bd92a5e,18,43),(0x2a3b1e969e747fc93d5ee8,18,45),(0x40d8bfe10dacbb7fbbac60,18,49),(0xc061d2916d668646cf85b0,18,51),(0xd85e342bdfd89ba524e9c,19,43),(0x51172d9202bf1a8c96629e,20,50),(0x2eaefb125f912ca5695a0c,20,58),(0xbfb92aaa903cdfe65d98a0,22,36),(0x6c1f0bd97ba66117c51678,23,34),(0x5c81be619de002214cc6e8,23,58),(0x334d292258e04a0980351a,23,62),(0x19671c6ecd624fa0e90cd18,24,34),(0xe3e7fa210697a660936f2,24,43),(0xb81d02cb139a1e4e908be4,24,48),(0x1e2b7af40017de9c3d572,24,50),(0x114cc64355ecd50a4106ca0,24,58),(0xf071f14772828c3b994a96,24,62),(0x6f6ff0b11a3064fc17735c,25,48),(0xa409f02ea44a63012619b4,26,34),(0x425fd98745d95da32ab66,26,43),(0xec2968531e304a2bb81efc,28,36),(0x3a7b58cc4f4bbea2174afe,28,45),(0x1c8e9bf50c0a4c3c675680,28,64),(0x7d4106e9b30a11de094a28,29,34),(0x7e2e7006e4c9bc87915e4,29,35),(0xd1c176bf8b9ab610c8f30,29,45),(0x43c1aefc763ee49c45bc08,29,46),(0x612dfc9f266126bde86160,29,49),(0x359b2141013dda24d767dc,29,51),(0x466b5bd889a1502b078e60,29,64),(0x2ebaa3637f4d54f3e5146,31,43),(0x4f59b91075315e95067220,31,61),(0x14333fddbf108bb6f630850,32,36),(0x416d59759db921fbb02416,32,64),(0x136021b964e23da408c60dc,33,36),(0x5032f5101ef5fd22f55d40,33,52),(0x4b4c54d1e6bf4c4af77ce,34,41),(0x330db5303564df7c839dea,36,62),(0xab5d826f6ad7fdbe15f,38,48),(0x19e369b288f625f54769d,39,43),(0x2a43f7e1eaf4665411b75,39,58),(0x264bb9e566433c9a4b9d,41,43),(0x15103dc80a4c0448d251e,41,58),(0x432815b44835ebb6a8ed,41,61),(0xab1100065db8c1b558a9d,41,62),(0x53c21d6289416445b47a3,43,49),(0x6107b9065bb706eb7af26,43,51),(0x100acb99cdbf8c40a42872,43,57),(0x6a693e75b027e0a8981325,44,61),(0x6ff27587ad68f12a92edc5,45,55),(0xb7c26ab235b0b2c6b8226f,46,61),(0x76983a354d5c5cd8c6ad92,51,63),(0x88ce6c030658574d4fea79,60,64),(0x1104126edc98b51a7765309,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3799

namespace W113Vega13.C04.N3800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xef661d3baf2f5297f60,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x8a06b3c43b0ce1dd2340,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xceaa1d3b93e7b701f540,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x132eb84f4d6d6728aa8a0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x24087a564c659afc91280,0x1100100121100,[.raw 2 0x17df75f 32 0x13202143f193d193b463a1e37373441300f2d032b0a1f141d0a182c0d018c1b]⟩,⟨2,0xca48f351fb296632cba0,0x10110100120,[.raw 2 0x3dd77df 11 0x1934012b012a1907014002]⟩,⟨2,0x8b859865a58b42d73200,0x1101001021011,[.raw 2 0x177df75 10 0x14002013c013b013406]⟩,⟨2,0x1a8110b8688f1011e8e40,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x161c5f1d79ac3ed61a60,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3c1e3b053001290a2216163c0d013102]⟩,⟨2,0x4b3d7253258306fbf200,0x10110201101,[.raw 2 0x3dd7f5d 41 0x13f02240402f74007cf3e07cf3301af3001af2d352b032701fa2301c81301d212461001dc0e09c919]⟩,⟨2,0x8dfd54654138ee29c40,0x1011010200110,[.raw 2 0x1d77fd7 13 0x193e012b012a1907013a020b04]⟩,⟨2,0xefbb542b47d2b872bde0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x29cf482f6419e5cdc700,0x10120101101,[.raw 2 0x3ddf75d 14 0x13f0224040140013b012d022408]⟩,⟨2,0x1ecaf47f87eaf69ea180,0x1101001210010,[.raw 2 0x177ddf7 41 0x2f74007cf3e07cf3301af3001af2d352b032701fa2301c81301d212461001dc0e09c919013f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3800.length) := [(0x3d06288714359f368f2c0,3,29),(0x5ecd57b7a13be930d200,7,29),(0x5217884f224947b0bdc0,13,52),(0x1aee3ca18ad927e324ee0,13,61),(0x152d3a040b0dacf281a2,14,43),(0x286bca312f0265ad54140,15,36),(0x237f852779063572727a,15,43),(0x407bf77ec072123eb4680,15,52),(0x5934685ffdf5c9839524,16,43),(0x29cc327753aa113b0340,17,43),(0x1ad473f93d6d2473700,18,18),(0x30ef95cf19a9fc8efe140,18,34),(0x10e857b1c4912217f000,18,43),(0x396f11f832401fd33d640,19,34),(0x20462b23292300f0661e,19,43),(0x18e2b7badc2dc1aba2780,20,48),(0xf3706e18faaff2afbe40,20,58),(0x3fc9f7da70430ce7ef00,22,34),(0x43bd03e84b78556645800,22,48),(0x4aea0681eeb282b030e80,22,52),(0x303fbb987b2c7eed460,22,58),(0xf32574e832ba9df9aa00,24,24),(0x139588ad2d023f8870e880,24,34),(0xce574c5ad9b2506adc4,24,43),(0x528829e423b24d6d63a00,24,48),(0x2351b9429f8eb721329c0,25,48),(0x8393a56df3c8e3d71200,26,29),(0xf677a329147974de83c,26,43),(0x223deca105dea35b459e0,26,48),(0x25efd0b871f07bd3f00,26,52),(0x294911d169451ed86c480,27,36),(0xff79d9af2ac7d45f1dc,27,43),(0x224d4535a3f0c0dddc4c0,28,36),(0x7b8cfd9e1a72f3d9c0e0,28,48),(0x4cb314124710c686afbc0,29,34),(0x81a9d071daed121fe080,29,35),(0xb15d1311bc664c4237e80,29,36),(0x88e3c87a3dcbffb6d52e0,29,45),(0x19539c76c1fb0d45ab740,29,49),(0x705074e847d6ecd6466e0,29,58),(0xe785dad5ccbe5cbe1300,29,59),(0x176c5db0bc86620286a40,31,52),(0x3562fb7188baa09b4c5c0,32,36),(0x3bb81c7414d18e6cdf9c0,33,36),(0x34b806376c8fc26c61080,34,47),(0x2291bd6e29b347505e3b80,34,58),(0x533717e1e93ca319cd440,34,62),(0x6d0783a9bb7277e3de0,36,38),(0x3a6cb7aa3dbf9c7a06a0,36,41),(0x8c9b2bb33d1832abfc0,36,52),(0x17db05904207b17faba9c0,36,63),(0x2e495920bb578969af6,39,43),(0xaedb49478ca5fc64b0,39,51),(0x7ebe7b3386a71ec2f0a0,39,63),(0x9998ec2e99cf7080b930,41,48),(0x3a2a24d7644e8d6780,42,43),(0x3c09b730904983aa97b5,43,51),(0x122a81e8c22b90aa3f5,43,61),(0x3976227974cc73457d5b0,45,51),(0x463942ee5c93fadd78b80,45,58),(0xe539e0aae2ea1b24e8a0,45,59),(0xb96afe579508c57889c0,45,60),(0x7e8f30bd29588e4132030,46,52),(0x4185bc89f550ff18ec520,46,61),(0xdc9cd9a515f490811620,50,50),(0xf3e5b6abaf949f286cf0,50,62),(0x19397407966ab7b7d0b40,51,51),(0x6d33d0eff17007b9bba10,51,56),(0x4c4d68d12fc7d0c731570,51,60),(0x48e3447e364ec42dcfbb0,51,63),(0x79df7f1e3d8027a6280,52,52),(0x3278f099e894bd0537df0,52,54),(0x1db8bec2f1b3c22668610,52,57),(0x88baa4a38a21dcaa7490,54,54),(0xc79ef25b937d7ffe003e0,54,61),(0x647e7197a5a07b8a2e7b0,61,61),(0x4e12e49d17d8b47a198f0,62,64),(0x3d04b39a36fd7857d1a40,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3800

namespace W113Vega13.C04.N3801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,25097,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x403eb,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2cae8,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,70520,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,66443,0x100120111100,[.raw 2 0x37df55f 14 0x13d013b0131022402030a013002]⟩,⟨2,22726,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,47904,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,17258,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020304013302]⟩,⟨2,82721,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3c1e3b053001290a2216163c0d013102]⟩,⟨2,0x19dd1,0x1011010200110,[.raw 2 0x1d77fd7 15 0x193e012b012a1907013a0132012c06]⟩,⟨2,0x1c21f,0x110101020011,[.raw 2 0x35ddff5 14 0x13f013d013a020a08013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3801.length) := [(4250,0,0),(8232,0,1),(8046,0,2),(8565,0,3),(8735,0,4),(8585,0,5),(8521,0,6),(8451,0,7),(8526,0,8),(8538,0,9),(8484,0,10),(8554,0,11),(8532,0,12),(4664,1,1),(10088,1,2),(8253,1,3),(7271,1,4),(8468,1,5),(8230,1,6),(8051,1,7),(8044,1,8),(8452,1,9),(8128,1,10),(8176,1,11),(8278,1,12),(5476,2,2),(7972,2,3),(7319,2,4),(7771,2,5),(7980,2,6),(8213,2,7),(8059,2,8),(7968,2,9),(8028,2,10),(7864,2,11),(7918,2,12),(4272,3,3),(8682,3,4),(8675,3,5),(8542,3,6),(8435,3,7),(8541,3,8),(8575,3,9),(0xae9eb,3,10),(8575,3,11),(0x9269ae,3,12),(0x4b68b,3,29),(0x34874,3,33),(0x170545,3,35),(0x3d058,3,57),(0x2798a2,3,58),(0x2da597,3,62),(0x12fca8,3,63),(4353,4,4),(9006,4,5),(8694,4,6),(8958,4,7),(8933,4,8),(8593,4,9),(8761,4,10),(8643,4,11),(8843,4,12),(4228,5,5),(8622,5,6),(8136,5,7),(8314,5,8),(8917,5,9),(8342,5,10),(8777,5,11),(8478,5,12),(4251,6,6),(8515,6,7),(8475,6,8),(8681,6,9),(8352,6,10),(8543,6,11),(8553,6,12),(4463,7,7),(8862,7,8),(7847,7,9),(9113,7,10),(8371,7,11),(8485,7,12),(4404,8,8),(8188,8,9),(8783,8,10),(8484,8,11),(8521,8,12),(4314,9,9),(8667,9,10),(8774,9,11),(8604,9,12),(3974,10,10),(8294,10,11),(8440,10,12),(0xa10b5f,10,36),(4334,11,11),(8576,11,12),(4240,12,12),(0x8fc0fa,12,34),(0x1afbfb,12,58),(0x236ee6,12,62),(0xdffe0,12,63),(6998,16,43),(0x10e7b9,18,34),(9770,20,43),(52470,22,34),(12527,22,43),(0x37593,22,48),(0xb60c8,24,34),(27857,24,51),(0x7a310,24,58),(0x82656,24,62),(0x3943c,24,63),(30424,26,48),(0x18c977,29,35),(0x57b80,29,45),(0x5c5ec,29,46),(0x7c4e4,29,48),(0x9bafd,29,58),(0x2b362,29,61),(0x974f2,29,63),(55009,33,63),(55578,34,43),(0x18b06a,34,50),(0xedb10,34,55),(0x82382,34,56),(0x27bd78,34,58),(0x412f28,34,62),(0x1d5ea8,35,48),(60002,36,43),(0x694b2,36,52),(0x14aa0e,36,58),(0x40223,36,62),(979,41,43),(1220,42,43),(1049,43,43),(7255,43,48),(15650,43,52),(34784,43,54),(18542,43,60),(47970,43,62),(0x67e6e,45,50),(0x68692,45,56),(46975,46,52),(0x8a12b,48,48),(0x33f77,48,54),(0x4d229,48,59),(0x10e567,48,62),(0x727c4,50,63),(0x4bcbc,51,56),(0xd6f85,52,52),(0x1035da,52,60),(0x257342,52,61),(0xb31f7,54,58),(0x1ce97d,54,61),(0x26109,54,62),(0xa1554,54,63),(0x995e8,56,58),(0x429a2,56,63),(0x57962,57,61),(0x5f0ab,57,63),(0x108cad,60,61),(0x34d3a,61,61),(0x4d7bc,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b0ca,![0,0,0,0,0,0,1,-2,-1,-2,4,1,0]),(460,![1,-1,-4,-1,-2,-3,-7,21,7,20,-40,-8,-5]),(86,![4,14,-13,6,-8,24,7,-40,-24,30,-15,17,3]),(168,![1,14,-10,10,40,-39,3,-7,-6,9,0,12,-12])]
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
theorem conclusion : AffineWireTree.Solves t3801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3801

namespace W113Vega13.C04.N3803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa80d8c1ca970d6619b4,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0xdf6da42aed0dc2b05e8,0x1001010101201,[.raw 2 0x1f7777d 23 0x13f020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x3d11552ef0d36458764,0x11211000011,[.raw 2 0x3d75ff5 31 0x233f693e23385f34018230232d012b261d061b041814170a1401b419013202]⟩,⟨2,0x25de6602b3f5a7a478c,0x1012011000011,[.raw 2 0x1df5ff5 29 0x13002463f193d0f380f370f345f322831282d022b221d081c0e186919]⟩,⟨2,0xb12130e82bc9e53eed8,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x57360e1d3abbe318e10,0x1001010201101,[.raw 2 0x1f77f5d 34 0x13f02643a643401af3319316430642f0d2b082902ac235a20781d78103c0d048d1b]⟩,⟨2,0x9c9c6dc34c6730cd250,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x18fc4663f2ac7f6a6c0,0x211010000111,[.raw 2 0x3d77fd5 10 0x13d0201320131013006]⟩,⟨2,0x86cb0f517d526ad2400,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xc54f483bcd37a9ac0c,0x112010000111,[.raw 2 0x35f7fd5 6 0x13d02012f02]⟩,⟨2,0x15369a6598e10bd4a258,0x1010200110,[.raw 2 0x3f77fd7 43 0x6873f643801e13403c2337d3004a62d2c2b042903c2225a1d28195a1806eb19013a02320130012c020a0a]⟩,⟨2,0x65b44fa2f5e1c6beb40,0x1010201110,[.raw 2 0x3f77f57 33 0x553f0a3d41341e31552d062b0a28081a0814161269150139013301320230020a0a]⟩,⟨2,0x48244b520b86d5dfe8c,0x11021010011,[.raw 2 0x3d7ddf5 36 0x323d463a32374b345530192e0a2c032b141d121802172c0d01a019013f0132012d022408]⟩,⟨2,0xfe195121c9415deda10,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x4464ed49f97f52d0c7c,0x100120101100,[.raw 2 0x37df75f 39 0x13f013e01340132012d0a1e3b193a0f344b300f2f012b0e21061d021906180616060f1c0d691b]⟩,⟨2,0x31a45e1f80d94b8db3c,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x12f02012e022204]⟩,⟨2,0xbfe4bab14989c16f16c,0x1100210101100,[.raw 2 0x17f775f 29 0x13f0132012d022408193a1e30012b0220161d0a180216020f1e0a3213]⟩,⟨2,0xa9b264301329ca09540,0x100210101100,[.raw 2 0x37f775f 33 0x13f013e01340132012d0a193a32325030012b0220161d0a180216020f1e0a3215]⟩,⟨2,0x4118bb29521c859ff60,0x120110100,[.raw 2 0x3fdf5df 16 0x13e013b01340601320130012c020308]⟩,⟨2,0xe163bb6ccb24b4cc198,0x120111100,[.raw 2 0x3fdf55f 16 0x13e013b013402030801320130012c06]⟩,⟨2,0x6b51f1fbd632f35ffa8,0x110010200111,[.raw 2 0x35f7fd5 8 0x12e022204012f02]⟩,⟨2,0x5f13d887dcf088185a0,0x110210000111,[.raw 2 0x35f7fd5 8 0x13d022404012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3803.length) := [(0x115e047564f5a77dd594,12,38),(0xb8f5bac359dfd371978,13,45),(0xed8e3c5a0e5b29cec48,13,63),(0x19a93d401140f7f75fd8,15,50),(0x6bcea00636792ce968,16,29),(0x43f0a4d06d52fa210c,16,43),(0x9e7d420ad1894143a8,18,24),(0x60882b5083aae2279c30,18,47),(0x760063d80a74ac26e48,19,29),(0x234b73e6eddc01245862,20,52),(0xdb05a6486580828d9c2,21,52),(0x57f6d3ea4f2846f45b8,23,43),(0x739f077383d6cd319b32,23,52),(0x717020acf2dce5b36884,23,63),(0x65c0601d88aeec4f9530,24,34),(0x23908737623bd008788,24,43),(0xaac649a52d98b439320,24,63),(0x21d0547d4d132c260bd8,25,29),(0x1e75a4a1c455df8b8fc,25,43),(0x4196923c68fbf0eda3f4,25,48),(0x2a7aaed32ac9166f104,26,43),(0x12bbd9d3382ab4f6cba0,26,45),(0x3471d0f2b348117f8fc,26,50),(0x543adf3bf611a2727e6,26,52),(0xa2805e7e307fcde0218,27,45),(0xa03a27a35a5069094c,29,41),(0x2e7f70f45c66082fe008,29,45),(0x5c0df4e20613fc2fea0c,29,51),(0xd980e74e44eede11e84,29,62),(0xe0905a84f8f46a29560,30,52),(0x2ff6a959d12731a198a4,31,61),(0x382927e3fdf789f05c8,31,62),(0x12f23f069b633236b520,32,32),(0x1fb77a4b4662a008aa8,32,43),(0x15ebaa6ea0a06cfdf3b4,32,52),(0xcd21e5dd354c6d281f8,32,58),(0x360bc627359e278d8fe0,33,36),(0x420392d1b3ec94f44a00,33,52),(0x4c472afcec7ec0ce61c,36,38),(0x6990112f885cf030a4,38,43),(0xfb52f835fc6e7c8d5b8,38,48),(0xa85552db9fb852bd642,38,49),(0x649aa45db10ed06eb7c,38,51),(0x78b35e7e80fe8a4f4e9,38,52),(0x26763bd03664bcbd6,38,58),(0x50b23563db367152f3e,38,63),(0xa125f77cf27ba462bc,39,43),(0x19fbb6285905e87ce6c,39,45),(0x1cbdd02283d3358d80c,39,48),(0x3d82cc9886733a38474,39,63),(0x6f4dc464909e9b49de,41,43),(0x59db73066325a98094,41,45),(0x1fbd30cfa4ef6416500,41,48),(0xb2b5477593ca23e8fbb,41,52),(0xffad55a1f300dc185b8,41,63),(0x72928198f0ad74d6e2,42,48),(0x77f08c8fb9c1db8088,43,43),(0x16e9900f85bd89edbc2,43,47),(0x4a61dc0d2f6e64e587a,43,49),(0x97b4eef182ad9e691c6,43,52),(0x1ca3efad012bbdfa0e0,45,61),(0x719e1f5e7c79889783ce,47,51),(0x3a3a25db9f86a2e7f52,49,55),(0x4c5525eca2b45efe824c,51,56),(0x24e43b43e7b5ab691f56,52,52),(0x1bb5d93299f88851f98,54,54),(0x4122c913b8b004a47c4a,60,60),(0x23e1fcea8b8e1d97ff26,60,62),(0xc331d8bd03bc9faf786,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3803

namespace W113Vega13.C04.N3804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb3d10d7,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x510b225,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x5a548b5,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x2a950bd,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0xb9f7009,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x7e33ee,0x111021001011,[.raw 2 0x357df75 10 0x12c020304013b022404]⟩,⟨2,0x252f2fa,0x1001010100121,[.raw 2 0x1f777dd 16 0x13e013b0130022202030a013f020304]⟩,⟨2,0x23cdd2,0x110010200111,[.raw 2 0x35f7fd5 8 0x12e022204012f02]⟩,⟨2,0x1e9e114,0x110210000111,[.raw 2 0x35f7fd5 8 0x13d022404012f02]⟩,⟨2,0x6e047eb,0x1011010200110,[.raw 2 0x1d77fd7 21 0x193b1930012b01273222320a320d013a0132012c06]⟩,⟨2,0x236c9b4,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3c1e3b053001290a2216163c0d013102]⟩,⟨2,0x19123,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020304013302]⟩,⟨2,0x96784fa,0x110101020011,[.raw 2 0x35ddff5 12 0x13f0139013006013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3804.length) := [(0xe68f0,0,0),(0x1cd063,0,1),(0x1cd276,0,2),(0x1cd363,0,3),(0x1ccf94,0,4),(0x1cd64d,0,5),(0x1cd60c,0,6),(0x1cd34a,0,7),(0x1cd344,0,8),(0x1cd2f4,0,9),(0x1cd44a,0,10),(0x1cd254,0,11),(0x1cd3a0,0,12),(0x217cd757,0,45),(0x2332bb13,0,52),(0xe6c3d,1,1),(0x1cd89f,1,2),(0x1cd1be,1,3),(0x1cd075,1,4),(0x1cd308,1,5),(0x1cd247,1,6),(0x1cd157,1,7),(0x1cd1a3,1,8),(0x1cd0b7,1,9),(0x1cd2db,1,10),(0x1cd143,1,11),(0x1cd343,1,12),(0xe6c42,2,2),(0x1cd1f2,2,3),(0x1cd2fc,2,4),(0x1cd167,2,5),(0x1cd073,2,6),(0x1cd228,2,7),(0x1cd1a5,2,8),(0x1cd226,2,9),(0x1cd108,2,10),(0x1cd22e,2,11),(0x1cd18d,2,12),(0xe69ca,3,3),(0x1cd393,3,4),(0x1cd394,3,5),(0x1cd39d,3,6),(0x1cd390,3,7),(0x1cd392,3,8),(0x1cd37e,3,9),(0x1cd38e,3,10),(0x1cd39a,3,11),(0x86f080ad,3,12),(0xdd631d,3,13),(0x183c1cec,3,17),(0x4d09a2e,3,22),(0x13a32ef,3,26),(0x5807bad,3,33),(0x887f66c4,3,35),(0xa0d9e3,3,43),(0x253faf01,3,47),(0xa54d423,3,55),(0xe67c2,4,4),(0x1cd5c0,4,5),(0x1cd821,4,6),(0x1cd210,4,7),(0x1cd40a,4,8),(0x1cd16c,4,9),(0x1cd40a,4,10),(0x1cd1b6,4,11),(0x1cd47e,4,12),(0xe697c,5,5),(0x1ccf90,5,6),(0x1cd4fb,5,7),(0x1cd275,5,8),(0x1cd598,5,9),(0x1cd3f5,5,10),(0x1cd455,5,11),(0x1cd441,5,12),(0xe69bc,6,6),(0x1cd35f,6,7),(0x1cd55d,6,8),(0x1cd3d1,6,9),(0x1cd1c2,6,10),(0x1cd602,6,11),(0x1cd012,6,12),(0xe6a2e,7,7),(0x1cd2df,7,8),(0x1cd45a,7,9),(0x1cd3f4,7,10),(0x1cd29e,7,11),(0x1cd4cd,7,12),(0xe6a41,8,8),(0x1cd2c8,8,9),(0x1cd30e,8,10),(0x1cd3f6,8,11),(0x1cd20d,8,12),(0xe6a2c,9,9),(0x1cd3ba,9,10),(0x1cd24e,9,11),(0x1cd4c6,9,12),(0xe6b0d,10,10),(0x1cd44c,10,11),(0x1cd592,10,12),(0x38ea524,10,43),(0x42ba190,10,48),(0xb6a38db5,10,52),(0x11ae9b324,10,62),(0xe69b9,11,11),(0x1cd312,11,12),(0xe6c3a,12,12),(0x1e76641f,12,29),(0x14a0cc5db,12,34),(0x3eaf2c4,12,43),(0x47ab99cc,12,45),(0x1620344d,12,56),(0x59c57ff8,12,58),(0xd8cabb,16,43),(0xe113977,20,58),(0x324f26a,22,34),(0x1a4a0a7e,22,48),(0xbec9517,22,52),(0x2f7049bd,24,34),(0x5d3e88,24,52),(0x976ffc0,24,58),(0x26f188b,27,52),(0x48dbd7fb,29,35),(0xe2bc0f,29,43),(0x12be3918,29,45),(0x68b8621,29,46),(0x403726f8,29,48),(0x1f87f11d,29,49),(0x5d14e7d,29,51),(0x12aee03e,29,52),(0xc6003ef,29,62),(0x78ee41c,31,52),(0x3076eaa,34,43),(0x628922a7,34,50),(0x7740b99a,34,55),(0x5bf0954e,34,58),(0x16934f6e,34,59),(0x47def1c,36,43),(0x21bacc44,36,52),(0x5e1fa,43,43),(0x164e8c2,43,45),(0x101081,43,50),(0x22df926,43,54),(0x1cf48f7,43,56),(0x290265,43,62),(0x26452c17,45,54),(0x134efbd3,45,56),(0x3edb36d,45,62),(0x4644aac2,47,50),(0x88bdc64,48,48),(0x2562c1f2,48,52),(0x241f8859,48,55),(0x2ca60b6c,48,59),(0x15ce037f,50,56),(0x26e15b48,50,58),(0x2f5f4435,51,56),(0x1a1feade,52,52),(0x264b30bf,52,56),(0x3cee9b87,52,61),(0x1a1c274e,55,62),(0x216bcc91,58,62),(0x76567e51,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x689e1,![12,28,-32,0,37,-40,22,-21,27,-10,-8,-1,-33]),(0x8ab1f,![36,-2,1,0,-10,8,-18,8,-8,17,-2,8,-40]),(0x51743,![34,15,-10,0,40,-25,-35,10,-1,15,-4,17,-11]),(0xe84bb,![3,-18,5,0,-3,7,-1,18,-5,26,-40,-21,-7]),(0xedcac7d,![2,1,0,0,0,-2,-1,0,1,-2,4,4,0]),(0x6728c,![32,-6,-40,0,39,-13,-20,5,13,40,-23,19,-4]),(0x293233,![5,10,-2,0,-4,19,-35,13,-19,14,21,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t3804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3804

namespace W113Vega13.C04.N3809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5c9ad,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,47677,0x111021000011,[.raw 2 0x357dff5 15 0x12c020141013d013b01350224020b]⟩,⟨2,0x227b1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2ba7f,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,61094,0x1011010200110,[.raw 2 0x1d77fd7 42 0x1913f0f3d4b3b2334193364307d2d032b10200e1d52160c151e1402931b013a01390131012c020c020b]⟩,⟨2,0x1fc12,0x1011010200111,[.raw 2 0x1d77fd5 34 0x7d3f7d3b643a01af3664341930192e042b052a0429321d01be164615058a1b013102]⟩,⟨2,6629,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,18666,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩,⟨2,36511,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3809.length) := [(10776,0,0),(21961,0,1),(22040,0,2),(22920,0,3),(22085,0,4),(22292,0,5),(22383,0,6),(21751,0,7),(21412,0,8),(22487,0,9),(21624,0,10),(21356,0,11),(22390,0,12),(10939,1,1),(22167,1,2),(22261,1,3),(21944,1,4),(22275,1,5),(22096,1,6),(21998,1,7),(21919,1,8),(22028,1,9),(22131,1,10),(21915,1,11),(22189,1,12),(11132,2,2),(22170,2,3),(22055,2,4),(22129,2,5),(21894,2,6),(22014,2,7),(21919,2,8),(21905,2,9),(22090,2,10),(21986,2,11),(22243,2,12),(10596,3,3),(22291,3,4),(21545,3,5),(21588,3,6),(22004,3,7),(22559,3,8),(20859,3,9),(23090,3,10),(23058,3,11),(22055,3,12),(0x26a40a,3,34),(0x633326,3,48),(0x57c7ee,3,50),(0x15da19,3,52),(0x4e085c,3,54),(0xd0350,3,65),(11046,4,4),(22099,4,5),(22146,4,6),(21824,4,7),(21851,4,8),(21888,4,9),(22295,4,10),(21953,4,11),(22305,4,12),(10888,5,5),(21784,5,6),(22093,5,7),(22314,5,8),(21658,5,9),(22213,5,10),(22418,5,11),(21842,5,12),(10947,6,6),(22141,6,7),(22380,6,8),(21719,6,9),(22296,6,10),(22499,6,11),(21862,6,12),(11050,7,7),(22032,7,8),(22436,7,9),(21645,7,10),(21801,7,11),(21785,7,12),(10832,8,8),(22897,8,9),(21251,8,10),(21314,8,11),(21957,8,12),(10842,9,9),(22332,9,10),(22863,9,11),(21341,9,12),(10865,10,10),(21356,10,11),(22662,10,12),(42759,10,36),(18582,10,43),(0xc5bfd,10,48),(0xedc1c,10,58),(10526,11,11),(22332,11,12),(11209,12,12),(0x55eb52,12,50),(0x35d962,12,52),(53663,13,29),(9816,13,43),(0x7da99,13,48),(0x19d4c,13,52),(1529,14,43),(4490,15,43),(0x368e8,15,48),(33616,16,43),(2574,18,43),(0x25706,18,61),(2332,21,43),(0x99c97,22,34),(15494,22,43),(0xecb5d,22,48),(0x2a3e1,22,61),(0x108d32,22,63),(0x267e1,24,34),(0xa9d38,24,45),(0x10448b,26,34),(0x71cfb,26,61),(0x3e052,26,64),(0x2cfc9,28,61),(0x7868d,28,65),(0x1d1fc,29,45),(0x2992c,32,61),(0x3de17,32,63),(97656,32,65),(0x696f8,33,48),(0x26d305,34,50),(0x2df0ad,34,52),(0x17b0f4,34,53),(0x2f0ccf,34,55),(0x12941b,34,59),(0xf693f,34,62),(61152,35,43),(0x25524f,35,48),(0x14001c,35,61),(0xaf0ca,35,63),(0x2d6b21,35,64),(24682,36,43),(0x91147,36,45),(0x218af4,36,56),(10358,43,46),(57919,43,48),(0x24593,45,58),(0x12bafe,45,63),(0x1176d3,45,64),(0x11de06,46,65),(0x11af38,48,52),(0x46d93,48,55),(0x219185,50,61),(0x3393b,52,52),(0x16eb52,52,65),(57737,53,65),(0x3239c,55,61),(0x1ce105,55,65),(0x7d4e2,56,58),(0x22656,56,65),(0x53266,57,65),(0xb96fd,58,60),(0x145da0,58,61),(0x15ded1,58,64),(0x15ac30,59,61),(60111,59,64),(0x6a952,61,61),(0xb4f3d,63,63),(84289,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(729,![3,29,-24,8,40,-21,-21,16,-3,6,-30,11,8]),(158,![14,6,10,30,21,-2,-2,-22,-23,-32,33,1,40]),(1900,![28,4,0,-40,3,-16,-16,8,28,-32,28,38,-12])]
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
theorem conclusion : AffineWireTree.Solves t3809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3809

namespace W113Vega13.C04.N3811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1dd7008b82ec1e64ff10,0x1001102110000,[.raw 2 0x1f5f5ff 34 0x19424b41323f4b3d193c193819333230322d012b0127141d1e1801961b012e020304]⟩,⟨2,0xf0bb84fc559cad524284,0x1001120111000,[.raw 2 0x1f5f57f 14 0x142013b012d022402030a012e02]⟩,⟨2,0x1bb464b51281e77b21b98,0x1102111000,[.raw 2 0x3f5f57f 35 0x19420a401e3d0a3a0f380f370a330531282d012b1428021d06184b1b01320130012e06]⟩,⟨2,0x26de1ade7d8d9ddf22138,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x4523ea163cac38b03918,0x1011021000011,[.raw 2 0x1d7dff5 14 0x13002013b0139012d022402030a]⟩,⟨2,0x818666768ab58da3b8c8,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x154456c9e60852ed9aea4,0x1011011000021,[.raw 2 0x1d75ffd 31 0x13002054255391e34553201a5313c2d092b361d0a1c361a0a18361002b119]⟩,⟨2,0xef47248b5d505d880eb8,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x142013b012d022408012e020304]⟩,⟨2,0x11a9ed33d58477c8c666c,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0xdcf1dae8910379cf579c,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1942012b01261907012c02]⟩,⟨2,0x124fd83f5b0b095d7f4f4,0x1100100121100,[.raw 2 0x17df75f 32 0x132023740373b373a143714355f345530142e412c062b101d0817220d01b41b]⟩,⟨2,0xe4600de1be9a4b716078,0x1001200111001,[.raw 2 0x1f7f57d 30 0x1420201963301963001962d0d2b0129072602ac24461f3c1b3c0f03db15]⟩,⟨2,0x31b80388905f9782dfa78,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x263d05222eafea63100c,0x1001100121001,[.raw 2 0x1f5f77d 34 0x1420201af407d3d01af3b01c83401c83103a92e4b2d1b2b0726320f01a00d04bf17]⟩,⟨2,0x4e1aa3a4b04bfd3c7e68,0x11211001011,[.raw 2 0x3d75f75 30 0x644232401e3a0f3823345530642d042b0528301f14170e1401aa19013f02]⟩,⟨2,0x1af4c4fdb5bdcdcf7868,0x1101100210000,[.raw 2 0x175fdff 34 0x142013f012d06323d4b3a193719347d2e192d012b2020201f0a1e2019521601e619]⟩,⟨2,0x52ebcc2eec5572edf358,0x1101211000,[.raw 2 0x3f5dd7f 37 0x19420a401e3d0a3a0f380f370a330531282d012b1428021d06184b1b01320130012e022208]⟩,⟨2,0x583a8b5779c041209824,0x112101000011,[.raw 2 0x35ddff5 12 0x142013c012d06013b020304]⟩,⟨2,0x6fdf65018794cc0c8da4,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x141022d3914381934192d142c012b121e081d021c021b0a1a2610018c19]⟩,⟨2,0x22b61ebf3ab248d7c2b3c,0x100102110000,[.raw 2 0x37df5ff 33 0x1330201963e4b3d4b377d3502de300b2b06265a1f0a1a3c161e0e01fa0303f419]⟩,⟨2,0x1936d57d94fdc95daee28,0x100101210001,[.raw 2 0x37dddfd 27 0x1420133012e0619341932192f192d022b0127012628160a0d6413]⟩,⟨2,0x78fa2bfaf2367b9aa734,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0xb904ab8da739816c7038,0x110012001111,[.raw 2 0x35f7f55 34 0x12e02030419424b41323f4b3d193c193819333230322d012b0127141d1e1801961b]⟩,⟨2,0xf0b3a1f4881729c429f4,0x1110012000111,[.raw 2 0x15f7fd5 35 0x1320130012e0619420a401e3d0a3a0f380f370a330531282d012b1428021d06184b1b]⟩,⟨2,0x8c06126fc98c76d4e2a8,0x1011010200111,[.raw 2 0x1d77fd5 37 0x7d420196417d3f7d3b7d39048d36039034102b0b2a0a29321d02b61601fa150c8e1b013102]⟩,⟨2,0xb1d64185804433af8470,0x1011010200110,[.raw 2 0x1d77fd7 44 0x4d8410ac63f01963b05ee3405ee3009b02d432b0c2a0d2925263c1d06d21601b41415a51b01420131012e06]⟩,⟨2,0x50f9241f559cc8cc4960,0x111010020111,[.raw 2 0x3577fd5 28 0x3240323b4b394b3619354b344b2c062b01260a1d1e0d019617013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3811.length) := [(0x459d7023cd07d1ca0efa0,13,13),(0x1bd0c4e93aecc62c3278,13,16),(0x2154e37656e3b8a1d8f18,14,14),(0x7fcda15738ee3086bd5c8,14,45),(0x27d9c8b3270c64e0150b8,15,15),(0x19ec8d5d53d8f6c44796,15,43),(0x2325bea44a2539e6cc700,16,24),(0x4d8883d15a15c11fd8d80,16,33),(0x654b40d5808054c2186a,17,43),(0x237468aeb6889af103d70,18,18),(0x3f586f55df05c357dd6c,18,43),(0x9a75f8d513898902cb28,20,43),(0x91307d8b107bf11416ab0,20,52),(0x15df98a63b701a12eb008,23,52),(0x8b93faa81a4a67a04d60,23,63),(0x6dbf78dc7c361ea38a95c,23,66),(0x578242c0018a4aea7a14,24,43),(0x14c7156a31716cb21bea0,25,45),(0xfbd2ec6363df07af40b0,25,66),(0x15e691da46609b960cf8,26,43),(0x29d16338ff00210c56dc4,26,52),(0xa524c2f117139a42d8218,26,66),(0x74d56549819bb4c614014,28,51),(0x148ca2062c6e63e36e98,29,31),(0x503bb86b5ae906e9ac5c4,29,46),(0x85260e871a1919284f9d8,29,49),(0x1d423a37677ad1fd1a7d4,29,51),(0x15d43648786361c6fba24,29,57),(0x72052d4b1d65e5027411c,29,58),(0x6395d2d6e23f340d15c10,30,52),(0x3802440d42ff7145b5c,31,60),(0x15f316ece7b4c6b85ff0,32,33),(0x35323dab35d14263f624,32,43),(0x2a4f4cc865d37ef9df6fc,32,58),(0x9a81ffc20bcbbb88d058,33,33),(0xbdcbef784fc37eb7d56c,36,38),(0x84e5c6a03c0294604894,36,42),(0x149e982a735e311c9cb,38,43),(0x757f464f7bd4f8c488e8,38,45),(0x3d5226a9e50cba7ea5a2,38,49),(0x81fa3bc2a40ef5896dae,38,51),(0x7c0b415feeec888d2796,38,52),(0x7919b25003ab026ebd92,38,58),(0x6e1b1c8ae9429df88be0,38,61),(0x245c19e7ead498198ab72,38,66),(0x176439277b1287c3f8d40,39,45),(0xa56708c8df750b25704,39,51),(0xc7d3ef108b35fd5518b0,39,57),(0x56cd4f17ffef0d71b178,39,59),(0xcf637b1af567ca809260,39,65),(0x20408c5f4dc27f052882,41,43),(0x76a568d10ef7d15bddde,41,45),(0x1925ee10abe138e7f46e2,41,52),(0x658e7e0df8b59dec394,41,61),(0xcb7e5ed338ec7eb25c4e,41,65),(0x29481c69bc4847f29ce56,41,66),(0x897c3f887b9838e86ef2,42,45),(0xcb58894a4435595c881e,42,46),(0x1c6f37d1752e23c523ac,42,48),(0x8effed42aec5a9123cde,42,63),(0xb885aab82808eaa6e1c4,43,47),(0x4190ff23614de1a2d769,43,50),(0x294568b4f6a2b082c212,43,52),(0x337ede04c98b9ba78ade,43,66)]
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
theorem conclusion : AffineWireTree.Solves t3811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3811

namespace W113Vega13.C04.N3813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4759f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,74901,0x111021000011,[.raw 2 0x357dff5 12 0x12c020143013b013a020308]⟩,⟨2,0x2290c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,65103,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020143022304]⟩,⟨2,0x2262d,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,77205,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x26288,0x1011010200110,[.raw 2 0x1d77fd7 44 0x4d8410ac63f01963b05ee3405ee3009b02d432b0c2a0d2925263c1d06d21601b41415a51b013a0132012c06]⟩,⟨2,22741,0x1011010201110,[.raw 2 0x1d77f57 27 0x19341932192f192d022b0127012628160a0d6413013f013a012c06]⟩,⟨2,29075,0x1110010200110,[.raw 2 0x15f7fd7 8 0x143022304012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3813.length) := [(1663,0,0),(3676,0,1),(3705,0,2),(3229,0,3),(3251,0,4),(3269,0,5),(3353,0,6),(3252,0,7),(3261,0,8),(3280,0,9),(3353,0,10),(3290,0,11),(3216,0,12),(693,1,1),(2581,1,2),(3725,1,3),(2813,1,4),(4367,1,5),(4203,1,6),(3338,1,7),(3761,1,8),(3540,1,9),(4547,1,10),(3532,1,11),(3702,1,12),(877,2,2),(3948,2,3),(4358,2,4),(3441,2,5),(3255,2,6),(4171,2,7),(3858,2,8),(3933,2,9),(3130,2,10),(3867,2,11),(4013,2,12),(1610,3,3),(3088,3,4),(3359,3,5),(3361,3,6),(3127,3,7),(3222,3,8),(3199,3,9),(3372,3,10),(3201,3,11),(0x1a69dd3,3,12),(49876,3,29),(0x3d1f5e,3,34),(0x1b464d,3,45),(0x413e3,3,50),(0x27bfc3,3,52),(0xe4df2,3,62),(0x1ca7e0,3,65),(1038,4,4),(4001,4,5),(4045,4,6),(2623,4,7),(3190,4,8),(2983,4,9),(4398,4,10),(3031,4,11),(3027,4,12),(1418,5,5),(2831,5,6),(3592,5,7),(3293,5,8),(3420,5,9),(2590,5,10),(3401,5,11),(3386,5,12),(1445,6,6),(3664,6,7),(3345,6,8),(3476,6,9),(2664,6,10),(3457,6,11),(3388,6,12),(1464,7,7),(3193,7,8),(3090,7,9),(3845,7,10),(3122,7,11),(3068,7,12),(1615,8,8),(3209,8,9),(3336,8,10),(3255,8,11),(3193,8,12),(1601,9,9),(3561,9,10),(3220,9,11),(3178,9,12),(1153,10,10),(3561,10,11),(3441,10,12),(0x683e9,10,48),(1630,11,11),(3180,11,12),(1585,12,12),(83065,12,43),(0x4f6183,12,50),(0x3cb40e,12,61),(0x145d3c,12,65),(0x22e88,13,29),(15572,13,43),(0x47a71,13,48),(0x2b749,13,52),(56366,16,43),(0x620a5,16,52),(12123,20,43),(30524,22,43),(0x2cdb2,22,48),(0x63599,22,52),(0x582f4,22,61),(9834,22,67),(0x7d103,24,34),(0x6caab,24,45),(0x5fc11,24,61),(46740,26,29),(0x39468,26,52),(3241,29,45),(41487,29,52),(0x4a2f5,29,61),(0x35b05,29,66),(0x4e19e,32,67),(43139,33,52),(13463,34,43),(0x33e4a7,34,45),(0x5c14f6,34,50),(0x19bc51,34,52),(0x17bbac,34,54),(0x114fce,34,56),(0x2606f2,34,59),(0x1f3ab,34,61),(0x37dde8,34,62),(0x3c5c8a,34,65),(20328,35,43),(0x1ee2f6,36,56),(336,43,43),(57405,43,45),(15531,43,52),(391,43,59),(2710,43,61),(62185,43,65),(0xec63d,45,48),(0x440b7,45,56),(59330,45,58),(0x170696,45,61),(0x117cfc,45,64),(0xae6dd,46,67),(0x10d1cd,48,52),(0x1f2f95,48,54),(0x4f32f,48,59),(0x113eb1,48,63),(0xdd6bc,48,65),(0x6084d,52,52),(0xf41f7,52,61),(0xfbac2,52,67),(0x4ebb3,55,61),(0x5e336,56,58),(0xe26ab,58,58),(0xda04c,58,60),(0xc285a,58,64),(47213,59,61),(0x207c9,61,62),(0xd0a6c,61,63),(0x1def83,61,65),(0x5c567,63,67),(0x15ad6f,64,66),(0x1163a0,65,67),(0xf9bf2,66,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(373,![2,28,-23,6,40,-23,-23,21,3,10,-35,9,8])]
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
theorem conclusion : AffineWireTree.Solves t3813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3813

namespace W113Vega13.C04.N3815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xcc4acc7aedab21eaa777aaa,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x2f5e7bd9966df318d819692,0x11011020011,[.raw 2 0x3d75ff5 30 0x46440a43143b3734192e052d1e2c032b061b141902161a0d018219013202]⟩,⟨2,0xdd2b38caa28c7c9750bc6ca,0x1100100121100,[.raw 2 0x17df75f 30 0x1320246440a43143b3734192e052d1e2c032b061b141902161a0d018219]⟩,⟨2,0x106e52819da2194cc25ff40,0x120100111100,[.raw 2 0x37df55f 12 0x14401420132022208013002]⟩,⟨2,0x1ec5d1aa080c751b7b0841e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x551ab156642db9aa8bf68b2,0x1001102110000,[.raw 2 0x1f5f5ff 34 0x464441415a3f283d053864336e30372d032b0a221c181814161201be1b012e020304]⟩,⟨2,0xa3a274dce96f7cf10508638,0x1102111000,[.raw 2 0x3f5f57f 33 0xf440f430a3d053a053805340f33142d012b0618041408122d19013d0136012e06]⟩,⟨2,0xa353b77d50a4dbaa7455368,0x1101211001,[.raw 2 0x3f5dd7d 12 0x128020142013d0136022208]⟩,⟨2,0x24346f59e808d0b899447e8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x208f7173e5877afadd805de,0x1110010200111,[.raw 2 0x15f7fd5 33 0x13602240223060f440f430a3d053a053805340f33142d012b0618041408122d19]⟩,⟨2,0x6d787b925c991903b9aaf86,0x110110201110,[.raw 2 0x35d7f57 30 0x2d3914381934192d142c012b121e081d021c021b0a1a2610018c19014102]⟩,⟨2,0x16fc2bbc7a3a5bf5da23f1a,0x1110110000112,[.raw 2 0x15d7fd7 8 0x136022404014302]⟩,⟨2,0x158e2c747fe9c19e0b2ce70,0x1112010000111,[.raw 2 0x15f7fd5 29 0x136020f440f430a3d053a053805340f33142d012b0618041408122d19]⟩,⟨2,0x1508977f2140fac289c48ba,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0x2fdf6a0d5a4f47e97de1698,0x1011010200110,[.raw 2 0x1d77fd7 42 0x4d8410ac63f01963b05ee3405ee3009b02d432b0c2a0d2925263c1d06d21601b41415a51b013a020b04]⟩,⟨2,0x3aeae0e8800371aec8374dc,0x1011010200111,[.raw 2 0x1d77fd5 35 0x7d4401af417d3f7d3b7d3903a93602ac34112b0c2a0f2902c0160196150ac619013102]⟩,⟨2,0x15eacecb8f0df3e8cb4388e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3fd93178cbc2ff1fea83b52,0x1110012000111,[.raw 2 0x15f7fd5 33 0x13d0136012e060f440f430a3d053a053805340f33142d012b0618041408122d19]⟩,⟨2,0x53143f8b5b8cb35ce01cba,0x1110110000121,[.raw 2 0x15d7fdd 29 0x1360224045a43143d41340a32232f4b2d072b08161e120a10120d6e17]⟩,⟨2,0xac84348dae80433f2f2de0,0x1110110001121,[.raw 2 0x15d7f5d 29 0x136022402030664437d417d343232322f01af2d0b2b01291e1301e113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3815.length) := [(0x2a72025a35bc91b9ab55e0c4,3,13),(0x159a58c33dc9a111b51a24b8,12,13),(0xd3871b7919c291118c08304,13,29),(0x13df050f1d72a4cb34ae930,13,43),(0xe632caa69ae72aed9c66aaa,13,50),(0x3216cf333e3148ebb0d8d2b4,13,54),(0x3c49ef00c9595a479dc60c,14,43),(0x1c33e02555e316d5e1a5594,15,43),(0x6d67704a96d6dca780006c,16,43),(0x23a685e434b7c994591dbf8c,16,52),(0x13fc83515dac644d4de03db2,16,54),(0xea285330c461f0d7733c5c,16,57),(0x62f92dd6cd16a0f006cb134,16,63),(0x28c82568eceb5aa9d117b02e,16,68),(0x7ee3e789cc458ff547840,17,43),(0x5f535affaea40b5b47c64e0,18,63),(0x3a0f2cdcddc70f94dc816d34,18,67),(0x1dfe12a9178b6c9569bf596,19,43),(0x10df099134373a646a44330c,20,52),(0x917811c92d391f2fb767614,20,67),(0x52ea76e276f7167a4a57f0a,21,48),(0x578dd98cd54fddeb672d9a0,21,68),(0x99493c41f470bea0bf76392,22,63),(0xa7fb927b025a1ce8bb0234,23,52),(0x9798ffd299497e6519cb88a,24,48),(0xe2b1a7318db1b97772b9eec,24,61),(0x2e28c6953f10ccb1cdcfd386,24,65),(0x1172762ff4d453d1650404c0,24,67),(0x401495094c7be11b577ac574,25,48),(0x222df4d7a18f4c36ca1469d8,26,34),(0x15b9f85069cc181760cf9a8,26,43),(0x361469070d1018833010199c,26,52),(0xaaddde332b51fc52dac67a,27,45),(0x7c6276a051b687b36c1e550,28,34),(0x1fb3e45c694fe8d9c8288464,28,45),(0xf668a11ad502a92f8aff298,29,46),(0xf8afbe5c34a11353dbe9602,29,51),(0x7fa108137a3dd4dff7c1c64,29,52),(0x990f07b5b84813b5dd502f0,29,57),(0x291bc142207077eda8e74906,29,58),(0x108770b83c36b9fd2457fd5a,29,67),(0xff1305a0a8a6cb0b099b9dc,31,36),(0x2148b030758ec82123a4fb4,31,45),(0x1e1b08cde77e452a8dee4f7c,31,54),(0x33927fffc961a55625a09060,32,36),(0xe3ae7aabc82d30e07a07c76,32,45),(0xccfc01aab1fafad920a9e04,33,52),(0x4676769e3bd752606f6c62c,34,38),(0x1ab36b970e16775f80b1804,34,41),(0x2a3faf15c71fd2c5b884074,34,42),(0x143fdb74adee69a5f454922,35,43),(0x450a78ddabee5a94791afba,36,38),(0x2178cda1995acd6e64ef3ce,36,42),(0x6742dab1ef6f68c80d54a8,39,43),(0x6c8fed698816f14725c71f,39,45),(0x1bc2fe6af7ba81195f4d744,39,63),(0xa0c1e783c9499998fbb180,39,67),(0x161b222bc844b659d65c8ba,41,52),(0x69eaeb2cc5fbf772869f41,41,68),(0xe425ec78b9ee794f282eb4,42,63),(0x60807d10509c68fa116b4,43,43),(0x323d4b42d221f6c60e345c3,43,54),(0x2259b3d615ccde374c10b09,43,57),(0x61c4079294249d9e8414f8,43,63),(0x360c0ff7708b18b059ca8ad4,45,45),(0x778642476126345dc558ffe6,46,68),(0x2010bdd87aecc84e7ad3fa30,50,50),(0x1c9d242f899c9273d20f4e91,52,52),(0xe9e9ee41a0aced7e44e801a,52,61),(0x2ff2a45f1379d8bd8201e327,61,68),(0x16c9c922f9385e66facca61a,65,65)]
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
theorem conclusion : AffineWireTree.Solves t3815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3815

namespace W113Vega13.C04.N3816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f5b6,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x28adc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x438a8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,60802,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,52406,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020304013302]⟩,⟨2,28544,0x1011010200110,[.raw 2 0x1d77fd7 51 0x4d8410ac63f01963b05ee3405ee3009b02d432b0c2a0d2925263c1d06d21601b41415a51b0144013e023a01390131012c030d]⟩,⟨2,23107,0x111101021001,[.raw 2 0x355df7d 27 0x140020a440541053d053b05350a34012b0a240219020f040d1917]⟩,⟨2,0x1f84c,0x211101011001,[.raw 2 0x3d5dd7d 6 0x14002014402]⟩,⟨2,12919,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,366,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,7404,0x1110010200110,[.raw 2 0x15f7fd7 8 0x144020a04012802]⟩,⟨2,91175,0x110110201110,[.raw 2 0x35d7f57 30 0x2d3914381934192d142c012b121e081d021c021b0a1a2610018c19014102]⟩,⟨2,22473,0x1110110000112,[.raw 2 0x15d7fd7 8 0x136022404014302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3816.length) := [(14724,0,0),(31207,0,1),(29936,0,2),(31140,0,3),(31475,0,4),(30569,0,5),(31851,0,6),(29509,0,7),(29960,0,8),(30149,0,9),(31032,0,10),(31031,0,11),(30729,0,12),(15012,1,1),(31951,1,2),(30313,1,3),(28982,1,4),(31170,1,5),(30770,1,6),(30924,1,7),(31277,1,8),(31098,1,9),(30245,1,10),(29814,1,11),(30260,1,12),(15516,2,2),(30968,2,3),(30969,2,4),(30231,2,5),(31049,2,6),(30145,2,7),(29876,2,8),(30155,2,9),(30480,2,10),(30919,2,11),(30721,2,12),(15199,3,3),(30313,3,4),(30857,3,5),(30441,3,6),(31101,3,7),(31246,3,8),(30895,3,9),(30510,3,10),(30439,3,11),(0x922b41,3,12),(0x1e1492,3,50),(0x4ff250,3,52),(0x215b2b,3,63),(14671,4,4),(31568,4,5),(30884,4,6),(31094,4,7),(31867,4,8),(31402,4,9),(30563,4,10),(29886,4,11),(30386,4,12),(15190,5,5),(30546,5,6),(30778,5,7),(30465,5,8),(30480,5,9),(30803,5,10),(31184,5,11),(30928,5,12),(14536,6,6),(31746,6,7),(30835,6,8),(31114,6,9),(31365,6,10),(31208,6,11),(31136,6,12),(14665,7,7),(30041,7,8),(30188,7,9),(31657,7,10),(31058,7,11),(30734,7,12),(63751,7,43),(14913,8,8),(30311,8,9),(31792,8,10),(31633,8,11),(31239,8,12),(15172,9,9),(31051,9,10),(31128,9,11),(30744,9,12),(13940,10,10),(29365,10,11),(30053,10,12),(0x107eeda,10,36),(14804,11,11),(30194,11,12),(15167,12,12),(0x60338,13,34),(710,13,43),(0x56562,13,48),(28271,16,43),(0x357a5,18,48),(0x55094,18,52),(0x5d2ee,18,63),(2368,22,43),(0x30f27,22,61),(285,23,43),(19751,24,43),(0x96cf8,24,48),(0x77a74,24,52),(0x30210,24,61),(0x1b5f7,24,63),(0x88365,24,65),(3772,25,43),(49826,29,29),(0xd6806,29,67),(0x213e36,34,50),(0x22e792,34,52),(0x11aad8,34,53),(0x1e2752,34,57),(0xf6c48,34,59),(0x1b8f31,34,61),(0x10b9ec,34,63),(0xeb867,34,66),(0x1c50e,34,67),(0xc13d8,34,68),(0x1dc82,36,43),(0x10370a,36,45),(0x49972,36,50),(0x383321,36,52),(0x9da3e,36,60),(0x1c2af5,36,63),(0xb833b,36,64),(0x1f8ed2,36,67),(10634,37,43),(1809,41,43),(1213,42,43),(38960,43,45),(36910,43,68),(0x186c49,45,52),(0x8a570,45,60),(93439,45,63),(0x1113e6,45,64),(0x99908,48,50),(0x1a2bbe,48,52),(0xde4d1,48,54),(0xf5dde,48,65),(0xe518f,48,67),(0x1c43d1,48,68),(0x11e32e,50,61),(0x93375,52,54),(0x5c4ce,52,56),(0x4029e,52,68),(39940,56,58),(0x2348a,56,63),(0x8075f,56,67),(0x351cd,57,61),(0xf3fad,58,61),(0x31a87,58,64),(0x56e01,61,63),(0xc0e6a,61,65),(0xd1860,61,68),(23173,62,68),(0xfece6,63,68),(0x1824ff,64,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(856,![10,20,-16,4,34,-17,-14,30,0,0,-40,4,5]),(428,![29,-30,23,-17,-38,14,-6,28,36,19,-40,-35,-16]),(2003,![12,3,-8,-37,0,-33,21,6,37,-31,14,31,-40]),(230,![25,2,14,-6,-2,-3,-40,18,-1,7,30,16,11])]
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
theorem conclusion : AffineWireTree.Solves t3816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3816

namespace W113Vega13.C04.N3817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e752b98734c130226d84,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x21aff28e864c3313b0716,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x143d9d467ba804d640bce,0x2111010000111,[.raw 2 0x3577fd5 6 0x13602013d02]⟩,⟨2,0x32cfc60bdf59c5da0ce,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0x38ba2de18285fd0eb032,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13f02012c020304]⟩,⟨2,0xe731092cc95db00f79c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1168f698ac0b00244f0b0,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x1b55aae3434d165892a24,0x100120111100,[.raw 2 0x37df55f 25 0x540053b0f390534053205310a2d041f0418020d1415013002]⟩,⟨2,0x2d614e868947d8b6b20da,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x2e25ba44f31063a46b230,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x569acfe749188d9560e6,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02013c020304]⟩,⟨2,0x3be4d669dc5be044f32d0,0x1001010200110,[.raw 2 0x1f77fd7 44 0x1e400a3b0a3805360a300f2d012b0a22021d041802160a122d19023e013c013a01340131012e022302220311]⟩,⟨2,0xac3b3a2f0abf4c304564,0x1001010201110,[.raw 2 0x1f77f57 33 0x1964001962d062b01270a1a3c183c163c1202ac0302c513013f013a012c020a08]⟩,⟨2,0x20bba733509dd83b13914,0x111101010021,[.raw 2 0x355ddfd 29 0x193e012a042902270226282101941d0a1c0a1b281a03a4150140020304]⟩,⟨2,0x159f3e50e34261ea925ca,0x101101211001,[.raw 2 0x375dd7d 23 0x5390531052d0528021c021b021a041214110140020a04]⟩,⟨2,0x19f50dd44a1e58b6defaa,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,0x14ce6b5f284f7fc22920a,0x1000010101120,[.raw 2 0x1ff775f 29 0x140020304193e012a042902270226282101941d0a1c0a1b281a03a415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3817.length) := [(0x1ffbef29db01465cb6dccc,3,26),(0x14a3d4ceaffcf78adc18,3,38),(0x21770cd47ea82eb0cb564,13,18),(0x7773a48473a7e48084f7c,13,29),(0xb158119c2b5a2aa65185c,13,54),(0xb5e20d9dcd1dbe3b47234,13,64),(0xbbd81b466f2df7cf6bbc,14,45),(0x9fa386400f24264d49d08,15,36),(0x65d1ba347a2d5cea4ba04,15,52),(0x198440a0ebef641bb800,16,43),(0x2d986cfad602b6759e5b6,16,62),(0x1e5ded66cf4e782cbf40c,18,18),(0x79da5b7b88e3f0743b0a,18,43),(0xd1d1f73bef4f21342a25e,18,59),(0x2e5d1243671b89485712c,18,61),(0x2379b95c8270deb2689e8,20,58),(0x47612cde75c0de060856,21,52),(0x4bac16bcea3686b636e0,22,22),(0xeb85f3716e43d19311e2,22,48),(0x33d574c3f0601e6873f28,22,52),(0x1a1b715c17e8aca93d00,22,59),(0x5feadbd5fa248d4342860,22,61),(0x14ce67eab60a50ffdde03c,22,64),(0x2ae12653de360a6fb5934,24,24),(0x13914d52b134f91538128,24,26),(0x9d95a40a23d7e97f51eec,24,29),(0xa3fc406d2a8d47989954,24,43),(0x7312a15c003c619f6d1d0,24,48),(0xc31d6a02aca7d19d01476,24,52),(0x3c91f59cf19b269f2acca,24,58),(0x199fe5bc6c5f45f5cdb3bc,24,64),(0x6eeec63538a57f65b5c4,25,48),(0x90746004683c28782022,26,48),(0x139551194d2c0e1ec487a,26,61),(0x8e5bf3144864968d38a82,26,62),(0x3e83ab61e3209ec60bbde,26,64),(0x1a6c0cc4cce8b5e13876c,28,58),(0xea67b5a5ca691c1e42ec,28,61),(0x8ef8ae7117fb23b1d5d2,29,43),(0x2652a8846285356ec04e6,29,45),(0x133fdc5a63e848431c7526,29,58),(0x6f79098ec37103ad5e86,29,61),(0x942da60f069e23a88e0a2,29,64),(0x1b1060f846d7ac3eae47e,31,60),(0xe0f89ee40c35152536d2,31,63),(0xee0b86be603f3e477d064,32,36),(0x28d298e71b6ae8b1dc94c,32,60),(0x26f6a7dbea2e62687eea8,33,50),(0x4a4037a2803ec56cf2f94,33,52),(0xbadea39f86e0231c7232,33,63),(0xd9562c7979e7fcfb781f6,34,59),(0x7c57545c4f47f4fa2342,36,38),(0x17949105f849a90232acc,36,43),(0x2ba468f1ba9bfc151442,38,58),(0x7ba687d28ea0cfa4fff,39,58),(0x3d93eec6af0c3c92ed87,41,58),(0x43fd327f9d781946fbac,42,58),(0x2c2f35cd723df56c0ca,43,43),(0x16c00cceeebe3bf8d2017,43,45),(0x5d3d7946c77e981046de,43,48),(0xe7b70e77a934999ed4f0,43,50),(0x34028399ff1415018359,43,54),(0x777d722d73ccbf36c3e8,43,63),(0x1cd11d51edde203c1ea70,43,64),(0x158b07d6eec9e77a1fc860,46,60),(0x845f462872994b15e9381,47,61),(0x6eff3d9bd006bbfdaed44,48,59),(0x158321e32c7bfdf6a880fb,50,50),(0x8fc2836f304c8b0c91885,50,62),(0x86697225a75d437051492,52,53),(0x1026dd7391e12123840f46,52,63),(0x25a05d1f39efadcf7aa1f,53,64),(0x9f74957d2c76e5f695ac3,55,64),(0x814d1677889acee9209b7,57,57),(0x1c82c3c140d601882424c,58,63)]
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
theorem conclusion : AffineWireTree.Solves t3817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3817

namespace W113Vega13.C04.N3820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x130901fbdf59eed7f0fa99c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x31209ca3109048ea36cff8a,0x1000120111100,[.raw 2 0x1fdf55f 19 0x1441143a012b081802170a0f080d2d0f012c02]⟩,⟨2,0x10b1c3f30fbd689cae8b188a,0x1000210101100,[.raw 2 0x1ff775f 27 0x14102193e012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,0xf7f47c2734c61b5ec7d544,0x1001010200110,[.raw 2 0x1f77fd7 38 0xf410f3b0a300f2d012b14220216021304121e13023e013c013a01340131012e022302220311]⟩,⟨2,0x31bdb6dabb784549d4d9478,0x1011012000111,[.raw 2 0x1d77fd5 23 0x193c19355030012b02210a200c1802150c0e5513013102]⟩,⟨2,0x36c8186f8c618142f54a8e8,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0x35e1562b91dfaa85da8aaec,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x4e62eb17e79b0e3e8647fe,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196390293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x141e55a5d77621e2bc71d4,0x1011021000011,[.raw 2 0x1d7dff5 31 0x13002324132400182391e331931692d012b0c1f0c1a1618160f140d01b919]⟩,⟨2,0x2ef559fe67cd51d6948ee40,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x14102482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x6e84575b1b2851c6aab85fa,0x1001010200111,[.raw 2 0x1f77fd5 37 0x196417d3b7d3a01af3664307d2c0b2b012a192801fa2214190a16321202c51b0131020a04]⟩,⟨2,0x7df43f05709f7eea73b79a,0x1001010201110,[.raw 2 0x1f77f57 37 0xf410a3f053d053b0a32192d012b0a22041a0218061606120a0c231b013a01360133020a08]⟩,⟨2,0x2f1208e63c9e2921bfca02,0x200100111101,[.raw 2 0x3fdf55d 8 0x13902012d020c04]⟩,⟨2,0xa512683223c86e43ed798a,0x100102110100,[.raw 2 0x37df5df 32 0x193c01963b01963a01963903c2330c2b052a0c2632213c0e04d815013f020c04]⟩,⟨2,0x11eb252f858260054686bbe,0x100200111101,[.raw 2 0x37ff55d 23 0x139023241193d4b30192d012b01261e1d0a180a104b13]⟩,⟨2,0x15b352b3dc3e35c02356ccc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x30eeba1922865c791b7f80,0x1100120110100,[.raw 2 0x17df5df 34 0x48d417d3b0293397d360390330b2b0629321d3c186e0f3c0e01a00d05a319013f02]⟩,⟨2,0x342c85db669b757b252192e,0x111001010211,[.raw 2 0x357ddf5 27 0x53b19391937012b022104200e1d04160c0e0c0d1e0a3c17014102]⟩,⟨2,0x35c02a5d8448cecee2386d8,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117014102]⟩,⟨2,0x30f3015215d43e65e11b8a0,0x100102110000,[.raw 2 0x37df5ff 17 0x13302053f053d022102180216040e0a0d]⟩,⟨2,0x282978b6b3b1ac8b3c4bc8,0x200101111000,[.raw 2 0x3fdd57f 6 0x13102013602]⟩,⟨2,0x2e4adccb0b5416ce03237a4,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404013f020b04]⟩,⟨2,0x36c3929d2c9010b3ec41b8a,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x6aed0debae79c707abe224,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x12f02012e022204]⟩,⟨2,0x76114959e03223db22cffe,0x100101210001,[.raw 2 0x37dddfd 27 0x13a013601330619341932192f192d022b0127012628160a0d6413]⟩,⟨2,0x16f0ce280777a9abd1546f2,0x101211001,[.raw 2 0x3fddd7d 31 0x13a02193b64361932192d032b02290427022664230196220a0d320a01c819]⟩,⟨2,0x2301fd5acc0147fe9ae34c4,0x210100110,[.raw 2 0x3ff77d7 40 0xdd64101e140643b323a323903db3403a93307842c442b0d2a05ee2202d41d0196190cc01b013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3820.length) := [(0xaa9e0bb9664305b6f763cd4,13,14),(0x4f5d4bad9604d33ac1da164,14,14),(0x13b6e1d21d73b7f7dbadb7a,14,46),(0x11bd42d9585ecd92bebcb7c,15,15),(0x1d57d3fe62c6de7e48110c4,15,32),(0x6d90e4954e65745a523cf80,15,50),(0x27adfe12bd9e162c6e46382,15,65),(0x4cb44ee1086867563bdf94,16,22),(0x6e250bdd22186ee1a7e164,16,43),(0x81a40aa81d57149d1cfb3ae,16,57),(0xbd9dbf34834ded32013ffe,17,43),(0x716aa01d507efb7d7c74320,18,18),(0x18ed0e8071f3ec9db15f8d0,18,24),(0x65e018e200ee7b52f537c,18,26),(0x314e1a990b1eec46c0f3c28,18,29),(0x22b0ac78c7d324b1fe8ff8,18,43),(0x5f4dbcf231cd6e92fdb566,19,43),(0x10b4746f61b88f5de132b04,20,22),(0x1001d4dd435fb2c0739032e,20,52),(0x29d23f50e894afcfa368da,22,41),(0x4fdf5fd42b8117f0c7f50ac,22,52),(0x77f1f60a4db80771e841416,22,65),(0x255db8c7e3d93548cea578c,23,34),(0x894c96edb3867edd04e4c9c,24,34),(0xbdcc3372b3c220b006dd2a,24,43),(0x552d21c9495adf8eee82bea,24,52),(0xe42a3c6542103651ac051e,24,63),(0x86a533fb9f32e7e7778dc88,26,26),(0x72b90f4a19b97e9fd405bc2,26,61),(0x1e098b9f04f876b89fe50b50,28,29),(0x3271925121a2fdae41f2278,29,43),(0x7a32fb6c9a9ee71740d66e0,29,45),(0x10137061e7aa0b193dd6f810,29,51),(0x4f23033121d7fbf86b245b8,29,55),(0xa8a72930970bdcd3aee008,31,43),(0x6d90e4954e65745a523cf80,31,57),(0x607edfe6a986edbf55bc074,32,32),(0x552ff002cb14ab968fe13ce,32,46),(0x10179fec3ec2747ca3fbe19c,33,35),(0x289943f822e16c7106bf690,33,46),(0xa8f46332fe38e475628602,33,57),(0xf6f3360403a819c018dbe8,34,41),(0x1bb3952c50bece0c28b5f48,34,42),(0x1b05ff770d09de2308c55fa,35,38),(0x3b0e3de5bc5dc560a579ebc,38,49),(0x225bd2d8f0af9140e398786,38,61),(0x4847e8802ff36322fd394f,38,63),(0x471a452024dd9cc623d73f3,38,65),(0x155fa72084ec9d18dc2a37,39,43),(0xa207bd790e156996faa3cb,39,54),(0x744b5b6d4b92be1c3f5462,39,57),(0xf50ae9a26e6b6bdb10f484,39,59),(0x1cb1c99a5db28fa524757ce,39,63),(0x14425bfbb0cb525fc6f4dab,41,55),(0x1bcabd56297271f0387ed5d,41,58),(0x14f062c7b8f418017e079f8,41,59),(0x141cb781205bc790bb1b2d5,41,65),(0x1722e99a6f511bf591255e,42,43),(0x54e5b062db5121e5221e6b,42,48),(0x15905246364a620a9aeb30a,42,52),(0x10079a7ccb33227d8156d8,42,58),(0x7bda488f267b78165bc9f9,42,65),(0x5de3f622bb32074585e91f,43,51),(0x1173b938e4eb2eddfa0ac73,43,61),(0x26efdc5261c7c79c92c7ea1,43,65)]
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
theorem conclusion : AffineWireTree.Solves t3820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3820

namespace W113Vega13.C04.N3821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,31196,0x111021000011,[.raw 2 0x357dff5 8 0x12c020140020c04]⟩,⟨2,87239,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2fa4d,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x31960,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x291d1,0x111001020011,[.raw 2 0x357dff5 8 0x141020140020c04]⟩,⟨2,40461,0x1211010001111,[.raw 2 0x1d77f55 10 0x13f0136013206013302]⟩,⟨2,9417,0x1011010200110,[.raw 2 0x1d77fd7 26 0x193b1930012b01273222320a320d013a01390131012c020c020b]⟩,⟨2,56221,0x1011010201110,[.raw 2 0x1d77f57 27 0x19341932192f192d022b0127012628160a0d6413013a0136013306]⟩,⟨2,0x1da66,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,65989,0x110101000211,[.raw 2 0x35ddff5 10 0x13c02013f013b013206]⟩,⟨2,5806,0x100101211001,[.raw 2 0x37ddd7d 26 0x13a01390131012c020c020b193b1930012b01273222320a320d]⟩,⟨2,15571,0x1110120001111,[.raw 2 0x15dff55 16 0x13f01360132022408013f013b013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3821.length) := [(3513,0,0),(6096,0,1),(6106,0,2),(6592,0,3),(6749,0,4),(6843,0,5),(6914,0,6),(6853,0,7),(6860,0,8),(6862,0,9),(6853,0,10),(6908,0,11),(6831,0,12),(3212,1,1),(6598,1,2),(7540,1,3),(6921,1,4),(6686,1,5),(6565,1,6),(6683,1,7),(6628,1,8),(6556,1,9),(6515,1,10),(6572,1,11),(6599,1,12),(3279,2,2),(7550,2,3),(7063,2,4),(6617,2,5),(6503,2,6),(6549,2,7),(6570,2,8),(6549,2,9),(6607,2,10),(6580,2,11),(6637,2,12),(3090,3,3),(6315,3,4),(6456,3,5),(6480,3,6),(6463,3,7),(6478,3,8),(6463,3,9),(6491,3,10),(6458,3,11),(6421,3,12),(0x298b2,3,50),(3198,4,4),(6636,4,5),(6665,4,6),(6716,4,7),(6652,4,8),(6666,4,9),(6536,4,10),(6563,4,11),(6564,4,12),(3344,5,5),(6715,5,6),(6680,5,7),(6689,5,8),(6726,5,9),(6773,5,10),(6717,5,11),(6729,5,12),(3392,6,6),(6694,6,7),(6725,6,8),(6753,6,9),(6794,6,10),(6794,6,11),(6755,6,12),(3344,7,7),(6716,7,8),(6735,7,9),(6690,7,10),(6739,7,11),(6720,7,12),(3363,8,8),(6751,8,9),(6760,8,10),(6743,8,11),(6752,8,12),(3372,9,9),(6712,9,10),(6751,9,11),(6717,9,12),(3415,10,10),(6747,10,11),(6706,10,12),(0x5d9020,10,36),(24419,10,43),(0x448e56,10,63),(3382,11,11),(6703,11,12),(3329,12,12),(0x2ab3d,12,62),(0x2c57e7,12,63),(0x172b54,12,65),(34111,15,63),(8302,16,43),(0x5255d,18,34),(170,18,43),(0x6737f,18,61),(0x2a7e0,18,63),(0x4c724,22,34),(16461,24,63),(0x317ce,26,63),(2219,28,43),(0xb7d47,29,35),(31644,29,43),(0xaff6b,29,44),(0x409a2,29,51),(0x31f27,29,54),(8112,29,57),(0xb4e9b,29,58),(0x602b3,32,36),(0x6eb8bd,34,34),(0x2160f,34,43),(0x4d006,34,45),(0x17f5dc,34,50),(0x7fcb0,34,55),(0x4acab1,34,59),(0x5f62f7,34,61),(0x4e5363,34,62),(0x2cc9a0,34,63),(0x310f6,34,65),(37650,35,43),(0x56f8a,36,45),(0x1f1557,36,52),(0x7ace6,36,54),(0xa0ae6,36,55),(97997,36,56),(0x680576,36,57),(7010,37,43),(1868,39,43),(1071,42,43),(62260,43,45),(35050,43,48),(54223,43,61),(0x3950e,44,52),(0x1a18f5,45,52),(0x83057,45,57),(0x46f38,45,58),(0x993a5,45,60),(0x166cdd,45,62),(0xd8ca4,48,48),(0x7a86a,48,52),(0x89023,48,59),(0xe5734,48,61),(0x2e3a7,48,65),(0x5620d,50,50),(0x16874e,50,62),(0x7e120,51,56),(0x7e735,52,54),(0x2cd8c,52,60),(9858,53,63),(98250,54,57),(0x1b26c,54,58),(0x9b1bd,54,60),(0x5a724,54,65),(68530,56,57),(0x74f6b,56,58),(0xfc1a1,58,63),(0x71769,59,61),(0x5657f,59,63),(0x196bd2,61,61),(0x1785d0,61,62),(0xb8875,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1114,![4,6,-7,-1,16,-11,-11,24,3,16,-40,-4,1]),(609,![4,29,-20,11,40,-14,-14,-22,-13,-3,15,11,17])]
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
theorem conclusion : AffineWireTree.Solves t3821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3821

namespace W113Vega13.C04.N3822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb89bec48ff83d0a661284c,0x112011000011,[.raw 2 0x35f5ff5 25 0x12c0232400f3a0a390a340532012b0620021d1c1802162d15]⟩,⟨2,0x128f4113c5dccbff30a4396,0x111001020011,[.raw 2 0x357dff5 33 0x1e40053f0a3e143b0f3a14390f34142d012b0221021d040d1e19013b0224020306]⟩,⟨2,0x2b17319573c06141a26342,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x15302e7fbc597dbafad0160,0x110011000211,[.raw 2 0x35f5ff5 25 0x12e0232400f3a0a390a340532012b0620021d1c1802162d15]⟩,⟨2,0x287d763c3a56ae816eebf0,0x112011000010,[.raw 2 0x35f5ff7 31 0x12d026440233e193c233b4b3a3c390f360f34022b1424041d36181216781b]⟩,⟨2,0x1f669c50711e596926aed54,0x1111001000021,[.raw 2 0x157dffd 29 0x14002039034039031202b11290a2101a01f0a1e01aa1a01aa1806b913]⟩,⟨2,0x152c983ce8e00e1abefdd88,0x1111002000011,[.raw 2 0x157fff5 23 0x14002323b323a19341931032b03261e1f0a190a176413]⟩,⟨2,0x62f40ef633383f15a5b57e,0x1112001000011,[.raw 2 0x15fdff5 28 0x140025f393237643405315f2d022b2d28021c2a1b161a641802ac17]⟩,⟨2,0x81da382f0306c8e0eea31a,0x1001100111200,[.raw 2 0x1f5f57f 25 0x32400f3a0a390a340532012b0620021d1c1802162d15012e02]⟩,⟨2,0x645b0f3588d76d95ef8410,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x391e7092d2a9004b2e0b0e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x92b37de3640a07cfe3c5c8,0x110012001111,[.raw 2 0x35f7f55 29 0x12e0203044b404b3d323b193a193832331930012b012a141d1e187d17]⟩,⟨2,0xd66b37af47ad04d07fbd5c,0x1100100121100,[.raw 2 0x17df75f 29 0x13202283f2d3b193a19340a300a2e012b04210e1d021b0215100d5019]⟩,⟨2,0x13a0aa09bc76bfeac38a706,0x1102111000,[.raw 2 0x3f5f57f 34 0x5a400a3d503a1938193719343231322d022b14280a1d2e1801871901320130012e06]⟩,⟨2,0x2a3d803be4c52113955780e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0xfc145174388a9f378cc6a,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,0x2a79439500971930d37329a,0x110101020011,[.raw 2 0x35ddff5 35 0x196404b3c4b3a4b390196344b33062b012902ac2428213c1d5a0d03db19013b020304]⟩,⟨2,0x11e2a8c2fc41a02dc61c7c8,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013b02]⟩,⟨2,0xd4ed35a9466167f17d2dc6,0x1000110121100,[.raw 2 0x1fd775f 33 0x13b02240203061e40053f0a3e143b0f3a14390f34142d012b0221021d040d1e19]⟩,⟨2,0x66dfe3f667ee93c2fdf34,0x11011001021,[.raw 2 0x3d75f7d 11 0x13f021932012b01291907]⟩,⟨2,0x61c91de547e5ed06a59250,0x1001010110200,[.raw 2 0x1f775ff 27 0x13b0219400a3e0f3a05390a380532012b022102200c1f02102d17]⟩,⟨2,0x7c722779ce6d89000b5ac2,0x1001010121100,[.raw 2 0x1f7775f 35 0x13b0203040196404b3c4b3a4b390196344b33062b012902ac2428213c1d5a0d03db19]⟩,⟨2,0x16e2f55453c71dd36bb171e,0x100102110000,[.raw 2 0x37df5ff 17 0x13302053f053d022102180216040e0a0d]⟩,⟨2,0xfd070765d7e7761359e146,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e3c1e3b053001290a2216163c0d]⟩,⟨2,0xc9e05803b257fdf4bd033c,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1341d1f880bce0d18633104,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0xb92a8d74fd63288b179f8a,0x101211001,[.raw 2 0x3fddd7d 37 0x13a024b404b3b04a63601c83202932d162b13290e27132604a62305bc2250161e0f09971b]⟩,⟨2,0x6b032a9c9946b874a641a8,0x110112001110,[.raw 2 0x35d7f57 37 0x1af3d7d347d3102de2d112b162705267821039a1f7818460f640d0aad190140013b013a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3822.length) := [(0x2bda1fc0bb68372d06e3688,13,13),(0x59303058bfa28b195bf39c,13,25),(0x17f31717553b432b51da8c,15,16),(0x1b433bd7c96cd5ccf3e6800,16,33),(0x290b50a7ef9b04734d2dba,16,43),(0x64ea9255d3f13e6f70878d2,16,57),(0x5596521576c0813d649414e,17,51),(0x1328d1072968f5e5636b7bc,18,18),(0x182e8adfc35f85fd7dbb88,18,43),(0x27ea2789ac0f9c2be0e1a6,18,61),(0x3fb86d563e22283353484c,22,31),(0x39e1e91839850e9e034357c,22,52),(0x51228ee67bc462c1d284d08,24,24),(0x1ad9a5e42095ea14b1cc364,24,25),(0x73e9c216d9290330134ffe,24,38),(0x2e112f0d8552e4b2b0168a,24,39),(0x6073e3180e03c94b142f3a,24,51),(0x960e71d8232ee875fe5284e,24,59),(0xf77c13e101d8d4a485270,25,25),(0x7a1fed2f74694202c328a4,25,26),(0x4dfcc5e8c3aeebf479e43c,28,43),(0x563b5ee9ef77ed5548cbba2,28,58),(0x1563ca5639d57e41f1923c4,28,63),(0x1bd624bc5df83ee08ab3a6,29,39),(0x388d89018062f05e5741e4,29,43),(0x65049a9c61a574dc23d3b1e,29,49),(0x1921c5f1df26c0c0b65c622,29,61),(0x407283310e7f8c2a1e6d73a,30,52),(0x1f275d74841cf5e9f0b5cc8,31,31),(0x3ad1617f49de96477806f5c,31,32),(0x5e5b37864a64d8c7a07cf8,31,46),(0x4f6db8ce196e46f110023a,32,43),(0x3a21e48a0b1997ccaeaef2c,32,57),(0x72219c7e283d8473fb6506,34,38),(0x44afaae873ad6745e380e06,36,38),(0xe4f79d052fe06cee9609b6,36,42),(0x171a012c6850ba3e0071650,38,45),(0xc0a0c417b4c0f47b6512e2,38,51),(0x179621e21e21e3145c51429,38,52),(0xfa796190d345e08a26c196,38,57),(0x1b03c263d52d0443da4ff10,38,58),(0x3298e57ed1998776c7f5194,38,64),(0x51ae59bd59ae5249e6589,39,43),(0x57549fba84d0e4c25148a9,39,45),(0x47683625209f5b0e5619c,39,57),(0x3bdc09dfd5bd1ad9a7a05c,39,59),(0x4374bea07a2fcbe5707e8,39,63),(0x1c00a1f5c66d8d46c101db,39,64),(0x20208667aeee58d3ed95e7,41,43),(0x1dc97b6c7de40537b8bf56,41,45),(0x30c4fa195bc028e5894891a,41,52),(0x1aec9422ad98f763cabe864,41,57),(0x283f6527f48d1374ec9fae3,41,58),(0x25eb107132abbdf141325d,41,63),(0x3f65a86a3defc2ab936af27,41,64),(0x88c43def633bc5c4719f8,42,43),(0xec44c6eceb839b40ea6fbb,42,44),(0x418312f7cce31ec25d4183,42,45),(0xb9f650b9653bb8f10770e1,42,48),(0x33bcc3322ff17b10ecd7d,42,56),(0xde99a851ee514652a6c570,42,59),(0xe9ad3a6db55c17612d58f6,43,61),(0x123dccf41a76e5db2f32c7,43,62),(0x5d5479bf2179a1dde70595,43,64)]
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
theorem conclusion : AffineWireTree.Solves t3822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3822

namespace W113Vega13.C04.N3823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x16139111aa48af74fa9a,0x2111010000111,[.raw 2 0x3577fd5 6 0x13602013d02]⟩,⟨2,0x20970875c77c339ff7dc,0x1111010000211,[.raw 2 0x1577ff5 11 0x13602193a012b01261907]⟩,⟨2,0xc503b30aa3be5a40136,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩,⟨2,0x2137e212e7198c237cdc,0x1011010201110,[.raw 2 0x1d77f57 27 0x19341932192f192d022b0127012628160a0d6413013a0136013306]⟩,⟨2,0x2c70de036e7a3558fa46,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,0x195be7615a378ca6f188,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x84cdf09ae6166989854,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2df96474754ab5908b62,0x100102111100,[.raw 2 0x37df55f 28 0x196390293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x2a50e8c68d5ebe18f05e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x2cc5dda90bdce4c119e4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x301cdacc57f50b3b795c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x3e91fc2c51bc7916abae,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13e0136012f06013a01390131012c020c040a020d]⟩,⟨2,0x9126a86a6703b952406,0x1001010201110,[.raw 2 0x1f77f57 36 0x1963e01962d062b01270a1a3c183c163c1202ac0c02ac0302c515013a01360133020a08]⟩,⟨2,0x26ba8eb96517729ba156,0x110101000211,[.raw 2 0x35ddff5 8 0x13c02013b020304]⟩,⟨2,0x145c451b52ef59115fc8,0x101101211001,[.raw 2 0x375dd7d 25 0x5390531052d0528021c021b021a04121411013e020c020a06]⟩,⟨2,0x4adfd6b6c738a61c800e,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a12029813013e020c020306]⟩,⟨2,0x20df4b305d728f801aba,0x1001010110200,[.raw 2 0x1f775ff 8 0x13b02013c020304]⟩,⟨2,0x1763b5fe8f41ebdd3f6,0x111101011021,[.raw 2 0x355dd7d 31 0x534142d1221041f1c1d061c081a02180c140e12080d64036919013e020c04]⟩,⟨2,0x347a5d728f0868bb2c,0x1000010101120,[.raw 2 0x1ff775f 28 0x13e020c0203060329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3823.length) := [(0xe1fb9304bacb25bbcad0,3,17),(0x19dd76830a71fb665ad60,3,26),(0x209ec9fe76afa7eb154,3,43),(0xd127bff322e56f910cf2,3,59),(0xeecd6c1af679304089e8,12,26),(0x38d9eef779775d29e7ec,13,18),(0x42951fb2a9890b635b20,13,24),(0xb516971cbe0f45d125e8,13,29),(0x11ba2512e0b509ee60cf2,13,48),(0x663ec165304bfeb19e,14,45),(0x542e540c3755a90546aa,14,62),(0x626746c15a0debab68e4,15,36),(0xc4ed0b7c16d1b2dc5b98,15,52),(0x18ee2b39c2d3ee7358f4,18,18),(0x258c474fb4d3b4ba2708,18,29),(0x19291a2ca2bac71dca2e,18,58),(0x153f1aa0fa6254fdd6a42,18,59),(0x54720ad4bb5d31b23f0,18,61),(0x6995ea7ab389025960c0,20,61),(0xe77e4466660d97d928a,21,62),(0x10c1c55f628c3b354d0d4,22,48),(0x50cba63deb5b0dc54762,22,50),(0x92cd6496abe2b14b8b24,22,52),(0x30ba9e51f2aee04a529c,22,61),(0x70a8fc2688775d721a20,22,62),(0x5a011bedb19d94cc0834,24,24),(0x6e846b921ec6822c6c,24,26),(0x10b312e53eeb74da09ee0,24,29),(0x1d6a6b256024fc03b64,24,43),(0xc602534bd16f8e6330da,24,48),(0x31bc25be2ec5d10fbaf8,24,52),(0x125b54f4d14eded86b9c,24,54),(0x1223b4dd886e18eb7cde0,24,61),(0x21cb93945fe27bccf95ca,24,62),(0x36272861c76d7df16866,25,48),(0x69a0d52780e7a43f217c,26,50),(0x21587e44cf5b91606be,26,54),(0x9c9e6e00d265309ef9a0,28,61),(0x338c216b68f272599b84,29,29),(0x2da4bf3310671a52f54,29,43),(0x1070fe8776cde9bfc46d6,29,58),(0x6fb2788c68baa5a2acc,29,61),(0x198afd7542c8c32262bf8,29,62),(0x178ca1cde349efd69284,31,54),(0x2bea8db9eda4326538d6,31,57),(0x7cc0ea318c445df938fa,31,60),(0x1c2058ba47813e7fc2904,32,36),(0x78c453f76028a17cbb60,32,60),(0x715bda402a5e10157360,33,36),(0x43b26d8244448d2b7e00,33,50),(0x33a3934e1b8ba2afa90e,34,43),(0x311e468b2a00ca409744a,34,53),(0x464e9c41851cfb64045a,34,59),(0x17fb251da45cc87eca10,36,38),(0x1a6e161cca4fb9b6bb2,39,58),(0x722c139bda245d2b4c9,42,58),(0x2892f3e9a0717f3f6,43,43),(0x1f1e1e501060dedc94c0,43,45),(0x52af935a8d984ad91aba,43,48),(0x4e2d4527d816c69a2629,43,50),(0x193d4fd953425d3767d,43,61),(0x1825fd5f1dbfc26bbc70,43,62),(0xb2728de552080e4b149,46,60),(0x11cf551595bc5cbcface7,47,61),(0x59bdbcf284c54e0435d0,48,59),(0x147b3de23294d1d7ce59d,48,62),(0x18090bcc0e95552c2c736,50,50),(0x1712525b25c20e68d4e6,50,52),(0x6d342e2c7d255553a513,52,54),(0x13243378ff6022eea260d,55,62),(0xceb0439ad8a2bac34338,56,62),(0x3386bd57aedd9aa16f76,59,62),(0x6304e260b16d16d23fa4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3823

namespace W113Vega13.C04.N3824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6dda8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,62683,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,72337,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,65579,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,72626,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x1ae5c,0x110201001011,[.raw 2 0x35fdf75 25 0x13b021939193632333230012b021d20180215020f280a3715]⟩,⟨2,0x20b2b,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193919363230012b6422021d0a1802161615020f280a6917013102]⟩,⟨2,32713,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b012632221909013a020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3824.length) := [(5993,0,0),(11902,0,1),(11833,0,2),(12031,0,3),(12015,0,4),(11831,0,5),(11929,0,6),(11869,0,7),(11890,0,8),(11909,0,9),(11948,0,10),(11931,0,11),(11875,0,12),(0x3f9108,0,34),(0xb70f4,0,52),(6042,1,1),(12069,1,2),(11519,1,3),(11555,1,4),(12185,1,5),(11929,1,6),(12045,1,7),(12044,1,8),(11939,1,9),(12002,1,10),(11955,1,11),(12113,1,12),(6079,2,2),(11533,2,3),(11544,2,4),(12224,2,5),(11901,2,6),(12055,2,7),(12045,2,8),(11911,2,9),(11956,2,10),(11881,2,11),(12109,2,12),(6072,3,3),(12128,3,4),(11943,3,5),(11981,3,6),(12018,3,7),(11983,3,8),(12035,3,9),(0x71462a,3,10),(12005,3,11),(11982,3,12),(0x4b4e9,3,29),(0x22dba9,3,48),(0x2ab23,3,56),(6068,4,4),(11930,4,5),(11994,4,6),(12008,4,7),(11967,4,8),(12048,4,9),(11981,4,10),(12000,4,11),(11974,4,12),(5879,5,5),(11823,5,6),(11823,5,7),(11791,5,8),(11851,5,9),(11808,5,10),(11811,5,11),(11789,5,12),(5984,6,6),(11873,6,7),(11879,6,8),(11890,6,9),(11923,6,10),(11954,6,11),(11841,6,12),(5905,7,7),(11865,7,8),(11869,7,9),(11862,7,10),(11875,7,11),(11858,7,12),(48098,7,29),(5915,8,8),(11889,8,9),(11865,8,10),(11867,8,11),(11825,8,12),(5947,9,9),(11858,9,10),(11900,9,11),(11889,9,12),(5972,10,10),(11911,10,11),(11824,10,12),(0x5fd84c,10,34),(0xe9a04,10,35),(0xa48217,10,36),(9948,10,43),(0x32f404,10,45),(0x18ea49,10,58),(5977,11,11),(11841,11,12),(5914,12,12),(0x317a44,12,48),(0x94359,12,52),(0x156f47,12,58),(0x2412a,13,54),(0x26103,13,59),(13350,14,43),(0xa647b,14,59),(18670,16,24),(7555,16,43),(17706,21,43),(0x6a958,22,24),(32334,22,43),(0x165b73,22,48),(64654,22,50),(0x31182,22,52),(0x698d5,24,24),(0x5531a,24,34),(0xfc109,24,45),(0xd0d40,24,50),(0x149c7b,24,51),(0x2e271,24,54),(0x1496e6,24,57),(0x1056eb,24,59),(43875,25,29),(0x322d3,29,34),(0x6eb01,29,36),(7347,29,43),(0x2875c,29,45),(0xb60b4,29,48),(0x785e1,29,49),(0x223ad,29,58),(673,31,43),(0x19621,31,59),(0x87146,33,34),(49978,33,59),(0x822b9,34,50),(0xe9555,34,55),(0x4820b,34,57),(0x33b685,34,58),(42437,36,43),(80352,36,55),(37717,37,43),(184,41,43),(444,42,43),(15308,43,52),(51414,43,59),(0x5e319,45,57),(0x139a44,45,59),(0x766b9,46,52),(0x5a2b6,46,56),(0x12c09c,48,48),(0x1c5402,48,52),(0x73475,48,53),(0x1b5ec1,48,55),(0x237473,48,58),(0x6680b,49,59),(0x88032,50,50),(0x1e576b,50,59),(0x817a9,51,54),(0x3ef95,51,55),(0x37b92,51,59),(0x8a35b,52,52),(0xf5121,52,54),(0x1aaff7,54,54),(0x26aaf,54,57),(0x4de48,55,59),(0x629c4,56,58),(0x3ad2a6,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(987,![3,36,-34,14,40,-22,-31,1,-2,17,-22,6,2]),(53798,![3,1,0,-3,1,1,-2,1,-1,-4,3,0,2])]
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
theorem conclusion : AffineWireTree.Solves t3824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3824

namespace W113Vega13.C04.N3826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x27271,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,14717,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,83185,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x2220f,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,35996,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,50419,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,55099,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390132012e022208012802]⟩,⟨2,39873,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1280201390132012e022208]⟩,⟨2,7937,0x1010110200100,[.raw 2 0x1dd7fdf 29 0x13a0224041931142c012b1e23061d021c081a02160812020d1e032817]⟩,⟨2,75631,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x13a02240203062d332d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x26fa1,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,68153,0x1011010200111,[.raw 2 0x1d77fd5 25 0x2ac3a7d350c2b052a1129322101aa1602de0005d511013102]⟩,⟨2,62364,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,46818,0x101001210011,[.raw 2 0x377ddf5 29 0x2d332d2c022b50230e1d041c121a02131012020d5a15013a0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3826.length) := [(2171,0,0),(3553,0,1),(2782,0,2),(3338,0,3),(3639,0,4),(3260,0,5),(3507,0,6),(3283,0,7),(3517,0,8),(3427,0,9),(3314,0,10),(3399,0,11),(2552,0,12),(0xc2d9a,0,24),(0xa3da8,0,26),(0xbb329,0,34),(0x4544b1,0,54),(0x22437f,0,57),(1814,1,1),(3065,1,2),(3511,1,3),(3602,1,4),(3510,1,5),(3309,1,6),(3164,1,7),(3564,1,8),(3238,1,9),(3087,1,10),(3220,1,11),(3153,1,12),(1963,2,2),(3490,2,3),(3040,2,4),(3215,2,5),(3144,2,6),(3773,2,7),(3139,2,8),(3209,2,9),(3878,2,10),(3777,2,11),(3638,2,12),(1655,3,3),(3347,3,4),(3309,3,5),(3281,3,6),(3295,3,7),(3303,3,8),(3270,3,9),(3310,3,10),(3286,3,11),(0x721b7,3,12),(0xe549b,3,13),(0x19445f,3,17),(0x20602,3,32),(23721,3,39),(10019,3,49),(0x1cde5d,3,50),(73919,3,51),(0x1da80f,3,57),(1826,4,4),(3249,4,5),(3199,4,6),(3527,4,7),(3039,4,8),(3399,4,9),(3593,4,10),(3310,4,11),(3470,4,12),(1781,5,5),(3475,5,6),(3126,5,7),(3286,5,8),(3722,5,9),(2945,5,10),(2614,5,11),(3439,5,12),(1820,6,6),(3161,6,7),(3566,6,8),(3632,6,9),(3018,6,10),(2937,6,11),(3058,6,12),(1674,7,7),(3497,7,8),(2777,7,9),(3565,7,10),(4284,7,11),(3469,7,12),(1539,8,8),(3849,8,9),(3410,8,10),(2689,8,11),(2942,8,12),(1676,9,9),(2616,9,10),(3101,9,11),(3222,9,12),(1956,10,10),(4713,10,11),(3558,10,12),(2226,11,11),(3501,11,12),(0x1de30,11,43),(2304,12,12),(15555,12,57),(0x19ce2,13,57),(33719,14,43),(10511,15,43),(12800,16,43),(2781,18,43),(0x5e7ec,22,52),(10925,24,29),(0x1343a0,24,34),(8331,24,43),(0x3f322,24,51),(0x1ecd4,24,52),(5912,27,43),(0xa46f4,29,36),(0x5cbbb,29,45),(0x7b9ad,29,49),(65076,29,51),(0x19dab,29,58),(13870,31,43),(0x9282f,31,52),(0x1886f,32,36),(0xf4cc0,33,34),(0xba08e,33,36),(0x30ed00,34,50),(47189,34,52),(0x11a4fd,34,55),(0x19527b,34,58),(0x17fad4,35,36),(0x478bc,35,57),(21474,36,43),(0x19aa5f,36,50),(0x11e325,36,52),(0x17a985,36,55),(0x130ef2,36,58),(1975,39,43),(8898,42,52),(17787,43,54),(33590,43,56),(50710,43,57),(0x95b2e,45,54),(0x65736,46,57),(0xbfd72,48,52),(0x1089cd,49,50),(0x7e6c1,49,58),(0x94097,50,57),(0xb86e9,50,58),(0x85699,52,52),(0xa7e04,52,54),(0x23c12,52,56),(0x2eabe,52,57),(0x2f12b,52,58),(0x148dea,53,57),(0x2c5e3,54,54),(0x5ac8a,55,57),(0x19b69e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76835,![0,0,1,0,1,-2,-2,2,-2,-2,3,4,2]),(225,![2,1,-14,0,-11,17,18,-19,15,20,-32,-40,-17]),(13,![5,19,-20,0,-19,-19,5,38,-40,36,39,-35,-11]),(1684,![8,33,-35,0,39,22,-11,-26,-7,4,-34,-40,36]),(33059,![1,2,0,0,2,-3,-4,3,0,-2,2,4,3]),(1928,![38,22,-20,0,5,-12,4,5,-2,5,8,-4,-40]),(231,![29,-19,21,0,26,18,-13,-38,38,-33,-38,40,-20])]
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
theorem conclusion : AffineWireTree.Solves t3826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3826

namespace W113Vega13.C04.N3829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1cb3930408ee1746640d12c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x151e13da439eca1d890f9be,0x1011010200110,[.raw 2 0x1d77fd7 41 0x1963c07843b048d3901e1384b3701e13403c22d1c2b0d290a263c1d03cc1678150bf51b0131020004]⟩,⟨2,0x1358e8e9438d200ef93c4c4,0x1001010200111,[.raw 2 0x1f77fd5 13 0x193c012b012a19070131020a04]⟩,⟨2,0x19b55d8bd51eba4d9254650,0x1001010121001,[.raw 2 0x1f7777d 32 0x13c0202ac3b02ac3901963401963301962e1d2b0b29172602a221781d088115]⟩,⟨2,0x22cd0b806804ecf403638f4,0x1102111001,[.raw 2 0x3f5f57d 10 0x1280201390132012e06]⟩,⟨2,0x262c8014ac2cce4a83dfe2e,0x1001010201110,[.raw 2 0x1f77f57 15 0x193c012b012719070133020a020006]⟩,⟨2,0x797d94c54661dab346f73a,0x1111010000211,[.raw 2 0x1577ff5 8 0x136020137022404]⟩,⟨2,0x3997ba0f444cbcdc09062c,0x1100100121100,[.raw 2 0x17df75f 32 0x13202463c0a3932374b340a335530552e032b04212c1d0e180617100d01a01b]⟩,⟨2,0x3bbd1610f47d5510c6ad94,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xa08a2c4952a0d21eb010ba,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x8237a7597e094c99420194,0x1100200110100,[.raw 2 0x17ff5df 10 0x13b02013a0138013006]⟩,⟨2,0x14e7fde99f725bdd33bcc02,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13c013b013a013901380a012e02]⟩,⟨2,0x16940a340ed2cb2d07eb4a0,0x111021000011,[.raw 2 0x357dff5 13 0x12c02193c012b012632241909]⟩,⟨2,0xa25a92b154cbe2d6c061c2,0x1001101210000,[.raw 2 0x1f5ddff 14 0x13b0139012806012e0222020306]⟩,⟨2,0x73b61ac486a578b47080ac,0x100101210001,[.raw 2 0x37dddfd 25 0x13302000419341932192f192d022b0127012628160a0d6413]⟩,⟨2,0x80d63409cb1c9cbd1474a,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390132012e022208012802]⟩,⟨2,0x29b1618f08b9d6730837e8,0x1110120000111,[.raw 2 0x15dffd5 34 0x13602240401b43c4139018c373234503323310a2e642d022b201f0a180e1701f019]⟩,⟨2,0x1714d32a918bb0f49e4f45e,0x110121000110,[.raw 2 0x35ddfd7 24 0x19639019633072b01290126461f3c1b3c0f02c511013c02]⟩,⟨2,0xec7b87936847ae37902e28,0x110101020110,[.raw 2 0x35ddfd7 32 0x2ac3b02ac3901963401963301962e1d2b0b29172602a221781d088115013c02]⟩,⟨2,0x705eb75358113a8165faa,0x100101011021,[.raw 2 0x37ddd7d 39 0x13a0201963c07843b048d3901e1384b3701e13403c22d1c2b0d290a263c1d03cc1678150bf51b]⟩,⟨2,0x860fa5e9c7205da2958ad2,0x100201011011,[.raw 2 0x37fdd75 10 0x13a02013b0138013006]⟩,⟨2,0xb3ed177666ba86aa382a1c,0x1100101020011,[.raw 2 0x17ddff5 14 0x13b013a01300601370136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3829.length) := [(0x12ec2d61fc7be4f4e45f1bc,13,18),(0x24807ae53dd30ddfdbc11e,13,43),(0x639c8fc7bdf0be2e6deeefc,13,54),(0x3cf9832eed4d4bbe642d60e,14,45),(0x1057a2faa91d84843786acc,15,33),(0xafe82a0083a6ccfc9d2b80,16,24),(0x4f9cfb712ec45c202b0c,16,29),(0x20a8f834e49bb9e706dd04,16,33),(0x5b17e74777e829eea6e248,16,43),(0x10e32a6af01061551bfe852,17,59),(0xed7b044fd83e652beddd0fc,18,51),(0x10e8c79f979c23ba51cc2f4,18,60),(0x6c6b91f0e2a31544b3bdfe,19,43),(0x145bb6857bfe4d4686c11de,19,57),(0x452a0469f8199c9ed45010a,19,60),(0x32cde25607c03500bc986,20,43),(0x27c64ba840253b5b75b6d52,20,52),(0x35f803c1663cd2f3adb084c,22,52),(0x3c273d07ef08ef622125874,22,60),(0x60d1687e0eeaf112f2f124e,23,57),(0xe86de0a396a0f13580f550,23,59),(0xc485d56bb04fa6f7ba27b34,24,34),(0x5efd1f2fabf788ed76661e4,24,60),(0x1faf23271dc43e46b069a5c,25,29),(0x633d15da48e7a83442ff2,25,54),(0x228bcbd13ccba048f07cb5a,25,57),(0x5afaf44b2ecc931962b7e7c,26,57),(0x2ac58c958699441caa4b176,26,59),(0x597256930f058122f33984e,26,60),(0x642f6c840a53dbdea7adad6,28,45),(0x177cc569cbb439a1f4d17aa,28,51),(0x512bfd9dee992ef068d066a,28,57),(0x2e4df63235262082e09b40a,28,59),(0x2e28cdf0ecd2f5861ad3c,29,39),(0x318c766e8702d52e50732,29,43),(0x5877566b84ba5d7c0ab09a,29,45),(0x16d8e7455d1c55870dd6298,29,46),(0x4aadabc43675958ed052842,29,51),(0x829477d4882d30af690994,29,57),(0x92889850f84a815612527c,31,31),(0x1f062b65873b68912d4857c,32,32),(0x31f15e3e750342096e0e00,32,33),(0x1708146a21100f4ff3514d4,32,52),(0x4bddecd154d07f07248bbc,33,33),(0x32fb4ebf36f9a2194a64290,33,36),(0x14cfbecac51f4d7a8f68ac,33,43),(0x3ccac833a405eb9bc6f4af6,33,50),(0x12c01ff5e2d1edcd8f3c5b8,33,52),(0x208e2b38bb53e1ea0994d3a,33,59),(0x13dfa97ea5b9f03705a0972,34,38),(0x313e78deddb360eeb76f90a,36,38),(0x337f996c420ad4a20ce492,36,42),(0x185a840f0ecb9d4bacfa6f2,38,57),(0x5d8cdbb65ac92867fc4191,38,59),(0xa0e61d497020b8e5af871,39,43),(0x15bbce3c76808d584a05f7,39,45),(0xb0feb0bf201e8629b9a79,39,57),(0x9a49837353fb3631e6771,39,59),(0x2c48dcb070ba8b0a8c32c,41,43),(0x1d2c3476a92c574843252e,41,48),(0x31386a4a8d9204616add14,41,54),(0x11420dabc6525033277fb0,41,56),(0x5260ca1ef7ea9acd68624e,41,57),(0xece3ba1dfe5050edb06e,42,43),(0x96f926465a5d989d05e728,42,54),(0x627539932dd7aa23755b4,43,43),(0x18ec43bb33b6e2d7918591e,43,57),(0x8e7d02b2da57712dbc46c0,43,59),(0x18489b1d27011aa646f34281,51,56),(0x30f1ee703053207271a4520,52,56)]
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
theorem conclusion : AffineWireTree.Solves t3829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3829

namespace W113Vega13.C04.N3830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f720,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,83198,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,1925,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,35169,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x27aa7,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,61279,0x1011010200110,[.raw 2 0x1d77fd7 39 0x5ee3b02f7394b384b3701e13403c22d102b072904263c1d3c18039016781509c91b0131020004]⟩,⟨2,0x2b7d7,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193b1936193519341930012b012a32220a1d141614157d17013102]⟩,⟨2,7939,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x3f8d3,0x110101000210,[.raw 2 0x35ddff7 6 0x13c02013502]⟩,⟨2,7209,0x1001012110001,[.raw 2 0x1f775fd 12 0x1350133013006013c020304]⟩,⟨2,8032,0x1001012111001,[.raw 2 0x1f7757d 10 0x1350131013006013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3830.length) := [(4339,0,0),(9299,0,1),(9367,0,2),(9151,0,3),(8878,0,4),(9539,0,5),(9714,0,6),(8290,0,7),(9198,0,8),(9101,0,9),(8347,0,10),(8890,0,11),(9669,0,12),(33326,0,43),(0x315a82,0,48),(0x224d30,0,50),(0x327efd,0,52),(0x4f9293,0,54),(4462,1,1),(8990,1,2),(9260,1,3),(9043,1,4),(9648,1,5),(9269,1,6),(8949,1,7),(9083,1,8),(9072,1,9),(9178,1,10),(9007,1,11),(9834,1,12),(4591,2,2),(9250,2,3),(9045,2,4),(9372,2,5),(9118,2,6),(9101,2,7),(9022,2,8),(9194,2,9),(9210,2,10),(9391,2,11),(9894,2,12),(4576,3,3),(9149,3,4),(9138,3,5),(9124,3,6),(9155,3,7),(9142,3,8),(9130,3,9),(9128,3,10),(9147,3,11),(9134,3,12),(0x4578c,3,13),(0x6f5224,3,35),(70993,3,43),(0x1b4e70,3,48),(0x357168,3,50),(0x140f43,3,53),(0x188df5,3,58),(4606,4,4),(9013,4,5),(9448,4,6),(9062,4,7),(9314,4,8),(9385,4,9),(8835,4,10),(9306,4,11),(8959,4,12),(4880,5,5),(8731,5,6),(9029,5,7),(8942,5,8),(8449,5,9),(9574,5,10),(8158,5,11),(9224,5,12),(4224,6,6),(10091,6,7),(9074,6,8),(9064,6,9),(10103,6,10),(9267,6,11),(8438,6,12),(4233,7,7),(9489,7,8),(9579,7,9),(8093,7,10),(9468,7,11),(9165,7,12),(4620,8,8),(9251,8,9),(9352,8,10),(9250,8,11),(8730,8,12),(4793,9,9),(9201,9,10),(9921,9,11),(8726,9,12),(4023,10,10),(8817,10,11),(9556,10,12),(0x4e2863,10,36),(83153,10,43),(0x1d08b,10,52),(5258,11,11),(9041,11,12),(4861,12,12),(52638,12,43),(0x24108,13,50),(0xe6559,13,57),(0x1b97a,15,52),(0x199d9,15,57),(0x28785,16,52),(0x318a1,16,59),(0x45aab,22,34),(0x3d998,22,48),(0x302cf,22,52),(0x82f06,22,57),(0xe40b1,24,34),(0x6e954,24,58),(11008,24,60),(10265,25,59),(0x4690e,26,57),(0x17033f,29,35),(93910,29,36),(0x88509,29,46),(0x50e63,29,58),(51940,30,57),(0x23c76,32,36),(80671,32,57),(2290,33,43),(0x3b4d0,33,52),(0x25f65,34,48),(0x42b4d4,34,53),(0x17fffe,34,55),(0x1b3f77,34,57),(0xca2e9,34,59),(67940,35,43),(0x586ae,35,50),(0x86d9b,35,54),(0x1e3bd3,36,55),(1955,41,59),(6963,42,52),(513,43,43),(26997,43,46),(32582,43,48),(7477,43,52),(74035,43,54),(729,43,58),(0x46119,45,56),(0x72d87,45,59),(0x23ad0,46,52),(0x64cbe,46,54),(13329,46,57),(0x61be5,48,52),(11239,48,54),(0xc3408,50,50),(0x35be0,50,58),(75048,51,56),(0x30d9b,51,59),(0x40844,52,52),(0x126bd4,52,54),(0x1e11e,52,60),(60186,53,54),(0x4bbe1,54,54),(0x9bdad,54,58),(0x14d7c3,55,57),(0x4386c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23d7a,![4,0,-4,0,4,1,-2,-1,-1,4,-2,-1,3]),(1199,![11,17,10,0,-11,32,-10,-17,-10,-28,7,-40,21]),(936,![28,6,2,0,9,-10,-34,34,-8,-8,40,2,-15]),(837,![7,17,35,0,-10,-16,-14,-7,-15,5,-6,35,40])]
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
theorem conclusion : AffineWireTree.Solves t3830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3830

namespace W113Vega13.C04.N3832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfdce15e95f81894fca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x30ab5ea283f794372ac,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x2986f982ee6126bb10,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x20acb78825fa52c2d10,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x8d388f91ffeb4309cc,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x2086cf66c9f5cb6c56c,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x666a2cf5d4ae1f7f982,0x1011010200110,[.raw 2 0x1d77fd7 33 0x390397d36102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,0x82905d74a288f16912,0x1102111001,[.raw 2 0x3f5f57d 10 0x1280201390132012e06]⟩,⟨2,0x9d1fc90b6e4c587388,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1018d84fa68d0b3c6b0,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a12029813013c020c04]⟩,⟨2,0x7710b70515dbec531c,0x101101210001,[.raw 2 0x375ddfd 14 0x1360133012806013c020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3832.length) := [(0x222a148795beeacf298,0,25),(0x1eb2a3b0ee6994cf50,10,43),(0x35966013c02a1eda3f0c,10,52),(0x111a6175fbe3a68b4c4,13,22),(0x27a6021f97621408848,13,29),(0x82ac0c2289bd4e09f9a,13,50),(0x3d0666e68f230e5c8cc,13,57),(0x52e9ea1a64a140d5a2,13,59),(0x463ab276815f73dd0b0,15,36),(0x8e31985f978137ba7c,15,43),(0x170983de2fd47f71d6c,15,52),(0x9d9aae7850754f916ee,15,54),(0x5a883f56d1e541a1ba,16,43),(0x13845ad37d56c20ca42,16,50),(0x7df59abbd6be9de61c,17,57),(0x1ce8e5f078e39ae7e28,18,18),(0x52486f6bc185348a73c,18,24),(0x31b58154c2f920f9102,18,58),(0xc4e121e5cba5d1bca0,22,43),(0xaea1df1dc9b72ec1794,22,48),(0x2fdc45776b37ba7332c,22,52),(0x37b5b27391e00665f14,24,24),(0x244ae48f023e3f1b35c,24,29),(0x23b33c72c6998ee3d964,24,34),(0xc44693f31ca528ec6e0,24,36),(0x6392218150a90e9902,24,51),(0x9c5ef49d17761040da,24,57),(0x125b1eba0e29e0e191a6,24,58),(0x7195c28694b37eac6cc,24,60),(0x110a1150171ded7a92e,25,48),(0x323e89d9e1ebe73d1ec,26,48),(0x69a7ade7f3a11470ae4,26,57),(0x6d90e785f7d0e19c3c,29,43),(0xd21ff1a74b1fcb845a,29,48),(0x59d9bcf29a778118666,29,51),(0x7dc991a9127ada53662,29,57),(0xa005d200fc4a6fefd1a,29,58),(0xa025806ca821fee48e2,29,60),(0x4ea4a6e4ebf4378520,31,50),(0x61839970f392a61b32,31,54),(0x1eb03204a51a876dec2c,32,36),(0x1fbd2652561c1dd5ac,32,43),(0x1fb44d553a5f202b36,33,60),(0x78a07ccff424882a27c,34,53),(0x38f8418fa4acfbff38,36,43),(0x5f112374cb7bbbd2f0e,36,52),(0x1d604199177cb4578f32,36,54),(0x967ef5182128afdc9d,38,57),(0xc4936927e44bfacd4b,39,57),(0x11c9f9c1dcdf7adc7,41,43),(0x68cc718a04f5b342a,42,43),(0x10580d52da679f39c2,42,52),(0x5ab75904c44cb172a,43,43),(0x27b6692f146badffe49,43,48),(0x7fec2524e7abb508d0,43,52),(0xc68fa8d6e90f92620f,43,57),(0x76d318618eb2547371d,45,54),(0x5978f30943d7546ab47,45,59),(0x2298f40ee163aa581cb,46,52),(0x442bc2b95cd9ad2a87b,46,56),(0xc8da607d7d7c9211a54,46,59),(0x712743bf39bc95b41e6,47,57),(0x15df03d800b4136010c9,48,48),(0x2a3c99ec203d8e88c515,48,52),(0x12cdbb3a143a86457626,48,53),(0xf2a96d1158652dc3612,49,59),(0x765401676170568c3ce,50,58),(0x2f8c6ec4dbca53ba98f0,50,60),(0x988bc6016b4e55f62c,51,54),(0x2aae72f55c6782c9d4c,51,56),(0x10515fc16e5108d429f8,52,52),(0xe5eaf8a6f38b93f358d,52,54),(0x3fa19271cd176e98237,54,54),(0x1b220a3710014f65b1e1,54,58),(0x406318f28de5276bd02,54,60),(0x4ad3ede7df18f29ddd,55,59),(0x9229b19e268a8ac8bd5,55,60),(0x419143e214c6a28f31a,56,60),(0xe21d08181f912cff01c,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3832

namespace W113Vega13.C04.N3834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x189829dac9141ff3173c7be,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x17bd86f50a02b91081ee9e74,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x25dde6052bb5652521880c4,0x1100100211100,[.raw 2 0x17dfd5f 35 0x13202323b01af3402de337d3002c52c062b012a0196280a1d0a19018c16501504a619]⟩,⟨2,0xb85a684e6e03329ae7c0c16,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x835a286c1ed6f734ce8c4bc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xe3f5964cbc3d5f44f8e8e10,0x1100100112100,[.raw 2 0x17df5df 6 0x13202013b02]⟩,⟨2,0x2227b078d304b5cc82f57022,0x1011010200110,[.raw 2 0x1d77fd7 33 0x4b3c03c2390196364b34162b0129102609b0221e1828167815079d170131020004]⟩,⟨2,0x37cbe23bd5ec8854781386a,0x1011010200111,[.raw 2 0x1d77fd5 32 0x1963c0196367d3501963464300b2b062a03f4220a1946166e1505bc17013102]⟩,⟨2,0x24973b7a6d5fc5448ad5dc34,0x1210010001110,[.raw 2 0x1df7f57 10 0x13d0201360133012806]⟩,⟨2,0x3cb53a6eb460b7dac2dc410,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13d02012802]⟩,⟨2,0x27cd7ef21b9173b5ca6f0fc,0x1110010001121,[.raw 2 0x15f7f5d 35 0x13d020004053919340196334b2f322d082b50280a22321d081c30190a18301402931b]⟩,⟨2,0x1dcecd22025831d5229edd74,0x1110010001210,[.raw 2 0x15f7f77 30 0x13d02373c2d3823370a355a3323300a2e042b14281218041501e6006419]⟩,⟨2,0xcd8600cd99451a724e41952,0x111021000011,[.raw 2 0x357dff5 31 0x12c02283d283914376435143428331432012b01f02418180217020f01a519]⟩,⟨2,0x2328ac11248158f631dfc08,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0xc02798f0a9f5ef7b4ed6a04,0x111012000010,[.raw 2 0x3577ff7 14 0x12d02013701320130022402000a]⟩,⟨2,0x233a60f3fb70d050c29bd32,0x100102111101,[.raw 2 0x37df55d 29 0x2c53502c5330b2b012a14216e20781f0a16781203f40004d815013902]⟩,⟨2,0x2ad6b86775644b7ebc999e0,0x2100100111101,[.raw 2 0x37df55d 8 0x132020004013902]⟩,⟨2,0x10554b8374dbd29681fdefc0,0x100102111000,[.raw 2 0x37df57f 29 0x131020a3c053805370f352830012b14240420021f02180215080e3219]⟩,⟨2,0x139673bc0134a51fffca1ec,0x100102111001,[.raw 2 0x37df57d 13 0x1310200041930012b01261907]⟩,⟨2,0x125bf67dd6a633841dfd7c60,0x100101211000,[.raw 2 0x37ddd7f 32 0x1310201963c0196367d3501963464300b2b062a03f4220a1946166e1505bc17]⟩,⟨2,0x2481d06056a0da306477488,0x1101110201,[.raw 2 0x3f5d5fd 30 0x373c2d3823370a355a3323300a2e042b14281218041501e6006419013d02]⟩,⟨2,0x18008d9a82d0ac4ef6d23c0c,0x110101020010,[.raw 2 0x35ddff7 31 0x1963d01af3901963402ac330196327d30062b01294621781d03db15013502]⟩,⟨2,0x11af3eb4c84914f0e157cca2,0x1001010121101,[.raw 2 0x1f7775d 31 0x1350201963d01af3901963402ac330196327d30062b01294621781d03db15]⟩,⟨2,0x63b46ef843fac2f6a2dc41e,0x1121110000,[.raw 2 0x3f5d5ff 35 0xa3b05382337413401af335f30372c012b1928021d1e1b1219441801d21b013d020004]⟩,⟨2,0xeaff78567d3b26e2a73f00c,0x1101001020111,[.raw 2 0x177dfd5 29 0xa3d143c053a053714350f330530052c022b0812040e040d2319013402]⟩,⟨2,0x41b8fec66a250dd7c9b05ec,0x100101011021,[.raw 2 0x37ddd7d 31 0x13a024b3c03c2390196364b34162b0129102609b0221e1828167815079d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3834.length) := [(0xf3ceb8247340977148dd24e,0,41),(0x4fb16a26ac7fc95c23e55ea,0,42),(0x2ed24be8e90d44094810470,13,13),(0x30e539edbe6063749faf874,13,29),(0x28309881a561aac3d840c7a,13,43),(0x4b7815e5f52675aaaa49c28,14,59),(0x78e5d2656bcc079eea7a9a4,15,52),(0x965b77b69b800f5431c58192,17,51),(0x29d43c990c3e7ec119ae78c0,18,18),(0x94819717fd0afebdf87cfd8,18,24),(0x1b7d41e20eaa6bb2b04a7a1a,18,50),(0x4d4645ed99356b22b4d8d24,19,43),(0x1b8b09cd76bfe8d780b15ae,21,43),(0x1a76a14e9937195e028255bc,22,24),(0x21b3aeed7b7ddab98b12e50,22,25),(0x42d3149da2008c32eacfe36a,22,52),(0xf3846737a15fee73f3caad0,23,24),(0xe91c6cfadc043b03f964650,24,24),(0x17e98b7f9006567c8abf38f8,24,25),(0x26c7178712795b29a1606c4a,25,48),(0x569e8e5f12904cf62ec07096,25,57),(0x2ac7572d719bd6d26fd4b9d4,25,60),(0x4e3b3e43ea578817ce57074,28,28),(0x218b0d4a14571bfe4886fc28,28,29),(0x42dff278b4563a7e83b9b2e6,28,45),(0xabd752b4b1bda6bab1d989ee,28,51),(0x859c7f2ebff11400e10f830,29,29),(0x30f80db4040f22a09639bb54,29,45),(0xabebd125b2d42b08c156602,29,51),(0x18bbae1f813f3105b7d8142c,30,52),(0x16c3b39d656f234a33373d7c,30,60),(0x3c2fbaad6d7cb99b70740e54,31,46),(0x15d25ca3d3e3d8c52a91736a,31,52),(0x30644c864125022bdf96dcf2,31,54),(0x126b3ddf49c8c705741807c,31,56),(0x550cbd6375e6bd761023e1a,32,43),(0x4637e1127838d1e136a85e60,32,52),(0xc45e0b6f50373a5407b6d90,32,56),(0x50b72a6938d0d451f09785e,33,52),(0x499673ec2a1a4ff6f565336,34,38),(0x2a02cd141dd4f561328ce9a,34,39),(0x69867db885b6818d941f6e8,34,41),(0x1b0ad0d63c2436c8bf413c96,36,38),(0x2973e8ee685f83047520010,36,42),(0xd670714365bb34fd99ec633,38,59),(0xcf8887f255a146c9482711f,38,61),(0x844e7bce3617fcb728d49c,39,43),(0x29da23e4ba1ccbebdb54067,39,57),(0x78fa5eac9e46213446ea8f9,39,60),(0x18833bcd952c96f619c1201,41,43),(0xe35491a8e8ea27f09e38c0f,41,48),(0x1338782a0b2f50d41556fdcb,41,52),(0x21e3f840f65753e03d3bd5,41,55),(0x5745313c2309a6a83530416,41,60),(0x9587e386f7f690428e1a60,42,43),(0x26a576d7b48e7234b835ca7,42,48),(0x3874cc88612d6accdd39bed,42,52),(0x56b83d898d1f54174dacf95,42,55),(0x1eb1c00c1be1672470a4377,42,56),(0x32dd711a5b7d7afd787674,43,43),(0x457f23e412a7d8c629fe782,43,50),(0x29c74242310005a21aab6ea,43,57),(0xdd8e475781878ab4413206b,43,61),(0x25a9ef9adaf5a9442e75355f,54,58),(0x21fcaec7e0d5963383929134,56,56),(0x5cef8ef997bb369ddae829f8,58,60)]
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
theorem conclusion : AffineWireTree.Solves t3834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3834

namespace W113Vega13.C04.N3836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x34364,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,28096,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,88186,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1c134,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013e013b0132022408]⟩,⟨2,0x25158,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13d02013b01390232012e02220a]⟩,⟨2,0x25cbf,0x1011010200111,[.raw 2 0x1d77fd5 37 0x2ac3e02ac3c019634193001962e122b0c2a0b2902de2202de163c1502ac0009b019013102]⟩,⟨2,71875,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,2377,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩,⟨2,56111,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,38630,0x110012001111,[.raw 2 0x35f7f55 14 0x13b0132012e06013d0139013206]⟩,⟨2,79159,0x110101021011,[.raw 2 0x35ddf75 8 0x13a020a04013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3836.length) := [(4433,0,0),(9252,0,1),(9239,0,2),(9161,0,3),(9078,0,4),(8816,0,5),(8798,0,6),(8863,0,7),(8789,0,8),(8728,0,9),(9033,0,10),(8850,0,11),(9004,0,12),(88922,0,18),(85564,0,24),(0x32536c,0,34),(0xa8444a,0,48),(4670,1,1),(8935,1,2),(8129,1,3),(8520,1,4),(9028,1,5),(9070,1,6),(9017,1,7),(9077,1,8),(9170,1,9),(9379,1,10),(9620,1,11),(8958,1,12),(4772,2,2),(8622,2,3),(8113,2,4),(9410,2,5),(9312,2,6),(8976,2,7),(8974,2,8),(9209,2,9),(9088,2,10),(8633,2,11),(9654,2,12),(4888,3,3),(9191,3,4),(9234,3,5),(9134,3,6),(9104,3,7),(8940,3,8),(8869,3,9),(9394,3,10),(8737,3,11),(9790,3,12),(4726,4,4),(8948,4,5),(8964,4,6),(9121,4,7),(9148,4,8),(8987,4,9),(9259,4,10),(9492,4,11),(8901,4,12),(4494,5,5),(8941,5,6),(8876,5,7),(8870,5,8),(8859,5,9),(8688,5,10),(8458,5,11),(9064,5,12),(4463,6,6),(8916,6,7),(8873,6,8),(8932,6,9),(8660,6,10),(8550,6,11),(8907,6,12),(4476,7,7),(8956,7,8),(8943,7,9),(8792,7,10),(8887,7,11),(8758,7,12),(4522,8,8),(9001,8,9),(8645,8,10),(8982,8,11),(8526,8,12),(4535,9,9),(8390,9,10),(8691,9,11),(8437,9,12),(4842,10,10),(9217,10,11),(9387,10,12),(4933,11,11),(8278,11,12),(5005,12,12),(0x888d3,12,24),(0x3ccb82,12,34),(0x104da5,12,57),(0x47631,13,36),(75159,13,59),(0x1b2c4,15,36),(30094,16,43),(1497,18,43),(0xc7498,18,48),(0x55944,18,58),(7091,22,34),(0x9b095,22,50),(0x215ce,22,52),(0x5b2a8,22,57),(0x47b56,24,48),(0x29953,24,52),(44642,24,58),(944,28,43),(3921,29,43),(0x51e11,29,58),(0x3a008,29,59),(12467,31,43),(0x94686,31,52),(32211,32,34),(0x1667d9,32,36),(0x5959f,32,59),(4951,33,34),(81753,33,59),(0xdc08f,34,35),(0x1a20d6,34,36),(15407,34,43),(0x16b8a5,34,50),(0x460290,34,52),(0x16b2aa,34,53),(0x1afe84,34,55),(0xdb7b3,34,61),(0x96164,35,36),(0x1fa44,35,43),(0x2c33d9,35,60),(0x1bff7,36,43),(0x2837b,36,46),(0xf0957,36,50),(0x1e45bf,36,52),(0x215ab9,36,54),(0x262edc,36,60),(0x11d060,36,62),(1091,41,43),(1791,42,43),(3311,43,44),(20467,43,46),(0x227ed,43,48),(0x8d332,45,52),(0x9afd5,45,54),(60810,45,59),(0x29c09,46,52),(0xd242b,46,59),(0x97855,46,60),(0x4493d,47,57),(0x969aa,48,48),(0x2c6c6d,48,52),(0xc3a2e,50,50),(0x1153a8,51,60),(0x3be2e,52,54),(0x42c0c,52,59),(0x161b40,54,54),(0x5e9d1,54,58),(0x144a16,54,59),(0x573d5,55,57),(0xbcef4,56,58),(0x77817,57,57),(0x60685,57,60),(0x22791,57,61),(0x8eb92,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x239d1,![1,2,-2,0,4,-1,-1,0,-1,1,-2,-2,2]),(1577,![7,17,-4,8,11,-11,-13,-6,-11,-23,40,26,19]),(370,![4,-14,22,25,-12,12,7,-3,-10,-7,7,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t3836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3836

namespace W113Vega13.C04.N3837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x13b19e378b4e61e1b5e2d1ce,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x532b5730c2750e0f1ec5750,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x394a546aa62803e48723d40,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x9c824d413b919443b79f2ae,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xd0315dbe42a8a9981d5d4ea,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x855e32cbe8c5f2b39c262b8,0x1011012000011,[.raw 2 0x1d77ff5 21 0x1300219351e331931012b0c200c1f021a0c115511]⟩,⟨2,0x855c70ebc45991f210dac64,0x100102111100,[.raw 2 0x37df55f 21 0x19351e331931012b0c200c1f021a0c115511013002]⟩,⟨2,0x194ee33c9a2da9ed411d2d9c,0x110101020010,[.raw 2 0x35ddff7 27 0xa3e0a3c0a390f340f330a32052d012b0221021d040d1e17013502]⟩,⟨2,0x7f3cde095e8123fe5eca43c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xbeab5b8bf886476d65f252c,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1390132012e06012802]⟩,⟨2,0xad547a865effff33154f8e,0x1102110001,[.raw 2 0x3f5f5fd 12 0x13d02013b01390232012e08]⟩,⟨2,0x24abce4817650a0b343ff14,0x1110012001110,[.raw 2 0x15f7f57 12 0x13b01390232012e08013d02]⟩,⟨2,0x832938cc337a822d65e1298,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13d02013b01390232012e02220a]⟩,⟨2,0x503b86b7d1f1d7899699b30,0x100101211000,[.raw 2 0x37ddd7f 32 0x131027d3d193c01963619346430062b012a01fa220a1946163c15320f03c219]⟩,⟨2,0x1a33416c88d22c3437b3d6,0x100101211001,[.raw 2 0x37ddd7d 35 0x13e01350133064b3c03c2390196364b34162b0129102609b0221e1828167815079d17]⟩,⟨2,0x6a81a5bf2852965f6616e86,0x100101210000,[.raw 2 0x37dddff 25 0x13302012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x45ef79f33618b8eef410ddc,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x727a7a658407ef8c7eafc00,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xb05436f10614ad4fe552f38,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩,⟨2,0x64a102d836275efde3ccb4,0x1011010200111,[.raw 2 0x1d77fd5 32 0x7d3d193c01963619346430062b012a01fa220a1946163c15320f03c219013102]⟩,⟨2,0x7f409c496b62cc7ce3cee28,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3837.length) := [(0x4cbd864b6785e082b815ee8,13,13),(0x230631690a2c29f2c21abe30,13,34),(0x1d51cc7041f666b6b9349f8,13,43),(0x15237c3966dd9da85fb7651a,13,50),(0x168fddf75666392dafb573a6,13,52),(0x1b21d25baae140f8ea42cb22,13,54),(0x284a2ec4afd9a76517eb1816,13,57),(0xe9f56321506a05e208274d4,13,58),(0xad1e700fa81d778edd9b150,13,62),(0x33dcc04b604bfae9e1c9052,14,43),(0x197c4ee71017854fb5dc1590,15,50),(0x6254c1024d742746f89e550,15,52),(0xb0388a61ac147d97e909c56,15,62),(0x5758f4fb6bd206e95a40d5c,16,43),(0x20426748c47cf8a2df39ce92,16,50),(0x390831cbfabbae5d21b7b3ea,16,52),(0x18cb4371eb3abf41071df7ba,16,60),(0x14e9d67968d0aac1d870656c,18,18),(0x206d3f1c8ba08f5b4f13462,18,43),(0x113a1d8e0b2388d4b5857cc,19,43),(0x16a0d013183c9094549ca21c,19,57),(0x2db1734362105d1784fec1c,21,43),(0x44696b5790ae97ef8aee0784,21,52),(0x394e2f03718611bb8647746c,22,48),(0x18c08cbd35d907155c75439c,22,52),(0x6aa5ca20a6f59674d6168c2,22,59),(0x40c5c8a66c7e3176c3efd46,24,45),(0x21da45d3a1e099960cf4efce,24,54),(0x1d37c04b6c219a9171f23aec,25,34),(0x1604ae8a633e556caf12fce4,25,60),(0x6bcc6d2edab903c97a70fb2,25,62),(0x73c959e030d578b819d36b8,26,62),(0xa3207ca4e4bb3ee639fd1a4,28,51),(0x132c2ac774eee7098fb634,28,59),(0x5f8c46738cde378d099dd9f4,29,34),(0x3c9fd2454eeb396bd047182a,29,58),(0x21d861a3f1ac22ffcc27c23e,29,59),(0x1aa409138d6f57596b908fa,30,52),(0x660906a4640152a713605284,31,54),(0x2fc56a210c6cc4fe8c84bae,32,43),(0x2994a4e288913c258a24aaf4,32,46),(0x2739d84666d7733d87425cb6,32,57),(0x900a12d7290493863f15ebc6,32,62),(0x13ebd91230d9521415da81d8,33,34),(0x2e4585158e09df4160aa4d68,33,52),(0x28ff4ab7e13ef6e8fe8c4dc0,33,57),(0x127e68532dd6fb50ced33b94,33,62),(0x5e7e16b50abf635ff430fe6,35,43),(0x19cda4aabe3f18a1f93a911,38,62),(0x19142d22db4713945464a9,39,43),(0xf66b347afef1f5009eb70c,41,52),(0x1222900e370a0eafdebfa94,41,57),(0xc20603290f2a18691e788c,41,62),(0x11f84b5f70dc9d64ac4f86,43,43),(0x39b932b50b499c4468042ae,43,51),(0x27169ac61c7582ef54757cd,43,57),(0x26add6316513dd122487862,43,62),(0x3708f6a13706070fcc9f828b,45,45),(0x48354945e85aed2e0b7d824d,46,52),(0x7c3016db82dd77d37e43a92c,46,60),(0xb109d5c6d87d683c532229,47,57),(0xe99b11dbfe65ede3e085db60,48,48),(0x49fb4a98bda1e8203fa5224a,50,50),(0x8bc7a4b6deb3a1c98d1e4f1c,51,55),(0x83fc10300fe2d7b131121f25,51,56),(0xdd546fb93933e3bdc4961bc5,51,60),(0x531d49247eda93bdc41b4552,52,52),(0x27bf4262430d0616f78f6872,54,54),(0x2002202757a2926f81e25a27,56,56),(0xf0c7aaab9dea5e1c64a0787,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3837

namespace W113Vega13.C04.N3838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1627068a174aecba42,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x30967e36ec47ca8794,0x1011010200111,[.raw 2 0x1d77fd5 27 0x19361930012b6422021d0a1802161615020f280a32006917013102]⟩,⟨2,0x215765c7397890defc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x222de578a73e3a01e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x6c6b8d619ab742932,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x2684bd2ba7722de846,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1426b1853cc68ff01a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x9052304680c55c8e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x9a5e3c0230612f74c,0x1101001010021,[.raw 2 0x177ddfd 29 0x13802090402ac340c2b042a64280327281f0a1e28160a14281003a915]⟩,⟨2,0x1e76e554dac4f97d24,0x1101001020011,[.raw 2 0x177dff5 29 0x13802090405356934022b02211420021b14180215020f120e5a006e17]⟩,⟨2,0x3d4915497afe7025c,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩,⟨2,0x5090dfc31c9775ca,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013302]⟩,⟨2,0x13f1254964f163c2a6,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020304013302]⟩,⟨2,0x1980844988a95216d0,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3838.length) := [(0x2f00f77cc401f05f64,0,24),(0x3ccee8d5ff41601a70,0,29),(0x1cd3fd6f3a2eafc9a70,0,36),(0x1a3dfa82cda65ea7e2a,0,45),(0x1603bf9e5d5fd243556,0,48),(0x58adb2321a6fb372d6c,0,52),(0x1cf7bd891bb56f1b8f0,0,54),(0x9185d9b94cb0d2feb8,3,22),(0x1c2de801e98d49b5588,3,24),(0xc15f0054f2a05c232c,3,47),(0x3db56d5d3e819fbc12,3,56),(0x193bd4ed421108420,14,31),(0x4d0eda5fcf3d8b496,14,43),(0x16d3fae880fa54c452,14,46),(0xc0748f3fd1aed7734e,14,52),(0x17059261a8e2d1ff6,15,43),(0x272c8cec275b59ba2e,15,52),(0x1ada36c65e3799408,16,43),(0x3fdafd8e3e5f9e5d74,18,18),(0x7f29cc05b1c30b244,18,22),(0x3b7f354eb30cd30ec,18,43),(0x35cce3a7ee1f3f73c,19,43),(0x26b856bf3166435ee,22,24),(0x2b3ada45a9743ae7a8,22,29),(0x2390bbc00e226de1884,22,34),(0x52174e8c3c69356e90,22,36),(0x105cf117eb1bf5fb686,22,48),(0xc796a12da74be257be,22,50),(0xd80d2c5e12cc1e2130,22,56),(0xa92902c2b698dc924,23,29),(0x385f42819e622970,23,43),(0x470f07d9bd43a248a0,24,24),(0x3c7c77ad91da147f7c,24,29),(0x2e694cd7f0911948f60,24,34),(0x59a9e81a147abbe5f6,24,36),(0x4fb4c31f41f6fb1c0,24,43),(0xf41ab388e3b436b89b,24,48),(0x4a9d857d1595f884dd,24,52),(0xa36ddabe372d996295,24,54),(0x9b653905561622a0c3,24,56),(0x876479a42c447128,26,43),(0xf350af9b57831705c4,26,48),(0x74d8e0ce6ea2daddc,27,31),(0xe17f357b27de22d734,28,36),(0x11c7ba6b5d3dfa2a3c,29,31),(0x18c389471ab41495c24,29,34),(0xc54e932cc08fb74944,29,44),(0xc3f5235ecc37d625d8,29,48),(0x4671753d3782723ad4,29,51),(0x105e3043f4841ab7906,29,56),(0x2ed4c14cc7ace103e,31,43),(0x4236beef02f7944122,31,48),(0x32d19ec54466e09d8c,31,52),(0x95fd07afa2222067c8,31,54),(0x246327d3530c37ae9c,32,46),(0xbcc8afc6ced1921c,32,51),(0x96e57cd3edee22b056,32,52),(0x5e02d8300a11c09f2,32,55),(0x7d482cce6bcee8364,33,43),(0x52b20ba51a6a7c0cf6,33,52),(0x12ee15ee198dd400c,36,42),(0x131c3b5fca948d14fee,36,52),(0x8b8535b23029e71d,38,43),(0x1444be96e9e3392f,41,43),(0xa9081eee51e409a8,42,43),(0x7f9945eed5634cffa,44,54),(0x95a9ad637cc72bc728,45,55),(0x1ad7ec6cc65067c3b62,46,54),(0x11eb744d534ac88d1c4,48,48),(0x183ab4b1b8dfd6b54a,48,53),(0x7802e2c6a1566072b6,48,54),(0x20015107d740884d3f9,50,56),(0x20cdcf405f1c81ace9,52,52),(0x860627e8c7137a5f04,52,54),(0x1ebfda1cc22333f2ec,54,54),(0xd91edb6318ef398151,54,56),(0x3c2ae5ef0e9d81f401,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3838

namespace W113Vega13.C04.N3839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,116,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x2e4bb,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,30225,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2df5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,49898,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x4368a,0x1011010200111,[.raw 2 0x1d77fd5 29 0x537193605351430012b6422021d0a1802161815320a28006e19013102]⟩,⟨2,73615,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,67394,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩,⟨2,32025,0x1011012001011,[.raw 2 0x1d77f75 28 0x130020304193502c533062b012a0a213c203c183c0e01fa0002c513]⟩,⟨2,52970,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,39771,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3839.length) := [(12034,0,0),(24290,0,1),(24330,0,2),(24165,0,3),(24235,0,4),(24196,0,5),(24121,0,6),(24203,0,7),(24189,0,8),(24181,0,9),(24150,0,10),(24060,0,11),(24197,0,12),(0x8fbab,0,13),(0x8bebd,0,24),(0x3fd060,0,34),(0x1d5657,0,48),(0x4a6c8f,0,52),(0x854b4,0,55),(12225,1,1),(24438,1,2),(24203,1,3),(24118,1,4),(24162,1,5),(24167,1,6),(24280,1,7),(24161,1,8),(24238,1,9),(24124,1,10),(24156,1,11),(24232,1,12),(12204,2,2),(24189,2,3),(24092,2,4),(24156,2,5),(24207,2,6),(24255,2,7),(24176,2,8),(24210,2,9),(24164,2,10),(24192,2,11),(24223,2,12),(12103,3,3),(24227,3,4),(24209,3,5),(24196,3,6),(24208,3,7),(24211,3,8),(24175,3,9),(24257,3,10),(24203,3,11),(24210,3,12),(0x34afa,3,14),(0x21e62,3,22),(0xd98c8,3,24),(0x342b4,3,33),(0x1cf1d,3,38),(0x143ef8,3,50),(0x1d6886,3,53),(12150,4,4),(24244,4,5),(24213,4,6),(24167,4,7),(24250,4,8),(24216,4,9),(24230,4,10),(24252,4,11),(24229,4,12),(12113,5,5),(24221,5,6),(24183,5,7),(24226,5,8),(24194,5,9),(24252,5,10),(24254,5,11),(24217,5,12),(12116,6,6),(24211,6,7),(24218,6,8),(24207,6,9),(24225,6,10),(24185,6,11),(24181,6,12),(12069,7,7),(24171,7,8),(24177,7,9),(24230,7,10),(24262,7,11),(24196,7,12),(12123,8,8),(24214,8,9),(24227,8,10),(24233,8,11),(24167,8,12),(12107,9,9),(24168,9,10),(24224,9,11),(24199,9,12),(12118,10,10),(24192,10,11),(24206,10,12),(0x491b38,10,35),(0x2a18eb,10,46),(0x21d623,10,49),(0x4b5429,10,52),(0x16e651,10,53),(12027,11,11),(24204,11,12),(12122,12,12),(0x1d8714,12,55),(0x2091f,13,24),(3125,13,43),(0x75066,13,48),(12600,14,43),(0x2d2a2,14,55),(66147,15,43),(21495,17,43),(0x27977,18,18),(0x25644,18,24),(68054,18,29),(30467,18,48),(7044,19,43),(53334,19,48),(2328,20,43),(9394,21,43),(62292,22,29),(64554,22,43),(0x178438,22,48),(0x1f098,22,50),(50047,22,52),(73416,22,53),(0x691ee,22,55),(3915,23,43),(32949,23,54),(5008,24,28),(75961,24,29),(0x17af00,24,34),(0x98fba,24,35),(49642,24,44),(0x135431,24,49),(0xab172,24,54),(0xbf1aa,24,55),(2477,26,43),(0x57cf1,26,48),(26626,27,43),(58730,28,55),(47304,29,35),(17209,29,43),(0x20344,29,45),(0x532ee,29,48),(0x73403,29,55),(0x7389a,31,52),(0x201cf,31,54),(0x2625f,32,52),(0x63113,32,55),(18739,33,43),(87487,33,45),(0x6e6a6,33,48),(0x567ee,33,55),(0xf840f,35,48),(0x27143,44,48),(0x139479,46,54),(3812,48,55),(0x119ed9,49,54),(0x119655,52,54),(0x864a1,53,54),(0xbb644,53,55),(0x1438cc,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1007,![14,32,-35,0,40,-1,-35,-25,-7,25,-19,-3,3]),(23272,![1,-1,1,0,3,1,0,0,-3,-4,1,-1,3]),(7946,![22,7,-2,0,-9,-8,10,-19,-8,-6,6,40,-7])]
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
theorem conclusion : AffineWireTree.Solves t3839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3839

namespace W113Vega13.C04.N3843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4e74a7bb63fa11c70c28,0x100102111100,[.raw 2 0x37df55f 21 0x19351e331931012b0c200c1f021a0c115511013002]⟩,⟨2,0x74b2b72ad21ea05f711c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x5aa7c43523e195b94ad8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x7b1c7d69ed66cf3a6ae,0x1100100211100,[.raw 2 0x17dfd5f 21 0x132020539053605330a2c021d0219041602150f11]⟩,⟨2,0x14e751dff1243b828524,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1320130012e060136020904]⟩,⟨2,0x1cb05db14b06ee2c9c2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x174d2f309b98daa080c0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x18ef84b1736a4d219e18,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xadc9edde10a6632a0c2a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13902072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x21f6327a44cb28d9054c,0x1102111000,[.raw 2 0x3f5f57f 12 0x13602090401320130012e06]⟩,⟨2,0x131cf5711574e57d4c1c,0x11211000011,[.raw 2 0x3d75ff5 19 0x5390a380f300a24021f061d0219140f013202]⟩,⟨2,0xc256d688c177cc7963e,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x17cf28592b151e2eb370,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x37ab775cd20eb1f7123e,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013602]⟩,⟨2,0x47bec9efe3c7b6c7322a,0x1111010200110,[.raw 2 0x1577fd7 28 0x1932192d032b01270226192501c8220a16140e140d7d150136020004]⟩,⟨2,0x522a2931844a7480254,0x1110010200111,[.raw 2 0x15f7fd5 14 0x1320130012e0222080136020904]⟩,⟨2,0xaba1305724081f83584,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩,⟨2,0x14242c5d743c39dab8ac,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3843.length) := [(0x2ea54403879d5f92d0fd4,0,18),(0x31975f4c067e4fe999106,3,13),(0x221519e781c8a4a25b4cc,3,15),(0x188def115c8b040de9634,3,26),(0x25b2d24ff8b2b88367cd2,3,27),(0x16bb39109d075aa6443ca,3,28),(0x3bdbd7542564c2b4241a,3,29),(0x2b300ad4afc4bad510420,3,33),(0x3cbaf8342a5d7bd26e8d,3,38),(0x313b1a5825e5a0107e5c3,3,45),(0x2d77253abb9b0bae8704,13,24),(0x12c24c3416f47a2fda48,13,34),(0x31bfa83d53533a765ea0,13,56),(0x3f307ed8ce54a918874,14,43),(0x35824d040c523717513a,15,50),(0x5d3218fed52f3000592,16,43),(0x88a91d0d29ceae3436f6,16,50),(0xb70d3c40627027e1a8f8,18,18),(0xf1aeeb4f418d72d96454,18,24),(0xb591ae4d85bb35522880,18,34),(0x196c1c6c7f1094104ee2,18,43),(0x25188f4709fbbdef7488,18,53),(0x2135a03dbe96be12e3f94,18,54),(0x69ffd0c1307c0fd28b8,19,43),(0x40a2664947cf3571b2c,20,43),(0x5456cd4a4986bb0c2cec,20,54),(0xb11b51b388c91c7da18c,22,36),(0x74b425f3458a2723e0ae,22,54),(0x10dc2840c215e78fb0aa,23,43),(0x571a0ef8ddb6f23d7c5b4,24,34),(0x8d14998298a415014cc,24,43),(0x1259117549f608a65ae52,24,48),(0xd99ee894188e9fb8c176,24,54),(0x49a1bc85015179a10f1a,25,48),(0x3916319391d0e8eb95b0,26,26),(0x2346574a28e753d11d020,26,34),(0x1a980b811bfb27a2b700,26,48),(0x9ca817b7fd390bf3bf8c,28,56),(0x8a5cb35c42b518042c,29,29),(0x8f8ed2957a0999ccd6b8,29,34),(0x44db1e4fb380418381494,29,36),(0x1d223264ddd9e00e8d0a0,29,44),(0x11be4f208821fd88f6184,29,45),(0xda383bd56027cc816abe,29,54),(0x368a3501086efe9a850,31,43),(0x6cd0d7e05bb542df707a,31,50),(0x117e3f16bfaea5d9b83f8,32,36),(0x2b300ad4afc4bad510420,33,34),(0x6595906cb26e90dc772,33,43),(0xc2e555ca6fe36eb32e2,33,45),(0x42c2a250e3c2170623670,34,54),(0x39b3e63c0e18f386ab666,36,50),(0x7ea8e1a8b4f4cde39d168,36,52),(0x93466468f125893610806,36,53),(0xb2acee7a046624479392e,36,55),(0x251a0da283e0fcf3d77,39,43),(0xa0bdb261410b30c61b,42,43),(0x2155f527b1b5e8f72c,43,43),(0x6696ef82bf38f51d55d,43,48),(0x28360821756d54aa6e3d4,45,53),(0x5ea4c59650d5b4501c4f,45,56),(0xc264081844ac6d24315,47,54),(0x47170598217138e5ad32f,48,48),(0x23b69e2be9a1927069622,48,52),(0x58368f9a969cafd53fc20,48,53),(0x31c02fecc866c7210da63,48,54),(0x1803ecec31f29e7765caa,52,52),(0xf1dd0e4b7628abdaebde,53,56),(0x2f49693e0e6ea8614a208,54,54),(0x1348f68f139c98cec61b7,54,56),(0x1e35771c6ebead1dfc47,54,57),(0xd2644c3acd14a9900e9f,55,56),(0x28262dda23ce10129a3d9,55,57),(0x4a3a4a052004b57f2f4e5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3843

namespace W113Vega13.C04.N3844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1cb72e3184e82de372fe,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x5164a00bd25e45c587b2,0x1011021000011,[.raw 2 0x1d7dff5 14 0x130020139013801340132012e0a]⟩,⟨2,0xa105bd30765b30a41320,0x1011012000011,[.raw 2 0x1d77ff5 21 0x1300219351e331931012b0c200c1f021a0c115511]⟩,⟨2,0x76a30e0bfadd085731158,0x1101001020011,[.raw 2 0x177dff5 27 0x1390205356934022b02211420021b14180215020f120e5a006e17]⟩,⟨2,0x366de2bf14d846c73e9e,0x1101001010021,[.raw 2 0x177ddfd 36 0x139024b3801963605ee34212b0a2a0329642801821f461e1e1c018216641464100aad1b]⟩,⟨2,0x15546d57b9c59179d2ba,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x303a50d1d4b7d604d414a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4af89fb9ac639e2efa72,0x1100100211100,[.raw 2 0x17dfd5f 35 0x13202323601af3402ac337d3002f72c062b012a0196280a1d0a19018c16501504a619]⟩,⟨2,0x3389d768f6be000037c0a,0x1102111000,[.raw 2 0x3f5f57f 27 0x539053805371436052d021d021c04180216141301320130012e06]⟩,⟨2,0x1c8b45e3a9e0e686f0b0e,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x723706a6ca3034a2526c,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0xa4ade47ab0b2f9b9a7d0,0x1110201000111,[.raw 2 0x15fdfd5 12 0x13702240401390138013406]⟩,⟨2,0x165732563c43c1139d860,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13901380134013201300a012e02]⟩,⟨2,0x32990cdfd149a0e6fded0,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0xf2e41130720fc02efc10,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1937193519341930012b012a3222320f013102]⟩,⟨2,0xb5d5b41dca52108c5192,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩,⟨2,0x171e2aa457759997c3026,0x1111010200110,[.raw 2 0x1577fd7 28 0x1932192d032b01270226192501c8220a16140e140d7d150136020004]⟩,⟨2,0x36c67fa7bf477757dcce,0x101211001,[.raw 2 0x3fddd7d 28 0x1360200041932192d032b01270226192501c8220a16140e140d7d15]⟩,⟨2,0xd27ae484df0083198baa,0x1110012000111,[.raw 2 0x15f7fd5 27 0x1320130012e060539053805371436052d021d021c041802161413]⟩,⟨2,0x2ede3e729c1e3388d2436,0x10110101120,[.raw 2 0x3dd775f 36 0x4b3801963605ee34212b0a2a0329642801821f461e1e1c018216641464100aad1b013902]⟩,⟨2,0x7d290f0b483b95c9f11a,0x110121000010,[.raw 2 0x35ddff7 8 0x12d022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3844.length) := [(0x1be48eb4a71d84797d13a,0,38),(0xab7798bc45aafccbca18,0,39),(0x5c2ab1eb715147dc7f8e,0,42),(0x3c30282adfd9bdc9803b8,3,16),(0x513a5d995eb31cca7d5c,3,41),(0x2b135f8f4f8125a471670,12,22),(0xddd24ef311bd5e7e78764,12,24),(0x4fc6c3aa013bf419f8268,14,46),(0xbc3c633342bca9f4be91a,15,50),(0x9a80a9a3777e621da3e2,15,52),(0x26ea2f6bc5f0a8e2b8d88,16,22),(0x29b7cc378f8c79846f8a,16,43),(0xd8bfae42f53623d3846,16,53),(0xc1a66e8e307d6a356ceb4,17,54),(0x10400c7c7092fcd0f100,18,22),(0xb2bfa0b8f2d2a4a869e4,18,24),(0x173aa94aebde0fe83d9110,18,34),(0x6f90117414f542b2078e,18,43),(0x9ceed9b5d835e9ee70b14,18,54),(0x694d74af41ad82d2364e2,18,56),(0x11d400e3a3457cd6e64a0,20,22),(0x26e43fe2f7edf028fb12c,22,24),(0xe3d968e11c8a9d352e4c4,22,48),(0x90af55deac2d452de2e3a,22,52),(0x2cd102b7c8832ee433ba0,22,54),(0x809b6cca49606ce692f04,22,57),(0x1aed494651bdb701eb078,24,24),(0x1fb411924c53e1347dfe10,24,34),(0x17ff96403238675100e568,24,48),(0xa4dcf20fb44fe04e70736,24,54),(0x59c15adce49cf24b5945e,25,56),(0x36b53a3ca47d3394c2064,26,57),(0x5a22fa0bd43d0115af618,28,36),(0x6bc6898e780b0bb37c466,28,45),(0xd0c52ed5eda833ccff42,28,51),(0x177c654698f9d512cd7da,28,54),(0x1e8da293c45c514c3544e,28,56),(0x6588f4ffb65fe3fd1cb30,29,34),(0x80fe23e6e8552f9cc509c,29,36),(0x4940b115540a7e5d56f4,29,43),(0x80a618d64197010f4f9a8,29,48),(0x4d0228aa5ea3999ea22c2,29,54),(0xe45acc2af37112333832,30,56),(0x2c18a976b1bdd98ba5bc,31,32),(0xa274bb32bd663994fab8,31,33),(0x21d8dee7b181753d6ea86,31,46),(0xd99d8515c59978e42cf0,31,55),(0x257d467e6c1e931472a8a,31,56),(0x8076709c2bbabbeb3e9e,32,45),(0x312bedbdf3536c6471802,32,46),(0xa7ad7ae7849b31f6bc304,32,56),(0x199be73b75a777cd3dbc8,33,46),(0x4b3ca2198cf348b148284,33,52),(0x2c6ac4932063a4adeef10,34,43),(0x1291ea2d53db5d8988843,38,52),(0xea2475b568b2a257bc3,39,43),(0xa1b8e1ded97f88b4968,39,54),(0x7050fc1d5a7d1760d6d,43,43),(0x171041cfe4e62017833de,43,45),(0x3fb3ce8be74e282d9923b,43,48),(0x3ec6475b463758e059066,43,50),(0x1597264f5624a0c0df414,43,55),(0x10f16d0b943c9b55af271,43,56),(0x16a358b14bae53296d72a9,45,45),(0x61b4f47c348336a414f3b,46,56),(0x102f645d72f4d3316bf4d7,48,57),(0x124e6ac1e9636dec8be636,49,56),(0x80798693c902db0d1b12,51,56),(0xdbffb08de52ee5b7261f3,52,55),(0x66e55c947c00b29eff874,56,56),(0x247976d8bbf8e9f779d875,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3844

namespace W113Vega13.C04.N3846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e27e19a053d3967d08bc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x2dac583cb2e552b5316302,0x101001010021,[.raw 2 0x377ddfd 33 0x139020f3846360f344630042b018c240c2112171c160c152e143410220f02ac1b]⟩,⟨2,0xb208834c8c7f4892aa7a,0x1102111000,[.raw 2 0x3f5f57f 12 0x13602090401320130012e06]⟩,⟨2,0xb437db9b3bbb7c15e7806,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1c2c2e98cecb1ae49425ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xfd2926923028dff3c1938,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x46ac497ba5edba9b11674,0x100102111100,[.raw 2 0x37df55f 21 0x19351e331931012b0c200c1f021a0c115511013002]⟩,⟨2,0x1fb9a99b78ce3f1734862,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x11ee5d8204466fedfe8aee,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1320130012e060136020904]⟩,⟨2,0x1031395032a1b4294b2efa,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,0x507de3eff2df365bf19e,0x1000120111101,[.raw 2 0x1fdf55d 8 0x135022404012d02]⟩,⟨2,0x895e19874067715d3580,0x100102110100,[.raw 2 0x37df5df 28 0x193502c533062b012a0a213c203c183c0e01fa0002c5130130020304]⟩,⟨2,0x397095a707a7880091992,0x1101001011021,[.raw 2 0x177dd7d 17 0x139013201300203081934012b012a1907]⟩,⟨2,0xdf8433cfeaafc8f65a3e,0x1111010200110,[.raw 2 0x1577fd7 25 0x538052d012b012701266e2202180c0e080d37130136020004]⟩,⟨2,0x15787360822035b6c55798,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x649052ae7f418ca32f5a8,0x1011010201110,[.raw 2 0x1d77f57 30 0x193819341932322f4b2d032b03260a1a46160a140a1001c8170133020004]⟩,⟨2,0x29bc558e5a95c07e9e194,0x1010110101120,[.raw 2 0x1dd775f 33 0xf3846360f344630042b018c240c2112171c160c152e143410220f02ac1b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3846.length) := [(0xf4acd7f70a6919ef61db5c,0,14),(0x32388e49d3b43b2c7ba750,0,24),(0xee6a0ec1861e7dbbb80f7c,0,29),(0x31f5c5c517ab6fec5b585c,0,31),(0x413645ae6d89fcc5d70774,0,57),(0x272e82693b927416da16c0,3,22),(0x9939a84f1e8f99a7f1054,3,42),(0x6a2e8e0b25932b1b3e5b8,3,46),(0x7b12d57c082997664af772,3,52),(0xb59dc6874c123965967c8a,10,45),(0x3ab3758331f0f630a269f0,12,18),(0x11c5ed391a5de810dd57fc,12,43),(0x631aa8da1f77617e7fdd58,14,36),(0x2bb6215c298d96ed94eda6,14,50),(0x5378ab1cb52b80fd3c328,15,31),(0x21960d951655d465e62440,16,55),(0x11ce9449f3b43ad4a96134,18,22),(0x1fd0501aad521d83170840,18,24),(0x36acaa8e10791faa98c2c,18,43),(0x5ba814666815d9b7be771e,18,50),(0xf37c40785dd3c9bb970e2,18,52),(0x98fff2ae737deb54f72a90,18,54),(0x12667ba8c602482e6862a4,20,22),(0x13f86e2514290cb918228c,22,22),(0x522b71023eb247d98040,22,24),(0xe2b16cb3cbc42fb120a85c,22,36),(0x289362e4d17f64dd5fa4c,22,43),(0x3800ad862e09d24a168e04,22,48),(0x53c1dd4835f468965a0866,22,54),(0x63b51b1c2447184d8fe14,24,29),(0xca87e91735c14e06c4d80,24,31),(0x16a8e1ed91ea1e3d6bc2b9c,24,34),(0x478654e7563f1b49b5490c,24,36),(0x17b118cf55a7a1a88d91e8,24,40),(0x333f314f56fa36556eaa4,24,43),(0xcbcab23bfed2bd71f935f0,24,48),(0x17c998532b283efb05263e,24,54),(0x5033e68e58b0d844aecab2,24,57),(0x1199dc4a124193bcef8380,29,34),(0x16bed85aa9845a425d7e60,29,36),(0x97909ad9eb0af0ff0cb0,29,43),(0x69e4e2669e5a4c45bdfbf6,29,44),(0x940b0ff0b229651ca5210,29,46),(0x57b5d6120ef373ba89cda,29,52),(0x8825b07f641ef313c93314,29,54),(0x3ce444b84cdb2a91959f14,29,57),(0xbe7e30556d48dc0e35c4c,31,31),(0xc937552d86cc40e3d7f00,31,44),(0x2b23062bc3dc84b726b48c,31,50),(0x2ec8e05a7899b40dd3d064,33,45),(0xe58f96011c87833b5db118,34,36),(0x15cbf302f4e97da965c66,34,43),(0x9d44790555964859a22b26,34,54),(0x11c04884efce8acb0c70eb2,34,55),(0xcb8b47511a917231cf46c8,35,48),(0xdf8f3b00fbb44265645e1c,36,50),(0xbf529d9b8427c734fd5c8,43,45),(0x8a22eecf2132d41992372,43,50),(0x901a95062df2da1223eee,43,55),(0xdca4c076dd8fb89f9495c,45,54),(0x2e172fb1db8a5081de67f1,45,55),(0x53fb0a647b9e63b22b2cc9,48,48),(0xaca129151a7804e3feb77e,48,55),(0x2ae347e152400883ecd029,48,56),(0xb84ec2bd9f1e00bb310bef,48,57),(0x2c0b8362cccd3ac1775309,50,50),(0x2088cd863f538c0f8dcf95,50,54),(0xd18bb0df30daad957442d,50,55),(0x51aac6ee733eb53ed768b3,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1df2583d8dc44b2f55374c,![2,0,-2,1,4,-1,-2,0,-2,1,0,2,2]),(0x456a283764159ce799a4,![30,-21,-24,11,27,-3,17,-16,-40,34,-21,25,37]),(0x2a62e043db90c6715f3c,![40,0,14,-2,7,34,-33,-30,5,-30,0,20,-6])]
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
theorem conclusion : AffineWireTree.Solves t3846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3846

namespace W113Vega13.C04.N3847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4a9db,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,84792,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,48917,0x1102111000,[.raw 2 0x3f5f57f 12 0x13602090401320130012e06]⟩,⟨2,32749,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1f6c2,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x139022d332d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x2adde,0x1110012000111,[.raw 2 0x15f7fd5 12 0x1320130012e060136020904]⟩,⟨2,59555,0x111021000010,[.raw 2 0x357dff7 8 0x12d020135022404]⟩,⟨2,75143,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,36016,0x1011010201110,[.raw 2 0x1d77f57 30 0x193819341932322f4b2d032b03260a1a46160a140a1001c8170133020004]⟩,⟨2,52913,0x101001210011,[.raw 2 0x377ddf5 25 0x2d332d2c022b50230e1d041c121a02131012020d5a15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3847.length) := [(3051,0,0),(4511,0,1),(4693,0,2),(5424,0,3),(5661,0,4),(5152,0,5),(5189,0,6),(5760,0,7),(5464,0,8),(5370,0,9),(5447,0,10),(6301,0,11),(0x2a9df6,0,12),(0x4c844,0,29),(0x212716,0,45),(0x294ec4,0,50),(0x6406a,0,57),(2721,1,1),(5571,1,2),(5320,1,3),(4823,1,4),(5401,1,5),(5419,1,6),(5592,1,7),(4894,1,8),(5476,1,9),(5100,1,10),(5932,1,11),(6148,1,12),(2391,2,2),(5405,2,3),(5005,2,4),(5285,2,5),(5065,2,6),(5791,2,7),(5977,2,8),(5841,2,9),(5951,2,10),(5086,2,11),(4714,2,12),(2615,3,3),(5368,3,4),(5199,3,5),(5169,3,6),(5142,3,7),(5196,3,8),(5145,3,9),(5150,3,10),(5180,3,11),(5127,3,12),(0x3d211,3,21),(0x56c96,3,26),(0x17073e,3,28),(0x7a2b1,3,29),(36697,3,38),(0x2a2a3f,3,45),(0xff748,3,46),(0x168f75,3,48),(0x2a31d,3,52),(0x311546,3,53),(0x100c2d,3,54),(2832,4,4),(5284,4,5),(5335,4,6),(5372,4,7),(4783,4,8),(5215,4,9),(5027,4,10),(6130,4,11),(5753,4,12),(2720,5,5),(5412,5,6),(4703,5,7),(5260,5,8),(5149,5,9),(5033,5,10),(4294,5,11),(5220,5,12),(2739,6,6),(4687,6,7),(5340,6,8),(5197,6,9),(5145,6,10),(4285,6,11),(5109,6,12),(2860,7,7),(5144,7,8),(5010,7,9),(5476,7,10),(6213,7,11),(4783,7,12),(2745,8,8),(4764,8,9),(5198,8,10),(5737,8,11),(5093,8,12),(2335,9,9),(4998,9,10),(6291,9,11),(5333,9,12),(2674,10,10),(5398,10,11),(5432,10,12),(0x27346,10,34),(0x1b5ebe,10,36),(2704,11,11),(3369,11,12),(2555,12,12),(0x2b449,12,43),(0x12097e,12,54),(0x46e54,12,56),(6212,13,43),(40337,13,48),(20063,15,43),(11625,16,43),(0x1b51d,18,24),(7831,18,43),(0x83399,18,50),(0x52f50,18,54),(3686,19,43),(24368,20,43),(0xc7440,22,36),(0x1e76c,22,45),(0x5dd71,22,50),(0x1561e2,24,34),(0x54328,24,45),(21862,24,48),(0x31f2e,24,54),(0x6007d,24,56),(0x43301,28,34),(0xf552a,28,36),(6202,28,43),(0xd3f91,29,34),(3557,29,36),(0x151866,29,44),(78258,29,48),(0xdfe4d,29,54),(1920,30,43),(18495,31,43),(95969,32,34),(0xe48b2,34,50),(0x3f5332,34,53),(0x25c2ec,34,54),(0xd7cdd,34,55),(0x29c39,34,56),(0x74ad0,36,52),(0x21a006,36,53),(0x12a42b,36,56),(690,39,43),(465,41,43),(1059,42,43),(45871,44,52),(0x7da25,45,52),(0x9fd98,45,56),(93042,48,48),(0x24117,48,52),(0x301935,48,53),(0x6ba39,50,50),(0xe979b,50,54),(0xd4f78,50,56),(0x15d2d5,52,57),(75788,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![27,-19,35,0,-27,-18,-18,36,40,-8,26,33,-34]),(9,![7,5,-9,0,11,-6,-6,6,19,30,-6,-40,-30]),(52686,![3,2,-1,0,4,-2,-2,2,-1,2,-3,-1,2]),(0x1ebe8,![1,1,0,0,1,-2,-2,2,0,-3,4,1,1]),(162,![14,10,2,0,8,-21,-18,18,4,-26,40,12,9]),(807,![2,-23,33,0,-14,-1,6,13,-18,-5,-15,27,40]),(918,![14,8,5,0,13,-16,-16,21,-11,8,-2,40,-8]),(1324,![34,17,-15,0,18,6,6,-16,-14,0,-40,-9,18]),(2657,![5,1,-6,0,5,0,0,-7,21,17,-13,-5,-40])]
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
theorem conclusion : AffineWireTree.Solves t3847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3847

namespace W113Vega13.C04.N3849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x157f7134d98fc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x160d23c484be2,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x605d7db7dc08,0x111021000011,[.raw 2 0x357dff5 25 0x12c02143714361435012b2824081802170a0f080e280c4115]⟩,⟨2,0x49938c763ef0,0x1111021000011,[.raw 2 0x157dff5 25 0x130020b0432370a35142e012b0a240a20021b10181e004b13]⟩,⟨2,0xc1616051dce4,0x1011010200111,[.raw 2 0x1d77fd5 17 0x19351930012b012a3222320a320d013102]⟩,⟨2,0xb0856c5f0274,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x21e5057000ec,0x100120111100,[.raw 2 0x37df55f 33 0x4f13701e13502ac32193101c82e0d2b0826281c5a1b0a0f06d20b05ee17013002]⟩,⟨2,0x101a5b32b4b4c,0x1102111000,[.raw 2 0x3f5f57f 15 0x1380136012d01280209012e020c04]⟩,⟨2,0x53750c54327c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x6ad94200fa10,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b022a01d222141c141a0a100a0f340e0a0d019b13013602]⟩,⟨2,0x61c81aa2f262,0x1120111000,[.raw 2 0x3f5f57f 12 0x1380137012c06012e020c04]⟩,⟨2,0x7c19c157b834,0x111012000111,[.raw 2 0x3577fd5 28 0x7d3501962e02932c0b2b06263c1c3c1b0a1a3c0e04bf130136020c04]⟩,⟨2,0xd36565a1dd50,0x100101211001,[.raw 2 0x37ddd7d 15 0x1310200041930012b012632221909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3849.length) := [(0x1f7041345ee48,0,18),(0x4dc40b9581f30,0,31),(0xadc91e8d52a8,0,42),(0xb47501c9f6168,3,13),(0x9589e3a8704e4,12,26),(0x933e37afd71be,12,53),(0x3fc3d7a708e8,13,22),(0x1b37477c0bbb0,13,29),(0x59cb9ba2bd980,13,34),(0x4604ed7ffed32,13,48),(0x1bdd5ba857f6a,13,50),(0x14547b60fc6a,14,43),(0x167438f4256fe,14,48),(0x4803e02367738,15,36),(0x1e012b086aa2,15,50),(0x36b194706bce,16,43),(0x1f63a16775202,16,52),(0x26ca04c72a762,16,56),(0x194692a7987a8,18,18),(0x29d603de3982,18,43),(0x388cbbce4aaac,19,56),(0x1be6211546f0,20,43),(0x204b042e384da,20,52),(0x12979906e2d8,20,55),(0xdf5a79a0f114,21,48),(0x40ac8c14b698,22,22),(0xbe82decb5758,22,29),(0x305b905c00fc,22,43),(0x21841528a07fc,22,50),(0x4e11aa3e41f1c,22,52),(0x3dce0e00ac96c,22,56),(0x410f45fbf1b1c,23,55),(0x6063b3c67600,24,34),(0x244c48ea0b1c,24,43),(0x11402dea81e66,24,55),(0x7e9e819d6d88,25,29),(0x8aee785f18e6,25,56),(0x44edc6354fa0,26,29),(0x505315d00d00,26,34),(0x15e69e26a0e68,26,50),(0x31e6b59be58bc,26,55),(0x1b0b43716b7e,27,43),(0x1876efd3f8956,27,55),(0x20f06f5ac210c,28,55),(0xccfd9d1f60b8,29,29),(0x2fe5e455f3288,29,34),(0x331f950131b8,29,35),(0x1ad479df0b0e,29,43),(0x96dd6b0659ac,29,44),(0x3c0b9f18cdd08,29,46),(0x71b839a34f90,29,52),(0x52b239963065e,29,55),(0x19b42ff0a80,31,43),(0xa1db994965e90,32,36),(0x10109df66900,33,36),(0x21d52710799b8,33,50),(0x120d35e5603bc,33,55),(0xd397eb4b0acc4,34,53),(0x27f2b493dc7fa,35,56),(0x15c3a857db14,36,43),(0xc0f43c2e76d2,36,46),(0xd4b5038f7f9,38,55),(0x8d26b87b423,39,55),(0x26d2b4ed5b3b,39,56),(0x2e2d84781470,41,48),(0x18ddc857cc86,41,55),(0x7a9191147cbd,43,48),(0x96a284bd4c8da,45,51),(0x356a8ffe725c8,45,53),(0x53a9bc7e6330c,48,53),(0x465e5615cdc07,50,50),(0x26f73e11dafc1,51,56),(0x130ddbf7b31d9a,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3849

namespace W113Vega13.C04.N3851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c370d41ea990dbc10,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013602]⟩,⟨2,0x198fe104e69ed089e6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x278d8b7e92a6014814,0x111021000011,[.raw 2 0x357dff5 25 0x12c0214381436143514321430012b2824101802170a0f4115]⟩,⟨2,0x9e588772b82232f66,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x3236ab4e966153e6c,0x1102111000,[.raw 2 0x3f5f57f 12 0x13602090401320130012e06]⟩,⟨2,0x3f82c9a4ba9af9bfc,0x100120111100,[.raw 2 0x37df55f 33 0x4f13701e13505d532193101c82e03a92c0d2b0826281c5a1b0a0f05ee17013002]⟩,⟨2,0x342954fa348dcf5170,0x1011010200110,[.raw 2 0x1d77fd7 32 0x1930012b01263222190919381e370533052e012b02210a200216181232003c15]⟩,⟨2,0xcfd55577d8004d7c4,0x1111010002111,[.raw 2 0x1577fd5 6 0x13902013602]⟩,⟨2,0x44d60a203e2ab18ac,0x120111100,[.raw 2 0x3fdf55f 47 0x32370a35142e012b0a240a20021b10181e004b131e39283828324b30232d012a0a22021d02180e12040e0a0d018719]⟩,⟨2,0x78b172b907f78366c,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e0205390f370a320f30052f052d0a22021d061802121915]⟩,⟨2,0x117814c73ca1618f76,0x1120111000,[.raw 2 0x3f5f57f 12 0x13702090401320130012e06]⟩,⟨2,0x7ba1a9574843d832a,0x1001120111000,[.raw 2 0x1f5f57f 25 0x5390f370a320f30052f052d0a22021d061802121915012e02]⟩,⟨2,0x10719d81ab0dcf8f9c,0x100101211001,[.raw 2 0x37ddd7d 32 0x19381e370533052e012b02210a200216181232003c151930012b012632221909]⟩,⟨2,0x2374cff5bc4796922,0x1011010201110,[.raw 2 0x1d77f57 25 0x19341932192f192d022b0127012628160a0d64130133020004]⟩,⟨2,0x29bd5b2ddf4c8e008,0x1102111001,[.raw 2 0x3f5f57d 15 0x12802193819321930012b0126190b]⟩,⟨2,0x3967551986eb6b284,0x1111010001121,[.raw 2 0x1577f5d 11 0x139021936012b01291907]⟩,⟨2,0x25af96ef35a5d4946,0x101101210000,[.raw 2 0x375ddff 35 0x1330209045a38503605355a325030032b1424042102194a160215200f018c0001b41b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3851.length) := [(0x65baa5e7ab907efd44,0,16),(0x153c79f35058bbb824,0,31),(0x61e9a13a1e673daac,0,42),(0x8a8abe136b2e7811a0,10,15),(0xb041c07bc07e2aeb7c,10,16),(0x2e3c0c2cdfe89fbea04,10,52),(0x176fbd65d97c74a838,13,22),(0x1dedc98e5cae62b524,13,29),(0x35925084a3462974e,13,43),(0x42b3c63fee4e6db9f4,13,48),(0x446c4b118037baa7d8,13,57),(0x17f1667ea6abdaf20,14,43),(0x1dbd0eab6d7a2e94c,14,55),(0xc7fb5bee1cf6ad9b4,14,57),(0x67388709263804c20,15,22),(0x51ca6dca5440d32320,15,36),(0x5e5db5154e7215c06,15,43),(0x1805d9a72017f15a88,15,52),(0x157d71b829f026cf88,16,24),(0x1dbfbd7f98b79cf15c,18,18),(0x4886a4094ddbf5d8e0,18,24),(0x21e39caefbe8f24394,18,29),(0x10037489ed8024d630,18,34),(0x22fa747dbdfbbc7a0,20,24),(0xad7899b1a628a1032,20,43),(0xef31f1ecefd7f95de,21,48),(0x13ce831caef2789d1c,22,25),(0x19ead76c9dc2710888,22,34),(0x34015a9e1c4b05fe,22,41),(0x5dac7deaddc5f82e4,22,43),(0xc3a8a738c817b8fd72,22,48),(0xcd0e584384c26f072,22,50),(0xb5c616f6820a361b98,22,55),(0x13187b9f9fbc0b361c,23,29),(0x96cef070db91e3722,23,57),(0xe10af527b67deb6bc,24,29),(0xefd578fd37daa03b80,24,34),(0x6c047f3b22c4d7e80,24,43),(0x44c19aaa4a1fdf35e,24,45),(0x1b75ee5a2c26f7192d4,24,48),(0x8a799f1a84a1ab0516,24,50),(0x171deed97e1774c4692,24,55),(0xdeb2c8b543187b988,24,57),(0x165ea2210c29b985a8,25,29),(0x30b54810e493d25378,25,48),(0x4981ca17181607b16c,26,48),(0x9f69ef1c8643d3896e,26,50),(0x16d1caa5c83ea2ca88,28,55),(0x934f82d5df85ba0f4,29,29),(0x7cba47c0e531dbde,29,39),(0xa151ffdc1269b256a,29,43),(0x30ccb0933e09d9c6d6,29,45),(0x4320ff6b98b5ad3afa,29,48),(0x1068d0df735c42347ac,29,55),(0x2656fa2ad54c200f62,31,56),(0x39f710232592a3bada,31,57),(0x74a376669444b78dec,32,36),(0x139c38518070827d8,32,52),(0x500d8b1656d2247c8c,33,34),(0x177fa0858f7b3c7c2a,33,56),(0x5cdc250f433301ba6,34,43),(0x344a26a7c53972a0f6,34,53),(0x87427b005e67d510,38,43),(0x7b5fad3c99e6cba8f,38,48),(0xf3c89b8f2f4ae8b5,38,54),(0x5a44d2d36be36966f,38,55),(0x1b9f5c344a561f59f,41,48),(0x25f4bd1f41af27dd,43,43),(0x23f93c7171c1d9b8b,43,45),(0x100a7074fa37740406,43,48),(0xaa5f1d6963d277ad0,43,50),(0x6d76a0e3df3bb3482b,45,54),(0x25beaaf4b30749b0c7,50,50),(0x4e457e28f1b1b15ac0,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3851

namespace W113Vega13.C04.N3855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6c45655b4c72d78d3c,0x210011000011,[.raw 2 0x3df5ff5 10 0x13802013b0132012d06]⟩,⟨2,0x7b730823ff5f8712d8,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020a37052d021d041802160212140c0f0f]⟩,⟨2,0x12eb515145f448dc3ca,0x1110021000111,[.raw 2 0x15fdfd5 12 0x12e020c04013b0137012d06]⟩,⟨2,0xc92e91a0dca13f7200,0x110021000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x17a768776de2ddad4c3e,0x111021000011,[.raw 2 0x357dff5 23 0x12c02143914371435012b081f081802170a0f500c4113]⟩,⟨2,0x1b6d7c853472a7088ada,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x35397f208ae0a5e8f138,0x120011000011,[.raw 2 0x37f5ff5 6 0x13802013a02]⟩,⟨2,0xd19836cfb4216e776fa,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xf4f90c8aa134f9e1bcc,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143914371435012b081f081802170a0f500c4113012c02]⟩,⟨2,0x2fce7912f05ab9ce69c,0x100102111100,[.raw 2 0x37df55f 21 0x19351e331931012b0c200c1f021a0c115511013002]⟩,⟨2,0x61d109edbb42f0d9f26,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1561a37e8cc27c113294,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193c193919351934022b022a32221416140e0a0d6415013102]⟩,⟨2,0x1623707860fcd3727a4c,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b0136012d06012e020c04]⟩,⟨2,0x228b774e07a28f6cf80c,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1930012b012632221909373b6e3837370a33022b02211620021f021a02162e127817]⟩,⟨2,0x2bda35a3cd97cc9250ac,0x102111000,[.raw 2 0x3fdf57f 26 0x13602042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0xd4cd789591a8989e38,0x100102111000,[.raw 2 0x37df57f 27 0x13102193c193919355530022b04210a200a1f0e180415220e7817]⟩,⟨2,0x7f8e5f878b17dffaa74,0x110012001111,[.raw 2 0x35f7f55 45 0x37381935012b0c200c1f021a0c0e6e035511553c01aa390a30502d032b221804131c120611200e01a00c01b417]⟩,⟨2,0xe091e878bffc224a90e,0x120111100,[.raw 2 0x3fdf55f 29 0xf3b05393c370a351e2e012b0820021f021b0e18020f5517012c020c04]⟩,⟨2,0x1c96ed0eab3bcab562c8,0x1120111000,[.raw 2 0x3f5f57f 12 0x13b0137012d06012e020c04]⟩,⟨2,0x9399e0889e163c6090a,0x100101211001,[.raw 2 0x37ddd7d 34 0x373b6e3837370a33022b02211620021f021a02162e1278171930012b012632221909]⟩,⟨2,0x1ad1f2472a241797f3d4,0x110211000,[.raw 2 0x3fd7d7f 30 0x1370201963c3238082b032a022701fa232e2006161a132812600e028917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3855.length) := [(0x3fa323c1c008a6bcf7a,3,39),(0xff34f4de806ff1a8720,13,13),(0xd455cbd30053467e53c,13,18),(0x7f5e7d52ea517f2d12c,13,22),(0x2654bd9dda71ef89e38,13,48),(0x6a8600d6218a13e2332c,14,14),(0x12781628beb9219780bc,15,22),(0x169b0a6276f20ac84a38,15,31),(0x2df58392ecb7843bb8e,15,43),(0x1e91531a4a84eb441bbe,15,50),(0x193ab27c01301777ae8c,15,60),(0x7fd6778b961e727b5f4,16,33),(0x1e50e53e1c0308dd3e98,16,53),(0x1ca2d8996c5fa03149ec,17,18),(0x23ab02cb3bf94d3db570,17,45),(0x49d4c30da2b46817ed6,17,50),(0x433e8d9f9fe4b20ae750,18,18),(0x336786ae2d75da8c404,18,43),(0x65a5e9836da9464440e6,18,51),(0x49c51c800ff986e9dc8,19,43),(0x1e17b01a67941db16e8,20,24),(0x276388d1148ef25b3ae,20,43),(0xc556d945d301881c528,20,55),(0xe4a454879e90774da6,21,43),(0x5c181bf76ebf8ce1c3e,21,55),(0x803b579eff757306848,22,24),(0xa5c3a00fb65bd3ce33e,22,52),(0x24c49b4e76fc8c7fc6,23,43),(0x4ce9542aeb9fdf52c996,23,60),(0x80737fe83afad603b84,24,24),(0x4e2e79bfb64d5d16848,24,25),(0x41616fa99b8863194b8,24,42),(0x57b3b73adae9691e6178,25,45),(0x14719ca062b8b0e243b4,25,60),(0x6d07aa615c86736ea92,26,43),(0x2af8b371e61f44fbfbc,26,45),(0x929e04bda63716c72464,26,55),(0x9d74bc89d6acf30397cc,26,60),(0x26a6f6af16257d1d8b58,27,55),(0x592f38865c1fffa10924,27,56),(0x22ee3e069dc587413724,28,45),(0x540479dd8be53794752,28,49),(0x2337ebebf18ba339d7b4,28,51),(0x700f5a9d41c976d8d850,30,60),(0x1ad712801069d808fad0,31,32),(0x2b352f3773b6f379a4a2,31,52),(0x1704f433ce92565585b6,31,60),(0xa5cc99d764a65774e,32,43),(0x35c35e59944d9d57e06,32,50),(0x8f5ccd84916f70c63a4,33,43),(0x4be85995411b24756734,33,60),(0x189064a9bded0a5b4f6,38,43),(0x10794125e80db99461d8,38,45),(0x176dd768835907540f85,38,50),(0x9fccacc17c4322bade9,38,55),(0x13881fbf25b7c174013f,38,56),(0x1213aa923c160d9111aa,38,57),(0x205e4034d0de88f60dfd,38,60),(0xaacbc3edbe296e3f87,39,43),(0x1a066fc58778fd409f9,39,45),(0xf4bce6dd9b0bb081ec,39,53),(0x152b211ffa1ba75a5ec,41,43),(0x2691ccfadba1c61c78c,41,55),(0x1dfb970d8d83e33fdb1e,41,60),(0x439b896853c7c67879,42,43),(0x12072eda4d8a07e391c,42,50),(0x8961c8818df02c0066,42,55),(0xaee81f6703755875fcd,42,56),(0x3fc72fc3c58beffd53a,42,57)]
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
theorem conclusion : AffineWireTree.Solves t3855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3855

namespace W113Vega13.C04.N3856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3cf48e04d94dfec,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b0136012d06012e020c04]⟩,⟨2,0x124142735b4d7452,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x32036a139c272c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x4c6ef3f7cc40f6a,0x1120111100,[.raw 2 0x3f5f55f 31 0x3c23701fa357d2d172b082601b41c01821b1e1a01e6180784130138020c04]⟩,⟨2,0x1dcadb63282b724,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0xec0b734243e8f44,0x1001010101120,[.raw 2 0x1f7775f 40 0xa3c0a3705360532142d012b06180e1608121e0c23150539053805320a240221041d0216020d0f11]⟩,⟨2,0x7995db8bf1dadfa,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a3c0a3714361e350a30012b3c240c1802170e0f280c5517]⟩,⟨2,0xa346abf7ea78b68,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1930012b012632221909373b6e3837370a33022b02211620021f021a02162e127817]⟩,⟨2,0x31885a9b53478d0,0x111012000111,[.raw 2 0x3577fd5 28 0x7d3501962e02932c0b2b06263c1c3c1b0a1a3c0e04bf130136020c04]⟩,⟨2,0x34aaefea38a3e2a,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013602]⟩,⟨2,0x217586559406912,0x1011010200111,[.raw 2 0x1d77fd5 23 0x193b19391934012b012a32221416140e0a0d4b13013102]⟩,⟨2,0x41c401b62f23aae,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c04013b0136012d06]⟩,⟨2,0x7b297c1da05175a,0x1120111000,[.raw 2 0x3f5f57f 12 0x13b0137012d06012e020c04]⟩,⟨2,0x1c2b24363b93b7a,0x1111010200110,[.raw 2 0x1577fd7 30 0x1932192d032b01270226192501c8220a16140e140d7d15013b0138013606]⟩,⟨2,0xc6b085ff9610c82,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020a37052d021d041802160212140c0f0f]⟩,⟨2,0x13ca2cb278130f8,0x111012001111,[.raw 2 0x3577f55 29 0x3c35412d022b0421181f141c041602120211140e5a0373170139020c04]⟩,⟨2,0xa8445722fb9ee46,0x110101010021,[.raw 2 0x35dddfd 40 0x539053805320a240221041d0216020d0f110a3c0a3705360532142d012b06180e1608121e0c2315]⟩,⟨2,0x37494225ef84742,0x100101210001,[.raw 2 0x37dddfd 27 0x13b013801330619341932192f192d022b0127012628160a0d6413]⟩,⟨2,0x73e83c2a6144e66,0x100101211001,[.raw 2 0x37ddd7d 34 0x373b6e3837370a33022b02211620021f021a02162e1278171930012b012632221909]⟩,⟨2,0x1e0e53783ddeb72,0x101101010020,[.raw 2 0x375ddff 48 0xa3c0a3705360532142d012b0e1d061808121e0c231519394638143614351932012b28240a21021738160a0f5a0c7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3856.length) := [(0x128da323af031bf8,13,22),(0x12677e0cf89955b4,13,29),(0x380f17e3a456bbd4,13,48),(0x563e41141019b6e,13,50),(0x3b9f15920ca60a2,13,59),(0x21aa50f1bf68a5e,14,43),(0x32ab33d263552066,14,50),(0x16b09a365c5d4db6,14,56),(0x590dc9231c55c5c,15,31),(0x1099fb9472963424,15,36),(0x186e8c77136a674a,15,50),(0xbad78fb951005dc,16,24),(0xb99bcaba86a9aa,16,43),(0x62f2df7c585f4d8,16,53),(0xdc5788ad405326e,16,58),(0xc2058b76522751c,18,18),(0x15a9cd77b828e30,18,43),(0x176ee8137edfdb62,18,53),(0x167808fb063352a0,18,54),(0x4a36279d42477a2,18,57),(0xc5b8b03fc495aa0,20,32),(0x2ed346aab5d4478,20,43),(0xc5e5bef8b0be9b0,20,57),(0x15181c8c84362e64,20,58),(0x118b4cd7a602fbf4,22,22),(0xac226176c048d70,22,24),(0xa455ff2a556efe,22,43),(0x17dab811450f1648,22,45),(0x23561de5517f2786,22,48),(0x34c1d847e1d9cf86,22,55),(0x2e0e19368c07d588,24,29),(0x4605f43865294f4,24,34),(0x9d388cc2fefb274,24,36),(0xd9e8621628689a,24,43),(0x39837ea88c4afbc6,24,48),(0x6763e08750f3a0b0,24,55),(0x1f25a164f0dd993e,24,56),(0x3fefe56025caa5e,24,57),(0x167b75c03700608c,26,48),(0x3fab1bc2a9963666,26,50),(0x196030e8e38f4794,26,55),(0xc3a8acc3db416d2,27,56),(0x1fa33436910390a8,29,29),(0x54367c42f100ba0,29,33),(0x4f38866965ef1a,29,43),(0x68e8ab08d8e6482,29,53),(0x3784d42a8d9c82b6,29,55),(0x310effbafd8cf7f6,29,56),(0x1986df5a00b406c0,29,57),(0x1a1ccbeac4cb8926,29,60),(0x27945964f0261f0,31,31),(0x4d04116c95c10200,31,56),(0x229a8b7742d74a7c,32,36),(0x2c1eaa7da84a53d8,33,50),(0x4e29c22d8e84cd8,33,55),(0x295f26e87bdc3620,33,56),(0x27945964f0261f0,34,38),(0xed7a185da0e4ba,34,43),(0x517eda772de34a,36,38),(0xb906c4fc8785c93e,36,58),(0x1c048126625995a,38,56),(0x7d0f9d15b0d47c,41,55),(0x184ca94cc3cf350,41,59),(0xd4f13ef124d6e0,43,45),(0x3b4673b73f0a9c9,43,48),(0x25dea992600209e,43,50),(0x70be2b11655fa98,45,57),(0x635c40e7b3fca4e,48,53),(0x20046b9cfa6405d3,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3856

namespace W113Vega13.C04.N3857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4c3316fdb0dc66,0x111012000110,[.raw 2 0x3577fd7 15 0x192c012b012619070136020c020006]⟩,⟨2,0x11e96189f1f247c,0x1001010101120,[.raw 2 0x1f7775f 36 0x1963b062b01270a1a3c183c163c1201af0f0539053805320a240221041d0216020d0f11]⟩,⟨2,0x5fc213a459ea0,0x1102111000,[.raw 2 0x3f5f57f 10 0x136020904012e020c04]⟩,⟨2,0x10614966bb86498,0x1001010121101,[.raw 2 0x1f7775d 27 0x13502323b05392d36052f022b0221281d0210140f020d5a0c6917]⟩,⟨2,0x84d4e14b4df20c,0x111021000011,[.raw 2 0x357dff5 23 0x12c02143814361435012b2824101802170a0f280c4113]⟩,⟨2,0x3aa0938bf4b60,0x1102110000,[.raw 2 0x3f5f5ff 29 0x139020904053b05380536053505320221021f0216040e140c0a030f17]⟩,⟨2,0x162fe7fc63a69e,0x1001102110000,[.raw 2 0x1f5f5ff 31 0x139020c0209060a3b2d381e35012b02210a200c1f021602120a0e5a035017]⟩,⟨2,0x10b681df7c45ebc,0x1011010200110,[.raw 2 0x1d77fd7 34 0x1930012b012632221909053932383c370f2e022b0a2204211420021632125a007817]⟩,⟨2,0x30b455f180423e,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193919351930012b012a32220a1d14160a0f0a0e4b15013102]⟩,⟨2,0x10b404494609a76,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x353fc9a498dffe,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x2b280de095a6dc,0x1110012000110,[.raw 2 0x15f7fd7 21 0x2d3b3736022b0210140f2a0e020d5a0c6411012802]⟩,⟨2,0x81e23216fc9fd4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020904]⟩,⟨2,0x6d65313db426f2,0x1120111100,[.raw 2 0x3f5f55f 31 0x3c23701fa357d2d172b082601b41c01821b1e1a01e6180784130138020c04]⟩,⟨2,0x1febaf30eb9ab56,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020a37052d021d041802160212140c0f0f]⟩,⟨2,0x168ce965a1b62e,0x1101210001,[.raw 2 0x3f5ddfd 27 0x1390209020006193b14320420041a0a1602120610020e020d2313]⟩,⟨2,0x61e3de2406d3ec,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143814361435012b2824101802170a0f280c4113012c02]⟩,⟨2,0x83c28bc0b76988,0x1111010200110,[.raw 2 0x1577fd7 28 0x1932192d032b01270226192501c8220a16140e140d7d150136020004]⟩,⟨2,0xa6a06c7f09b310,0x120111100,[.raw 2 0x3fdf55f 29 0x5392d370a350f2e012b0820021f021b0e18020f1e004617012c020c04]⟩,⟨2,0x1b5ffaa9d00754,0x111012001110,[.raw 2 0x3577f57 35 0x1963503c22d102b0b260a213c1f321c0a160a11320e06a00304bf170139020c020006]⟩,⟨2,0x1c1f0333d064e,0x110101010020,[.raw 2 0x35dddff 49 0x323b05392d36052f022b0221281d0210140f020d5a0c691703a938112b012a01270a1f1e1a01aa1801b41601b41203f413]⟩,⟨2,0xd74960b6b4b27e,0x100101211001,[.raw 2 0x37ddd7d 34 0x53932383c370f2e022b0a2204211420021632125a0078171930012b012632221909]⟩,⟨2,0x8a7912cad7ad12,0x100101210001,[.raw 2 0x37dddfd 31 0x13302000402c53b02ac3a1932192f192d012b0b276e1a0a18019616058a15]⟩,⟨2,0x1d48b7893a022c,0x101210001,[.raw 2 0x3fdddfd 31 0x1390200045f3201912d012b141c141a3a1614111e100a0f0a0e0a0d01c317]⟩,⟨2,0x1195e21fcdbdf62,0x101101010021,[.raw 2 0x375ddfd 38 0xf380537012b081d021b06180a12020d19112d3b3736022b28160210140f020e020d5a0c6413]⟩,⟨2,0xfb9a778ba578c,0x101101010020,[.raw 2 0x375ddff 57 0x4bf3b3237192d1a2b01270a1f02841d01f0180a1301f0121411140d05a31919394638143614351932012b28240a21021738160a0f5a0c7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3857.length) := [(0xe1694e75df3e,3,41),(0x22fd1616bd83450,13,22),(0x29c080bc6a9e570,13,29),(0x391721414f3f370,13,48),(0x4e6f6bba653d2e,13,50),(0x4b56c2a8b7b774,14,31),(0x36c5d1167e782c,14,43),(0x34302a85a8eb642,14,50),(0x3b6d47f71e378f6,14,56),(0x7fceda6a7410d8,15,31),(0x4a037cfa4dc0960,15,50),(0x1954e730840254,16,43),(0xbc3e394fb1e83c,16,53),(0x16ae946d172b0f6,16,58),(0x1e86820786eb8c,17,18),(0x12c7dd4f3ac7fd8,18,18),(0x2d80557e80ec66,18,43),(0xba5c35ea647792,18,47),(0xb25a3269c8bb5a,18,48),(0x2decb45f9c9266,18,53),(0x6abf7cca556b0a,18,54),(0x11421a679ac1d94,18,57),(0x5f12608502b67e,20,43),(0x1cac6e332be230c,20,57),(0x52eff23d50c401e,20,58),(0x28fc3ddc58553c4,22,22),(0x3accdcf53675b9c,22,24),(0x4794b8135172d00,22,55),(0xa3d0deb78a21b3e,22,59),(0x110acb83f6fd58c,24,29),(0xdc62721886274,24,41),(0x29b4726ee02ee4,24,43),(0x588aa3842e9c00c,24,48),(0xc531d1314096b06,24,55),(0x918c4da424beee,24,56),(0x459ec41a3bf7ece,26,48),(0x6eaf6a295c241ae,26,50),(0x5ee92c86b281b2,26,55),(0x1ae4242dcf39d6c,28,59),(0x196e51c6f8dbe8c,29,29),(0x2d80557e80ec66,29,43),(0x84b77bf8a1a635e,29,55),(0x19bcf9dbc69bbaa,29,57),(0x4b4c16ecad9018,31,31),(0x20ea936e242108,31,33),(0x19fc6a346be4dc0,31,50),(0x4daef573f40a06e,31,56),(0x31b1e2e70ec1514,33,50),(0x97b48a6e5258e2,33,55),(0x16a8a0f26d7fbc4,33,56),(0x1f3d24df2847102,33,59),(0x63f6dc63b4169a,34,38),(0x3f6f69d84a1582,34,43),(0xe4729ca73c164e,36,38),(0x1a8efba54a7956,36,43),(0x228bd46e519f69,38,50),(0x6e3fd5ba55fcab,38,59),(0x3e3fc9f1597723,39,59),(0x51605dd9f4130,41,50),(0x355ba683217be9,43,48),(0x83d93797e5aecb,43,50),(0x8702bcbdec8bdd,43,59),(0xa09a6de11ed158,46,50)]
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
theorem conclusion : AffineWireTree.Solves t3857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3857

namespace W113Vega13.C04.N3858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd81782c199587f0d2,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a3a143614350a30012b28240c1802170e0f140c4115]⟩,⟨2,0xe9540061c7bd93c4a,0x1001010101120,[.raw 2 0x1f7775f 43 0x1963a01963201962f01962d062b01270a1a3c18781602c5130539053805320a240221041d0216020d0f11]⟩,⟨2,0x2abd35618ce727e64,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0xc1175e07715173aa4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4b3dc135e2c18b1a4,0x1120111100,[.raw 2 0x3f5f55f 31 0x3c23701fa357d2d172b082601b41c01821b1e1a01e6180784130138020c04]⟩,⟨2,0x11bf4dd39249c13a4,0x1102110000,[.raw 2 0x3f5f5ff 23 0x139020904053a053602210216020f040e0a0c0a030a11]⟩,⟨2,0xa06b45c4a310b3cf8,0x1011010200110,[.raw 2 0x1d77fd7 40 0x1930012b01263222190901963a5f3937371e354132012a2e210a20021f261c24163a120c0f028e1b]⟩,⟨2,0x2fd839caec5aef8b4,0x111012000111,[.raw 2 0x3577fd5 28 0x7d3501962e02932c0b2b06263c1c3c1b0a1a3c0e04bf130136020c04]⟩,⟨2,0xbfca6cb9355e4137c,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013602]⟩,⟨2,0x603bd54ab09ad7c42,0x120111100,[.raw 2 0x3fdf55f 44 0x5392d370a350f2e012b0820021f021b0e18020f1e004617053a0530052d021d02160212020f020e0a0c0f13]⟩,⟨2,0x2bb26821cfe6f3aac,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020904]⟩,⟨2,0xddf8ae3da414690f2,0x100101010021,[.raw 2 0x37dddfd 48 0x193a0a390a370a32012b142404210c1d02180612040d140c1400321b19341932192f192d022b0127012628160a0d6413]⟩,⟨2,0x28cfd207f2a33e1a8,0x1111010200110,[.raw 2 0x1577fd7 28 0x3232322d032b0129022619250196221416140e0a0d7d150136020004]⟩,⟨2,0x1e6d00a0d6e7faa7e,0x1100100211100,[.raw 2 0x17dfd5f 28 0x132024b3928380534282d041e021d141c121b161932160415018c17]⟩,⟨2,0x9854f8954af62b11c,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020a37052d021d041802160212140c0f0f]⟩,⟨2,0x2d7823285d1c7ad4,0x100101011021,[.raw 2 0x37ddd7d 39 0x733a78370a30052b34212c1d021836120410040d01c80c01dc0301f0191930012b012632221909]⟩,⟨2,0x63f0b7f4d4293f170,0x101101010020,[.raw 2 0x375ddff 47 0x2f73a323702de3202de2f02de2d112b022702c01d0196180a121411140d06a019053a053902210616020f0a0c0a0d]⟩,⟨2,0x6fa9bfef50ac97034,0x1120111000,[.raw 2 0x3f5f57f 10 0x137020904012e020c04]⟩,⟨2,0x28d9bad1c4372166c,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa37052d021d041802160212140c0f0f012e02]⟩,⟨2,0x940f61a808a58c5fe,0x100101211001,[.raw 2 0x37ddd7d 40 0x1963a5f3937371e354132012a2e210a20021f261c24163a120c0f028e1b1930012b012632221909]⟩,⟨2,0x2f03ecd449698e476,0x100101210001,[.raw 2 0x37dddfd 25 0x13302000419341932192f192d022b0127012628160a0d6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3858.length) := [(0x73c007ead119068914,0,15),(0xc0b5675c2e3e8d3b4,3,22),(0xb26cb42b3d4cc8ff4,3,26),(0x61324d0d75c80baa0,10,15),(0x49bee0449171aff138,10,31),(0xf656264b55f262ff0,10,32),(0xd92f76f8c4c4c54ac,10,38),(0xfd0527579e12cd8c,12,24),(0x1a8148edbd4af4935c,13,22),(0x1a9e5f5d7293ef8618,13,29),(0x22113d26b1b3255336,13,48),(0x466869d44c8f41aa0,14,14),(0x12c62c14f5896c488,14,43),(0x45934474ad0549f55e,14,58),(0x239e22833b03be34b2,15,50),(0x106e75023364320cc,16,24),(0x18dccfd6b2d9d32d36,18,18),(0x7740b65aecc091016,18,24),(0xdf4a2f909a4c3f3b,18,43),(0xce4fecc6faa3740e8,18,45),(0x12ce52b6a7b151726c,18,48),(0x12e72e7b19bc4b3df8,18,53),(0x140e52cb636563c492,18,57),(0x1aa5b2c897c3a2599,18,58),(0x686988dc4ada3ba04,19,24),(0x8c69bd748d1214fc4,20,32),(0x319760d9ea6dece90,20,43),(0xdbbb608d9e34805e,20,57),(0x19d5b1651840a493f0,22,22),(0xfaac83fe6150b572,22,38),(0x1f4cdeb19ca1ad8a,22,43),(0x7ccd6307750c7bc10,22,48),(0x108d9d7936eccf7f6a,22,52),(0x2b59e597b533b0bc02,22,54),(0x56340b9e3bf0854ac,22,55),(0x23b40d0de6889c6bf0,24,29),(0x24b656fa3c6885d574,24,34),(0x19d9c2271a82ded34c,24,36),(0x1c95cecd5b4e70c2c,24,43),(0x5c646601a53257b6e2,24,48),(0x8d3eabefe90e02ba5c,24,55),(0x33a6cd0e516bac176,24,58),(0x5989a00b3b3b7f6a2,26,50),(0x8be2ee619a7609054,28,54),(0x19530e40980bc4c2e2,28,57),(0x37fbb0ae5d4a0a9364,28,58),(0xf59f7c3dd58c0d58c,29,29),(0x1c75dd802dd74016c8,29,33),(0x62668eaa252276982,29,53),(0x38ed586ee80bc19ebe,29,55),(0x4119613654f4d1e954,29,57),(0x4a3a05817be8aad88,31,32),(0x292da00c303711cf0,31,33),(0x1bb231d1f74bc07632,31,56),(0x460558150bb6051084,33,50),(0x2a26cc02141514ca6,33,55),(0xb72e04ffbb26d3f4c,33,56),(0x3e17b2c7fff1fba6aa,33,58),(0x1f073f69fd2dec6cc,34,43),(0x61c8319b618c6baa0,36,38),(0x37b89c907dedc36e9,37,43),(0x2fb6ad39203f89dc4,38,50),(0x625dbe089fa5a19f2,43,48),(0x80f3c7f9f69337521,43,50),(0x13865c66a69eec2c9,43,58),(0x81c477d082f6985be,45,54),(0x44c4f02155ff33f444,48,53),(0x686961dab8ddaaeee9,50,53),(0x1c5ccfb5cafb23d178,53,58)]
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
theorem conclusion : AffineWireTree.Solves t3858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3858

namespace W113Vega13.C04.N3859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22404,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x201b3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,25152,0x100102111100,[.raw 2 0x37df55f 25 0x5331931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,3460,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x244c0,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205331931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,1583,0x100102110100,[.raw 2 0x37df5df 28 0x4d8330b2b012a0a2178200a1a7818780e04a60004d8130130020304]⟩,⟨2,6130,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,73159,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x26857,0x110201000010,[.raw 2 0x35fdff7 33 0x13502032a1e210a1d0a1c0a1b281a7e181e170a160a121e0f0a0e03e00002ed1b]⟩,⟨2,0x2195a,0x110201000011,[.raw 2 0x35fdff5 26 0x135020004012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,58501,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a0229032614210a1f1e1a66180a140a120298130135020004]⟩,⟨2,4025,0x1011012001011,[.raw 2 0x1d77f75 28 0x13002030404d8330b2b012a0a2178200a1a7818780e04a60004d813]⟩,⟨2,0x1b62e,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1930012b6422021d0a1802160c15020f0a0e280a32005017013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3859.length) := [(0x4d3455,0,0),(10480,0,1),(10826,0,2),(10110,0,3),(10063,0,4),(10169,0,5),(10252,0,6),(10003,0,7),(10126,0,8),(10026,0,9),(0xd1d88f,0,10),(10040,0,11),(10042,0,12),(0x2b5cc,0,14),(0x435b3,0,22),(23903,0,28),(0x217a5f,0,35),(0x32b4c,0,43),(0x185a5a,0,44),(0x6020a,0,48),(0x3a3dcb,0,53),(5880,1,1),(9886,1,2),(9905,1,3),(10469,1,4),(10259,1,5),(10202,1,6),(9021,1,7),(9411,1,8),(9877,1,9),(9835,1,10),(9042,1,11),(10735,1,12),(5453,2,2),(10075,2,3),(9372,2,4),(9802,2,5),(9900,2,6),(11170,2,7),(10529,2,8),(10250,2,9),(10285,2,10),(10891,2,11),(9180,2,12),(5167,3,3),(10326,3,4),(10340,3,5),(10268,3,6),(10278,3,7),(10315,3,8),(10234,3,9),(10270,3,10),(10275,3,11),(10335,3,12),(0x782e4,3,13),(0xdad07,3,14),(95148,3,21),(91906,3,22),(0x4f44b,3,32),(0xc4c12,3,33),(0x211de0,3,35),(16723,3,39),(0x17bd7e,3,46),(0x161d72,3,53),(5391,4,4),(10557,4,5),(10497,4,6),(9481,4,7),(9895,4,8),(10207,4,9),(10200,4,10),(9610,4,11),(11056,4,12),(5020,5,5),(9770,5,6),(10464,5,7),(10382,5,8),(10410,5,9),(10233,5,10),(10622,5,11),(10401,5,12),(4753,6,6),(10804,6,7),(10557,6,8),(10456,6,9),(10267,6,10),(11071,6,11),(10087,6,12),(5350,7,7),(10542,7,8),(10174,7,9),(10355,7,10),(10357,7,11),(9552,7,12),(5230,8,8),(10202,8,9),(10388,8,10),(10422,8,11),(9885,8,12),(5113,9,9),(10275,9,10),(10081,9,11),(10317,9,12),(5119,10,10),(10411,10,11),(10104,10,12),(43243,10,25),(0x3640e0,10,35),(0x1f9a81,10,36),(0x1b7ea8,10,44),(0x2fa3d3,10,46),(0x12f7d5,10,48),(0x1578d9,10,49),(0x27824c,10,52),(0x107c26,10,53),(5053,11,11),(9766,11,12),(30703,11,43),(5595,12,12),(0x3b99c,12,14),(0x9b14e,12,22),(0x1a3576,12,35),(31200,13,14),(0x2c9aa,13,48),(0x4844d,13,53),(26540,14,15),(9799,14,24),(1731,14,43),(0x2c060,14,50),(29287,14,52),(52556,18,24),(63207,18,28),(8545,18,43),(0x2df30,18,50),(0x4da34,22,24),(15270,22,32),(21331,22,33),(25284,22,43),(3189,22,46),(40901,22,50),(0x1ade7,22,52),(0x3753d,24,32),(0x44561,24,35),(0x30358,24,50),(0x65744,24,53),(5557,28,43),(0x96ad0,28,49),(42477,28,53),(0x407ff,29,45),(0xb9961,32,34),(0x3f94e,32,50),(0xb2247,32,53),(0x53d05,33,34),(58761,33,53),(2414,34,43),(0x215b2,35,43),(0x1bb33a,35,48),(2604,38,43),(4515,43,44),(58025,43,46),(0x311cd,43,53),(0x40274,48,52),(0x64749,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(934,![6,20,-14,0,14,-24,-40,22,9,10,-2,33,-3]),(1217,![1,-36,40,0,-31,-4,5,33,18,0,6,24,-37]),(14037,![3,0,1,0,1,2,-4,2,0,-4,4,-3,1]),(0x1b6d9,![4,1,0,0,0,0,1,-3,0,-2,0,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3859

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3859 : AffineWireTree.Solves t3859 goal := N3859.conclusion
theorem solve3858 : AffineWireTree.Solves t3858 goal := N3858.conclusion
theorem solve3857 : AffineWireTree.Solves t3857 goal := N3857.conclusion
theorem solve3856 : AffineWireTree.Solves t3856 goal := N3856.conclusion
theorem solve3855 : AffineWireTree.Solves t3855 goal := N3855.conclusion
theorem solve3854 : AffineWireTree.Solves t3854 goal := AffineWireTree.combine t3854 l3854 goal solve3855 solve3856
theorem solve3853 : AffineWireTree.Solves t3853 goal := AffineWireTree.combine t3853 l3853 goal solve3854 solve3857
theorem solve3852 : AffineWireTree.Solves t3852 goal := AffineWireTree.combine t3852 l3852 goal solve3853 solve3858
theorem solve3851 : AffineWireTree.Solves t3851 goal := N3851.conclusion
theorem solve3850 : AffineWireTree.Solves t3850 goal := AffineWireTree.combine t3850 l3850 goal solve3851 solve3852
theorem solve3849 : AffineWireTree.Solves t3849 goal := N3849.conclusion
theorem solve3848 : AffineWireTree.Solves t3848 goal := AffineWireTree.combine t3848 l3848 goal solve3849 solve3850
theorem solve3847 : AffineWireTree.Solves t3847 goal := N3847.conclusion
theorem solve3846 : AffineWireTree.Solves t3846 goal := N3846.conclusion
theorem solve3845 : AffineWireTree.Solves t3845 goal := AffineWireTree.combine t3845 l3845 goal solve3846 solve3847
theorem solve3844 : AffineWireTree.Solves t3844 goal := N3844.conclusion
theorem solve3843 : AffineWireTree.Solves t3843 goal := N3843.conclusion
theorem solve3842 : AffineWireTree.Solves t3842 goal := AffineWireTree.combine t3842 l3842 goal solve3843 solve3844
theorem solve3841 : AffineWireTree.Solves t3841 goal := AffineWireTree.combine t3841 l3841 goal solve3842 solve3845
theorem solve3840 : AffineWireTree.Solves t3840 goal := AffineWireTree.combine t3840 l3840 goal solve3841 solve3848
theorem solve3839 : AffineWireTree.Solves t3839 goal := N3839.conclusion
theorem solve3838 : AffineWireTree.Solves t3838 goal := N3838.conclusion
theorem solve3837 : AffineWireTree.Solves t3837 goal := N3837.conclusion
theorem solve3836 : AffineWireTree.Solves t3836 goal := N3836.conclusion
theorem solve3835 : AffineWireTree.Solves t3835 goal := AffineWireTree.combine t3835 l3835 goal solve3836 solve3837
theorem solve3834 : AffineWireTree.Solves t3834 goal := N3834.conclusion
theorem solve3833 : AffineWireTree.Solves t3833 goal := AffineWireTree.combine t3833 l3833 goal solve3834 solve3835
theorem solve3832 : AffineWireTree.Solves t3832 goal := N3832.conclusion
theorem solve3831 : AffineWireTree.Solves t3831 goal := AffineWireTree.combine t3831 l3831 goal solve3832 solve3833
theorem solve3830 : AffineWireTree.Solves t3830 goal := N3830.conclusion
theorem solve3829 : AffineWireTree.Solves t3829 goal := N3829.conclusion
theorem solve3828 : AffineWireTree.Solves t3828 goal := AffineWireTree.combine t3828 l3828 goal solve3829 solve3830
theorem solve3827 : AffineWireTree.Solves t3827 goal := AffineWireTree.combine t3827 l3827 goal solve3828 solve3831
theorem solve3826 : AffineWireTree.Solves t3826 goal := N3826.conclusion
theorem solve3825 : AffineWireTree.Solves t3825 goal := AffineWireTree.combine t3825 l3825 goal solve3826 solve3827
theorem solve3824 : AffineWireTree.Solves t3824 goal := N3824.conclusion
theorem solve3823 : AffineWireTree.Solves t3823 goal := N3823.conclusion
theorem solve3822 : AffineWireTree.Solves t3822 goal := N3822.conclusion
theorem solve3821 : AffineWireTree.Solves t3821 goal := N3821.conclusion
theorem solve3820 : AffineWireTree.Solves t3820 goal := N3820.conclusion
theorem solve3819 : AffineWireTree.Solves t3819 goal := AffineWireTree.combine t3819 l3819 goal solve3820 solve3821
theorem solve3818 : AffineWireTree.Solves t3818 goal := AffineWireTree.combine t3818 l3818 goal solve3819 solve3822
theorem solve3817 : AffineWireTree.Solves t3817 goal := N3817.conclusion
theorem solve3816 : AffineWireTree.Solves t3816 goal := N3816.conclusion
theorem solve3815 : AffineWireTree.Solves t3815 goal := N3815.conclusion
theorem solve3814 : AffineWireTree.Solves t3814 goal := AffineWireTree.combine t3814 l3814 goal solve3815 solve3816
theorem solve3813 : AffineWireTree.Solves t3813 goal := N3813.conclusion
theorem solve3812 : AffineWireTree.Solves t3812 goal := AffineWireTree.combine t3812 l3812 goal solve3813 solve3814
theorem solve3811 : AffineWireTree.Solves t3811 goal := N3811.conclusion
theorem solve3810 : AffineWireTree.Solves t3810 goal := AffineWireTree.combine t3810 l3810 goal solve3811 solve3812
theorem solve3809 : AffineWireTree.Solves t3809 goal := N3809.conclusion
theorem solve3808 : AffineWireTree.Solves t3808 goal := AffineWireTree.combine t3808 l3808 goal solve3809 solve3810
theorem solve3807 : AffineWireTree.Solves t3807 goal := AffineWireTree.combine t3807 l3807 goal solve3808 solve3817
theorem solve3806 : AffineWireTree.Solves t3806 goal := AffineWireTree.combine t3806 l3806 goal solve3807 solve3818
theorem solve3805 : AffineWireTree.Solves t3805 goal := AffineWireTree.combine t3805 l3805 goal solve3806 solve3823
theorem solve3804 : AffineWireTree.Solves t3804 goal := N3804.conclusion
theorem solve3803 : AffineWireTree.Solves t3803 goal := N3803.conclusion
theorem solve3802 : AffineWireTree.Solves t3802 goal := AffineWireTree.combine t3802 l3802 goal solve3803 solve3804
theorem solve3801 : AffineWireTree.Solves t3801 goal := N3801.conclusion
theorem solve3800 : AffineWireTree.Solves t3800 goal := N3800.conclusion
theorem solve3799 : AffineWireTree.Solves t3799 goal := N3799.conclusion
theorem solve3798 : AffineWireTree.Solves t3798 goal := AffineWireTree.combine t3798 l3798 goal solve3799 solve3800
theorem solve3797 : AffineWireTree.Solves t3797 goal := AffineWireTree.combine t3797 l3797 goal solve3798 solve3801
theorem solve3796 : AffineWireTree.Solves t3796 goal := AffineWireTree.combine t3796 l3796 goal solve3797 solve3802
theorem solve3795 : AffineWireTree.Solves t3795 goal := AffineWireTree.combine t3795 l3795 goal solve3796 solve3805
theorem solve3794 : AffineWireTree.Solves t3794 goal := N3794.conclusion
theorem solve3793 : AffineWireTree.Solves t3793 goal := AffineWireTree.combine t3793 l3793 goal solve3794 solve3795
theorem solve3792 : AffineWireTree.Solves t3792 goal := AffineWireTree.combine t3792 l3792 goal solve3793 solve3824
theorem solve3791 : AffineWireTree.Solves t3791 goal := N3791.conclusion
theorem solve3790 : AffineWireTree.Solves t3790 goal := N3790.conclusion
theorem solve3789 : AffineWireTree.Solves t3789 goal := N3789.conclusion
theorem solve3788 : AffineWireTree.Solves t3788 goal := N3788.conclusion
theorem solve3787 : AffineWireTree.Solves t3787 goal := AffineWireTree.combine t3787 l3787 goal solve3788 solve3789
theorem solve3786 : AffineWireTree.Solves t3786 goal := N3786.conclusion
theorem solve3785 : AffineWireTree.Solves t3785 goal := AffineWireTree.combine t3785 l3785 goal solve3786 solve3787
theorem solve3784 : AffineWireTree.Solves t3784 goal := N3784.conclusion
theorem solve3783 : AffineWireTree.Solves t3783 goal := N3783.conclusion
theorem solve3782 : AffineWireTree.Solves t3782 goal := N3782.conclusion
theorem solve3781 : AffineWireTree.Solves t3781 goal := N3781.conclusion
theorem solve3780 : AffineWireTree.Solves t3780 goal := AffineWireTree.combine t3780 l3780 goal solve3781 solve3782
theorem solve3779 : AffineWireTree.Solves t3779 goal := N3779.conclusion
theorem solve3778 : AffineWireTree.Solves t3778 goal := AffineWireTree.combine t3778 l3778 goal solve3779 solve3780
theorem solve3777 : AffineWireTree.Solves t3777 goal := AffineWireTree.combine t3777 l3777 goal solve3778 solve3783
theorem solve3776 : AffineWireTree.Solves t3776 goal := N3776.conclusion
theorem solve3775 : AffineWireTree.Solves t3775 goal := AffineWireTree.combine t3775 l3775 goal solve3776 solve3777
theorem solve3774 : AffineWireTree.Solves t3774 goal := N3774.conclusion
theorem solve3773 : AffineWireTree.Solves t3773 goal := AffineWireTree.combine t3773 l3773 goal solve3774 solve3775
theorem solve3772 : AffineWireTree.Solves t3772 goal := AffineWireTree.combine t3772 l3772 goal solve3773 solve3784
theorem solve3771 : AffineWireTree.Solves t3771 goal := AffineWireTree.combine t3771 l3771 goal solve3772 solve3785
theorem solve3770 : AffineWireTree.Solves t3770 goal := AffineWireTree.combine t3770 l3770 goal solve3771 solve3790
theorem solve3769 : AffineWireTree.Solves t3769 goal := AffineWireTree.combine t3769 l3769 goal solve3770 solve3791
theorem solve3768 : AffineWireTree.Solves t3768 goal := AffineWireTree.combine t3768 l3768 goal solve3769 solve3792
theorem solve3767 : AffineWireTree.Solves t3767 goal := AffineWireTree.combine t3767 l3767 goal solve3768 solve3825
theorem solve3766 : AffineWireTree.Solves t3766 goal := AffineWireTree.combine t3766 l3766 goal solve3767 solve3838
theorem solve3765 : AffineWireTree.Solves t3765 goal := AffineWireTree.combine t3765 l3765 goal solve3766 solve3839
theorem solve3764 : AffineWireTree.Solves t3764 goal := AffineWireTree.combine t3764 l3764 goal solve3765 solve3840
theorem solve3763 : AffineWireTree.Solves t3763 goal := AffineWireTree.combine t3763 l3763 goal solve3764 solve3859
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
    have v3763 : Valid t3763 x := by
      refine push_valid 38 t3719 ⟨negLinear l3719, true⟩ x v3719 ?_
      change 0 < evalLinear (negLinear l3719) x
      rw [evalLinear_neg, e3719]
      exact neg_pos.mpr (hneg 6727 (by decide))
    exact solve3763 x (fun j => hw.nonneg _) (weights_mass w hw) v3763
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
