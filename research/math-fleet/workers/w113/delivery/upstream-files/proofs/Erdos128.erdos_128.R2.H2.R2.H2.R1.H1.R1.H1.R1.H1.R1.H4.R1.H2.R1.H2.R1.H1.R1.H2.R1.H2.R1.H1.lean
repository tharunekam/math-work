import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4451 := AffineClosure.positive t4450 l4450
def l4451 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4452 := AffineClosure.positive t4451 l4451
def l4452 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4453 := AffineClosure.positive t4452 l4452
def l4453 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4467 := AffineClosure.negative t4453 l4453
def l4467 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4513 := AffineClosure.negative t4467 l4467
def l4513 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t4514 := AffineClosure.positive t4513 l4513
def l4514 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t4515 := AffineClosure.positive t4514 l4514
def l4515 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4516 := AffineClosure.positive t4515 l4515
def l4516 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t4517 := AffineClosure.positive t4516 l4516
def l4517 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4518 := AffineClosure.positive t4517 l4517
def l4518 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4519 := AffineClosure.positive t4518 l4518
def l4519 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t4520 := AffineClosure.positive t4519 l4519
def l4520 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4521 := AffineClosure.positive t4520 l4520
def l4521 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4522 := AffineClosure.positive t4521 l4521
def t4523 := AffineClosure.negative t4521 l4521
def t4524 := AffineClosure.negative t4520 l4520
def t4525 := AffineClosure.negative t4519 l4519
def l4525 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4526 := AffineClosure.positive t4525 l4525
def t4527 := AffineClosure.negative t4525 l4525
def t4528 := AffineClosure.negative t4518 l4518
def l4528 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4529 := AffineClosure.positive t4528 l4528
def l4529 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t4530 := AffineClosure.positive t4529 l4529
def l4530 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4531 := AffineClosure.positive t4530 l4530
def t4532 := AffineClosure.negative t4530 l4530
def t4533 := AffineClosure.negative t4529 l4529
def l4533 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4534 := AffineClosure.positive t4533 l4533
def t4535 := AffineClosure.negative t4533 l4533
def t4536 := AffineClosure.negative t4528 l4528
def t4537 := AffineClosure.negative t4517 l4517
def l4537 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4538 := AffineClosure.positive t4537 l4537
def l4538 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4539 := AffineClosure.positive t4538 l4538
def l4539 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,1,-1,1,1]
def t4540 := AffineClosure.positive t4539 l4539
def l4540 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4541 := AffineClosure.positive t4540 l4540
def t4542 := AffineClosure.negative t4540 l4540
def t4543 := AffineClosure.negative t4539 l4539
def l4543 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4544 := AffineClosure.positive t4543 l4543
def t4545 := AffineClosure.negative t4543 l4543
def t4546 := AffineClosure.negative t4538 l4538
def t4547 := AffineClosure.negative t4537 l4537
def t4548 := AffineClosure.negative t4516 l4516
def l4548 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4549 := AffineClosure.positive t4548 l4548
def l4549 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4550 := AffineClosure.positive t4549 l4549
def t4551 := AffineClosure.negative t4549 l4549
def t4552 := AffineClosure.negative t4548 l4548
def l4552 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4553 := AffineClosure.positive t4552 l4552
def l4553 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4554 := AffineClosure.positive t4553 l4553
def t4555 := AffineClosure.negative t4553 l4553
def l4555 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4556 := AffineClosure.positive t4555 l4555
def t4557 := AffineClosure.negative t4555 l4555
def t4558 := AffineClosure.negative t4552 l4552
def l4558 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4559 := AffineClosure.positive t4558 l4558
def t4560 := AffineClosure.negative t4558 l4558
def l4560 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4561 := AffineClosure.positive t4560 l4560
def t4562 := AffineClosure.negative t4560 l4560
def t4563 := AffineClosure.negative t4515 l4515
def l4563 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4564 := AffineClosure.positive t4563 l4563
def l4564 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4565 := AffineClosure.positive t4564 l4564
def l4565 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4566 := AffineClosure.positive t4565 l4565
def l4566 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4567 := AffineClosure.positive t4566 l4566
def l4567 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t4568 := AffineClosure.positive t4567 l4567
def t4569 := AffineClosure.negative t4567 l4567
def t4570 := AffineClosure.negative t4566 l4566
def l4570 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4571 := AffineClosure.positive t4570 l4570
def l4571 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,1,-1,1,-1]
def t4572 := AffineClosure.positive t4571 l4571
def t4573 := AffineClosure.negative t4571 l4571
def t4574 := AffineClosure.negative t4570 l4570
def l4574 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,-1,-1,1,1]
def t4575 := AffineClosure.positive t4574 l4574
def t4576 := AffineClosure.negative t4574 l4574
def t4577 := AffineClosure.negative t4565 l4565
def l4577 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4578 := AffineClosure.positive t4577 l4577
def l4578 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,1,1,-1,-1]
def t4579 := AffineClosure.positive t4578 l4578
def t4580 := AffineClosure.negative t4578 l4578
def t4581 := AffineClosure.negative t4577 l4577
def t4582 := AffineClosure.negative t4564 l4564
def l4582 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4583 := AffineClosure.positive t4582 l4582
def t4584 := AffineClosure.negative t4582 l4582
def t4585 := AffineClosure.negative t4563 l4563
def l4585 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4586 := AffineClosure.positive t4585 l4585
def l4586 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4587 := AffineClosure.positive t4586 l4586
def l4587 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t4588 := AffineClosure.positive t4587 l4587
def l4588 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4589 := AffineClosure.positive t4588 l4588
def t4590 := AffineClosure.negative t4588 l4588
def t4591 := AffineClosure.negative t4587 l4587
def t4592 := AffineClosure.negative t4586 l4586
def l4592 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4593 := AffineClosure.positive t4592 l4592
def t4594 := AffineClosure.negative t4592 l4592
def t4595 := AffineClosure.negative t4585 l4585
def l4595 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4596 := AffineClosure.positive t4595 l4595
def l4596 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4597 := AffineClosure.positive t4596 l4596
def t4598 := AffineClosure.negative t4596 l4596
def t4599 := AffineClosure.negative t4595 l4595
def l4599 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4600 := AffineClosure.positive t4599 l4599
def t4601 := AffineClosure.negative t4599 l4599
end W113Vega13.C00

namespace W113Vega13.C00.N4522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x14e2dbdf5f501117f3e,0x110101020001,[.raw 2 0x35ddffd 10 0x13902013c0203020106]⟩,⟨2,0x1aed5717e09a0182a06,0x110101021001,[.raw 2 0x35ddf7d 8 0x13802013c020104]⟩,⟨2,0x6a72279c3f69460e350,0x110102010001,[.raw 2 0x35dfdfd 27 0x139020a3c053b05370536192e052d041f021a021602111e031917]⟩,⟨2,0x21a74d2b19be2ee9da0,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013c0203020006]⟩,⟨2,0x159c87cddc8220d76cc,0x110101001210,[.raw 2 0x35ddf77 8 0x12d02013c020004]⟩,⟨2,0x3e354e681e6fd1579c6,0x110102000110,[.raw 2 0x35dffd7 14 0x13002013c0138012e020302000a]⟩,⟨2,0xbbf6920c9df7574b8e,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013c0138012e020008]⟩,⟨2,0x3a90e826d8739840996,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x62d2beb77ba1441a4,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,0x1e5dd5b08ac0e820d6c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ea03544620b1534ea,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13a020c04012c020304]⟩,⟨2,0x3673e0c855e24832f9e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28aa762d80006554e7a,0x1001010110200,[.raw 2 0x1f775ff 8 0x13c02012d020004]⟩,⟨2,0x16511a7200d5e12cf3a,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c0203040137022404]⟩,⟨2,0x7f8ba6651f297ee7a8,0x100100210100,[.raw 2 0x37dfddf 15 0x13a021e38052e01270a190c161e0b]⟩,⟨2,0x9c428c57c8f2c987fa,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0xae489a8eb84a94ad3a,0x1001010120110,[.raw 2 0x1f777d7 8 0x13c020104013802]⟩,⟨2,0xd63edb8d6b4bf645e8,0x1001012101110,[.raw 2 0x1f77757 27 0xa3c053b05370536192e052d041f021a021602111e031917013902]⟩,⟨2,0x2c8dd191f07093c7b2,0x110100200110,[.raw 2 0x35dffd7 16 0x130022204013c0138012e020302000a]⟩,⟨2,0x1b626cc06eb7b0f5f98,0x1001012110001,[.raw 2 0x1f775fd 12 0x13c0138012e020008012d02]⟩,⟨2,0x545640ff0874a593d88,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4522.length) := [(0x82bc2017ad643d8346,3,40),(0x2bd41a318c0f1eaedb0,3,41),(0xc28ce3ba10ab2bd9dc,13,18),(0x14fd1028f4aca3c6c84,13,53),(0x988a6dc44fa64413544,13,54),(0x1c018e39b4cf6862f7c,14,14),(0xec539a67fea238bb3c,14,16),(0x36ae8e36bbfcf5d4128,14,31),(0x2800d004eaf917527a8,14,48),(0x9c5d899855f9655638,15,46),(0x1491ad5386ed95d517c,16,26),(0x303131eca892ce34650,16,50),(0x90d25103efff3696c02,16,54),(0x62893740290899de66,16,55),(0x7f81c8a92a05162b238,17,48),(0x33e8b01cf1aad748208,18,47),(0xe14e3cdc95895b1ad6,18,52),(0x9318690bc3a104e1ae4,19,43),(0x1f55065c31d2e625ef6,19,58),(0xb412d055b7907f9c45a,19,60),(0x205342529e865d620fe,20,52),(0x3a36357dab17336ab8c,22,22),(0x30cf250db2c8fa3a0d6,22,47),(0x258c4bd730d3a3a9386,22,51),(0x11022aa8532182905b0,22,52),(0x36161401be22725c65c,22,60),(0xfe10d736723aef85b6,23,46),(0x1aa0e6bfa20d10d4610,24,24),(0x5c8bc599ae216517738,24,46),(0x12705a247c4d6323f77a,24,52),(0x370b4ccab6b982db0aa,24,58),(0x9262e80c151608eaa8e,25,46),(0x62b62768c1f9fbb6d4a,25,53),(0x20f4da94e6ba76c2730,25,54),(0x2ea48f50c71ca6e51ec,26,26),(0xc5487f3839e020d322,26,46),(0x17110ab4c8302dccd32a,26,53),(0x7d2b25aa71cebac058,26,54),(0xdee9efee928cc8f75a,28,52),(0x8835328bdd16ef1a0b8,28,57),(0xae35a25982e1671cec,29,35),(0x3ed70fff9033d5c184,29,40),(0x2f1a3e861288c0e6852,29,53),(0x7b9173ccbe62b7c67c,29,60),(0x8f638c81942be0f0b12,31,43),(0x20f3475d3c87344515e,31,50),(0x209d1d74de74749af9b8,32,36),(0x481365022583e128ca6,32,45),(0x39ea20493475fca409a,32,53),(0x5cfdeb6411bd0753414,32,54),(0x739004e38815c3828,33,43),(0x134dcc5c41e464af28fa,33,46),(0x7faf6e29d66ba69c838,33,53),(0x547f37d6344833dcd70,35,54),(0x2a9b9b87b0eb1cbfe0e,36,38),(0x1598dec2a868754af67,38,44),(0x1708f9b03496416c71c,38,46),(0x38dcd65f7c4c788dab3,38,53),(0x4b3fa7a005fb68c8af,39,48),(0x7ebbe8ab4ac13fecd1,39,52),(0x5161c8b6e84a64c95b,39,57),(0x407cbe3a84f1e81bd1,40,56),(0x17543af983cd756fc5e,41,46),(0x542fc4dda5b34b0bd3,42,52),(0x89317e113da723ff67,42,60),(0x8d055cbe86d18ed5969,45,45),(0x165ed497dcc907ea069e,47,54),(0x11a4073d27e72a34f179,48,55),(0xa9b6a8b8d57509c949e,52,52),(0x194e53c9efbdf248bb27,52,55),(0x3ccc5f3b57072012747,53,60)]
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
theorem conclusion : AffineWireTree.Solves t4522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4522

namespace W113Vega13.C00.N4523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23e6ed35755a26a2b958,0x110201010001,[.raw 2 0x35fddfd 19 0x139020a3c053a052e021a04180214020e0a0f]⟩,⟨2,0x1c01d551d281deab7404,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x167144b0bb681e1f91158,0x110102010001,[.raw 2 0x35dfdfd 27 0x13902053b053705360a32192e052d021a0418021602111e031917]⟩,⟨2,0x1ffb15daae59816a6f8b6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x155012f5af4aacf4a448,0x100100210100,[.raw 2 0x37dfddf 20 0x13a024b3c4b3b192e0328022732193c1601960f]⟩,⟨2,0x1684ce3f61e9b17c72d40,0x110201001011,[.raw 2 0x35fdf75 17 0x13c02053a0533021d02190418020e0a0d]⟩,⟨2,0x2c45cfa0fa0e5bd47f4c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13402053c0a3705350a2b0a2306190213020d140c1413]⟩,⟨2,0x2fcdb09ea7d2a69dfafe,0x1001210110100,[.raw 2 0x1f775df 17 0x53a0533021d02190418020e0a0d013c02]⟩,⟨2,0x1e0b3feabf44b745c644,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5a264e84a4c2f4fd0ca,0x110102011100,[.raw 2 0x35dfd5f 8 0x13b02012e020004]⟩,⟨2,0x831d541b5eee6c607cc2,0x1001210101110,[.raw 2 0x1f77757 19 0xa3c053a052e021a04180214020e0a0f013902]⟩,⟨2,0x4ca8fb8f93dd899ff94,0x1001012101110,[.raw 2 0x1f77757 27 0x53b053705360a32192e052d021a0418021602111e031917013902]⟩,⟨2,0x32af2c84ae4294aed93c,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x1f00871eb6d0776b621e,0x1011011201011,[.raw 2 0x1d75f75 20 0x4b3c4b3b192e0328022732193c1601960f013a02]⟩,⟨2,0x9a34ccfca11e4e60b944,0x100101210000,[.raw 2 0x37dddff 26 0x13a0138012e06012a01290128012701261421141a461601af11]⟩,⟨2,0x4998856adeaa1b231ec,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af11013a0138012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4523.length) := [(0x88ade6109fb850302674,3,41),(0x551b4364d60577edeebc,12,16),(0x6c30a45db616d6a2073c,13,13),(0x16c03442cff38f1e88e64,13,24),(0x124cd7b1f06c82b4ca0a4,13,31),(0x1d61688ccb2ab72312bda,13,53),(0x226feea8c8ee55969bc72,13,60),(0xe7387d248b885e921df8,14,14),(0x4198ff2fd658a0d9a0de,14,50),(0x1a7c4cc5a12544b87e60,15,24),(0xb44350d5b1e707dd02fc,16,26),(0x1d033cf4e8803ec126be6,16,45),(0xbf0d5ee7dd37b13ff10e,18,47),(0x182871c7df4580684b6f4,18,58),(0x189c92636a80185377b36,21,46),(0x59e765d35b98663bcd4,21,55),(0xa64a06b10a760320e8ac,22,22),(0x16a9970f8cc77c8fbc9a,22,48),(0x1392502fc57beb06db850,22,52),(0xbcf3f10110d2c826315e,22,54),(0x17b80cc41f3e3111267ba,22,60),(0x377671dbc1f856f12d660,23,35),(0x1f08d021b8e0671efc84,23,58),(0x7193baece660af39528,24,24),(0x2d19ceed8c5865840ed0,24,38),(0x2d7ba32946ff8446942a,24,39),(0x24f4271a05dd49468620a,24,46),(0xc0eb2322b3b5c8eba7ca,24,52),(0x1a8573becee8f25690592,24,53),(0x386e8646209f73a1db68,25,25),(0xf241a35e4228094d0338,25,58),(0x66cb568f9c816340472,26,40),(0xefcaaf7358c1cdfae82e,26,43),(0x85495078a23523c942de,26,53),(0x52bf6784baa9646c4bae,26,60),(0x7fade9d54c7af2427fe2,28,52),(0x433198169d852c41eda4,28,55),(0x76e954b47f389f86c638,28,57),(0xaf10b768b1ddacb2410e,28,58),(0x1905c116786653d311ac,29,29),(0x75f3cdada35933ed9238,29,44),(0x20fedf345be2edcbfbdda,29,46),(0x4fae3b2602e538825986,29,53),(0x80ffa39b3cf628b4981a,29,60),(0x19cf48899039c720ba0c4,30,58),(0x3d9b32f1166efd1307a2,31,55),(0x24a1475f4fa024562e1e,31,59),(0x20f81e814cbf2f45ca664,32,54),(0x2819cecdb72ff375fac52,32,58),(0x122914239697fd4aed2ea,32,60),(0x399c9ed65623046285e0,33,35),(0x1a71a92953b2d558f0fe,33,44),(0x3949a503dba18b206073a,33,46),(0x74127bb3c10e9e06d4f6,33,58),(0x3403da7799aa6737fe10c,33,60),(0x15a9750625736f5c14ac,35,54),(0x290ced7cf5d6146db16f,38,46),(0x9e568bde9e982c6cf44,38,52),(0x4ad9225ca421f6788589,38,60),(0x782960e0ff91dbd7a0,39,47),(0x20e6e350c30e73b4288e,39,48),(0xaecf1d58c58b9be56b5,39,58),(0x7b47975733d04f51284,40,48),(0x2ecfe5ca06955041c63,40,55),(0x3e7e224a0b9fc63b96c0,40,59),(0x2c88c3a5b86f8d942eb4,41,46),(0xba22a5d1d9e6658b2c,42,45),(0x119e8d07daf128d55370,42,46),(0xff2059b8b62510d7875,42,47),(0x192c71a7ad0b24b67417,42,48),(0x30b8869e8c7ec2627d3f,42,59),(0x285085fa655bc91821e3,46,47),(0xbf4ead413f7c6f1c4ab2,47,60),(0x3718fc8abf76759b1194f,52,52),(0x12a5edb257f67c8a38b73,52,55),(0x15130839389954d2ab1d2,55,60)]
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
theorem conclusion : AffineWireTree.Solves t4523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4523

namespace W113Vega13.C00.N4524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xd9428f2301224d569c,0x110201010001,[.raw 2 0x35fddfd 21 0x13902373b372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x1ceab6ba4ed475fc1a0,0x110201011001,[.raw 2 0x35fdd7d 27 0x13802693b018230012a0a1b0a1a0a193e180a140a130a1001b415]⟩,⟨2,0x8bd1897f753c6b45a0,0x110101010002,[.raw 2 0x35dddff 27 0x139020a3b05370536052e052b021f021a02180216020e14031417]⟩,⟨2,0xbf4af1dff75bc8eb76,0x110102010001,[.raw 2 0x35dfdfd 25 0x13902053705360532142e052d0220021a0418020e1e031415]⟩,⟨2,0x508a7aee94efaafbdce,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3b053505330a31052e052d0f2c060e040d2313]⟩,⟨2,0x1cccc6d4623590253b2,0x110201000110,[.raw 2 0x35fdfd7 26 0x130025a3b4138193603280a1f141d141a2e180a170a1001a515]⟩,⟨2,0xa224e980398601edac,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013b0204020306]⟩,⟨2,0x8d1526489d8273de0e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020404]⟩,⟨2,0x4c25d5b221e2be179a,0x1001210101110,[.raw 2 0x1f77757 21 0x373b372d01270a1f0a1a20180a140a136911013902]⟩,⟨2,0x87fec5d99528dff1f4,0x1001010100112,[.raw 2 0x1f777d7 31 0x1e3b0a3a0a370a3605320530052e021f041a061802160215040e2d1b013802]⟩,⟨2,0x1ac2c79490b3edf1c6e,0x1001010101112,[.raw 2 0x1f77757 27 0xa3b05370536052e052b021f021a02180216020e14031417013902]⟩,⟨2,0xb6ce5518eac350a1d0,0x1001210100110,[.raw 2 0x1f777d7 27 0x693b018230012a0a1b0a1a0a193e180a140a130a1001b415013802]⟩,⟨2,0x32b6c15af2004943c1a,0x110201000011,[.raw 2 0x35fdff5 26 0x13b0138013006012a01290128012701261421141a461801af11]⟩,⟨2,0x7f0499049caf5005e2,0x110100210100,[.raw 2 0x35dfddf 33 0x13a012f012c060a3b0538053705360532142e021f021902170216021232031e19]⟩,⟨2,0x54b23d6d4ccc9657f6,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13402053b0a3705350531052e0a2b0a23022104190213020d0a0c1419]⟩,⟨2,0x15d7dba725cf653fc8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa7d5e6f52290be4698,0x110101210000,[.raw 2 0x35dddff 52 0x143a1e390f380a35143405300a2f232e1e230620061d0210060d371b0a3b05370536052e052b021f021a02180216020e14031417]⟩,⟨2,0x92021cfd974cca41de,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020404012d02]⟩,⟨2,0x209fa3354820c72bb60,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3b053505330a31052e052d0f2c060e040d2313012b02]⟩,⟨2,0xcb03f70062b9faa9a0,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3b5a391936022901280a1b0a1a2e18018c11012d02]⟩,⟨2,0x31886409e26ac689e0,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x73289d4cad42405342,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x709b5b51c3cb70100a,0x1011011200011,[.raw 2 0x1d75ff5 17 0x53919381e2e01290c160a15370d012b02]⟩,⟨2,0x1913e7f5121ed4b5ea,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x108bd3af029a603ecd0,0x100101210000,[.raw 2 0x37dddff 26 0x13a0138012e06012a01290128012701261421141a461601af11]⟩,⟨2,0x7b13d91ecadcb4c28c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b053a052f021b04160215020d0f0f0138012e012b06]⟩,⟨2,0x672d2bc468a51d3dae,0x101011200011,[.raw 2 0x3775ff5 27 0xf3b05370a320f2e142c192b021f021c0219021702121e17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4524.length) := [(0x15b8891227bf3b182e6,3,38),(0x142a55abe87853a2730,13,13),(0x2419c348e9a11775954,13,14),(0x2b1bef60e3c6d049644,13,24),(0x14c915832c0824488a4,13,29),(0x66429584b341c50963c,13,31),(0x1c8153b589e30000cf8,13,49),(0x63ae539a2456dae53da,13,53),(0x6dae4d7176e7598de4,14,14),(0x123761ffada7649fec0,14,16),(0x111d75a6bc5ee1f99d8,14,20),(0x15e2dc641cad22271bc,15,24),(0x161512eccdf120db43e,16,43),(0x3c5473ac1fd7a3a938,16,47),(0x277588b1b590842a700,16,50),(0x26b55e83d40a6e26ea2,17,58),(0x3b550249ae41186b56,19,58),(0xeed1a1ade7d83c6920,20,50),(0x10ee628315d77f2567e,21,52),(0x667d0387081f856570,22,22),(0x3adedf8cab7db25922a,22,50),(0x124fcbb20bf3a6a0b06,22,51),(0x2e460e38befb2317c80,22,52),(0x46700c59a32d2d403ac,23,35),(0x843de4724b47187702,24,38),(0xa2e15092dd3b0a9a26,24,39),(0x7a7b7a3fe3a692140a,24,40),(0x1fbbcf214c9e14758da,24,53),(0x1a570b36246b7e5e6bc,24,58),(0x35fce07cea6eeac19c0,25,35),(0x3c14ad38a68fba95476,25,46),(0x747c3ca765a7f69b18,25,58),(0x20b7b6046ee9ae30658,26,46),(0x3c01c766fa4753627f4,26,53),(0xcaf22d3e66ed8b1cff8,26,59),(0x1988c2f8c42e1075700,27,48),(0x3307fe1f09b36056340,27,57),(0x1f31459258070285096,28,46),(0xb454af2baa62420be54,29,46),(0xb2cc195578b21bc5e2,29,48),(0x30e2d6979d355695b0,29,55),(0x35134e35ec010cc727a,29,57),(0x6ce54b980979734fa2,30,43),(0x31572abf6b34a937b98,31,55),(0x1454e9a9753ed176da0,32,32),(0xe9f3433e32f7ab79dbc,32,43),(0xcc8a8564d9cfb3b9de,32,52),(0x2226b173c217c87f19c,33,45),(0xa01ace24255a27d21a,33,53),(0x13359f3008913b4e3cb,38,46),(0xbbc6b807fd6ed4f72,38,49),(0x756ab7dbe80eae5faf,38,56),(0x28382f0125e84778efc,38,59),(0xfb2ce69289d0237f9d,39,45),(0x61713b8fd3c6e9e9ee,39,47),(0x618b1064875a39a6ff,39,48),(0x394107b08c81ba2daa,40,47),(0xb8613bb48fd54f5505,40,55),(0xcfbcffb9712feb5276,40,56),(0x126ccbd8ccb0f17f679,40,57),(0x6c35339cba7610451c,41,48),(0xe1ae45bf67659c3c1,41,55),(0x3546528d29545f2de,42,55),(0x2a223373a9846a3379e,50,53),(0xbbdd2019df4d9eaa10b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4524

namespace W113Vega13.C00.N4526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb10e6cdd11f58349216,0x100200111100,[.raw 2 0x37ff55f 15 0x12b020f3b053a06180215020d0a0b]⟩,⟨2,0xc913e97a303bd5271fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xce13463079141287990,0x110102010001,[.raw 2 0x35dfdfd 27 0x13902053a053705360a32142e0a2d0a23021a0618021114031917]⟩,⟨2,0x21a4513ee0e6e2707ba,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x464750f5e16d4890d24,0x110201011001,[.raw 2 0x35fdd7d 19 0x138020a3b0530052e0a22021a0618020e0a0f]⟩,⟨2,0x86626c68e74c288196,0x100102110100,[.raw 2 0x37df5df 27 0xf3905370536053205300f2e142b022002190418020e1417013a02]⟩,⟨2,0xfbada16e60890f763f6,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x7b3f0047c435c9d0456,0x110201001011,[.raw 2 0x35fdf75 19 0x13b020304053905300a2202190618020e0a0d]⟩,⟨2,0xc69e65e9be1ca6d6de,0x1011011200011,[.raw 2 0x1d75ff5 26 0x193b193a0f39282e022901280a200a191a161415018c15012b02]⟩,⟨2,0x2721ba8a2d9b123b82c,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x2ac5fa8658562f5ae52,0x1001210100110,[.raw 2 0x1f777d7 19 0xa3b0530052e0a22021a0618020e0a0f013802]⟩,⟨2,0x3b5c34add523c55b472,0x1001210101110,[.raw 2 0x1f77757 31 0x463b0a35192e142d052c0a2b0127021f141a241808160210040e4b1b013902]⟩,⟨2,0xd72bcb3b402381e7ce,0x1001012101110,[.raw 2 0x1f77757 27 0x53a053705360a32142e0a2d0a23021a0618021114031917013902]⟩,⟨2,0x108f0d8715c4af8b75a,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x12aa47500be4d2cec7c,0x1011012001011,[.raw 2 0x1d77f75 27 0x13a020f3905370536053205300f2e142b022002190418020e1417]⟩,⟨2,0x439866df57b0f600e8a,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x5696e05d1ba307657c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53905300a22021902180416020e0a0f0138012e012b06]⟩,⟨2,0x17eb9d3cef3610fea5c,0x1101001210011,[.raw 2 0x177ddf5 29 0x53b0a3705350531052e0a2b0a23021a04190213020d0a0c1419013402]⟩,⟨2,0x2960df97cb7ae8d7a7a,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4526.length) := [(0x117cc4598236be93986,3,38),(0x21a4857423ec4d49918,12,16),(0x3468ec4536689802b88,13,13),(0x28aa3509655c3027814,13,25),(0x15ac6c2ca097a2e01c,13,26),(0x19f42255db3ca7799164,13,31),(0x45df97e84409b967aaa,13,44),(0x64ca2153f06e91c3908,13,46),(0x2634872524ec843d9464,13,53),(0xde7928b7d76ceaca3ac,13,59),(0x4989d495c586a6d24e4,14,14),(0x7764122e4b6d6be03d6,14,58),(0x6feeaa8c59c94398a34,16,26),(0x10d6a79a7b7ce8a33e32,16,45),(0x288fb292ddb74b75aac,16,47),(0xdee264edeeee60b7be,17,43),(0x6b23b03407fc4fffcc8,18,45),(0xa450c4443f7b222c0da,18,47),(0x9fc225cec72ca3ed2e,18,48),(0x156bd18eb9349996bbe,18,55),(0xc49ef51bf0271e7a80,20,46),(0x42f362e773696f07c96c,21,35),(0x1e4354267fd9adfc70,21,52),(0x5acddb0a425acefcd68,22,45),(0x8ac03e4ae1ba74e9fcc,22,52),(0x1030abb369c07a90ce20,22,58),(0x38520dd5bc2a50f3d780,23,35),(0xa118d17e85facc943d4,23,48),(0x81a21295eb3b3d73afc,23,55),(0x133987cea516ea450828,23,57),(0x3294796246c22dd9ac6,24,38),(0x187ed9e5e9d6494dfe8,24,39),(0x1423477d7fb6a838f8c,24,40),(0x35500aba21c848d45374,24,46),(0x65cb99ceaa6d49b1652,24,52),(0x4976903aca13d21eb00,24,53),(0x101ba248bef704f4cb32,25,46),(0x2140c4a24a77981bbc,25,57),(0x41d27c5c8e3ffeea812,26,44),(0xa7857eeab5ba774c81e,26,53),(0x149c577c94be3b2d759a,26,59),(0x22ddbf267690e87fc30,28,55),(0x12046ed358093ba95048,28,57),(0x2fe12afe5b8df753b4,29,29),(0x447ab30f3ff5e2f31f8,29,44),(0x27362baa53fb9af197ae,29,46),(0x3d3b624761648c4a14,31,47),(0x477d47878931438690c,31,55),(0x1990a97cd324bfec6a58,32,43),(0x3702cde970e3194d36a0,32,59),(0x1dd6a682e2ea449bcec,33,35),(0x264ce4452f411b7b426,33,44),(0x1a427a90e91ad0dad00e,33,46),(0x6a0a66974ba0581a3b8,33,56),(0xa54e81c76e7df9af820,33,58),(0x7cd03084bb4c4ec80d4,33,59),(0x1a4bc5286a13ede4ea8a,35,54),(0x1da92dfa9d69a40a8e4,38,43),(0x16201edb3cfdbddff25,38,46),(0x2cfd9e21474f5c3836,38,54),(0x1a453b60d935dfd2138,39,48),(0x100f8ab002f788f4fec,39,58),(0x856eed8c91f8951df9,40,47),(0x6d051db3d481629587,40,55),(0x14354899d386cbba44,40,58),(0x8a6edf7103e709e4b4,41,46),(0x19f4bff4ffd575a38af,41,58),(0x50764b18f4f28bdc9c2,42,48),(0x201fe158fd01c7a5182,42,58),(0xb702ca2b8880df8e47f,46,47),(0x38fd5490bfaca346df9,47,59),(0x2e78468448364dfd2680,52,52),(0x861fddf83e8e1e51fe2,55,59)]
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
theorem conclusion : AffineWireTree.Solves t4526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4526

namespace W113Vega13.C00.N4527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2eec5261f2242bde59fa,0x110102000110,[.raw 2 0x35dffd7 14 0x13002013b01380136012e012c0a]⟩,⟨2,0x313be1685dade12ec8ca,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013b0136012c06]⟩,⟨2,0x2c74f53cb8bb7bed2c4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x273dd76b35e987d9f338,0x110102001110,[.raw 2 0x35dff57 14 0x12d02013b01390136012e012c0a]⟩,⟨2,0x69500c413952c2f0a44,0x110101000211,[.raw 2 0x35ddff5 10 0x1360130012c06013b02]⟩,⟨2,0x41a58283732ff537acd2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x2f765ba98d067af4851c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9fd0eb932a6ffe40b2,0x100100112100,[.raw 2 0x37df5df 6 0x12b02013a02]⟩,⟨2,0x37cedfe842e7a923785e,0x110102010001,[.raw 2 0x35dfdfd 29 0x13902193b053a0a370a362d2e0f2d0220081f041a021604110a033219]⟩,⟨2,0x3aa92d93b761222a9c68,0x110101020001,[.raw 2 0x35ddffd 8 0x13902013b020104]⟩,⟨2,0x2f4540ef0c618cbabe62,0x120101010001,[.raw 2 0x37dddfd 12 0x13902013b013a0130022208]⟩,⟨2,0x320e05a2d9e3efc9438a,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b0201360130012c06]⟩,⟨2,0x3e3f7cfa8afad72ed78,0x120101000110,[.raw 2 0x37ddfd7 12 0x13002013b013a0139022208]⟩,⟨2,0x1aec19c19e375a06c6a,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104013902]⟩,⟨2,0x95e47c286d50dc25676,0x110100201110,[.raw 2 0x35dff57 16 0x12d022204013b01390136012e012c0a]⟩,⟨2,0x2924127f86cd56c25c14,0x1021010101110,[.raw 2 0x1f77757 12 0x13b013a0130022208013902]⟩,⟨2,0xec8b1ee0643b72bdcf2,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b022404]⟩,⟨2,0x5014c529619b2c0e7ac,0x1011010201110,[.raw 2 0x1d77f57 20 0x13b013a013002220801390136012e012c012b0a]⟩,⟨2,0x572db7909082cec6ccf8,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x183ce7745f4e99c01466,0x1001012110001,[.raw 2 0x1f775fd 14 0x13b01390136012e012c0a012d02]⟩,⟨2,0x661f4be4379b64f3172,0x11011200011,[.raw 2 0x3d75ff5 25 0xa380a370f340a2e052c0a22021d061902161413012b020c04]⟩,⟨2,0x2cc7e1bff05578d6bde,0x111010200110,[.raw 2 0x3577fd7 16 0x13b0130012c02220801380136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4527.length) := [(0x7bcaeae6fc460c5b880,3,40),(0x16144ec7184178bdf64c,13,18),(0x1718e02cdfa0648f84e4,13,31),(0x3b09b6aa34d94df889c2,13,53),(0x53822bc25ea9afaaab42,13,54),(0x4e8909ca2f94b354a01a,13,58),(0x6f05fcd56bfe91c2458,14,14),(0x1316a564a8560bec4360,14,31),(0x17bbf2deb4e5b7426da4,14,44),(0x169e67b9da8f955359d2,15,58),(0xdfb8d636fc3147ea88c,16,26),(0x4e4d59aff182f150d31c,16,50),(0x7b1aa53a3e498abce210,16,54),(0x2733decf301915b6a618,17,48),(0x2714ebc6844aec84a19e,18,43),(0x4e409ca9cee2739a2096,18,48),(0x3bab654fa6f2cb2f2de8,18,52),(0x8dd4ce0c136de615d778,19,43),(0xc76be613589d37706cf0,19,59),(0x6ab26218d9d11331578,20,46),(0x50483746bd44935a018c,22,22),(0x684f0b8d249206cfb4e6,22,51),(0x9859664a62a248f4f340,23,46),(0x4a9f4e90efccecdc388,24,24),(0x6facef165abe3761c30,24,29),(0x1743e431b4f521cea2dd6,24,52),(0x5403db5b775bbf4cc766,24,53),(0x31d7c4258e6e78e6c29c,25,25),(0xa196c3de7d8257c7bd16,25,53),(0x3ac666b917febd95426,25,54),(0x190e54ba74ae5eb5ad238,26,53),(0x28deeb7fe742b5232934,26,54),(0x4adae01e14c05415241a,28,52),(0x6af5cfa75de70e94ee92,28,57),(0x53397dfb165c03365300,29,46),(0xdc0389fa265c0f9c856,29,53),(0x659835f4d1003999ee62,29,57),(0x132c3baaefad6d877fe6,29,59),(0x1407a6cdfc7b5dff45c8,31,45),(0x5b972979c801f3e517a0,31,50),(0x653b4b4ce935d4adb84a,31,59),(0x1a8badceefd46eac6d964,32,36),(0x23f7895be544c27eac88,32,54),(0xcb91e6e7631d9e225a9c,33,43),(0xa755db0b6e73d90f8710,33,46),(0x6839caa9514739f39d22,33,49),(0x4b08cd31afc97385d65a,36,38),(0xfddadac18de8d786fd7,38,44),(0x1172692155f252fe0cdc,38,46),(0x3c89a3698a642794ee66,38,53),(0x742ad7bc08cf21a92a3,38,58),(0xa50e451dbd6ba5de594,39,43),(0x1a4735712005c5b6ba28,39,48),(0x44f2ca6a1d36ce51dc9,39,52),(0xe160f34f13bccd0fb6d,39,55),(0x93515a0f2bc99b1c1f2,39,57),(0x8a3514eabd20d38eb46,40,43),(0x14c2b4817cb417a62f3,40,44),(0x263e3d306dd573c8421,40,46),(0x415bbf94e8152bad4d1,40,56),(0x8eadb9483d8ef66ef7a,41,46),(0x11520145f9acf3bbde1,42,52),(0x85edca3f0301a19e6f1,42,59),(0x9721a3af15b8e4fda903,46,47),(0x1357934ce58b4a9d5af4d,47,54),(0xad39f55ed97c14693200,48,55),(0x3d85d868ef44f7993aa6,51,55),(0xa66f5a3f59ccfd783236,52,52),(0xe3b5a9bb7b12d72b6a38,52,55),(0x16ebd5e718096f21d565d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4527

namespace W113Vega13.C00.N4531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ecde,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x399ef,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,14218,0x110102011001,[.raw 2 0x35dfd7d 31 0x138020a3c053b05390a370a360f320a30322e041a081804150211020e371b]⟩,⟨2,0x23bf6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1737,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,70621,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x29d58,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,7772,0x1001012100110,[.raw 2 0x1f777d7 31 0xa3c053b05390a370a360f320a30322e041a081804150211020e371b013802]⟩,⟨2,86948,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,7671,0x111010200110,[.raw 2 0x3577fd7 31 0xf3b0f39053705350f3405300a2c0a23021d0216060d141701380136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4531.length) := [(1188,0,0),(2499,0,1),(2005,0,2),(2250,0,3),(2533,0,4),(2043,0,5),(2034,0,6),(2734,0,7),(2402,0,8),(2002,0,9),(2040,0,10),(2145,0,11),(2132,0,12),(0x161420,0,56),(0x116007,0,59),(1874,1,1),(1294,1,2),(2261,1,3),(3392,1,4),(1610,1,5),(1211,1,6),(3713,1,7),(3355,1,8),(2421,1,9),(1183,1,10),(1574,1,11),(739,1,12),(0x22cec,1,31),(1474,2,2),(2185,2,3),(1384,2,4),(2677,2,5),(2916,2,6),(1195,2,7),(1467,2,8),(2183,2,9),(2913,2,10),(2711,2,11),(3080,2,12),(1111,3,3),(2277,3,4),(2220,3,5),(2237,3,6),(2246,3,7),(2280,3,8),(2224,3,9),(2232,3,10),(2264,3,11),(2215,3,12),(1629,4,4),(1715,4,5),(1454,4,6),(3482,4,7),(3158,4,8),(2280,4,9),(1342,4,10),(1718,4,11),(1190,4,12),(0x3b72e,4,31),(1305,5,5),(2688,5,6),(1405,5,7),(1846,5,8),(2450,5,9),(2564,5,10),(2530,5,11),(2479,5,12),(1469,6,6),(1191,6,7),(1480,6,8),(2202,6,9),(2894,6,10),(2697,6,11),(3099,6,12),(2176,7,7),(3257,7,8),(1520,7,9),(1204,7,10),(1770,7,11),(1398,7,12),(1613,8,8),(2570,8,9),(1383,8,10),(1675,8,11),(868,8,12),(1764,9,9),(1978,9,10),(1934,9,11),(938,9,12),(0x8a9f1,9,46),(1693,10,10),(2543,10,11),(3753,10,12),(1351,11,11),(2869,11,12),(2543,12,12),(0x2d7b92,12,57),(0x3f4e5,13,36),(0x2aa1e,13,57),(0x9755a,14,56),(0x2c928,14,57),(0x3dfaf,15,57),(28377,16,48),(0x4279f,18,46),(0x7c5e1,18,47),(89656,18,56),(0x89fab,18,59),(0x2de9b,20,52),(0x2a2ee,20,57),(7481,22,24),(0x2469d,22,57),(0x1a1af,22,59),(0x92c31,23,56),(0x131ea0,24,34),(0xa371e,24,44),(0xb8f86,24,46),(0x231af,24,57),(44461,25,31),(0x6fba8,25,36),(0x44a7f,25,46),(0x32ac7,25,53),(22724,26,31),(0xe0579,26,36),(0x4d471,26,53),(11559,27,52),(0x1ae66,28,46),(31282,29,31),(0x20f23,29,44),(0x5a6ce,29,46),(23452,29,52),(0x6ad27,29,53),(17518,30,52),(0x1d351,32,52),(0x1a35e,33,52),(0x239dc,35,36),(0x1ae5c6,35,54),(0x176faa,35,56),(0x30d34,36,50),(0xc3512,36,59),(0x4faf7f,36,60),(77966,40,56),(7926,42,52),(26392,43,54),(0x8214a,44,48),(18257,45,52),(46623,46,46),(0x133b4e,46,47),(0x9e83b,46,54),(0xa384e,46,59),(0xfbc43,47,53),(0x107657,47,54),(0x3f031,47,57),(0x62ee0,48,48),(0xe378d,48,52),(0x3f3c0,48,53),(0x5f2da,51,59),(0x8a358,52,52),(0xa6364,52,54),(0x48531,52,59),(0x1f70a,53,54),(0x194825,53,57),(0x79b22,53,59),(0x1340ac,53,60),(0x44638,54,56),(0x9a19d,54,58),(0x499cc,54,59),(0x29d6d,56,59),(0x255c0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(468,![5,35,-24,1,28,-14,-24,26,30,15,-21,-21,-40]),(27481,![2,-4,-1,-1,2,1,-1,2,-1,1,0,-2,1]),(993,![0,9,-2,0,5,5,-2,6,9,13,-27,6,-40]),(298,![10,15,-12,0,15,-13,-12,40,6,-32,-12,1,11])]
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
theorem conclusion : AffineWireTree.Solves t4531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4531

namespace W113Vega13.C00.N4532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5d0ce2d7303fb403b842,0x110101010021,[.raw 2 0x35dddfd 12 0x13c01380130020408013902]⟩,⟨2,0xe5d186b23bcb07929330,0x110201011001,[.raw 2 0x35fdd7d 27 0x13802693c018230012a0a1b0a1a0a193e180a140a130a1001b415]⟩,⟨2,0x522f793192f454027c24,0x110102011001,[.raw 2 0x35dfd7d 23 0x138020537053605320530142e0220021a0418020e1413]⟩,⟨2,0xb9bf40e5f0a9e299f472,0x110201000110,[.raw 2 0x35fdfd7 26 0x130025a3c4138193603280a1f141d141a2e180a170a1001a515]⟩,⟨2,0x1f9e35cea94a9715bb7a8,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3c053505330a31052e052d0f2c060e040d2313]⟩,⟨2,0xc1deb969c14e328d11ba,0x110201000011,[.raw 2 0x35fdff5 26 0x13c0138013006012a01290128012701261421141a461801af11]⟩,⟨2,0x48e36f4dd4fe819c35b8,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13402053c0a3705350531052e0a2b0a23022104190213020d0a0c1419]⟩,⟨2,0x3c9afc7aef49edcbe772,0x1001010100112,[.raw 2 0x1f777d7 29 0x233c0a3b05390a370a3605320530021f041a06180415040e3219013802]⟩,⟨2,0x8e9030f42f0b63df0296,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x200283774dc7050f9010,0x1001010101120,[.raw 2 0x1f7775f 12 0x13902013c01380130020408]⟩,⟨2,0x4018fd7c0832c28fcfee,0x1001210111001,[.raw 2 0x1f7757d 26 0x5a3c4138193603280a1f141d141a2e180a170a1001a515013002]⟩,⟨2,0x2d4f1e1b2614506d9bf2,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x8c2e22776f12e7180282,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3c053505330a31052e052d0f2c060e040d2313012b02]⟩,⟨2,0x4b469bf1004b01d91262,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c020404012d02]⟩,⟨2,0x77fbf2466c76e548f74,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x12eeb31ec81593d30cb8,0x1011011200011,[.raw 2 0x1d75ff5 28 0xa3c0a3a73380a347d2e04290a23041d2e162e15020d01f017012b02]⟩,⟨2,0x209d908c2767110f8604,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x33b8f01453a2aa52bdb8,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c053b052f021b04160215020d0f0f0138012e012b06]⟩,⟨2,0xe93b19775afb10fa7b4,0x101011200011,[.raw 2 0x3775ff5 27 0xf3c05370a320f2e142c192b021f021c0219021702121e17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4532.length) := [(0x2a4ca0678dc168433f88,13,13),(0x61c7d5c82e64a1388c1c,13,14),(0x13a2d76ac5bcad8bd30b4,13,24),(0x6cd69852ac561b17b3fc,13,29),(0x251c93d417ea2dbd3a638,13,31),(0x1ed63dbbf7f6214b8b12a,13,49),(0x224ba5546b5d291981dfe,13,53),(0x4cb59caaadeddf809e58,14,14),(0xfac12d589970df781dc,14,20),(0x56ad3c13078a983ee84c,14,31),(0x410b4cec486e8b4b7612,14,49),(0xf67a5d26551aca178dc2,14,60),(0x3cc9b8a63588193628ba,15,45),(0xbf4f7a517056bd500c8,16,50),(0x10d986448e858391a5fd6,16,57),(0xa716728deacb0e535d18,19,59),(0xc1a3e3a981b6e69ed1e6,21,52),(0x21cc1c063cf6285c4997c,22,50),(0x1e0cc84f9d39b03037d58,23,35),(0xdd386b1de733557655f2,23,47),(0xee8714d801d4bcb451e,23,55),(0x5bfba9b1c8e8be72d53a,23,58),(0x13465eede8e9cffcf53da,23,59),(0xdfae41633904cb151d4,24,38),(0x28f5e1804fe18889b134,24,39),(0x50ec56b16186c2ee6c70,24,40),(0xe088413896da66a01530,24,53),(0x77c13a9696e59ac838a6,24,59),(0x5257a3eb7ff55dad5b7c,25,25),(0x871afa761ef4d5fb4248,25,35),(0x239e390e2b74c9f0498,25,40),(0x141ae3cecbb7954cc4f22,25,46),(0xa4b9fd3f146b33c38ee6,25,59),(0xca7c72208527cead23c0,25,60),(0x58177702f4f8b425c9a8,26,35),(0x23a92ba4ae2478424928,26,46),(0x1895b12ef96443ae84f98,26,53),(0x1fd409a16eb87df580212,26,60),(0xe1f763729eb00ceb5e1e,27,48),(0x747de2419a06531ccf50,28,46),(0x41a406524f63150e6a964,29,46),(0x14dc6e353d7505d279f8,29,48),(0x239149c2a5607534030a,30,59),(0xbf4f7a517056bd500c8,31,55),(0x5a73c8ed7e2f34ec9170,31,56),(0x4b2790d9221f05f316686,32,43),(0xe89bb380296097170ac8,32,52),(0x11e56abdd18f95c48e546,32,54),(0xe5699c04bd7ba924e5fa,32,59),(0x4af49671c1a1391cb810,33,45),(0x1aeed0b654f29be83ff96,33,48),(0xdaa224e00fbedcea434,33,58),(0x13138a47a1ae5650d801,38,45),(0x692298fda930549920a5,38,46),(0x3067712445be27a1e9d,38,48),(0xa681fcb4a3227b1dc214,38,60),(0x42973c9e4b918eba9265,39,45),(0x206d2e030ce14d3b2799,39,47),(0xf9d4f0a3f9a31ec91cf,39,48),(0x556a059d8ac6a907555,39,55),(0x18150effcf5ec68480a7,39,57),(0x25966702d9e238f20d7c,40,47),(0x333a7ce5975df47cfec0,40,50),(0x4d5db73c8133f59951c1,40,55),(0xb45128c954fc5716cad8,40,56),(0x1b8f6740d1d9edecf17b,41,55),(0x252e2c7fe58172799199,41,56),(0xed74a4c5a02d5f7ea78,42,47),(0xcb57de1ea0ffaa7301c,42,59),(0x3ce0e872b4886429c2883,52,52),(0x64a0347b28355b431440,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4532

namespace W113Vega13.C00.N4534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x32ddc,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,0x49ffb,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3136b,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x2392c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,76765,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,2646,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,61855,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4534.length) := [(5835,0,0),(9809,0,1),(9296,0,2),(11282,0,3),(10841,0,4),(10407,0,5),(10895,0,6),(11711,0,7),(9265,0,8),(9291,0,9),(10760,0,10),(10435,0,11),(10073,0,12),(0xdaeb2,0,43),(0x685b9,0,48),(0x6cfbe,0,56),(5018,1,1),(10683,1,2),(9645,1,3),(10144,1,4),(10914,1,5),(10826,1,6),(9208,1,7),(11208,1,8),(11090,1,9),(9997,1,10),(9814,1,11),(10204,1,12),(5614,2,2),(9560,2,3),(9980,2,4),(10522,2,5),(10113,2,6),(9109,2,7),(11381,2,8),(11420,2,9),(9986,2,10),(10165,2,11),(10574,2,12),(5724,3,3),(10734,3,4),(10670,3,5),(10505,3,6),(10939,3,7),(9545,3,8),(10810,3,9),(10588,3,10),(9979,3,11),(10284,3,12),(5271,4,4),(10422,4,5),(10554,4,6),(10840,4,7),(9985,4,8),(10078,4,9),(10546,4,10),(10351,4,11),(10260,4,12),(4944,5,5),(9832,5,6),(10944,5,7),(10060,5,8),(10033,5,9),(10584,5,10),(10883,5,11),(10650,5,12),(5186,6,6),(11590,6,7),(9853,6,8),(8791,6,9),(10661,6,10),(11106,6,11),(10276,6,12),(5511,7,7),(9633,7,8),(9679,7,9),(10559,7,10),(9866,7,11),(9712,7,12),(5610,8,8),(10595,8,9),(10179,8,10),(10724,8,11),(10742,8,12),(6103,9,9),(10320,9,10),(10479,9,11),(11365,9,12),(5204,10,10),(10185,10,11),(10174,10,12),(4959,11,11),(9997,11,12),(5201,12,12),(0x149866,12,57),(0x191d7,13,46),(0x6f9e3,13,57),(0x2c193,14,43),(38466,15,52),(0x20be1,18,43),(0x5d52a,18,47),(54686,18,48),(67946,18,60),(0x17c8d0,24,34),(0x959a0,24,44),(0xed424,24,46),(94195,24,52),(0x9d6ed,24,56),(0xa81d3,24,57),(0x49aff,24,59),(22387,25,31),(0xaeef1,25,36),(0x598d9,25,46),(0x82b37,25,53),(0x77ae7,25,56),(0x136e0d,26,36),(0x2196c,27,43),(8086,29,31),(0x303a7,29,36),(82319,29,44),(0x55375,29,46),(72465,29,52),(0x29947,29,53),(53410,31,60),(0x2d129,32,52),(0x121cc9,34,46),(0x91414,34,52),(0x1f7648,34,57),(0x2ac279,35,54),(0xfc831,35,56),(0x9068f,35,59),(0x5af012,36,60),(54519,40,56),(5496,41,52),(28,42,52),(0x22ba1,43,43),(0x15a1e9,43,46),(0x711db,43,52),(0x17b7fe,43,53),(0x142ed3,43,54),(0x2e990,43,55),(32416,43,57),(0x7bf38,44,48),(0x109d9b,44,56),(0x3a60e,44,60),(0xae0e8,46,47),(0x9e824,46,48),(2785,46,50),(0x86b87,46,54),(0x5aca5,46,55),(0x4ea78,46,58),(0x149c3c,47,53),(0x922b7,47,54),(0x770c7,47,57),(0x19fbcf,48,52),(0x1c491,48,53),(0x233d9,48,55),(0xa2456,48,57),(0x424c7,50,52),(0x121d71,50,56),(80099,50,59),(0x88420,52,52),(0x140381,52,54),(0x3a9d9,52,58),(53752,53,54),(0x3dab5,53,55),(0x11895a,53,60),(0x1ad8d9,54,58),(0xd0ad1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7343,![0,4,-3,0,3,-2,-3,3,3,2,-2,-2,-4]),(86612,![1,-4,-2,-1,2,2,1,2,-1,0,-1,-1,-1]),(1269,![17,16,-14,-12,9,-4,-23,22,24,20,-20,-2,-40]),(356,![7,-40,-17,-12,1,34,39,-33,15,24,-11,-35,-20]),(44,![40,-19,-34,21,14,3,22,37,-30,-35,10,0,-14]),(499,![6,-9,-5,34,4,3,-21,3,-18,40,4,-10,12])]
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
theorem conclusion : AffineWireTree.Solves t4534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4534

namespace W113Vega13.C00.N4535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x129dfba7ceacef7a4b80,0x110101010021,[.raw 2 0x35dddfd 12 0x13c01380130020408013902]⟩,⟨2,0x14a4eb8fa1a86a15b574,0x110101011002,[.raw 2 0x35ddd7f 25 0x13802143c0537053605320530052b021a04180215020e1915]⟩,⟨2,0x2d60a3680cbcf2fa45ba,0x110201011001,[.raw 2 0x35fdd7d 27 0x13802693c018230012a0a1b0a1a0a193e180a140a130a1001b415]⟩,⟨2,0x14e3e337d4bb73d0228c,0x110102011001,[.raw 2 0x35dfd7d 23 0x138020537053605320530142e0220021a0418020e1413]⟩,⟨2,0x3e7715b8ccb6a082efcc,0x110201000110,[.raw 2 0x35fdfd7 26 0x130025a3c4138193603280a1f141d141a2e180a170a1001a515]⟩,⟨2,0xabf965dafc7b919d3e8e,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053c053b053a05350531052e0f2c0210060e020d2315]⟩,⟨2,0x4222e19084b411b83de8,0x110201000011,[.raw 2 0x35fdff5 26 0x13c0138013006012a01290128012701261421141a461801af11]⟩,⟨2,0x7b7709466d7699db8a2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x37c8536f8f1b8af40ae0,0x1211011000011,[.raw 2 0x1d75ff5 25 0x53c053b053a05350531052e0f2c0210060e020d2315012b02]⟩,⟨2,0x1be5681699f92fcb74aa,0x110101000021,[.raw 2 0x35ddffd 12 0x13c01380130060139020404]⟩,⟨2,0xdf3de81aa0d1a11c898,0x100200111100,[.raw 2 0x37ff55f 29 0x12b02193c233b143a05340a3319300a24081d061b04190a1802173219]⟩,⟨2,0x2cee3cca06821286fe2c,0x1001210111001,[.raw 2 0x1f7757d 26 0x5a3c4138193603280a1f141d141a2e180a170a1001a515013002]⟩,⟨2,0x1a6afbe5544b00507b7e,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13402053c0a3705350531052e0a2b0a23022104190213020d0a0c1419]⟩,⟨2,0x1b706ce5cab451476630,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53c053b053a32380534372e02290a23021d141616157317012b02]⟩,⟨2,0x19dfe3ae06d174c05634,0x1001010100112,[.raw 2 0x1f777d7 25 0x143c0537053605320530052b021a04180215020e1915013802]⟩,⟨2,0x38c8e215b89f22d973a8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x7a99dcbe11f7d0a10c,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c020404012d02]⟩,⟨2,0x490ba9ceef20286cfa2,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa3c05370532052f021d021802160215020f0f130138012e012b06]⟩,⟨2,0x148c4209f58edc3db42a,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x5219e71d89bb9e7089c,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xa95fdff681ac046aaba,0x1001010200111,[.raw 2 0x1f77fd5 48 0x143c0537053605320530052b021a04180215020e19152d380a3514340a2f232e052d142b1e230620061d0210060d3719]⟩,⟨2,0x921926d9d7569698ca4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x3fbb26d08fe87d15e18,0x101011200011,[.raw 2 0x3775ff5 27 0xf3c05370a320f2e142c192b021f021c0219021702121e17012f02]⟩,⟨2,0x7428dae114aee6caa3c,0x1101001210011,[.raw 2 0x177ddf5 29 0x53c0a3705350531052e0a2b0a23022104190213020d0a0c1419013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4535.length) := [(0x3c1badefb592a780c598,13,13),(0x3b4d754f085e519946c,13,14),(0x56f33284972b79b03d48,13,24),(0xd331268104fcc87a6374,13,31),(0xc372618d4b5d24982,13,49),(0xc9474828362e0be9d9fa,13,53),(0xe292a2b1052d66b4bde4,13,59),(0x26839f0de286a3fb2f6c,14,14),(0xaab4f2d6b80c4fd3ae4,14,16),(0xd2d0225b0db9999fedc8,14,60),(0x15db2b4b75368500783a,15,54),(0x1e9def6041605c2a5c88,15,57),(0x10ee9c8282811f57ccf4,16,26),(0x38e30c4ad9511a680954,16,45),(0x10ba079a8cfe8b1422f0,16,47),(0x83c328f96f98e5fb7dc,16,57),(0x114c3f2aed36e159fab6,17,43),(0x10ba079a8cfe8b1422f0,19,58),(0x3cae29be82f427bfee3a,21,52),(0xcd1a2c962cf754f0de94,22,50),(0x1fdf9f7fcc4401357c14,22,52),(0xa053860308a9bf8b07ec,23,35),(0x5a2222fa31b507cacb28,23,47),(0xa92c86c22734380fe0c6,23,55),(0x1a6d78d540ab1163b8f2,23,58),(0x3d640a8cf866672a458,24,38),(0x94a28ce722cd7163a52,24,39),(0x1e19f57a82a43cf343f8,24,40),(0x2678269217b32fa15fc,24,41),(0x102a4352a8b7353a8ad82,24,46),(0x3db70e2c1be50d0cbfe2,24,53),(0x22eb478754561e8b2798,24,60),(0x68e768cdb71d615f9e4,25,29),(0x7a65c4ec6877bfd5acd8,25,35),(0x4bb142248a70c2e84894,25,46),(0x115b21a1b114bddc9f774,25,60),(0xab9b63cb2f6c33430bbc,26,53),(0x6ac13013abf2f04322d2,26,60),(0x24edf3647a9ab22a1d4,27,48),(0x19351eedf6b0de647118e,29,46),(0x655bbd72a5020f6adc02,29,48),(0x28c035245835b1181e3e,29,50),(0x1ab87d17a596a24b5cbc,30,47),(0x7d3733ec2977633b6b8,31,55),(0x12f0ca410a80baf08ca6,31,56),(0x414feb36bd4b60fb6fdc,32,32),(0xfe95b49fe0701ce4bd52,32,43),(0x10e5c880f503ede7c5608,32,46),(0x7bee9fc9acdd042b086a,33,48),(0x721fa474204a7a8b4ae,38,48),(0x35054dbfbb4513253243,38,60),(0x38404aa3fad536ba8f2,39,47),(0x14a2dd6a0d78c4457e84,39,48),(0x13f7f9b9f4e68752ba49,39,57),(0x27638f665117b0ae896,39,59),(0x2fb4828e621e0210d7a,40,47),(0xaa8abcef3576c13d19a,40,48),(0x7cb6a93972489db3939,40,50),(0x10208506fb1593d4ea3,40,54),(0x5c92a0fd89f8362fab2,40,55),(0x3ad9f93b9b203f64c4d3,40,56),(0xd4925cd19faa8e6f5fe,41,55),(0x1560b752d6dc82bcd486,41,56),(0x4de40fac6f14b26a63e,41,58),(0x32e3d4d681db92caba,42,58),(0x91775ed4b2a0c1a4000f,45,45),(0x1ba6e9b0354153708cc12,52,52),(0x99c22bdd0bb410b7c7e6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4535

namespace W113Vega13.C00.N4536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x36b3f17414ea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20d5275ed4ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2bfa988dd862,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,0x9497511a23e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x31902190c40,0x110102011001,[.raw 2 0x35dfd7d 21 0x13802053a053605300a2e022002190218040e0f11]⟩,⟨2,0xc794bd57eec,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x7a129e2d3fc,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x83176f73d12,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4536.length) := [(0xa2c20491e588,0,24),(0x91c22b181b494,4,36),(0x33c6eb17af0f8,4,53),(0x67137bdff70,12,14),(0x26bf32a44e040,12,49),(0x818a11a13a8,13,31),(0x22d0d795fb58,13,36),(0x43b46937a94,13,49),(0x1eda1436800,13,53),(0xbd405b8928e,13,57),(0x28c71f74fd6,13,58),(0x76788ad2ea0,14,47),(0x802e4a6372ea,15,58),(0x41bcb3bf2b9a,16,58),(0x74cab710a030,18,43),(0x1918251a0ff8,18,47),(0x1025cde57d8c,22,24),(0x12e30dce600,22,43),(0xc365471bd80,22,48),(0x12f3949b5b4,23,29),(0x213f7b112598,24,34),(0x67b3879d5074,24,36),(0xcb3d9ab8121e,24,44),(0xa4e3acae9b26,24,46),(0x2d26b55441b6,24,52),(0x6483a3b4153c,24,53),(0xe131a7bf244,25,29),(0x8a4480d94e60,25,46),(0xa5259c29556,25,52),(0x27af3b3b83d4,25,54),(0x7ac7765c1120,25,56),(0x264b2ddc381a,27,56),(0x1647dfd2266a,29,43),(0x5bbe485ae1c,29,44),(0x5b1170fd75a0,29,46),(0x234434bb0f8,29,50),(0x1c9c28d48dda,29,54),(0x250b5b5586ca,29,55),(0x4882cfa880d2,29,56),(0xb088c177c248,29,58),(0x1ccb2bb56374,31,48),(0x4b3a24e234e4,31,56),(0x106b2d3217e0,32,46),(0x4d0ffab2256c,32,52),(0x4acee5dfe892,32,54),(0x518d3f1c532c,32,56),(0x173dcdc14b8f0,35,54),(0x49d490b5783c,36,43),(0x224cf3551628,36,50),(0x4cccf62defd,39,48),(0x54f6a4fe231,40,55),(0x6ef2a708010,40,56),(0x785d07d054a,41,56),(0x93c7cf1e80b,42,48),(0x243c105ca01,42,54),(0x1aab4e7e28,42,55),(0x22b9cd990c60,43,44),(0x159ab421f43f0,43,46),(0x32fa02153bd,43,52),(0xbee66da14371,43,54),(0x20c2bf457886,43,58),(0x9bbc0aa44707,44,56),(0x10530cfae689c,46,47),(0x4c9da300d687,46,52),(0x56f5ee152ca6,46,55),(0x1b5ffcf7ec71,46,58),(0x11f110f6708a,47,49),(0x12fc8c0566e45,47,53),(0x9cede8324493,47,54),(0x11a7bc200074,47,57),(0x14433997ba22,48,48),(0xb32080491c82,48,52),(0x87afc4b1f48f,48,53),(0x389da6d7d76f,49,57),(0x2516d0aaa10c,50,56),(0x50ad6db79876,52,52),(0x127afb1981852,52,54),(0x96ebe6e362,53,58),(0x243da68f62a6,54,54),(0x33ae4666385c,54,55),(0xcdb372b1b18,55,55),(0xa86ced977360,57,57),(0x34455bf8e8df,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4536

namespace W113Vega13.C00.N4541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b37f91b7128b992b5e1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31572cf92942b08e4d518,0x10110201100,[.raw 2 0x3dd7f5f 25 0x134020a3b053605350530052b2823021d04190813060d2815]⟩,⟨2,0x2474a07e8256f8d413e74,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xabbe2a13e80027eeafa8,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x11354409032fc31c5b9b4,0x110100201100,[.raw 2 0x35dff5f 24 0x13c022204012a01290128012701261421141a461901af11]⟩,⟨2,0x70ab41eb9badd3f83b8,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310a2e052c0a22021d0219021604151413]⟩,⟨2,0x23f9d3ff63c947e60de8,0x110102001100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x2e33fbe2a7c91d9237848,0x110101001200,[.raw 2 0x35ddf7f 30 0x13c021e39233823362332012a46220e1d241a0e190e18020e0c0d018219]⟩,⟨2,0x363506a965638194f4370,0x1001010100210,[.raw 2 0x1f777f7 25 0x138020f3c0a3905340a31052c052b021d061a021914001415]⟩,⟨2,0xd7d8bc5f39b987f0ba5e,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340a31052b0a241423021f021d041c02191413013802]⟩,⟨2,0xa106452e0bfa9d203f18,0x110101010200,[.raw 2 0x35dddff 10 0x1390201380203020006]⟩,⟨2,0x17c4fefeaac90df5db3c6,0x110101010201,[.raw 2 0x35dddfd 10 0x1390200040138020304]⟩,⟨2,0x105853f4f78f5f3fdb4fc,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x7dd9db97cf12d3e32de4,0x1001100111201,[.raw 2 0x1f5f57d 17 0x5370a36021d0418021602120f0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4541.length) := [(0x40582b88e95d77ba53a78,3,13),(0xbefb1f94d314014a2fb38,3,15),(0x1e048871952184ed32d94,3,24),(0x35b4c0c9a54881f120b2c,3,29),(0x39c1802717891c803a04,4,40),(0x46c519ba322d135ad4fb8,13,31),(0xfbebe784b061a764e390,13,44),(0x104b30d99c8a82cdb5400,13,49),(0x3eecc29cd389e90686da8,13,53),(0x10e678dfd30ff66684218,14,22),(0x1e58b85f2d0680a9bd4c8,16,24),(0x242f3e000755a8a16cf0,16,26),(0x1dfac0501400590405678,16,54),(0x2352063bcfc567dfa766e,16,56),(0x9f1b92c0b3a529d5b069c,18,43),(0x38a49527f0d1149d5aab0,18,54),(0x4cde464bdedfe5406ef8,20,29),(0x7d1eb6149fad41fe46a34,20,53),(0x3044f76ee04ee905c9f88,21,36),(0x4416416c4df871f412368,21,54),(0x8586ad72f0380ff83cebc,21,60),(0x202b2258bc9569e90b360,22,22),(0x27a4cb564623cf5172880,22,24),(0x91ec6358813229388a60,22,31),(0x92518d42c46a697da3b0,22,51),(0x31571aa25dfa6f94fcb38,22,52),(0x5110363589f93348b0b0,22,60),(0x13e8976f1754887204418,23,29),(0x25bf0c7088e3e967c4fb0,24,29),(0xe94fa15deacf27412bf38,24,34),(0x602f65b8c81efa6139760,24,35),(0xbd4d5b2c182ae22974410,24,46),(0x8285cb6d7e7085056094,24,52),(0xbfde94dbdfdc96039198,25,25),(0x5f18895994a2e10accd4,25,40),(0x2dabfb90c1d19141b30f8,25,46),(0x1d962c18dfe31d8fb7738,25,53),(0x5b69e58b99c9f355ec274,25,54),(0x17fac833576081a7f1a30,26,31),(0x1338b4caf13d96f821d994,26,36),(0x19e8d4bc9be919bdee92c,26,44),(0xad98384e264fde5acb644,26,53),(0x1e91c4d095eea1c1e9b88,28,43),(0xa6fb0eacd7f949dfb0c4,28,60),(0x2814e059020af99467a60,29,29),(0x227351ef4b1a97911a088,29,31),(0xefe1f3533c357365d968,29,44),(0x86742c9a1f84cd6dbd074,29,46),(0x3f484aa4b4b11e614f248,29,52),(0x568aac35892149602cb70,30,60),(0xc862814e964ba6f8c6d0,31,58),(0x1ade1f33985b21e28f1ae0,32,36),(0x205afdcc3d9b47449d220,32,43),(0x52ea59da5533bb77142e4,32,54),(0x10d9eef28c2f2ece408948,33,36),(0x56553e9fa8fc220aaeb68,33,52),(0x57eaf2e64a9f4b3b9248c,33,53),(0x8ce2758f9df0bccc4754,35,40),(0xa314f9b31a2a4efcf7d4,36,38),(0x19b9f6a7f634033442aa,36,39),(0x4e7effcf5ec121e9e5e8,38,53),(0xf00da0508cac02602d3a,39,60),(0x3b10c79e74b81223092,40,40),(0x52b898709a84831d6fc6,40,52),(0x105969b62cd853ddf958c,40,57),(0x59744e15897487828a78,40,60),(0x32d179d3757bad37fb4a,41,60),(0x55e95d8647b2088b3632,42,43),(0x6f8453e63c298aa62f34,42,54),(0x433d3f254f141b86e9ef,42,56),(0x491d54b92551f6b8e142,42,60),(0x4ac3c4c5daaebdd5e5064,44,44),(0x6970b65710a8b7e5be170,46,46),(0x7baf094099162d9e768fa,46,57),(0x9829f94d8fa2b7460db72,49,49),(0xbe05cfe15ea74ad13d8c8,52,52),(0x74daf78aaf8aa1cf5271,56,56),(0x387f6dcce6ee1c8873b6,56,59)]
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
theorem conclusion : AffineWireTree.Solves t4541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4541

namespace W113Vega13.C00.N4542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42ec87b5fa28f0f8090,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xff706532fd1c46ad10,0x110101011201,[.raw 2 0x35ddd7d 10 0x1390203020006013802]⟩,⟨2,0x2c95394b6573d3b6344,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013c020304]⟩,⟨2,0x25de4a6e9675d1f0be4,0x10110201100,[.raw 2 0x3dd7f5f 25 0x134020a3b053605350530052b2823021d04190813060d2815]⟩,⟨2,0x15460a5a9df12ccb8a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ae478af50184a0f018,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013c02]⟩,⟨2,0x1929d4328dfe09a2f4,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340a31052b0a241423021f021d041c02191413013802]⟩,⟨2,0x1d3a10d53f44abc9b1c,0x1001010100210,[.raw 2 0x1f777f7 10 0x1380201390203020006]⟩,⟨2,0x120ade2b45b24c786a0,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1380205340a31052b0a241423021f021d041c02191413]⟩,⟨2,0x9d196b543393b73dc0,0x1101001010211,[.raw 2 0x177ddf5 10 0x13c013b013906013402]⟩,⟨2,0x10c5de6e6745b38858,0x1001100111201,[.raw 2 0x1f5f57d 17 0x5370a36021d0418021602120f0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4542.length) := [(0x16ff52c545254326df28,3,13),(0x6483ee0b2b571567218,3,26),(0x2a20294164e133c5ed0,3,31),(0x1801ef4d3533babfa80,3,40),(0x2543cf820708cd329f0,13,58),(0x815a729c97f6f30ee8,15,49),(0x2705485116e03394e90,16,59),(0x2a03159df5ccd302924,18,54),(0x35b70a7aa468ac06eac,22,49),(0x51c5337eeeb47e5a2a4,22,51),(0x35d4b654001a1a5cbf4,22,56),(0xa053dbffa4a77fc40a4,22,58),(0x66786c3f6876567628,23,29),(0x37a80c6ca729b2af3bc,23,46),(0x1e207de8cff40b19e0c8,24,34),(0x706cf9d9211422f7d5c,24,44),(0x2e1ff4f7845ad65ff9c,24,45),(0x1c2a7770fac4d2ffef4,24,46),(0x205299944f5bcb5041c,24,48),(0x1b80073aa29bf5c9c14,24,52),(0x5438cec64d5ccefca90,24,53),(0x2e8807a44d24f81d76e,24,59),(0x30f6e40d84c36456dc,25,40),(0x3c16faf50997ebea90,25,43),(0x1603c2377484f32dec4,25,46),(0x23f5349010e95891f0c,25,49),(0x8fdeccf920bd3a4658,26,34),(0x73b9d94fde2b2316ee4,26,49),(0xd5afbebd9c70aff776,27,59),(0x46ea5d52161a9324c,28,40),(0x26fc664307c8d1fa038,29,29),(0x1351ac9c6e7e5bff98,29,40),(0x40698caa11078b4cf48,29,44),(0xf2951eb0fa47b22e94,29,46),(0xcb4e9f87a575c20c3b8,29,52),(0x70e642b606adf59433c,29,59),(0x67c62c77595001ddfdc,31,43),(0xd7e3f9d7e774bb8a20,31,44),(0x45872c807adfb3b9e9c,31,49),(0x2b093b946aad4772840,31,59),(0x100b5bfa7be9907e6208,32,36),(0x57b26c3a49759783fc,32,49),(0x7e18f45a2bf9bc5aa24,32,53),(0x37a49b89f5faa151688,33,36),(0x2fafd9446447e5124164,34,54),(0x7d48e4efcb97363938,35,40),(0x180bdc041b9081ca0680,35,43),(0x186bb2271e95f8dbe96c,35,54),(0x2e907e158862b13ab80,36,55),(0x4bbfbef256c5bea46054,36,57),(0xee6de6695f640bc28,40,43),(0x652a091f103970804a,40,49),(0x11cde2e2992fc05fea,40,52),(0x67107664ceee3389f4,40,54),(0x14ea0517bdd212aec14,40,57),(0x2d4dba24df4aca7084,42,54),(0x19a45a14341caa783256,43,44),(0xb864f9e2a8e95aa3e08,43,46),(0x38d7685c98dece6ca82,43,50),(0x6cb5bf4d6665dcadd5e,43,60),(0x1a7ac102f9bfedd243e4,44,44),(0x74e3464449e10dded26,45,52),(0x81f8a5ccc8af72f2a44,45,53),(0x1a593151a16b500c9ce,46,46),(0x1abe24d2f436d734f9e,46,53),(0x13b9a017f57de680d84,46,54),(0xd0e0a9ebc973a026a0,46,57),(0xa2fcdd7d23f4266f476,47,53),(0x7f11bca055f813c6d6e,48,48),(0xc295f685dba182737ce,48,52),(0xe571b420cdadac2ea05,48,59),(0xb56f7a2ca99c7c7a358,49,52),(0x241a2132d2a28373037c,52,52),(0x134f216cb8b4eb96953a,52,59),(0x4fe501dd1670de6238,53,56),(0x554c1bd47a986462fb2,53,58),(0xa33a82c489182d0843c,53,59),(0xb414e894c39ad0040e,54,54),(0xf97c9ff4e2be0c306cf,54,59),(0xa99195552c55682868,56,56),(0x88d09d63473321c8320,58,60)]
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
theorem conclusion : AffineWireTree.Solves t4542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4542

namespace W113Vega13.C00.N4544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa1c44453dadeb499513a,0x110010001121,[.raw 2 0x35f7f5d 23 0x13c02053605350530052f0f2e0221041d021902180f13]⟩,⟨2,0xe73c72e61a06bf7fb054,0x110010001211,[.raw 2 0x35f7f75 23 0x13c0219390f371436052f1e2e041d0a18021504122313]⟩,⟨2,0xcb6909906e9ec255b0c4,0x210010001111,[.raw 2 0x3df7f55 21 0x13c02053b0f3905380a350a2e02130612020e1911]⟩,⟨2,0x58ddb63395c57a2cfe52,0x110020001111,[.raw 2 0x35fff55 28 0x13c0201e13901fa2e012a052904286424141d1e196e183c1703db15]⟩,⟨2,0x15b0b3450051043422220,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3c053b0f3a0f360f31052f0f2e0a2b1424041910182d17012c02]⟩,⟨2,0xe03aae91d01f4e771886,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d409ad6ec3bc758f6c,0x110101011200,[.raw 2 0x35ddd7f 10 0x1390203040138020004]⟩,⟨2,0xae1f56ed09304b47b5a8,0x1001010101120,[.raw 2 0x1f7775f 25 0x1380203040a3c053b05360a310a30052e052b061d04191413]⟩,⟨2,0x42ff3cbbba11a5b0b3ae,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13402053c0a370a3505310530052b0a23081902130a0c1415]⟩,⟨2,0xac3121a37f0187133c88,0x1001010100210,[.raw 2 0x1f777f7 23 0x138020f3c19390a370a3605310221021c061714032313]⟩,⟨2,0xc467af77247c7ad4bb42,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3c053b05360a310f2e052b0421061d14031413013802]⟩,⟨2,0x2a7ba92f58a7cafa017e,0x110101211001,[.raw 2 0x35ddd7d 21 0x53b05310a2414230221021f041c02121411013802]⟩,⟨2,0xc4cf4106e697ffcd79b8,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b020a3c1e3b41315a2e192c012a1e2414230c1d0a1c0c1920161a1501af1b]⟩,⟨2,0x39738cb573d1a1f95152,0x111001000211,[.raw 2 0x357dff5 27 0x137020f3c053b0f3a0f360f31052f0f2e0a2b1424041910182d17]⟩,⟨2,0x8408dca4242bef7e093a,0x110101010021,[.raw 2 0x35dddfd 25 0xa3c053b05360a310a30052e052b061d041914130138020304]⟩,⟨2,0x3284e454f1c745691ed4,0x10010201111,[.raw 2 0x3df7f55 31 0x13c013b01370136012e02030c053b0f3905380a350a2e02130612020e1911]⟩,⟨2,0x5e75d2033e3018ba7fe,0x110102010100,[.raw 2 0x35dfddf 10 0x13902012e0203020006]⟩,⟨2,0xbd86aad17c04786d588,0x201010100110,[.raw 2 0x3f777d7 10 0x138012c012b06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4544.length) := [(0x1af42280496ebac9cacea,3,38),(0x9a2b8f3814a96e802014,3,40),(0x7c66ee5881432baf0694,13,23),(0xf2168f1c10a385a3e718,13,29),(0x9e436e84faa914afe0,13,31),(0x33d63853b3f4530e8982e,13,49),(0x2b35b9292772d95680ff4,14,46),(0x1dd3714a8418b862e01d2,14,60),(0x2c5856e21cc8355110b2,15,60),(0x9bea7d38d3cbc87e03c,16,24),(0x569c2ecfd23578d7fa8e,16,47),(0xa6bdbfa9a1ff11a8d1a,16,60),(0x2190821b87a9d06ad966e,17,53),(0x1370c9d427448db40c524,19,43),(0x1e93fa7d446cdf92e248,20,24),(0xd018b9846e93705895aa,20,59),(0x463842ed541fb4cda2996,21,46),(0xa397f47ace988b45e2e4,22,31),(0x20db0059ef3af806e0a,22,40),(0x11c6c4a503d9d7c0ae364,22,52),(0x427bad2c7c76e6c4b4ba,22,58),(0x30825d524fbab1e815b42,22,60),(0x2fae63ba03424e2e1064,23,25),(0x6b9a0f0f7ef36d384c40,23,49),(0x411cd3d28b2367321b9c6,23,59),(0x2d9b24f9ee43f003ef44,24,29),(0x9adb1cd39a13da2d8fe,24,39),(0xc59a3c671aa35b8e4e8,24,41),(0x24bd2837b48304feef566,24,45),(0x3edccde6cd2698a81825e,24,46),(0x104fc7c2240331cb84d92,24,47),(0x145dfc039a7684e0a1d78,24,59),(0x1b4f98b5d9e9be4899b0,25,49),(0x8fa80a44e4e0226340c0,26,36),(0x106253c0007f2efb63d8c,26,46),(0x1107ba96cc5fb22f2a9c8,26,49),(0xc25d3c229271d2296a3a,26,53),(0x10ec8b124fe47d5479b8,27,45),(0x5d99c5f75d216956a468,27,46),(0x569c2ecfd23578d7fa8e,27,59),(0x67f30f3ec30e6f76b648,29,29),(0xb364a046f600354f9e8,29,41),(0x1da72ff37f8ce76a3d662,29,46),(0x1d549d5ebdb9611f901c2,29,48),(0xc6e7842bbf12576ce0a8,30,57),(0x11b95309e46e0b59cbb0e,31,58),(0x44eb158837d45f2512c6,31,59),(0xcc8e4f320ec854053cca,32,43),(0xc0532381fa5f106279b0,32,54),(0xdf9e404843f647b6bf3d0,33,36),(0x1b1a18e4f54b295ea4d8,33,58),(0x8bcb59347777a17ad44,35,42),(0x886967c13b3cf481ff24,38,45),(0x3c8ebaa1c3cabdc09c66,38,46),(0x2232de1901e8617f6411,38,49),(0x879f55f93615bc364272,38,54),(0x23b182cacae2dc6c7477,38,59),(0xc19350c8046c53d09c6,38,60),(0x2bb836dcac27d7f6b60f,39,55),(0xa7b397c86085a90f91f,39,56),(0x31222b06bb6ba19164c6,39,57),(0x23a2e4f78432ba0cf38c,40,52),(0x57f3b7b39f4d653729af,40,55),(0x3853d4bc2ec86902508,40,59),(0x1db85adf6c5421ab7d35,40,60),(0x76b44d05995509db1030,41,54),(0x15dc60862b20c36e5f1d,41,57),(0x246e2414fcd0f1179bb8,41,59),(0x297b23817fc7bbcc2558,42,46),(0x46ff874737d06f22a1c3,42,47),(0x6542db481adce13b43a5,42,55),(0x73bb7434fc77fe016995,43,43),(0xd37fba9e93816deb1a02,43,53),(0xfa56b44c12d1089221ae,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4544

namespace W113Vega13.C00.N4545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,822,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x494ba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x269a7,0x110101011201,[.raw 2 0x35ddd7d 10 0x1390203020006013802]⟩,⟨2,0x25405,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304013202]⟩,⟨2,87778,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13802053b05310a2414230221021f041c02121411]⟩,⟨2,0x2eb95,0x1001010100210,[.raw 2 0x1f777f7 10 0x1380201390203020006]⟩,⟨2,0x1aa2d,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4545.length) := [(6433,0,0),(14006,0,1),(13213,0,2),(13877,0,3),(14680,0,4),(13990,0,5),(14307,0,6),(13380,0,7),(13462,0,8),(13905,0,9),(13637,0,10),(14001,0,11),(14888,0,12),(0x7001b,0,58),(6845,1,1),(13521,1,2),(13852,1,3),(13908,1,4),(14139,1,5),(14325,1,6),(14088,1,7),(13949,1,8),(13995,1,9),(13403,1,10),(13693,1,11),(13270,1,12),(6360,2,2),(13869,2,3),(14667,2,4),(14492,2,5),(15053,2,6),(13597,2,7),(13627,2,8),(14054,2,9),(13036,2,10),(13764,2,11),(13905,2,12),(6939,3,3),(13873,3,4),(13873,3,5),(13879,3,6),(13897,3,7),(13872,3,8),(13872,3,9),(13879,3,10),(13882,3,11),(13882,3,12),(0x7b295,3,13),(0x8f481,3,20),(0x84351,3,24),(85668,3,29),(0x4106b,3,31),(0x6d9e6f,3,36),(74912,3,40),(0x183e83,3,44),(18226,3,46),(0x2128aa,3,48),(0x3776dc,3,49),(0x5e1559,3,53),(0xa4e8d,3,59),(6660,4,4),(13474,4,5),(13128,4,6),(14122,4,7),(14193,4,8),(13681,4,9),(14417,4,10),(13977,4,11),(13458,4,12),(6767,5,5),(13242,5,6),(13935,5,7),(13891,5,8),(13819,5,9),(14366,5,10),(13927,5,11),(14198,5,12),(6335,6,6),(14002,6,7),(14015,6,8),(13686,6,9),(14784,6,10),(13996,6,11),(14180,6,12),(6903,7,7),(13698,7,8),(13965,7,9),(13695,7,10),(13833,7,11),(14330,7,12),(6855,8,8),(13883,8,9),(13797,8,10),(13930,8,11),(14311,8,12),(6949,9,9),(13961,9,10),(13827,9,11),(13889,9,12),(6637,10,10),(13826,10,11),(13587,10,12),(6964,11,11),(13695,11,12),(0x90890,11,43),(6183,12,12),(3807,13,43),(0x4642b,14,43),(84497,18,35),(0x6fd7a,18,59),(66930,22,52),(86680,23,59),(0x1256f9,24,34),(0x105231,24,35),(0xc5ca2,24,36),(3691,24,45),(17414,24,46),(3882,24,49),(0x4c0a7,24,58),(0x9f331,25,49),(64201,25,52),(0x34fed,26,36),(0x3a898,26,49),(16457,26,52),(9276,29,40),(85938,29,43),(0x19695,29,44),(36422,29,59),(0x16d11e,35,49),(0x1ce48,35,52),(0x8f7c8,35,53),(0x27abe6,35,54),(0xd6dc8,36,54),(0x271662,36,55),(0x4784dc,36,57),(0x149dd4,36,59),(13909,40,55),(0x215df,43,43),(0xbe61f,43,48),(0xfe6b7,43,49),(0x6afbb,43,53),(0xf7a26,43,54),(0xbfd36,43,55),(0xa83bc,44,44),(22986,44,55),(0x1f2b13,44,57),(0x24441,44,58),(0x80645,44,59),(0x4f61d,45,59),(0x89e49,46,47),(0xe5a23,46,53),(0x17579a,46,54),(0x6ad13,46,55),(0xaec6e,46,57),(0x61e0c,47,53),(0x485cf,48,54),(0x774e5,49,49),(0x23ad28,49,54),(0xeb871,49,57),(0x5026e,49,58),(91605,49,59),(0x1b1f82,52,54),(72268,52,56),(0x14c763,52,58),(0xd24c4,52,59),(0xc2d93,53,54),(0xc056b,53,56),(0xa084e,53,59),(0xd0935,53,60),(0x33063,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(618,![23,36,-14,0,35,-32,-30,40,13,-16,-21,7,-14]),(838,![19,-21,-15,0,1,15,23,8,9,2,-18,-5,-40]),(0x2921d,![2,1,-2,0,2,-1,1,2,2,-1,-2,-1,-4]),(483,![36,5,40,0,-33,-17,-36,14,14,-6,25,1,-20]),(1774,![29,-40,-7,0,30,-5,6,-30,10,-17,19,28,-10])]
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
theorem conclusion : AffineWireTree.Solves t4545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4545

namespace W113Vega13.C00.N4546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x66f613805b6e3f14,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13a01390138020308012c02]⟩,⟨2,0x1e25d5b0ea835fb6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012b06012c02]⟩,⟨2,0xdcbc5afcd13c74e2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380131012c06]⟩,⟨2,0x343f11ec23cd1822,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310a2e052c0a22021d0219021604151413]⟩,⟨2,0x10cc21fc932cc9a9e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13002013a020704]⟩,⟨2,0x615909766fd32f84,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1380205340a31052b0a241423021f021d041c02191413]⟩,⟨2,0x27ff3b200891649c,0x1001010100210,[.raw 2 0x1f777f7 10 0x1380201390203020006]⟩,⟨2,0x4b09714bca3358f2,0x1001010101210,[.raw 2 0x1f77777 10 0x1380203040139020004]⟩,⟨2,0x40915cb729148962,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0139012e060132020304]⟩,⟨2,0x2c8abe27fb26af54,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c02013a01390138020308]⟩,⟨2,0x93b73a834cd80b52,0x112101010001,[.raw 2 0x35dddfd 12 0x13a0139012c060138020304]⟩,⟨2,0x1a2fb69f3d6eaa12,0x112101011001,[.raw 2 0x35ddd7d 12 0x13a0139012c020308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4546.length) := [(0x1ae65fe1066ec56c8,3,13),(0x471b4540b05fbc,3,15),(0x32fb92f364602b60,3,25),(0x10dc5cf83ca7111a,3,38),(0xa6e68d6af70c156,3,41),(0x2ac51f6a3cb6a570a,3,46),(0x1efd8403686b0e0fc,13,36),(0x3b6e943e86a828fd6,13,44),(0xf7b160a29a3c1490,13,49),(0x901b2f8d5af54458,14,34),(0xb97efddd20e9ea9c,14,49),(0x49fe933b398ea51c,14,54),(0xd2c94e2df1b24008,18,35),(0x1cc0cfbbce4c8010,19,43),(0x1084e2d7d8a384686,22,54),(0xdfb433f8ea6b98fa,23,43),(0x2d733ede3f566330,23,49),(0x198a166b4acfb85f8,24,36),(0x131a82225f689f800,24,46),(0x4863003493245a22,24,53),(0xdb39be6acf1ca16,25,40),(0x15db453097bfc633c,25,46),(0x53d0b153b51cd0ca,25,52),(0x18dcfde104d056960,26,36),(0x6ca7fa3ead10002c,26,43),(0x11a972c3a9ae58f72,26,53),(0x44d3a39c7712c6c0,27,49),(0xc986fd3c2c2bade8,27,52),(0x4bef1dd010c036fc,28,36),(0x8acdcb3b4dde9eda,28,43),(0x15030eaa2b4734f38,28,52),(0x599e4167451a7848,29,29),(0x50590dd9dd460564,29,36),(0x41763976be4eb8a,29,44),(0x1f6c2e36b4c666f7e,29,46),(0x864431ffd02814d8,29,49),(0xfab70987022bfa58,31,34),(0x375e933017f061a6,31,52),(0x1860e0995c2f57548,32,36),(0xb2bc94f0249264e,32,43),(0x5650cb6d855c7938,32,46),(0x17e5f7291f32de70,32,52),(0x17adf5416890705cc,33,36),(0x1310393979541e452,33,43),(0x4a575ed7faa60752,33,46),(0x211a01c80930b5eb2,33,49),(0x3e15470285cfb7d8a,34,54),(0x3022ef98c663f519a,34,55),(0xf7897d5642592b9bc,34,57),(0x38bdb53d754d07fc,35,45),(0x157a79902bfee6dfc,35,48),(0x48cc18403239c32f2,35,58),(0x11703b22812366,36,38),(0x121baba2f1580f28,36,40),(0xf82c363c99a9e04d6,36,57),(0x1f3770e8bf22c480,38,49),(0x1b1a099d017c26a,40,40),(0x22a9897fed10db2c,40,43),(0xe62952896f29cbb,40,49),(0x223edea1cf7e3316,40,52),(0x54e595ec4d111d9,40,54),(0x6ac6d470f7efbd2,40,57),(0x53e3d04451f28d67,40,58),(0x1d97a3ff96f00185,41,43),(0x22d5d937c217bf,42,58),(0x15214125e5399b404,43,43),(0xcb68d980775ad92a,44,50),(0x6941bd35b8fc8d1fa,44,57),(0xd3c89e1e89b9469,45,47),(0x2817258e75598c188,45,48),(0x38bd75a9a5959a79a,46,47),(0x1791e6d3e8200f363,46,57),(0x2cdfa68a7f4c27bc9,49,57),(0x161b31380b3e9a144,50,52),(0x1038661671b2aad1e,50,58),(0x15085d5df15543b60,51,54),(0xf31e4653e82ab97d,52,52),(0x3a5b9efb3cf4283b4,53,57),(0xad11541f7c0f24dc,54,54),(0x2488dd5f316511b09,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4546

namespace W113Vega13.C00.N4547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x31619,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012b06012c02]⟩,⟨2,0x1a859,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380131012c06]⟩,⟨2,37040,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310a2e052c0a22021d0219021604151413]⟩,⟨2,0x4c448,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020139020404]⟩,⟨2,0x1a7b1,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1380205340a31052c052b142414230221061c02191913]⟩,⟨2,26500,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13402053905380a3705350a3105300a2b0a2306190213020d1417]⟩,⟨2,5911,0x1001010111021,[.raw 2 0x1f7757d 8 0x139020404013002]⟩,⟨2,12535,0x110100211100,[.raw 2 0x35dfd5f 14 0x12f012c012b060136012e012c06]⟩,⟨2,0x2d793,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380131012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4547.length) := [(10604,0,0),(20817,0,1),(22081,0,2),(21129,0,3),(20318,0,4),(20841,0,5),(20477,0,6),(21311,0,7),(21672,0,8),(21581,0,9),(20387,0,10),(21585,0,11),(21194,0,12),(10288,1,1),(20678,1,2),(20516,1,3),(21929,1,4),(21936,1,5),(20882,1,6),(22048,1,7),(21029,1,8),(20286,1,9),(22046,1,10),(20202,1,11),(20093,1,12),(10821,2,2),(20585,2,3),(20638,2,4),(20057,2,5),(20913,2,6),(20980,2,7),(22212,2,8),(21657,2,9),(20460,2,10),(22246,2,11),(20647,2,12),(10189,3,3),(22196,3,4),(21501,3,5),(20919,3,6),(22084,3,7),(21124,3,8),(20369,3,9),(22242,3,10),(20354,3,11),(20201,3,12),(0xdf999,3,13),(0x191af3,3,35),(0x168e00,3,46),(0x100a39,3,47),(0x995c0,3,49),(0xe98f7,3,57),(10381,4,4),(21973,4,5),(21792,4,6),(20048,4,7),(20254,4,8),(21187,4,9),(20503,4,10),(20833,4,11),(21945,4,12),(10694,5,5),(21999,5,6),(20573,5,7),(20051,5,8),(20670,5,9),(21920,5,10),(20564,5,11),(21688,5,12),(10389,6,6),(22009,6,7),(20634,6,8),(20345,6,9),(22034,6,10),(20042,6,11),(20716,6,12),(0xb0a48,6,29),(0x4a50c,6,53),(0x197f70,6,57),(9638,7,7),(21130,7,8),(22161,7,9),(19570,7,10),(22302,7,11),(22195,7,12),(10857,8,8),(21873,8,9),(20479,8,10),(21947,8,11),(21607,8,12),(10585,9,9),(21426,9,10),(21284,9,11),(20514,9,12),(9934,10,10),(21236,10,11),(21825,10,12),(10630,11,11),(20587,11,12),(9895,12,12),(83602,13,13),(23985,14,14),(0x5c24d,14,48),(28835,24,29),(0x10ffab,24,34),(3522,24,40),(0x1dc87,24,44),(0x2c545,24,46),(0xa9087,24,48),(0x81724,24,49),(0x28d2b,24,51),(0x2c61b,24,52),(0x3d7e4,24,55),(0x12eeeb,24,57),(0x3bad8,25,47),(0x2b71a,29,32),(0x20936,29,48),(0x74970,29,50),(78408,31,55),(0x6a9cd,32,43),(0x39d9a,32,49),(0x45de1,32,52),(1106,33,40),(0xb992f,33,44),(31135,33,49),(0x4ad53,33,52),(0x4c2ef,33,53),(0x1fc7b,33,57),(0x1667fe,35,54),(0xd9758,36,47),(0x11c105,36,55),(2852,40,54),(0x3bbe7,43,46),(0xd38c2,43,48),(0x31db1,43,49),(0xb3813,43,52),(0x1175bc,43,54),(0x54f5a,43,55),(0xa7f8c,46,47),(0x1f475,47,47),(0x34c05,47,49),(0x35bc0,47,50),(0x85241,47,52),(0x91438,47,54),(0xe2f7c,47,57),(0xf4a9b,48,48),(0x9941f,48,52),(0x12cfa4,48,54),(0x771cb,48,55),(47151,49,49),(0x6c1cf,49,50),(0x8c4b4,49,52),(0xba1fb,49,54),(0x3ed42,49,55),(0x983b2,50,51),(0x112842,50,52),(0x1b4d6,50,53),(0x1e4713,50,57),(94815,52,54),(0x8e746,52,55),(0x41043,53,54),(66095,54,54),(0x50102,54,55),(0x1787fb,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(365,![15,-40,-14,-10,-24,19,39,-19,24,28,-19,-17,-27]),(294,![26,-13,39,-13,-21,-40,-22,13,27,21,-10,27,4]),(77,![10,-28,-7,-34,31,1,-15,40,13,-20,36,-16,-37]),(8065,![3,-2,2,-1,0,3,-1,-1,0,-2,-1,-3,4]),(1011,![19,2,36,-8,-4,-40,-17,21,0,9,22,5,23]),(0x1bd6c,![1,2,2,1,1,2,-2,-1,-4,-2,-2,1,2]),(850,![7,25,19,12,6,17,-18,-15,-40,-16,-18,7,21]),(29053,![0,0,3,-1,-2,0,1,-2,4,-4,-2,-1,2]),(780,![27,23,-25,-1,9,-35,34,-40,1,13,-5,29,10])]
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
theorem conclusion : AffineWireTree.Solves t4547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4547

namespace W113Vega13.C00.N4550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x398142912df5b0,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5393c371e361e321e3001260a1a0c185a11012c02]⟩,⟨2,0x32155765cfd3b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x206f3702014db8,0x1001010121100,[.raw 2 0x1f7775f 23 0x1390205380a370536053205310a300a23081d02191413]⟩,⟨2,0x8bb2daca1605dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a00619c44915c,0x110101000120,[.raw 2 0x35ddfdf 21 0x13002053805370535021d021a041902160a030f11]⟩,⟨2,0x4253380bffc4e2,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201390136012c06]⟩,⟨2,0x5733a0e5036c1a,0x110201000110,[.raw 2 0x35fdfd7 21 0x130020a370f360535142c021d0418021702161411]⟩,⟨2,0x1fd2d0478fe7e8,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360130012c060137020904]⟩,⟨2,0x4cac8aa821d40,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020137020904]⟩,⟨2,0x6201ec18a30c58,0x110010001121,[.raw 2 0x35f7f5d 23 0x13802053605350530052f0f2e0221041d021902180f13]⟩,⟨2,0x1eacd30be09ac4,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310a2e052c0a22021d0219021604151413]⟩,⟨2,0xb13ee6bfa6bbc,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4550.length) := [(0x47915b0697f268,3,40),(0x1c52453af58d74,3,41),(0x7ac9117fa3fec,3,42),(0x12fa3b7a4590e0e,3,56),(0x310ab54ada899c,9,40),(0x2ad97f23216aa0,13,22),(0x692ecbde1657a,13,29),(0xa2bdb4a1f39b3c,13,46),(0x37bce1c1562204,13,49),(0x175648639d9710,14,22),(0x134ae0c493c038c,14,52),(0x11eeaa7253b4134,14,53),(0xf2de00f1f2020,15,29),(0x23f112b25ccb72,16,29),(0x255f6facc5c6172,17,48),(0x9664044a48f50,17,53),(0x293ebe855c1768,18,43),(0x547d4091f87778,18,48),(0xce1ffc69848952,20,48),(0x624125c5be5b84,21,52),(0x52a0be97574a74,21,53),(0x1c5e4ad5bb86c0,22,29),(0x12a54eef05d398,22,32),(0x1455a93f9f6d5a0,22,35),(0x10738ae0c7e630,22,47),(0x112545bcf90f73a,22,48),(0x55034e5a124aac,22,50),(0x272baf09acf908,22,56),(0x1fc9fb2d3b76a00,22,57),(0x6d2050b3496d94,23,52),(0x18420c6c6e6af40,24,52),(0xec00ddd2ba5048,25,46),(0x1a7fd760eb68764,25,47),(0x44db5ee4b079e0,25,49),(0x2b9715f5965202,28,29),(0x3318fcb5284a30,28,48),(0x570ddb5bf3244c,28,52),(0xd689ff78396cd6,29,32),(0x90358e889ba2f,29,41),(0x51747c2a7d08,29,42),(0x4de340492a081d,29,43),(0x6b6731c2133677,29,53),(0x18c14e08b0cdb,29,56),(0x2a6b4eab1d9fb8,32,34),(0x20845fcc5d72050,32,46),(0x17c3132951030d0,32,52),(0x18f6ff0db76b390,32,53),(0x6f15616ae3998c,32,54),(0x200ba2d49be45a0,32,55),(0x9d0273b92e6914,32,56),(0x23214105dc95f08,33,35),(0x2def9ec4f2aa50,33,46),(0xa9f64919deee5c,33,49),(0x3427256c36ba5a4,34,54),(0x13442bc796e6c90,35,35),(0x3ea60cb73ed58cc,35,43),(0x2758cf6f336cf60,35,45),(0x2822841c210a404,35,54),(0x701c583eb43ae8,35,55),(0x18341b4c5d7434,35,56),(0x1831804dd5400,38,52),(0x4e1be6f56bb0e,40,54),(0x1474b81dee95f2,42,54),(0x14c6115ae483f5b,45,48),(0x50389ee5b350b89,45,56),(0x1cf5e43c7a61d3e,46,57),(0x3d98702efb34c4,47,47),(0x293ba6927802e93,47,48),(0x6015b714167498,47,49),(0x334585cd6222aa,47,54),(0x1ab184196896a06,47,56),(0x4e7ec979c39d7,48,54),(0x1d0283b628d0a3a,49,49),(0x2f6264c3dbeea62,49,57),(0x730983c6854ee2,52,52),(0x31a6f487f358b72,52,54),(0x4966665eefd8338,53,54),(0x752687cca59404e,53,57),(0x103c2c204e1640e,55,57),(0x29aae448378f510,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4550

namespace W113Vega13.C00.N4551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16278bf3caeba,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020539053705350531052e0a2c0216060e020d1913]⟩,⟨2,0x11bce062698d8,0x110101000120,[.raw 2 0x35ddfdf 21 0x13002053805370535021d021a041902160a030f11]⟩,⟨2,0xba85d1ddb76c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x143705360f320530052f021a061802111e11012c02]⟩,⟨2,0xb8da632d61e6,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020137020904]⟩,⟨2,0x32ecb66d592a,0x111021000111,[.raw 2 0x357dfd5 8 0x132020904013702]⟩,⟨2,0x2a0350c786a,0x111201000111,[.raw 2 0x357dfd5 15 0x1390136013201300609020b013702]⟩,⟨2,0x2b3274f1e89c,0x110201000111,[.raw 2 0x35fdfd5 17 0x1390136013201300209020b0137020904]⟩,⟨2,0x5170ea3041fe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xa0455fd87148,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x69fad74f1d54,0x110100211100,[.raw 2 0x35dfd5f 33 0x6438193419307d2f01962b01280426642364220a20321d02ac170136012e012c06]⟩,⟨2,0x4e47c859e10a,0x1211011000011,[.raw 2 0x1d75ff5 23 0x539053705350531052e0a2c0216060e020d1913012b02]⟩,⟨2,0x38aa482a263e,0x1001010111021,[.raw 2 0x1f7757d 21 0x53805370535021d021a041902160a030f11013002]⟩,⟨2,0x7300b9fafe,0x1011011200011,[.raw 2 0x1d75ff5 31 0x196390a340a2f5f2e06281a20041d381940163c1516141e0d038119012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4551.length) := [(0x1b003002eda10,2,45),(0x143ec5c2913126,2,48),(0xbe000210e3f64,2,52),(0x2067f348d3908c,2,53),(0x154a690e09a296,2,57),(0x5a6185a13df80,3,13),(0x93b56d2615a54,3,25),(0x179bdbbf1e7dc,3,26),(0x4ee77129ec790,3,33),(0xbc89b17ae2b4,3,38),(0x505fee6ea79e2,3,49),(0x2cbefb6f69180,9,24),(0xdfcc67c2b276,9,48),(0x4c988b72f428,9,52),(0x2a11c01be448,13,13),(0x1c351b88cfb8,13,29),(0x27f1d493c6fa8,13,47),(0x9b96260a4bb6,13,49),(0x4f00f85ec12e,13,56),(0x1038140eab0c4,14,14),(0x1d1052e9bb88,14,22),(0x1bd8e341d836,14,45),(0x969897f311fc,14,52),(0x44604f9e036,14,56),(0x937cbed83514,17,52),(0x1cb2dea9634dc,17,56),(0x91424953966c,21,52),(0x1af9c47ab29f0,22,45),(0xc7e7e38b1f8,22,48),(0x23ad9fb5d856,22,49),(0x56588df64c12,22,52),(0x443f6390ce96,22,54),(0x8c17f034d570,22,56),(0x183b0b184c18,24,24),(0x145e173260d22,24,47),(0x6821f1f79902,24,52),(0x1ed7571dcd4,24,54),(0x377a5568a0c,25,29),(0x435fe5e010748,25,35),(0x40291b309c234,26,35),(0x1e284ea32aebc,26,47),(0x53762ed06fae,26,54),(0x60eb29ee6db0,26,56),(0x1acbbea8d3ca0,28,35),(0x2134b5a284e8,29,29),(0x22d5825cf984,29,35),(0xf95bc506768,29,40),(0xaec607648e2c,29,46),(0x17821e3515422,29,55),(0x8e72515b2334,29,57),(0x3d49d2fe7154,32,43),(0x100b793ccc54e,32,46),(0x8ca21b2a5efa,32,47),(0x2040061de5cee,32,52),(0x2fb4098b1a5ea,32,53),(0x435708673b24,32,55),(0x3c6bb71636c3e,32,57),(0x6051e449c7634,33,35),(0x2ad505b513aa,33,46),(0x15ed2a1df4624,33,53),(0x630cfb58a5104,33,57),(0xadcf016dc8f0,35,35),(0x44113d0deb7c2,35,43),(0x6716adb6e48,38,47),(0x1b6e140077f4,38,56),(0x110249bb0f73,40,47),(0x455398240dc5a,43,47),(0x145289310b466,45,52),(0x2d43ddf7d417,46,56),(0x286814da0774,47,53),(0x2fd9de02f74d8,47,55),(0x30ac9675eba8,48,52),(0x2d43ddf7d417,49,56),(0x3b0f3e31373ac,52,52),(0x31f0e5ccb2249,52,54),(0x55fa0ea698418,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4551

namespace W113Vega13.C00.N4554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2510240ecf40f1a38ed1c4,0x110201000110,[.raw 2 0x35fdfd7 21 0x130020a370535052c021d0418021702161e001411]⟩,⟨2,0x20f12e45dc86067f8f116e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x6939693701823601260a210a1f14193e180a100a0f029d15012c02]⟩,⟨2,0x48a8c6f7564e63a78b3b2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13299869d9c091299af7b6,0x120101010001,[.raw 2 0x37dddfd 21 0x13a020a390535052f052e021d021806160a030f11]⟩,⟨2,0x17c44aef03d55082114b28,0x110101020001,[.raw 2 0x35ddffd 21 0x13a020a390535052f052e021d061a02180a030f11]⟩,⟨2,0x1021e2571bdd1c43ede720,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb1ecb102f734fcb75450a,0x110102011001,[.raw 2 0x35dfd7d 10 0x13a020304012e020204]⟩,⟨2,0x11db8ac7914b9df0e758b0,0x110201000111,[.raw 2 0x35fdfd5 23 0x13002000405380f3705350a2c021d061802160a031911]⟩,⟨2,0x77701da9d041232d6e288,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013202]⟩,⟨2,0x83258813469bd004d8414,0x1001010121110,[.raw 2 0x1f77757 21 0xa390535052f052e021d061a02180a030f11013a02]⟩,⟨2,0x1398807ac43fae7b38b09c,0x1021010101110,[.raw 2 0x1f77757 21 0xa390535052f052e021d021806160a030f11013a02]⟩,⟨2,0x6502572f629a00c278714,0x1001210111001,[.raw 2 0x1f7757d 21 0xa370535052c021d0418021702161e001411013002]⟩,⟨2,0x1f4b727e2863925df58760,0x100101210000,[.raw 2 0x37dddff 26 0x13a012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0xf4d9e6c0df59bb0bd4aa,0x1000102110100,[.raw 2 0x1fdf5df 12 0x1390138013606012c020304]⟩,⟨2,0xc3e79ebd8f59ffad64f98,0x110010201111,[.raw 2 0x35f7f55 10 0x1320222020306013802]⟩,⟨2,0x709916cf8a70098b10200,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4554.length) := [(0x288a22a3f300fe9a24f134,3,40),(0x458224921a6a97c2a1934,3,42),(0x82bb24d0d3b2992d5ccb2,9,42),(0x3d41cf45105d23fa79d64,13,14),(0x171ce867bcd5c0cbf4cdb8,13,31),(0x2ce3a36658e366180764e2,13,54),(0x2b236846bde65ed2f73ab4,14,22),(0xb3ed4598d874fe95064bc,14,26),(0x63212005d6c88427529910,14,53),(0x3f0c0dc63ba3027604cac4,14,57),(0x111b64acbbb9fa91d721a4,16,26),(0x1f1cd00bf8957b7031a98e,16,47),(0xc7c536a9a2461cc4b36e6,16,48),(0xc5643074609848c08f608,17,29),(0x1a5eab836f466b3b23fcae,17,43),(0x1f6a7f76b49797777387e8,17,53),(0x75da77fbc7f81201919eba,17,55),(0xcaf5d853b43a5a9298f08,19,26),(0x56650ffe2f3298eb6950,19,29),(0x655b359c7c35c31c86f29e,19,57),(0x339d35b4b66f6f477a408,20,48),(0xa92fd373137475b366726,20,54),(0x110865ae7d654dfb9febf2,21,53),(0x112fd0555f4e151c5b86ec,22,22),(0x231df02c090ebdef4b1a2,22,42),(0x1a9cb04f472f2a36cc0c8,22,51),(0x121596d5cf893313d6d412,22,54),(0x8f7efe85ebc2bdbec0e8c,23,46),(0xabf838b9b66c146355e98,24,27),(0x321b36a03ac3ea762805a,24,42),(0x3136354325f6bc929c65d0,24,52),(0x20a28706b38280b6538e92,24,53),(0x34b6f91ab2b0ce6e921914,24,55),(0x2526e88ff81975e79ee98,25,25),(0x48aac0d1db70cfd3b6bb4,25,29),(0x17914101989d81a5f1e206,25,58),(0x1ce220224fe65cd28392c,26,33),(0x175e0628508986a83803d6,26,43),(0x3dc7406c6f1757faf97222,26,53),(0x1a9b19d4fa4b209c093fc0,26,54),(0x3282d79a5aacbb1290f9ce,26,55),(0x57e1c6fab0d7aa0953a2,27,43),(0xbbd28bd2f6d1b3dda561c,27,53),(0x92a5fe67fd92699ce800,28,46),(0xc667c0b86f74c7e32cd6c,29,32),(0x133aa48b314111a20b1c0,29,42),(0xca69a1f85836cba9f6112,29,43),(0x35997aaf5bf3922e165f9a,29,48),(0x39fd05ce9403ba49affc2,29,55),(0x538655e46601769965be78,31,35),(0x1f8bf1f4b20f1c72865790,31,47),(0x91d4c5d34bc50bc09cbd1e,31,57),(0x5c4f55956f4401dc158434,32,53),(0x516752759d1d965f1eda4e,32,54),(0x77b02f40d6453591040d6,32,55),(0x8683dc7cd8bf10ed93cac,33,33),(0x286ebc8081f2557cdfd76a,33,43),(0x15658b090135e738d321a,33,45),(0x4f705954d08e1638851108,33,48),(0x15dabf1dd851cc4b303c34,33,53),(0x4eabe06fc3d319a342ab0a,33,55),(0x6249c7ccf2ed09e3ff538,33,57),(0x72f4c2db4a52eb794d49c,35,42),(0x2cd352f18e73fbbc57a77,38,44),(0x963c3b642bb85fc608cf1,38,46),(0x43773bc18c83a2c53b594,38,53),(0x49d067bd063e536b44f10,38,55),(0x250d4d74904e0bd245bf4,39,43),(0x7415a9f091d93624ce367,39,48),(0x114b5535141f73c1000362,40,58),(0x6db978665b2466994b74b,42,43),(0x93d8c8a836299e2107c13,43,43),(0x95755b10a458991e2dfd22,46,56),(0x29ee4c4a85e65555a506cf,48,48),(0xa87c4bbf5e84e56135b54c,52,52),(0x2dc43ed2b41444b8f03200,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4554

namespace W113Vega13.C00.N4556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1495ece2b1959281cc,0x1000120111100,[.raw 2 0x1fdf55f 25 0x6939693701823601270a210a1f14193e18140f029d13012c02]⟩,⟨2,0x16762f362bc007c1bc,0x110201000110,[.raw 2 0x35fdfd7 19 0x130020a370a360f2c021d0418021602120f0f]⟩,⟨2,0xc62dd2fcc1086f5a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013202]⟩,⟨2,0x10a8b895fa92050be0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14ca0da4635475a80,0x110201000111,[.raw 2 0x35fdfd5 25 0x1360130012c0605380f3705350a2c021d061802160a031911]⟩,⟨2,0x5fd3a6df8049826c0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020132020304]⟩,⟨2,0x6fa984b61adcd8f4,0x1001102111001,[.raw 2 0x1f5f57d 12 0x1380136012c020308013902]⟩,⟨2,0x3a87e06f6447a277c,0x110101010201,[.raw 2 0x35dddfd 10 0x13b0136012c06013a02]⟩,⟨2,0xfc4d26892ab715706,0x1001010101210,[.raw 2 0x1f77777 10 0x13a02013b0136012c06]⟩,⟨2,0x46291e84f290d0996,0x110010201111,[.raw 2 0x35f7f55 10 0x1320222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4556.length) := [(0xbcb40d40c4c3f347a,3,40),(0x1f5d62bddb032406e6,13,49),(0x1b9c32b14eb4b22eb8,14,22),(0x1c7d7a93316c3f4194,14,44),(0x185af7b6f00087638,14,53),(0xa4fc542dd77e1218,18,40),(0x8d32ddf3945c7e7a2,18,43),(0xc91065d180315bb90,18,59),(0x1d8744d2c1ef5c8830,22,43),(0xf9f02e27f43b2ab14,22,47),(0x2eaff3c4beda76118e,22,48),(0x568c19b28da4aa74a,22,51),(0xcd777d474f1baca20,22,53),(0x8c541e9605ea6d120,22,57),(0x43cfc48e583e29dae,22,59),(0x19f9c6751665d514e6,23,52),(0x315868434edc296da4,24,34),(0xeb867c3306d683a1e,24,46),(0xb4f080365cc7e0fda,24,53),(0x2a7fd14e4bc02264e,25,29),(0xd58f0f39cab1b564c,25,49),(0x38b6e4578e38ab40e,25,52),(0x68e2ed50aede67fcc,25,55),(0x42a49ff4e11ac54b68,26,34),(0x10857b2d91fb1262ec,26,48),(0x16c126c11d723ede20,26,49),(0x82d1284997495c62e,26,52),(0x582a01ac532c02f3a,26,53),(0x211424b00abbb568e4,26,55),(0xfba31ad4ed5e0c4d8,27,52),(0x19f17478007265f224,28,35),(0xe8e6f96a7fa519c68,28,52),(0x99edab4cdb47179ba,28,54),(0x989b2518c0b6b5e30,28,55),(0x322c18368f03265d6,29,29),(0x3a2adeae81b61806bc,29,35),(0xe940038ee0ace4928,29,43),(0x1b2af3bfd5c6e96f2f,29,48),(0x2c40f2383a331b4a4,29,52),(0x8cc53ae06b37e60c7,29,54),(0x46869ba08e8bf7bde,29,55),(0x214232b742287faf5,29,56),(0x4f48f489dd7613cf3,29,59),(0x13ffd2b71528b7d5a6,31,43),(0x305f45b009a775e398,32,34),(0x16c95bacc1ff04bb28,32,55),(0xdfd1a74be59b1894,33,34),(0x25b098bd9d76a649ac,33,48),(0x15ce24638ee7a07468,33,49),(0x26f0630fe4fd28958,33,54),(0x103005783a16d0cd9e,33,55),(0x39d16b8b2aeaea85a,34,47),(0x20559ada1c06967690,34,54),(0x75f74bb9803bc37cb4,34,59),(0x1d096becab58e7eaf0,35,53),(0xce39bda85afcd76778,36,59),(0x84fd660cdc70f40,38,53),(0x1fb8e2f454f1c33a,40,40),(0x342d841825de28347,40,54),(0xc1b68d4657849,41,54),(0x38ceec56e251c2073,42,43),(0x2ea331ec4bbeafbed3,43,48),(0x1ebeecec6db2070bc6,43,49),(0x2693a3ed2609c8dd5c,43,54),(0xc079ebe0b70e36b06,44,59),(0x296b7f257d28be58d2,45,57),(0x3b9b5626fc13073d08,45,59),(0xbde6c7ded242e687e,46,47),(0x15b3b534f43bae93f3,46,56),(0x239ca5ad5505f21a80,46,59),(0x17b0a78abf029c314e,47,55),(0x2442846756ce7cb38a,48,57),(0xc1c24f215320e4c74,49,57),(0x15e99c9f44427c533c,49,59),(0x1f4979b9d5b94d3cc8,52,52),(0x273c36890f73b0e9bf,52,54),(0x5ef9a1335816c0526f,53,58),(0x7e768c0a0c9fc23e54,53,59),(0x259f5913f8866b959e,54,54),(0xb05f2d04fc61d24c5,55,56),(0x726b51308fc9d9d826,55,59),(0x211c6aa2e9457463e0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4556

namespace W113Vega13.C00.N4557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xada1777cfacfb5be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7f280227db4617da,0x1000120111100,[.raw 2 0x1fdf55f 25 0x6939693701823601270a210a1f14193e18140f029d13012c02]⟩,⟨2,0x19f0bf56e28903b8,0x110201000111,[.raw 2 0x35fdfd5 25 0x1360130012c0605380f3705350a2c021d061802160a031911]⟩,⟨2,0x9a18e4da0db938,0x110201000110,[.raw 2 0x35fdfd7 23 0x130020f3b0f3714360a2c0128061d041b041a08182d13]⟩,⟨2,0x213e2bac04a18d4,0x110101000120,[.raw 2 0x35ddfdf 17 0x130020a3b05370220021d041a020d0f0d]⟩,⟨2,0x9fd06586344841ee,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a02013b033901370236013102240223021d0411]⟩,⟨2,0xb2f6a5571daf818,0x1001210111000,[.raw 2 0x1f7757f 25 0x5380f3705350a2c021d061802160a03191101360130012c06]⟩,⟨2,0x2856762adb87cd58,0x111021000011,[.raw 2 0x357dff5 25 0x12c026939693701823601270a210a1f14193e18140f029d13]⟩,⟨2,0x15ebaece7e1c1f82,0x1001010111021,[.raw 2 0x1f7757d 17 0xa3b05370220021d041a020d0f0d013002]⟩,⟨2,0x6c8cdc0aa4a56412,0x110021000111,[.raw 2 0x35fdfd5 21 0x1320205380f3705350a2c021d061802160a031911]⟩,⟨2,0xe44047ec19d0706,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020132020304]⟩,⟨2,0x9ccac27eaa56ed8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x32c4461da59b9f16,0x110101010021,[.raw 2 0x35dddfd 21 0x13b033901370236013102240223021d0411013a02]⟩,⟨2,0x1203e61b7a6fbcb8,0x1010010201110,[.raw 2 0x1df7f57 16 0x13b0139012f0601380136022c012b08]⟩,⟨2,0x27485ceb5d28ebd6,0x1010010201111,[.raw 2 0x1df7f55 14 0x13b0132012f060138012c012b06]⟩,⟨2,0x572d7aaa059759fe,0x111101210000,[.raw 2 0x355ddff 31 0x1939323819353234192b012a012803260196233c1d019615013b0139013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4557.length) := [(0x177be3f4128399ec,3,39),(0x2e07fb6450b14474,3,40),(0x8da44a0abb69654,13,29),(0xf720b1895006b0,13,43),(0x14a11b33537641bcc,13,49),(0x758da8401e58798,14,14),(0xcb6753365c5a1e0,14,29),(0x408f0f56a0df5720,14,44),(0x16592aadc2299193c,14,45),(0x3e02c7361838f8,14,53),(0x1162215245c232c,15,52),(0x1bc336571781f9e84,16,54),(0x16ee80fe6378327b6,16,57),(0x2038e3ee1643e6008,17,35),(0x165c2028fcbe940c,18,32),(0x41cb0b5296a8c63a,20,47),(0x927f197c125d733e,20,54),(0x6581e51d7544230,22,22),(0x43a2c1804456e58e,22,52),(0x1130ac9e009effaca,22,57),(0x2841f56363b7284a,22,58),(0x194a720160b672202,22,59),(0x1162215245c232c,23,47),(0x29c13c81f567418ec,24,34),(0x64a996fc3a48aacc,24,35),(0x34859315fc40b84,24,40),(0x1e86d7ffa6fefce28,24,48),(0x4e53ca0e4fe93cf6,24,49),(0x16539751c9ebec38,24,53),(0x2041c92bac3f5518a,24,55),(0x165549c12fe75ff5e,24,56),(0x1ca3fb7ced11d82de,24,59),(0x1f01639b0c1c7c,26,43),(0x3824d78dc358fba8,26,49),(0x1417405f23b558130,26,55),(0xc97062954a847cf0,26,59),(0x2611f436369a133c,28,54),(0x80114f7ad90ff750,28,56),(0xa99214bde271e96,29,41),(0x1f01639b0c1c7c,29,43),(0xf5bb2d9d73ab1568,29,48),(0xce15c9420dd27916,29,54),(0x143a73b75240404be,29,55),(0x10811f666e0cf5b90,29,57),(0x1e8c8d2d1b10f11e,30,47),(0x9b01a2f92cada1a,31,47),(0x24695e4468811ca6,31,57),(0xd607833c07764c8e,32,43),(0x963cbb3526615e4c,32,45),(0xeba8a2808902689a,32,52),(0x40892fc46f08a372,32,53),(0x94a52e69e19b48e,32,54),(0x966062220262dc34,32,56),(0x166ad27d360fdd174,32,59),(0xf9c5017cad19d530,33,48),(0x47541679c811231e,33,49),(0x13061581f11140a8,33,52),(0x76c4ce5d1ae177ac,33,54),(0x149b16cb1e6ba617e,33,55),(0x1f9036a4de4ec4b2,39,57),(0xe107e3247e69d8d,40,49),(0xd77cf4e45ac8a22,40,52),(0x15754d7c30fef034,40,57),(0x149afcc909dd51c,41,54),(0x1a292ad553395df,42,54),(0x13abc9c4968db3a6c,43,50),(0x120c8beb706a6fdd1,43,54),(0x2b056d1355a8af9c,47,52),(0xd83de208e40ba631,47,55),(0x12bfa9b338bfdc033,52,52),(0xa1d9cde009863c8c,53,57),(0x5cc70eacf4beb82d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4557

namespace W113Vega13.C00.N4559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5d0c8ced4eaa,0x1000120111100,[.raw 2 0x1fdf55f 21 0x143705360f320530052f021a061802111e11012c02]⟩,⟨2,0x9e8a0d047688,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x589a48834592,0x110102011001,[.raw 2 0x35dfd7d 8 0x13a02012e020204]⟩,⟨2,0x7409abae044c,0x110201000110,[.raw 2 0x35fdfd7 21 0x130021e391e37052c01280a1b0a1a02180a003c11]⟩,⟨2,0x129716ecaf3a,0x1001210111001,[.raw 2 0x1f7757d 21 0x1e391e37052c01280a1b0a1a02180a003c11013002]⟩,⟨2,0xd8edc9d354e,0x1001120111000,[.raw 2 0x1f5f57f 21 0x53a0a370535052e052c021d061802161411013202]⟩,⟨2,0x184b274941e8,0x110201000111,[.raw 2 0x35fdfd5 23 0x130020004053a0a370535052e052c021d061802161411]⟩,⟨2,0x6f3bf8e6c38,0x1001210111000,[.raw 2 0x1f7757f 23 0x53a0a370535052e052c021d0618021614110130020004]⟩,⟨2,0xf8609c0ac14,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x20c0db025d2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4872ea9c5590,0x111021000011,[.raw 2 0x357dff5 21 0x12c02143705360f320530052f021a061802111e11]⟩,⟨2,0x1a2db7cf3b08,0x110021000111,[.raw 2 0x35fdfd5 21 0x13202053a0a370535052e052c021d061802161411]⟩,⟨2,0xa9594b41d34,0x1001012100110,[.raw 2 0x1f777d7 8 0x12e020204013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4559.length) := [(0xed982fcc6a54,2,22),(0x60f406c2e19c4,2,34),(0x29d9eab2ca0bc,3,13),(0x2613c07e9d22e,4,46),(0xb28aa4fbf626,4,53),(0xed67734f17ee,13,45),(0x4a22e3279778,13,46),(0xbf8cc889401c,13,49),(0x27413fe8bf00,13,55),(0x5709d5f7d06,13,57),(0x175722d437b8,13,58),(0x283335a3fb38,14,14),(0x6bee7f2664cc,14,22),(0x90ab74398a68,14,43),(0x163483de11a6,17,52),(0xa644ec69a8,18,29),(0xf1370ef40614,19,35),(0x15a014ed458,20,48),(0xd0f252e92260,22,35),(0x42c49e769990,22,54),(0x5b88bc2c18c,22,58),(0x32f97ecf474,24,42),(0x3a374dbede80,24,43),(0x16d9b0076ad2c,24,44),(0xe8a4e5e19722,24,48),(0x6eb641d7edf6,24,52),(0x1a1d66ad9ef2,24,53),(0xf7c4fab65e92,24,55),(0x22e3837517dbe,24,57),(0x33ca9ce1d9dc,25,29),(0x97e351d558dc,25,35),(0x480749d374a6,25,48),(0x8b05f52780a4,26,34),(0xef57fc701d38,26,48),(0x79d6258b7a84,26,53),(0x162eafa1cd290,26,55),(0x8611819c414a,26,57),(0x41ab8ebd43ec,29,43),(0x107ccf9e470b8,29,46),(0x4f6175a4162e,29,48),(0x294e26db7638,29,50),(0xe3f25dfa922a,29,54),(0x19672bc1d580,29,58),(0x40013fe3f0a,30,48),(0x16acb99ca2df0,31,35),(0x1155328064d2,31,52),(0x2acaa46bda0e8,32,34),(0x95c3352c4db6,32,43),(0x3ae74fcecaa4,32,44),(0xd5fdb3cd8246,32,45),(0x12cbf386be354,32,46),(0x2d678d6883f6,32,48),(0xe38aff27ee58,32,55),(0x2251c19030686,32,57),(0x25084b2c803a0,33,34),(0xd6de2990004,33,35),(0x1421c091ca242,33,45),(0x46cf6841ad9c,33,53),(0x8eccb369b51,39,48),(0x5eba156d4e0,41,48),(0xac4b42645282,43,47),(0xb4123890a39f,43,48),(0xe05a7ead0958,43,50),(0x4d9f6ba22b9d,43,52),(0x151bb5431bb6a,44,58),(0x1c9c235047820,45,45),(0x1ca775325ee5,45,47),(0x12c5176c2d4b4,45,52),(0x3c1e030dcdd6,46,47),(0xbdccaaf8b049,46,52),(0x49adf9edc15f,47,54),(0x209c69c1e84cb,47,55),(0x1243b7a90e45a,48,48),(0x1316df7b1aa3e,52,52),(0x934b8132fbd0,52,54),(0x2b85ac3628c33,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4559

namespace W113Vega13.C00.N4561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf1705f83c754141c52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x104e259eb8614509aac,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53b3c371e361e321e3001260a1a0c185a11012c02]⟩,⟨2,0x8b2d0bd1b3fbfef8a4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0139013006012c02]⟩,⟨2,0x5694bf28ca808143f4,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b0201360130012c06]⟩,⟨2,0xc70be288848cb4108,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013202]⟩,⟨2,0x12a5ef4e0ab9f748540,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a02053705320531142414230221081c190f]⟩,⟨2,0x25628753c31b29ee2c,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013b0136012c06]⟩,⟨2,0x3e1398cbd25d119b70,0x110201000110,[.raw 2 0x35fdfd7 21 0x130021e391e3705360a2c01280a1b0a1a02183c11]⟩,⟨2,0x9c4ccbec6b5631a33a,0x1001010111201,[.raw 2 0x1f7757d 10 0x13b0136012c06013002]⟩,⟨2,0xb07ddac8805bf50ab2,0x110201000111,[.raw 2 0x35fdfd5 29 0x1360130012c06053b05390538143705350f2c021d061802140a032315]⟩,⟨2,0x62388f6d488de6c8ae,0x110101211001,[.raw 2 0x35ddd7d 19 0x53705320531142414230221081c190f013a02]⟩,⟨2,0x5e59c39d01522593a8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x138020132020304]⟩,⟨2,0x39b77ed70ec4f7a0e2,0x2001010100110,[.raw 2 0x3f777d7 6 0x13a02013102]⟩,⟨2,0x344ec133a0bd1e9d12,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020138020304]⟩,⟨2,0x28ffbd07bb6cdffa3e,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5340a310a2e052c0a22021d0219021604151413012b02]⟩,⟨2,0x6c094b4384cf223de,0x201010100110,[.raw 2 0x3f777d7 10 0x13a012c012b06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4561.length) := [(0x3f8f5f69022e8e65594,3,13),(0xd5212321f029be8810,13,22),(0xd07fb0b9e26091d8b0,13,46),(0x1203e24e2ab98d0b09c,13,49),(0x39f636669d0eed364a,13,57),(0xe9a0f1dce16b603c8,14,22),(0x1e97f9331fbb8a5addc,14,44),(0x29bf4b4ab93ef279fd6,14,49),(0x214f11bb39ece59260,15,45),(0x185993b2ea7cba7d44,16,45),(0x25d1e57e56b69bfd4b8,16,59),(0x9723ba21010da14ccc,17,35),(0x31eed33df08bef62438,17,55),(0xdb4482c06d819b58,18,32),(0x3ecd7c14375f83c57e,18,52),(0xb948de1852f75c90c,21,49),(0xa7437a6ca0a6289418,22,26),(0x2454e8ee77b8d941ba4,22,54),(0x1aadb4529a916108b4a,22,58),(0x166dc8848b592cfe718,23,35),(0xb21185c5aa77a6857a,23,52),(0x297320a6d7f556485d0,24,55),(0x16c189566a4835b3e0,25,29),(0xccfeb126a9205fe336,25,46),(0xebc559b42d19cb8a9e,25,57),(0x1aad2edb05ebde52142,26,45),(0x3d2b8b414658caeee0,26,48),(0x7754d4ff760e3bfa4a,26,49),(0x9375b2719c6c2b335c,26,53),(0x15ee2ff31a1aee29852,26,55),(0x67d4ac4e025b2b3f6,26,57),(0xe43bdd7b28060e82e,28,56),(0x3b5c7b02a7778d771d4,29,35),(0x9185b5b6d3ce219122,29,53),(0x1f89caa51732d874c12,29,55),(0x11ea729f82f6c31f4c8,29,56),(0x21306eea196deda18be,29,57),(0x9321c3acbb0bc69a1c,29,59),(0x10bc2c44cae2c8125da,30,48),(0x29fe823db5796ba488,31,50),(0x1959d10dee5bf792282,31,52),(0xad4dfe2ad41c01e496,32,43),(0x20379f37d82e3aac6e2,32,49),(0x16721b3a18ce4ec2a16,32,52),(0x2c30385ffc5939a9dd4,32,57),(0x2413bc7134c315e6a4c,33,35),(0xbd2a28918392cd8cc,33,45),(0x185ac979d392377e79a,33,48),(0x23746224d061f74b2b0,33,49),(0x1d6a6c33e9b016f3f0c,33,53),(0x26514742c31031e9574,33,55),(0x1866cc38ef7b3996064,34,59),(0xb90b45c3a12619d33c,35,38),(0x6c198916939502b996,35,56),(0x13421a4da2c4fa1736,38,52),(0x13b3cb42410ed3f55d,38,55),(0x58f950a92d1c60b985,38,57),(0x9a8aa3cec58e99b2c7,39,48),(0x2e6cd671a88fba4ab,40,40),(0x2785604a1cfecd487c,40,44),(0x6e236c866c8f98e17,40,52),(0x1bc9d0ddcc723e64d7,40,57),(0x3faaa41cb33de28c22,42,43),(0x13655bd2cc9139baed,42,54),(0x2f1029bdb3702c225d5,43,54),(0x2ca1db2207250b84f23,44,59),(0x1fc8ca1cdedf5ab8361,45,59),(0x243cda7532376bf225d,46,47),(0x4c9a3c9f8036e169e73,46,59),(0x2f8d5c55bf866738ccc,47,55),(0x29d7e7113313fb925c2,52,52),(0x8f77c9ed411dc94d08,52,54),(0x98b4b2378363d7b9758,53,59),(0x24919273c674d3171b8,54,54),(0xa27b6e8e5b53d7b69d,55,56),(0xa59764fc7e6d9daed3,57,59)]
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
theorem conclusion : AffineWireTree.Solves t4561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4561

namespace W113Vega13.C00.N4562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x160d73b697025c0e,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053b053705350531052e0a2c0216060e020d1913]⟩,⟨2,0x2aa2f1cf604745b4,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf370536053205300220021a0418020e1411012c02]⟩,⟨2,0x2443140752cbc2c,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xeda4e10c1706f48,0x1001010100120,[.raw 2 0x1f777df 25 0x13a02193b1937142312210a1d021c02190210060d50034615]⟩,⟨2,0x16c1588fbad49aba,0x1001010101120,[.raw 2 0x1f7775f 25 0x13a0203040a3b05370532052f052b0221041d0219020d1413]⟩,⟨2,0x486605cb9f0b814,0x1001120111000,[.raw 2 0x1f5f57f 21 0x5380f3705350a2c021d061802160a031911013202]⟩,⟨2,0x3218a11d055590,0x1001210111000,[.raw 2 0x1f7757f 25 0x5380f3705350a2c021d061802160a03191101360130012c06]⟩,⟨2,0x31ef93108049bc0,0x1000210111000,[.raw 2 0x1ff757f 12 0x1370201390130012c020208]⟩,⟨2,0x5aa20fa5d5f34e,0x111021000011,[.raw 2 0x357dff5 21 0x12c020f370536053205300220021a0418020e1411]⟩,⟨2,0x650ca6c2739bf66,0x110101010021,[.raw 2 0x35dddfd 25 0xa3b05370532052f052b0221041d0219020d1413013a020304]⟩,⟨2,0xef45a63ad9545b6,0x110101011021,[.raw 2 0x35ddd7d 25 0x193b1937142312210a1d021c02190210060d50034615013a02]⟩,⟨2,0x13ac4a95a5ff082,0x1001010111021,[.raw 2 0x1f7757d 25 0x53b053a05390a37052c0a23021d061a020d14031415013002]⟩,⟨2,0x7922c04015a8ae6,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020138020304]⟩,⟨2,0xca83c54f0f7b4c8,0x110021000111,[.raw 2 0x35fdfd5 21 0x1320205380f3705350a2c021d061802160a031911]⟩,⟨2,0x1e8111899b55d6fa,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xe99b85407bf5268,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53b053705350531052e0a2c0216060e020d1913012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4562.length) := [(0x34bc8b94af61c3b0,2,16),(0x7e16faead12b20a,2,39),(0xce5bb5aa0828b2,2,42),(0xb105fd9073f64eac,3,13),(0x378553feab86a398,3,22),(0x3d101322ebdf7d0,3,38),(0xa1e33ba477f920c,3,39),(0x555c9806b3cb71e,3,40),(0x3104d4faee13f08,13,13),(0x55e41c041de2fa8c,13,49),(0x13128bf6436f6848,14,14),(0xc17dcfcee3a6b0,14,39),(0x3f6c87ed72f0904,14,48),(0x246c96e04470d8ce,14,58),(0x46dcd334eacbc788,14,59),(0x1f0c317c3cd764c,16,33),(0x1fd7ac3862618e4,17,47),(0x932f97679ee52c8,18,32),(0x26d53e5653a6d2c0,18,35),(0x1843b51ffa20654,19,47),(0x3e5701f75bc56bc,22,22),(0x5182254e380e38,22,26),(0x625cfd357623734,22,31),(0x2b1603880b98ae4,22,45),(0x89e00b4cf1e894,23,29),(0xa5e1c83568d8cbe,23,47),(0xb9559b1da93944,24,40),(0x1a8e41f00cf5d066,24,47),(0x13f7eeb9ff442d76,24,48),(0x2d39954f574bde92,24,53),(0x63b157eb7a332606,24,55),(0x2d39954f574bde92,24,56),(0x4a511791bdebe680,24,59),(0x8a1d125a7a0caf6,25,47),(0x826af63188dfc9cc,26,35),(0x35bcc92b75707374,26,49),(0x1b8660940c3c66c4,26,55),(0x194afe5d832f9e58,27,52),(0x158b01c405cc572,28,52),(0x6e340a0ad2578f8,29,29),(0x1629f276bb9402a,29,50),(0x3487c0230d773ee8,29,55),(0x496d13d6238d971c,29,56),(0x23623e0614ef2b0c,29,59),(0x9056c671630c74c,30,47),(0x10a47eda803dcf00,31,52),(0x1bfe079021b7b88,32,39),(0x1433fbd75ab9a81e,32,43),(0x7b7e99ea565bfd4,32,52),(0x3eae04c8c718b81c,32,54),(0x6398dafdde07c7a,32,55),(0x1433fbd75ab9a81e,32,56),(0x91ae053317971c8,32,57),(0x103e75a91c972ce4,32,59),(0x324887f3fbf8eb0,33,33),(0x45ebdc36fa68b4d0,33,43),(0x1e1517f47e5831ea,33,45),(0x21106d1bce1c43d6,33,49),(0x35aa891f32cbf7d6,33,55),(0x6bc6f3b105808c5c,33,59),(0x90a40f9b6930df8,35,39),(0xf9b4997f30ea2e6,35,42),(0x4349e726f54e9bd,38,52),(0x2e60b65288cf4c,42,52),(0x2f7fd2267b73db42,43,47),(0x7f4a37504bb98416,47,55),(0x1fea1c97aa0f0b37,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4562

namespace W113Vega13.C00.N4568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x35fbe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x22779,0x120101011000,[.raw 2 0x37ddd7f 19 0x13a02053905300a22021902180416020e0a0f]⟩,⟨2,0x43f81,0x110101020001,[.raw 2 0x35ddffd 27 0x139020a3a0f360a300a2f0a2e052b141a041802110210020d2817]⟩,⟨2,48584,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x33dfd,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,70606,0x1021010101110,[.raw 2 0x1f77757 32 0x53a5a360535552f142e0f2d0a2b02271c1a06182c160210040e01b41b013902]⟩,⟨2,27636,0x1011010201110,[.raw 2 0x1d77f57 38 0x53a5a360535552f142e0f2d0a2b02271c1a06182c160210040e01b41b0139012e012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4568.length) := [(16292,0,0),(32011,0,1),(31540,0,2),(32077,0,3),(32204,0,4),(32080,0,5),(32263,0,6),(32259,0,7),(32192,0,8),(32260,0,9),(32302,0,10),(31919,0,11),(32177,0,12),(75612,0,22),(0x209f0,0,26),(0x8671ac,0,34),(0x2e7be5,0,54),(0x48f145,0,58),(16245,1,1),(32112,1,2),(32295,1,3),(32416,1,4),(31693,1,5),(32041,1,6),(32493,1,7),(32269,1,8),(32265,1,9),(31878,1,10),(32288,1,11),(31759,1,12),(16095,2,2),(32171,2,3),(32060,2,4),(32398,2,5),(31870,2,6),(31750,2,7),(32214,2,8),(32571,2,9),(32295,2,10),(32222,2,11),(31458,2,12),(0x6069e7,2,36),(0x70a4a,2,43),(0x102e39,2,59),(16110,3,3),(32276,3,4),(31928,3,5),(32060,3,6),(32311,3,7),(32178,3,8),(32165,3,9),(31975,3,10),(32201,3,11),(31981,3,12),(0x2ceac,3,14),(0x49fae1,3,57),(16224,4,4),(31650,4,5),(32131,4,6),(32546,4,7),(32219,4,8),(32116,4,9),(31856,4,10),(32228,4,11),(31915,4,12),(16370,5,5),(32191,5,6),(31574,5,7),(31941,5,8),(31964,5,9),(32499,5,10),(32044,5,11),(32535,5,12),(16081,6,6),(32119,6,7),(32138,6,8),(32250,6,9),(32272,6,10),(32024,6,11),(32094,6,12),(16331,7,7),(32317,7,8),(32348,7,9),(31872,7,10),(32199,7,11),(31744,7,12),(16057,8,8),(32063,8,9),(31980,8,10),(32173,8,11),(32193,8,12),(15844,9,9),(31864,9,10),(32249,9,11),(32624,9,12),(16141,10,10),(32013,10,11),(32725,10,12),(16111,11,11),(31879,11,12),(15849,12,12),(0x56793,12,43),(0x7d785,12,59),(28906,14,43),(0x35bd3,17,53),(44311,18,22),(0x26f45,18,26),(66509,18,29),(0x66c07,18,34),(0x2f894,18,46),(14867,18,47),(0x35564,18,53),(0x5a67a,22,24),(0x194ce,22,31),(77336,22,59),(62371,24,25),(81833,24,29),(0xa9102,24,34),(0xbb34d,24,43),(0xee041,24,46),(0x59d23,24,47),(0x422e2,24,57),(0x2a1c3,25,43),(0x558c0,25,46),(0x2f1bb,26,36),(0x7189f,26,43),(0x65a9e,26,44),(0x68f72,26,46),(33655,26,52),(0x3b4df,26,53),(0x9a043,26,59),(4689,27,29),(0x4d898,29,46),(0x4b8e9,29,48),(0x24bea,29,52),(0x39490,29,54),(0x795a4,29,57),(0x32f6e,31,48),(0x2a2cb,31,52),(0x51dd4,33,36),(0x1bed77,35,36),(0x4b4de,35,43),(0x165893,35,59),(0x4213c,36,48),(0x1e5c0,36,50),(0x19e200,36,52),(0x17b1a8,36,57),(0x175e21,36,58),(59948,43,43),(0xcd7ee,43,46),(0x165c4f,43,47),(0x2de55,43,50),(0xa48f4,44,48),(0x23af4,44,52),(0x108c7f,45,53),(0x1e8bd,45,54),(0xaebe8,46,47),(0xede79,46,48),(0x24490,46,56),(0x1dff5,46,57),(0xb8fc1,46,58),(0xdf183,46,59),(0x10d07e,47,59),(0x94acc,48,52),(0x143caf,48,53),(0x70f8a,48,54),(0x5b0ba,48,59),(31462,52,52),(0x12b696,52,54),(0x146613,53,58),(0x172867,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1840,![1,29,-5,13,26,-40,-3,36,9,4,-25,10,-22]),(36922,![0,2,-1,-3,1,2,1,-2,1,1,-4,0,1]),(292,![10,5,31,0,-2,-7,9,10,-7,-32,-17,6,40]),(1108,![40,-9,-39,-5,5,-7,14,14,0,-2,10,-16,17])]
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
theorem conclusion : AffineWireTree.Solves t4568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4568

namespace W113Vega13.C00.N4569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1023ea155a56496de84e2,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013b020c0203020008]⟩,⟨2,0x7b1e0be2638fb8c99650,0x110101000211,[.raw 2 0x35ddff5 12 0x130020004013b020c020306]⟩,⟨2,0x5a5c72d7d0665294fee8,0x110102000110,[.raw 2 0x35dffd7 14 0x13002013b0131012e020302000a]⟩,⟨2,0xba74eda658fccdf2f058,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013b0131012e020008]⟩,⟨2,0xbf8e6b438dd8f022efd4,0x120101011000,[.raw 2 0x37ddd7f 32 0x13a023c3b3c382330022a142428220a1d0a1a0e193e1604140610080e01a51b]⟩,⟨2,0xa47042b3c6c8d1573e5c,0x110101021000,[.raw 2 0x35ddf7f 29 0x13a021e3b1e381430012a0a241422061d261a081902180410040e5519]⟩,⟨2,0xd65052203b6bfa004f34,0x110101020001,[.raw 2 0x35ddffd 29 0x139020a3b233a1e3605351e30142f192e361a081806110810040d6919]⟩,⟨2,0x199e392ad4e6cc0d40b92,0x120101010001,[.raw 2 0x37dddfd 32 0x13902053a5a360535552f142e0f2d0a2b02271c1a06182c160210040e01b41b]⟩,⟨2,0xe391c849893e5b10603a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x517dce1ad8208cafe678,0x110102010001,[.raw 2 0x35dfdfd 10 0x13902012e0203020206]⟩,⟨2,0xf5c69a71d3f27c7e557c,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x6a3301da4cf2b804b89e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7c491dea63b9ab88bfa,0x110101020011,[.raw 2 0x35ddff5 12 0x139020104013b020c020306]⟩,⟨2,0x67ab28ce10f430950224,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0224020c020308012c02]⟩,⟨2,0x12cae84bfe21652e50f56,0x1001010111200,[.raw 2 0x1f7757f 12 0x13b020c0203060130020004]⟩,⟨2,0xf65f2dea4a463e981c6,0x1001010111201,[.raw 2 0x1f7757d 12 0x13b020c0203020008013002]⟩,⟨2,0x1226853eb8c0e84b5a3c0,0x1001012110000,[.raw 2 0x1f775ff 12 0x13b0131012e06012d020004]⟩,⟨2,0xeda9aae7747aa6751028,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x56a77c7a49aa74029860,0x1021010101110,[.raw 2 0x1f77757 32 0x53a5a360535552f142e0f2d0a2b02271c1a06182c160210040e01b41b013902]⟩,⟨2,0xc1a1e6fe7f5ef13ba7fa,0x11010200110,[.raw 2 0x3d77fd7 29 0xf3b053a05360a30052e0a240a22021d081614130131012e012b020008]⟩,⟨2,0x5201447bdf6e0ce1d0e6,0x11010200111,[.raw 2 0x3d77fd5 27 0xa3b05340a30052c0a22021d02190616140014130131012e012b06]⟩,⟨2,0x2d96fe9b5c45417e3e9c,0x1011010200110,[.raw 2 0x1d77fd7 31 0xf3b0a360a30052f052e0a240a22021d0816280c19150137012e012b020008]⟩,⟨2,0xd17e9c116645d4a725fc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013b0224020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4569.length) := [(0x3e2ca3b3d9dd55ae350c,0,38),(0x6c44a9e6ebf714d7431a,3,41),(0x5e5e0ee70ea1a4601cec,13,18),(0x24d302a62120d9855638,13,26),(0x117205f58326494815e82,13,49),(0xebbfc4a2b434b4dc0a4,14,14),(0xb452e3aa37d8e0c5b0b4,14,31),(0x1c97b04c515e3e43bd54c,14,54),(0x771aac793b504bcf2010,16,26),(0x27a8f6a50b396981eac90,17,36),(0xa7b92052fdd45c454504,17,48),(0xda61b0e3627acf59c234,18,35),(0xdbba097db0c195de74e,18,41),(0x2d8f912cd6a101964e93c,18,43),(0x8fa6629bf857bc2fbdf4,19,43),(0x4221f1ca7cf1da6ec2ce,19,59),(0xf7e6e5b30dff20761ec,20,52),(0x647f74a63b472b741812,21,53),(0xab57712b3e9890a73a78,22,22),(0x51d2d47ee475b5a77cc,22,42),(0x394aed4a915bfde81db20,22,51),(0xde54d35e19a313b34158,23,34),(0x1dd9b121bfdbf3c0e5348,23,53),(0x4ca7947fcb497ba223b0,23,54),(0x1488042bcca8aed75fa6a,23,57),(0x156ea91a5aed66d052212,23,59),(0x3b3c84b5f514d2a20218,24,34),(0x11273fe30a4513977fa,24,42),(0x2b70b52a5d064aadb18b0,24,46),(0x1e6dcdd452bac2de75c74,24,52),(0x177f0e50f47fd0f85d7b4,25,25),(0xcd9bac17eacf67b6fbc,25,26),(0x133251e68ee272846fab4,25,53),(0x1e496252c3c74ab94aa00,26,43),(0x77144f78a14c00a834dca,26,53),(0xd4e8488c76c74c9520aa,27,54),(0xc690254b3b251d2abbe8,27,59),(0x28faa41f0adba92c8a78,28,46),(0x389e70583fb298af5c9c,29,35),(0x3c8dc3d1e40d84fd263f8,29,46),(0x2a8ffe462bab9f2b1acb6,29,58),(0x1901fb57eee37410109e,31,43),(0x35bcbe5ef5f5d36f6b006,31,50),(0x3de0e69f1157a8a4f0d2,31,54),(0x1e1fffcda284e0b38cc96,31,58),(0x44e9510ed845a01cf1fa,31,59),(0x23f23ddc42a42eceee0e8,32,36),(0x37604bd8c2be0ba662626,32,48),(0x213174931f5d69d837e10,32,57),(0x1dcd3b4e664d30ffa8630,33,43),(0x1459e89b032abc1dd3ed4,33,57),(0x585a2aea71d89356a3ce,33,58),(0x1869397ae5c43394be65c,36,38),(0x9d75c940326b4a067cd0,38,46),(0x1226f88f736d97e4f65ef,38,53),(0x28d8fce82b236cee7b14,38,57),(0x11fc6d145c180889081c,39,48),(0x1aa1643e61a51e34693e,40,53),(0xf1b0bc9433c18b35a56,40,54),(0x533f4afaf0db020e98f1,40,57),(0x39f77e9ba3a160242746,41,59),(0x50fc9564621a2e4a6e5c,42,46),(0x12c5734540b5ab25a378,42,48),(0x2dec79ef0e47ef2f31e,42,59),(0x8d678d8200101f130cac,43,43),(0xcb952132e8a4523215b0,48,48),(0x12ad0848d850af3db5c4a,49,56),(0x64e7e5e5ba2105574e999,52,52),(0x3bad7f39d7028d1f627af,53,59)]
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
theorem conclusion : AffineWireTree.Solves t4569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4569

namespace W113Vega13.C00.N4572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe92457d7f84142,0x110201010001,[.raw 2 0x35fddfd 27 0x13902053c053a05360535052e052d1424021a0418021602141417]⟩,⟨2,0xb286fc5053f824,0x120101010001,[.raw 2 0x37dddfd 25 0x13902053b233605301e2f052e052b01270c1a021812164615]⟩,⟨2,0x183af972d92dc50,0x110101010002,[.raw 2 0x35dddff 8 0x13902013a020304]⟩,⟨2,0x7b215c6687ed02,0x110101020001,[.raw 2 0x35ddffd 32 0x139021e3b373605352330142f1e2e0f2b0820021d441a10180410020d01821b]⟩,⟨2,0x8bc76861f4348a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013a02]⟩,⟨2,0x6810568dbc54a,0x120101011001,[.raw 2 0x37ddd7d 10 0x13702013a0136012f06]⟩,⟨2,0xf796d18b5ec4e,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b02053919371e2e01290c160a15370d]⟩,⟨2,0x117dcc781e143ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb9463e6e3322ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x29d73a33d09fca,0x1001010121110,[.raw 2 0x1f77757 32 0x1e3b373605352330142f1e2e0f2b0820021d441a10180410020d01821b013902]⟩,⟨2,0x55087bffae03b2,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x74751b9ec1ad24,0x100101211000,[.raw 2 0x37ddd7f 27 0x137012e012b060a3a0534052f0a22021d02160215020e020d1413]⟩,⟨2,0x428587a0c2da06,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x12776d5d247e48a,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4572.length) := [(0x7c87ede44676e90,13,36),(0x2c453dc90df5db8,13,54),(0x2be89ffcb08894e,13,60),(0x2e640e0c302378,15,36),(0x10f76000aef5af2,16,59),(0x1158737f18ca796,17,46),(0x42dd277771eb34,18,43),(0x4ba455c6d491a6,18,45),(0x3c21b5621af6d9e,18,47),(0x1d2e7177dc31d56,19,43),(0x587641b3b36dc,19,46),(0xd645b874f77b48,20,53),(0x7437cfe84d4838,21,46),(0xedd25199f7d2e8,22,22),(0x1749bc51008e3d2,22,52),(0x43021d93adb970,22,59),(0xd62955e9e7ffdc,23,25),(0xbd257058a86cec,23,26),(0xfb64a0aeefc91e,23,43),(0x26390b4200563e,23,54),(0x31d9f633248c74,24,26),(0xafc4e176bdf1524,24,36),(0x39d00c05322d0ee,24,53),(0x524624064e6a53e,24,54),(0xcdc452eee152e8,24,58),(0x7230f8c3a9e0a48,25,36),(0x3fe33955b3bf5bc,25,43),(0x17b87c404e126ee,25,46),(0x21f5eb98210b79a,25,54),(0x6abc53df41fc9e,25,55),(0x52dd8208b01c7c,26,26),(0x1382fa694f6d3d8,26,31),(0x2c4975349324808,26,43),(0x210924f9d497e92,26,44),(0xc4ec4a9d27e356,26,58),(0x7134ddce7e2e6a,26,60),(0x3d48fc0050eb8fc,29,46),(0x13f62dbe62a60ba,29,53),(0x22f04eb21efb18,29,54),(0x3c8671e6604d5be,29,57),(0x212380b99ddf1e4,29,60),(0x3d1f77a473731e,30,57),(0x1d3b582b1776b2c,31,43),(0x1f65b7877dc0b16,31,54),(0x6013c0c1ca4824,31,57),(0x1629731ebf53468,31,59),(0x6de0bfce6f83e90,32,36),(0x7c97ca3d1f5cc2,32,46),(0x4060526b2ac9b66,32,53),(0x3609d9ca6587b24,32,60),(0xc33c47bb7c9f07c,33,36),(0x1938b198b67ea70,33,53),(0xa694b30c6b2952,35,60),(0x3ccce7ec69c25a,36,43),(0x126341090e0abe82,36,54),(0x1611b42d7af8952,36,59),(0xa318fa1a34267,38,53),(0x4ca54c7d034902,40,55),(0x23a3c2a3430d91,40,57),(0x31f8910077151f2,43,43),(0x2388a0cb8e2e5ad,43,58),(0x259bdd6fe0d864b,44,54),(0x543f75a5299506a,45,53),(0x933b7cc8e5935b8,46,47),(0x2fd950fff71d271,47,53),(0x1d22586a87d1d74,47,58),(0x1dc16647c251537,47,60),(0x1a4c62b0206135c,48,48),(0x479328a1a265300,48,51),(0xe62c0faeef2b3de,48,52),(0x2e2cf0137b2c3a1,48,60),(0x926d23bceb55327,52,52),(0x5c33f7710306355,52,57),(0x969447d19a5f0ad,54,60),(0x286d81a1b9f58e4,55,55),(0x163ec7201592a76,56,59),(0x4d486248a8afcb5,58,59),(0x223606588c59eb9,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4572

namespace W113Vega13.C00.N4573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x521f8e32dee5310,0x120101011001,[.raw 2 0x37ddd7d 25 0x13702193c143a0f361930041d021a04180c16021406112d15]⟩,⟨2,0xb0de5274c7ddc2a,0x110101020001,[.raw 2 0x35ddffd 31 0x139021e3c0f3b1e360f300f2e142d0f2b01270421061d361a0c180611691b]⟩,⟨2,0x193624308aebc6e,0x110101021001,[.raw 2 0x35ddf7d 21 0x13702053c0530052e052b021d041a0218020e0a11]⟩,⟨2,0xef8dc31ab48e610,0x120101000110,[.raw 2 0x37ddfd7 21 0x130020a3c0a37052c021a0218041602120a090f11]⟩,⟨2,0x47e45645b32d0ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x196ff03efd419f0,0x110101010002,[.raw 2 0x35dddff 8 0x13902013a020304]⟩,⟨2,0xa6e07d11896a7a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013a02]⟩,⟨2,0x1ce38207c1af16e,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3c053b05370a2e052d0a2b0221021e061c1913013a02]⟩,⟨2,0xd343c9c56fb2a,0x110201010001,[.raw 2 0x35fddfd 25 0x13902143a05360535052e0a2d1424021d061802141e031915]⟩,⟨2,0x445681105f19a74,0x110201011001,[.raw 2 0x35fdd7d 23 0x13702143a053605350a30052e1424021d061802141913]⟩,⟨2,0x4843762d12e38f2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x33d8b5c6a40710a,0x101101210000,[.raw 2 0x375ddff 20 0x139012e012b020908013c023a0137012d02030a]⟩,⟨2,0x36667b1073b9166,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13a020a3c053b05370a2e052d0a2b0221021e061c1913]⟩,⟨2,0x7bba755c9218b0e,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x757acb4b14d9188,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x3a1720ecd28182a,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110139012e012b06]⟩,⟨2,0x1e9cb7b0cfb436,0x1011010200111,[.raw 2 0x1d77fd5 31 0x143c0f3a0a2f0a2b012a081d041b061a10160415040e46170137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4573.length) := [(0xabc99933458ac2,3,40),(0x6078ce323bd16d8,3,41),(0x868698fffdd17c,3,42),(0x4a6ee50b91d7d40,13,26),(0x10457b82a53443c,14,29),(0x93e486652fe7da4,14,34),(0x1209621649879b14,14,36),(0x418452c06877d8a,14,44),(0x53f164d3a7f137c,14,54),(0x34a3a1d5b8c84e4,16,59),(0x142293c8b6468c0c,17,36),(0xdfbdb6d29bbaa82,17,46),(0x2a46d0e53f2d641c,17,53),(0x9ba907f33a2416c,18,22),(0x9489ecfd4615b84,18,29),(0xc904786269f4e54,18,45),(0x195d7e42f831904,18,52),(0x13d5464294a00252,18,60),(0x13db8fdac4372bc,20,46),(0xc2248bf0eb812be,21,53),(0x9c5c68baabae8d8,22,22),(0x36cc2afe24428ec,22,59),(0x3aa0ac96635db3c,23,24),(0x1093a0101a155ae0,23,46),(0x4b71d5675b22e2,23,54),(0x3aa52bc0f9cfb46,23,57),(0xdfc436a2c5669fc,23,60),(0x31484f9e8cb11e8,24,25),(0x989523e5eed01e4,24,34),(0x139fe147718ea3e4,24,36),(0x127509d4f80ed1a8,24,43),(0x1e6ce27104dbe268,24,44),(0x4bf88dde20437e4,24,46),(0x13e9821e7c71b910,24,53),(0x4bf84db769b0768,24,58),(0x52daf072736aa64,25,25),(0x13406061d09b70d6,25,43),(0x9dc69f0c0c66a0,25,54),(0x48cc14c8eca2fbc,26,26),(0x1ceeca79c00cb648,26,31),(0x1368ca56a254001c,26,36),(0x13a87ffb7205330a,26,43),(0x57c3e32cae96396,26,44),(0x1416347dd7315c96,26,53),(0x5162674aff49808,26,58),(0xf0eacc8415ae53c,27,54),(0xe9f6e0f23284df0,27,57),(0x23645b3d678fe6c,28,46),(0x20cb5ed4a3513912,28,57),(0x693b7e545259d6,29,40),(0x17c643f29a2b925c,29,46),(0x13e599d6ae50b9f6,29,50),(0x187a12d11da5576,29,55),(0x6eb883d7e441a02,29,60),(0x145c1f4ad5adb542,31,43),(0xf471456d3569c5a,31,50),(0x1a69aa39d0dc9e42,31,54),(0x1c2ac81f8f54fc8c,31,57),(0x1a912a606ca311bc,31,59),(0xc1a372d3c22f5d0,31,60),(0x1918b0839662b6cc,32,36),(0x7aabb78af5b6b6c,32,46),(0x250abfdedb7b9e64,32,53),(0xc3c6ceb48c53f58,33,36),(0xebda544d030506c,33,53),(0x5612db7d55ef04e,33,54),(0x451733884600600,36,38),(0x4979c09e48ef498e,36,50),(0x15ea4a8a3f474e1,40,55),(0x4a810bd3805bcd1,46,46),(0x502bfceabb7ad59f,48,52),(0x26bd1fe7c21ebec,49,59),(0x197775b06e07939a,49,60),(0x414c6be7df976236,52,52),(0x27f296b32560072d,58,60)]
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
theorem conclusion : AffineWireTree.Solves t4573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4573

namespace W113Vega13.C00.N4575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x28234a8e6c81f93442,0x210101010001,[.raw 2 0x3ddddfd 14 0x13902013a0136012b020c02030a]⟩,⟨2,0x8e129c1274c6661ac4,0x120101010001,[.raw 2 0x37dddfd 34 0x13902053c01b4360a3501aa2f232e232d0f2b0427361a0c1854160210060e02de1b]⟩,⟨2,0x1a05dc19b9b1fec9ba,0x120101011001,[.raw 2 0x37ddd7d 10 0x13702013a0136012f06]⟩,⟨2,0x6ef7f76ba0c9518472,0x110201011001,[.raw 2 0x35fdd7d 23 0x13702143a053605350a30052e1424021d061802141913]⟩,⟨2,0xbcd6adfa7463fb728e,0x110101020001,[.raw 2 0x35ddffd 21 0x139020536052f052e052d052b061a0218020d0f11]⟩,⟨2,0x255138629fbb7d07c4,0x110101010002,[.raw 2 0x35dddff 8 0x13902013a020304]⟩,⟨2,0x17c1ef7b2b21dc9d24,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013a02]⟩,⟨2,0x154fc8a3bef4d707764,0x210101000110,[.raw 2 0x3dddfd7 8 0x13002013c020904]⟩,⟨2,0x2965648cd3ba72da24,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013902]⟩,⟨2,0xeeda69cac6084594e,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13a02053c14370536052f0f2e052b0a220620021d02141915]⟩,⟨2,0xbaf3711c737e2b5f76,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5b726350dd2096aeda,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x59969f0271f766bcc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e75d641c5c3e8f124,0x1011010200111,[.raw 2 0x1d77fd5 25 0x1e3b053a053805361e2f012a0c160a0d3c110137012e012b06]⟩,⟨2,0x59939afc1c89b42074,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110139012e012b06]⟩,⟨2,0x3266c867fb39bc9d30,0x100101210000,[.raw 2 0x37dddff 26 0x139012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x529c718a6d60f6e0e,0x100101211000,[.raw 2 0x37ddd7f 25 0x137012e012b061e3b053a053805361e2f012a0c160a0d3c11]⟩,⟨2,0x2e98c4f80964d13e08,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x3d61daf92bc7b846b4,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xd9df086c1ae833cc,0x1011011200011,[.raw 2 0x1d75ff5 17 0x53919371e2e01290c160a15370d012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4575.length) := [(0x5ab8786b58230bd01a,3,39),(0x2ac76d1cedbd163a02,3,41),(0x51a0f09131955c150,13,23),(0x16a4d58a4f901ae14c0,13,31),(0x22f0a013bb8b7e2704,14,16),(0x8a71256881935f9998,14,20),(0x46b6d1525a6f78bd24,14,22),(0xd9230a82d770667a98,14,29),(0x54e04f7dfe7ae35e4c,14,53),(0xe3c37e06386646f364,14,56),(0x2dcb8c0bb47e4d4842,14,58),(0x126f7ec6d1eeae19b5a,14,60),(0x4ba146c1a6b4fe8a9e,15,48),(0x369ad21721316844a,15,59),(0x903b485e9bc39a052,16,50),(0x21349e5c2bc559327e,17,46),(0x1a17237a66e6e8f2d00,17,53),(0x760bb8fcb3957a1004,17,60),(0x45c8db721d223171f0,18,25),(0x371c526b0164f8a134,18,26),(0x139579eb42559679f18,18,35),(0x25a0418b02430d241fa,18,47),(0x1fdfdadf654b337f2e0,18,54),(0x2e69bc19ef2fcd666c,18,55),(0x920f67122c6669dca8,19,24),(0x3c165e0e65e50a02fc,19,26),(0x84a2a437a589194cac,22,22),(0xd8fa789776f60e3138,22,51),(0x90c71f69ea6fdd7b2a,22,52),(0x497241d0950af3bf52,22,59),(0xfa176b5eef8a7a2776,23,54),(0xa5addf78757a466634,24,24),(0x54b1fdeedf38d5d12c,24,29),(0x4b9e7e4e0f503d20b8,24,31),(0x465fba630fe33ac4fe,24,46),(0x8255e7ac693c75f05a,24,53),(0xd8ae0662df1af0d69e,24,54),(0x92309e818d7662157e,24,60),(0x7e8b12a57dfef2e450,25,25),(0x7bbd04da222fc0541c,25,29),(0x1381a53739e76d637cc,25,53),(0x5d89b48b53cf0fbc38,26,29),(0x849a1ebd4f29d4ee60,26,31),(0x3e671674bec29bf9e0,26,46),(0x854ad8c01af4fab810,26,59),(0x2d4c970828f68615e46,26,60),(0x1fedc6a4aa380a2e2ce,27,54),(0x4289ecefa127f9ed38,27,60),(0xcd06aa01d8371d978e,28,57),(0x1f2c8bbea5e5a0019c,29,50),(0x1b042a02a2a3838d8,29,57),(0xb3a2d31c2ba0421b9a,31,43),(0x1858f84529d5846e582,31,47),(0x5760ef524ae0bbb398,31,54),(0x4428c015198f18256f4,32,36),(0xe3041652f9e5bee4ae,32,45),(0x1bbd0d5827a8ac743b4,32,53),(0x1c0cc0cb72a3c36000c,32,59),(0x7e6cfc6b31ad0d532c,33,48),(0x14cb982bb4d2f19e9c2,33,60),(0xada42897c41006f478,36,38),(0x28d6217a06b0419bae,38,46),(0x1aacae43dfac227dbb,38,53),(0x1f6726ccdba8780d63,38,59),(0x393da03434b0256ae,38,60),(0x2da9f160381df53b4b,40,55),(0x3b0d65d2449fa45745,40,57),(0x12be5170c276e821c,42,47),(0x120759b496bd3e77c9,43,52),(0x5b66d91355d87ec255,47,48),(0x28cfd0e2e3696d6e67,49,49),(0x290a2acac9bf58225f1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4575

namespace W113Vega13.C00.N4576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,46781,0x120101010001,[.raw 2 0x37dddfd 25 0x139022836232f052e052d052b01270c1a021812160a0c4b15]⟩,⟨2,4868,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013a02]⟩,⟨2,0x53a5b,0x110101020001,[.raw 2 0x35ddffd 21 0x139020536052f052e052d052b061a0218020d0f11]⟩,⟨2,454,0x120101011001,[.raw 2 0x37ddd7d 10 0x13702013a0136012f06]⟩,⟨2,80794,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31d7d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,47344,0x1001210100110,[.raw 2 0x1f777d7 25 0x53c143a053605350530052e1424021d061802101915013702]⟩,⟨2,28732,0x1021010101110,[.raw 2 0x1f77757 25 0x2836232f052e052d052b01270c1a021812160a0c4b15013902]⟩,⟨2,0x19f5d,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x1ecdb,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,11747,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110139012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4576.length) := [(4388,0,0),(9187,0,1),(9142,0,2),(9245,0,3),(9268,0,4),(9538,0,5),(9089,0,6),(8937,0,7),(9130,0,8),(9786,0,9),(8883,0,10),(9415,0,11),(9397,0,12),(4617,1,1),(9223,1,2),(9210,1,3),(9233,1,4),(9253,1,5),(9216,1,6),(9224,1,7),(9211,1,8),(9273,1,9),(9176,1,10),(9224,1,11),(9244,1,12),(0x86374,1,18),(4620,2,2),(9239,2,3),(9279,2,4),(9238,2,5),(9178,2,6),(9203,2,7),(9226,2,8),(9269,2,9),(9167,2,10),(9247,2,11),(9218,2,12),(4611,3,3),(9212,3,4),(9222,3,5),(9242,3,6),(0x27254e,3,7),(9229,3,8),(9196,3,9),(9216,3,10),(9229,3,11),(9215,3,12),(0x39d01,3,13),(0x7f379,3,17),(0x9363a,3,25),(0xc2743,3,31),(17501,3,41),(0x661e6,3,50),(4593,4,4),(9186,4,5),(9228,4,6),(9250,4,7),(9221,4,8),(9171,4,9),(9285,4,10),(9185,4,11),(9216,4,12),(4502,5,5),(9324,5,6),(9435,5,7),(9288,5,8),(8879,5,9),(9449,5,10),(9099,5,11),(9122,5,12),(4592,6,6),(9127,6,7),(9176,6,8),(9386,6,9),(9120,6,10),(9274,6,11),(9279,6,12),(4528,7,7),(9144,7,8),(9591,7,9),(8994,7,10),(9342,7,11),(9333,7,12),(4596,8,8),(9337,8,9),(9152,8,10),(9260,8,11),(9262,8,12),(4263,9,9),(9636,9,10),(8952,9,11),(9039,9,12),(4495,10,10),(9388,10,11),(9346,10,12),(4569,11,11),(9148,11,12),(4585,12,12),(0x107972,12,45),(0x1ae9a,18,26),(0x7a661,18,43),(0x94e9a,18,46),(0x10573c,18,47),(0x410b1,22,48),(0x312fd,22,52),(1935,22,60),(0xba399,24,34),(0x80df7,24,36),(29194,24,45),(0x92c6b,24,46),(0x5434f,24,53),(0x6dfef,24,54),(0x4b003,24,59),(11437,24,60),(0xca065,25,36),(47681,25,46),(98878,25,53),(0xecc12,26,36),(33746,26,45),(0x2742e,26,46),(0x1a936,26,48),(0x49a30,26,53),(0x95424,26,59),(7931,29,31),(0x67d50,29,46),(0x4bcd3,29,57),(0x1e531,29,60),(0x38e69,31,43),(0x7885f,31,54),(91051,33,46),(0x4f7b6,33,53),(0x83d66,35,36),(0x570927,36,43),(0x115e14,36,46),(0x428c97,36,47),(0x23b67a,36,50),(0x54670,36,52),(0x49a0d0,36,54),(0x265fa9,36,60),(0x190b0,43,44),(66266,43,46),(0xfaf89,43,52),(0x2363c,43,53),(0xa6e7c,43,58),(0x2428d,43,59),(0x89af5,43,60),(0x20abe,47,52),(0x75439,47,53),(8978,47,60),(0x1b50e,48,60),(0x8ba67,50,53),(21935,51,52),(0x90c38,52,56),(0x20b0a,52,57),(0xb8c9c,52,60),(0xc9d23,53,54),(0x12ae6f,53,55),(0xb9b73,53,57),(0x24204,54,54),(0x80a32,54,55),(0x192d44,54,57),(0x1a7d74,54,59),(0xfd6a6,54,60),(0x112fdb,55,55),(0x146210,55,57),(0x19fab2,55,59),(0x8ab68,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70013,![0,4,0,0,4,-4,0,3,0,0,-4,2,0]),(3983,![31,2,4,0,-4,-21,9,21,7,-40,24,-14,-12]),(16523,![1,-4,-4,0,3,-1,0,-1,1,0,2,2,3])]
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
theorem conclusion : AffineWireTree.Solves t4576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4576

namespace W113Vega13.C00.N4579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x46352,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38597,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,37958,0x110102011001,[.raw 2 0x35dfd7d 8 0x13702012e020204]⟩,⟨2,0x47ebf,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013902]⟩,⟨2,0x2229d,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013702]⟩,⟨2,0x1ac0a,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,91773,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4579.length) := [(3096,0,0),(5964,0,1),(6399,0,2),(5599,0,3),(5812,0,4),(6119,0,5),(5881,0,6),(6013,0,7),(6482,0,8),(6359,0,9),(6313,0,10),(5790,0,11),(5838,0,12),(0x30d39,0,54),(0x434a0d,0,55),(0x188701,0,56),(0x1cd89,0,58),(3887,1,1),(5850,1,2),(6650,1,3),(7230,1,4),(4709,1,5),(5387,1,6),(7583,1,7),(6121,1,8),(5339,1,9),(4598,1,10),(6851,1,11),(6270,1,12),(3113,2,2),(6341,2,3),(6190,2,4),(6604,2,5),(6259,2,6),(6207,2,7),(5788,2,8),(4627,2,9),(5856,2,10),(5437,2,11),(7025,2,12),(2741,3,3),(6118,3,4),(5596,3,5),(5281,3,6),(5677,3,7),(6711,3,8),(7173,3,9),(5993,3,10),(6572,3,11),(5791,3,12),(0x15fce1,3,54),(3334,4,4),(4620,4,5),(5350,4,6),(6848,4,7),(6370,4,8),(6988,4,9),(5353,4,10),(6999,4,11),(5947,4,12),(4073,5,5),(6357,5,6),(4742,5,7),(5985,5,8),(5693,5,9),(7346,5,10),(4288,5,11),(6717,5,12),(3052,6,6),(4989,6,7),(6471,6,8),(7602,6,9),(7006,6,10),(6119,6,11),(5310,6,12),(3715,7,7),(7107,7,8),(6334,7,9),(4995,7,10),(6645,7,11),(5249,7,12),(2844,8,8),(4853,8,9),(5656,8,10),(5775,8,11),(6165,8,12),(2878,9,9),(5474,9,10),(7376,9,11),(5417,9,12),(3573,10,10),(5366,10,11),(5945,10,12),(3950,11,11),(5411,11,12),(4012,12,12),(0x6207a,12,43),(0x18f18f,12,57),(39446,13,57),(67708,14,43),(56771,14,55),(0x30abf,18,25),(96400,18,29),(0xbc75a,18,43),(0xf90ae,18,47),(48083,18,54),(12835,22,24),(0x281e7,22,43),(0x27a2b,23,55),(0x15884c,24,34),(74564,24,44),(0x36a24,24,45),(0xb012e,24,46),(1431,24,53),(83097,24,54),(30408,24,55),(0x1dd02,24,57),(0x617ef,25,36),(0x242ef,25,53),(0x13226f,26,36),(73308,26,46),(72349,26,53),(0x61cb5,29,46),(0x2969a,31,54),(16592,34,46),(0x395af,34,48),(0x2bc6fb,34,57),(0x33dd73,35,36),(0x2cfa8,35,53),(0x2d2f09,36,43),(0x91d53,36,46),(0x187f7b,36,47),(0xfbebe,36,48),(65228,36,52),(0x29fdd1,36,54),(0x43fc40,36,58),(0xb43b4,36,59),(0x990af,43,44),(60673,43,46),(0x642d3,43,51),(0x231fe,43,53),(0x2390c,43,54),(48883,43,56),(0x4eeec,43,59),(0xace58,46,55),(0x15373a,46,56),(0x39916,47,52),(0x986b1,47,53),(0x1f4240,47,57),(0x963fb,48,52),(0x21af1,48,53),(0xa2728,50,55),(0x30121,52,52),(0x29a8d,52,53),(0xcb1a5,52,55),(0x96a43,52,56),(0x371a3,52,59),(0x4c645,53,54),(0xb0986,53,58),(0x333ad,53,59),(0x13b580,54,57),(0x153ba8,54,59),(0x18ab67,55,56),(0x263df,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(398,![2,31,1,3,26,-40,-14,31,9,8,-29,27,-4]),(101,![4,5,-36,-17,15,20,18,3,16,10,-29,-27,-40]),(959,![1,-29,-22,11,13,-18,31,-19,-21,24,11,40,-18]),(1336,![4,8,-20,4,12,-12,1,40,9,10,-22,0,-39]),(35,![13,-20,-20,28,14,8,32,10,-30,-40,-9,2,12]),(1131,![21,-12,19,-17,-13,3,-3,19,23,-40,27,-34,-18]),(226,![6,-24,-14,-31,25,20,10,-40,24,-15,-13,28,-31]),(447,![17,-40,-2,-13,-12,29,25,-14,2,8,10,-13,-14]),(1779,![4,-7,13,4,3,11,-2,-6,-7,-20,-5,-13,40]),(28884,![1,-4,-2,4,2,-1,0,4,-3,-2,1,2,-1]),(21523,![1,1,-4,-1,2,0,3,0,0,0,-3,0,1])]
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
theorem conclusion : AffineWireTree.Solves t4579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4579

namespace W113Vega13.C00.N4580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x291812b059d7befc,0x110102011001,[.raw 2 0x35dfd7d 8 0x13702012e020204]⟩,⟨2,0x4b343694d566f5c8,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013902]⟩,⟨2,0x1930e119e66d31b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3f73d2627e81687c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013702]⟩,⟨2,0x3d190cf86bc19284,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x67d278bb0c94c750,0x210101000110,[.raw 2 0x3dddfd7 10 0x13002013b0209020006]⟩,⟨2,0x1cf1b2978ae22a4,0x210101000111,[.raw 2 0x3dddfd5 10 0x130020004013b020904]⟩,⟨2,0x1337da23d16aee20,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b024b38039037323403db2e192c012a0e293223141d141901be16019615078419]⟩,⟨2,0x21c1627f065a1784,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xf73f6957fbd21f8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x22c569614e71324,0x211011000010,[.raw 2 0x3d75ff7 10 0x13602012b020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4580.length) := [(0x4de52d02e848a80,0,26),(0x11bf8869eec104b50,0,32),(0xd8093f93a56bf94,0,38),(0x26f42872753d60988,0,50),(0x8c456482603875fc,13,57),(0x2a07b80f59b5ade0,14,22),(0x47e7ddc96e1b14a0,14,29),(0x2f645dd0debc1ef0,14,31),(0x2ba3456dc82b2f88,14,36),(0x424acabe353d7c28,14,49),(0x2f17c54a9daabac4,14,59),(0x218075718f9202f8,17,34),(0x47110f5783981f24,17,53),(0x44cb50f82600deb0,18,29),(0x1ab9366a30c5d6640,18,35),(0x7f5c5597d71c721c,18,47),(0xdad10e71178c1d4,18,52),(0x67701f3c60a74ffc,18,54),(0x5dd06f267f044e10,18,56),(0xbc9a1aaf522c9c0,18,59),(0x167c82eda3d8dd0,20,24),(0x2b692a4f5f0ab578,21,52),(0x16c6ab076f06f6b8,22,22),(0x1f11801aa24e218c,22,47),(0x6fd9e9653cae53ec,22,48),(0x63bfab5ad9f4d6f4,22,57),(0x17c551b7d66ed0e8,23,24),(0x37af458c6bb8eed0,23,25),(0x1a4f10d70dcd7bb8,23,29),(0x12bab0fd9d553d54,23,52),(0x11e15ba3e1b60228,23,54),(0x28434152d234b094,23,55),(0x51acb548727bbec,23,56),(0xc85593afed42bcc,23,59),(0x268770c79f592f40,24,31),(0xd97818a1c6008778,24,34),(0x46fa094f5925edc,24,42),(0x10cbe8c335a700f7c,24,44),(0x8c284cb068696634,24,46),(0x260c379a85279cd0,24,52),(0xedce2edcac7be458,24,53),(0x8776cd56026b7780,24,57),(0x55d5ac2cf18bea00,25,29),(0x69302d52e62a828,25,36),(0x443755308b6b9158,25,59),(0x128bf2bb6bb27d00,26,29),(0x2d1e8859ff88ae08,26,31),(0x3cdfbbff4972efb8,26,53),(0xc4c565fab92b495a,26,59),(0x71e6e7adfe2bd56c,28,52),(0x2f6c0d9f68c68b48,29,43),(0x22fdd6504cea7f5c,29,44),(0x41c6cc54df56f640,29,50),(0x24955f5e75e1e014,29,54),(0x104e86c59dc810ed0,29,57),(0x1c45896d8851c148,31,54),(0x224b5950c463a764,31,55),(0x64f6adcdaff104ec,31,59),(0xc501eb20340b6150,32,36),(0x39c67fafe2010038,32,52),(0x5cdb2f838839d6f4,33,59),(0xbc14d03de42849ac,34,43),(0xb69950366683efb8,35,36),(0x907a89d3961e24dc,35,53),(0x14a3cd9d1ece539c,36,38),(0x5415395318664d6b0,36,58),(0x1bf2fec67204c40,38,46),(0x5f54c411987bff3,39,59),(0x84f915014e99f38,40,55),(0xffce38e6ef27514,40,56),(0x3f80fcd13c354b0,42,43),(0x128dd3d84ade7d274,45,54),(0xc9844f158607c5ae,46,47),(0x119fa73cc344f978,47,53),(0x1f503f0395ed2a67c,47,57),(0x4ac23cbc1b55b61e,52,52),(0xe14dfeb72ed39fb4,53,57),(0x1ca06a4bb84599adc,53,58),(0x16446bc2f9b5a9690,54,54),(0x1abf08a52780fb0d4,55,55),(0xd1d07f3a53f72943,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4580

namespace W113Vega13.C00.N4581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14834291755fc7b45c12c,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0137013006012a01290128012701261421141a461801af11]⟩,⟨2,0x23ee80353341580ec80bc,0x110201000110,[.raw 2 0x35fdfd7 15 0x130021e3a053701280a210c181e0b]⟩,⟨2,0xee2242abb1bff982965e,0x210101011001,[.raw 2 0x3dddd7d 31 0x137025f3a28390f36053528300a2f0f2e732b01260418020f1e0e100d6e1b]⟩,⟨2,0x134a5b7bbb1cc4fe1fdea,0x110101011002,[.raw 2 0x35ddd7f 8 0x13702013a020204]⟩,⟨2,0x388d99cb8b899c0f4998,0x110101000021,[.raw 2 0x35ddffd 25 0x13a01370130060536052f052e052d052b061a0218020d0f11]⟩,⟨2,0x24dda632b4813bb2a0ac4,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3a05361e31192c01270c0e0a0d550f]⟩,⟨2,0x8a91f9dcd85501539d60,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3a3c370536052f372e0229141618157311]⟩,⟨2,0x14aa1c6f61e7ac3e85c4,0x1001012100110,[.raw 2 0x1f777d7 8 0x12e020204013702]⟩,⟨2,0x7ca6c6ab320594216266,0x1001210100110,[.raw 2 0x1f777d7 27 0x693a018230012a0a1b0a1a0a193e180a140a130a1001b415013702]⟩,⟨2,0x10f1a0fbb6db629644afa,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0xdfcb943f285d81de737c,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e3a05361e31192c01270c0e0a0d550f012b02]⟩,⟨2,0x3b3a769d5a63c4497080,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa7f3f631efb3642747e8,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x95705b9054feb93e7228,0x110101010021,[.raw 2 0x35dddfd 12 0x13a01370130020408013902]⟩,⟨2,0x172f171e7651f5a9926fc,0x110021000111,[.raw 2 0x35fdfd5 23 0x132020a3a0a370a360535052f0a24021908180a031413]⟩,⟨2,0x6f3ffd7e0e6f8c7f190,0x1001010200111,[.raw 2 0x1f77fd5 31 0x13a0202041437053605350534052f0a2e052b0a230420021d021902101919]⟩,⟨2,0x502b5604a7a7d2d4264e,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0x68b669af37a136045604,0x1001010111021,[.raw 2 0x1f7757d 23 0xa3a0a370a360535052f0a24081a02190a031413013002]⟩,⟨2,0x30c2d432a97c1df932f0,0x110100211000,[.raw 2 0x35dfd7f 18 0x13a01370136012f012b0a012e0202020006]⟩,⟨2,0xa77c9df958222de7c4e0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53a0532052f0a22021d021802160215020e0f130137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4581.length) := [(0x21bfcdac0521a424e8e28,13,14),(0x122855525a277a386910c,13,45),(0x42b2bd3c5cdb911eae8e,13,49),(0x454f12fe13b8c9c9076c,14,14),(0xedc561d992f6a8f24218,14,16),(0x128954877254666a6ab94,14,22),(0x15e5a258a1d72a1654e48,14,31),(0x5e9de0ac390ad8208640,14,49),(0x1e93e2296c28caa9b5ad8,14,53),(0x411911a67aed896ba720,15,43),(0x185f7848e01f2293fc2f4,16,26),(0x1e9ac9ecbcbc5f25f432c,16,33),(0x1069be7e210d3c078cb0e,16,43),(0x48f10e5e034d87aa2318,17,17),(0xf9897051d4bf4d20581a,17,43),(0xa990b20819b9c142a6c4,17,46),(0x131c978c08c4823a14c44,17,54),(0x263c086b8d913b4d0c80,18,25),(0xa4c5462d6b9be04aab08,18,32),(0x2b5fd353890265c97c8,21,40),(0x1135f66c45e0b41c3a48a,21,52),(0x5a12aeaeed8d788ee8656,21,58),(0x423e86d93a035d003608,22,22),(0xb7f2df51f8b6b93da78,22,31),(0x15eb80c7ff79264325ea,22,49),(0x108f1c033e131244a04a4,22,55),(0x4216b6b99c3f8671c5fc,23,29),(0xca01a5f2f2fa28682084,23,35),(0x31e3cb916b06b09fefcf2,23,47),(0x468bbe8b248cc5fae4a10,23,54),(0x24e413f9ccf870f1003be,23,56),(0x14b8c184208b67fc346c,24,32),(0x3b41f9eda7f6bb304f98,24,38),(0x19a468b32fd65548d000,24,39),(0x62b17bad7548657a41be,24,40),(0x91d0ae78af373a6ca52,24,46),(0x69903eaf66ac6f0b1a8e,24,47),(0xf3946b81feee877172f4,25,25),(0x2d012d94ccfab1f0d098,25,28),(0x1266e1f28daf16beda37c,25,29),(0x4e4d6e9b52de4ed7e0d6,25,58),(0x2d3378af6c48834a9f550,26,53),(0xbdabecd616ec9639132e,26,54),(0x3de63d524a9d277f824be,26,58),(0x4369f22ab95b8e574104,27,29),(0x22ba48ca7ee1bb74d77d2,27,54),(0x1ac0918fff98dc5b867dc,27,56),(0x2537f30a4acade0bf4b6,29,46),(0x4a95ffb0378f6ad4774c,29,48),(0x32ef8cb4af96b3651e1a,31,47),(0x20d41e2e00b43bae08ce8,31,54),(0x1acabdfff1d23987f94e8,32,32),(0x28e9889c32ea80ad64870,32,43),(0x2ab98a28d0b16b3d25bcc,33,49),(0x50b1093cfaac90dbef460,33,54),(0x32a7fdbc4fca33aa7508,33,56),(0x29950f7a87b3582da01a,35,40),(0x3a74daae21bce2c03057,38,43),(0x12c6488d541d4a6dc8f,38,46),(0x166a523f8e564e77cda2,38,47),(0x1499a21fbbc639db97da9,38,58),(0xbd1560b1949978e52c03,39,47),(0x3c72f4397c630f98f94c,39,48),(0xdd2dda630836e18f4625,39,54),(0x6d9c32ab79d0450556f,39,55),(0x4bd29944b54f8f28bd61,39,56),(0xccac03baa780b4e798c5,40,55),(0x4c7605648deefb8ae80b,41,55),(0x27331745a9d8bd2a7d84,42,43),(0x3c2d1c98530005193dc9,42,48),(0xb7fd89a9dba1a78a3d2,42,56),(0x66b86eba49f9dd403a77e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4581

namespace W113Vega13.C00.N4583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x244fc64d379000e44b25270,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x134449f0047c516fdda50ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6b13971c1eb597f74cb148,0x110102011000,[.raw 2 0x35dfd7f 10 0x13902012e0202020006]⟩,⟨2,0xfb01e5857ee4fba4797ce0,0x110101012000,[.raw 2 0x35dddff 10 0x139020138020c020006]⟩,⟨2,0x276cfe0dc52e11e8a72fe28,0x110101012001,[.raw 2 0x35dddfd 8 0x137020138020c04]⟩,⟨2,0xdfd43298ee410e1049dd34,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x16fdf4f7703c66a52c8408,0x1001010102111,[.raw 2 0x1f777d5 10 0x138020c020006013902]⟩,⟨2,0x124dfc923bf12ffa4e380c8,0x1001010102110,[.raw 2 0x1f777d7 8 0x138020c04013702]⟩,⟨2,0x123523ed6a07b72011f3984,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4583.length) := [(0x1f2d1fe3c9d6b8519cb73a4,0,13),(0x5debca6583db7e9627232c,0,29),(0x21b82fdd1474fbf8dfb3ac6,0,40),(0x385ca6062cbd236fe3605a8,0,54),(0xfac6fb3ede26d97521be5c0,2,36),(0x736a43e0d280efb42307f40,12,14),(0x29cf30aa5bf43edf86cef2c,12,22),(0x1b16ed389d1f5f8328c340,12,42),(0x1470605c1ad90f18318121ac,12,53),(0x14e27fc817ffa3394eb1250,13,18),(0x57869faecab8d05d384e5be,13,56),(0x1fad91c53662238436bff0,14,14),(0x185b8cf874f4bf32e12b9f8,14,29),(0x4af32985a64121e4c49d18,14,36),(0x2cc1d4b698b31a23073d392,14,48),(0xb0a915094b49e362710ce8,14,53),(0x599a5c6e5d231b6f81df7a,14,54),(0x1fc6f433bba8ca3029a367e,14,56),(0x8ec6eda0b08e69520713c0,16,24),(0xe982c69442b7e6426f9218,16,48),(0x1bc226b8c0e67f722e50dd4,18,25),(0x204cb321965789a8e3c6ed0,18,29),(0x185d9b8e3104ebc93606890,18,34),(0xa24a6b68d1163b2b6767982,18,43),(0x6f241e1dd5d3a4c8675b7c8,18,47),(0x5ce3d6bc75966af8ae2431e,18,57),(0x221b8f8630b5cb8b85eff4,21,53),(0xa2cf1c9ed99735c78fe8d0,22,22),(0x489da42288aab5328e1038,22,24),(0x1748752e0a90d3e28c0f59c,22,48),(0xaea698a75a98fa443ff4e,22,51),(0x40c8f831bdefbf41404f0ac,22,53),(0x1cc2fb98b4547b920dec60c,23,43),(0xc5750fd1b34cfa7276d340,23,54),(0x2c15ffcaa8912a695d3488c,23,57),(0xace45cf294d2b89c6e48bc8,24,34),(0x20d34f2ae8f25f200960f50,24,36),(0x4d9eea19219cbb57d3fefd0,24,44),(0x88640d1978cb591bf2b0a04,24,46),(0xc4d05f5d18449df0725b7c,24,48),(0x35b10a12ed929e44df5fa5a,24,52),(0x4a0b1e6837e53781f140e2c,24,53),(0xf4cf0a461cb6814cdb819c,24,54),(0x2fcbca3586d48be22bfb4d8,24,56),(0x842f053dfae4c4713a5d4f8,25,36),(0x1f217c531aa48f0af96c89c,25,53),(0x4f4525961d460aedd539568,26,36),(0x2471f829bbd37ee9c939ebc,26,53),(0x2b1a8d18ff1c3a30370b7e,26,56),(0x79fbad0c3cebba47d525448,29,36),(0x260606c7a94907517fe6b8,29,43),(0x39c7103e250ccfc5f8c26a,29,44),(0x639e5c4e2b35ef96f1a7974,29,46),(0xf9150d877309e3ea9a1052,29,48),(0x27b2fa1939705cbb506022,29,56),(0xc22469bcb6bffa507ae09b8,32,36),(0x1dc5c04710648ddaf78dda0,33,36),(0x3ef3944e284a1ed06709e10,34,45),(0x27267a7bb1759890028d3674,34,56),(0x22ac5f7344206d573d3f7818,36,47),(0x218dcbcccf70e57e79261a00,36,50),(0x3b283b83a2594f1513165e,42,57),(0x3f13bcf8441698a8ddb2da,43,45),(0x17e92eaba53a920847b2f7e,43,56),(0x1fec28c3bd80c911407393c,44,57),(0x5af987fe722b15befb48e6b,45,52),(0x7d3ac470606b1b4c4fa63d2,47,53),(0x6696fe4bf5152cc5070131a,47,56),(0x63768bf165e7aa24b6a5ae9,48,52),(0x1271a0e66b90d33ba9c2788c,48,53),(0x6c3d78a6bdcfcf2f9430860,48,54),(0xb72f0a21ed9289746f4cfc7,48,56),(0x1a2f9dd75b2545e15209962,49,52),(0x254ee0e9c702929a2e7334e,50,57),(0x14a218dbf6cfac7158509a5,52,55),(0x1d08985c1fd25d1dcddb17e,52,57),(0xfeba21aa0c4d14315c49df6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd2a7ce886f1768b97be538,![0,4,-1,2,2,-4,-3,3,0,0,-2,3,0]),(0x4ba04e866f16837d6fe68,![2,-11,-5,4,2,-10,12,11,-8,-8,8,1,40]),(0x62103de2da3aeb91815e0,![40,-2,7,-11,-2,-13,5,7,8,-7,6,7,-21]),(0x197885a52ce4ae1836878,![3,-38,23,5,-30,40,-11,-31,-16,-18,30,7,6]),(0x78de7e28e45085260030,![12,-25,-40,-38,26,39,23,-27,8,0,-33,-28,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4583

namespace W113Vega13.C00.N4584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x52431efa4778b04c3990b472fc,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013902]⟩,⟨2,0x98c1351aa5c4bd6cc24a6d098c,0x110101012001,[.raw 2 0x35dddfd 8 0x137020138020c04]⟩,⟨2,0x859f2e4d94ac82e024c24c934,0x110101211000,[.raw 2 0x35ddd7f 31 0x5385a3719360f350534142f2d2e0a2b32221820021d08190610691b013902]⟩,⟨2,0x8c3fd943cf0ee7b5d3c5e5d2a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4bc0deeb1ebba4a28a5088c9e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x384429f9414457d6a6344acea0,0x1001010102110,[.raw 2 0x1f777d7 8 0x138020c04013702]⟩,⟨2,0x1fc589c36e5e26631a513ed070,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x55b8f2671e040995b9c6e0c1b4,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x540c65594935df6f77b4990f8,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa390534052f0a22021d02160215020e020d14130137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4584.length) := [(0x17d18ae816c6396d51994b95b8,3,13),(0x205a97c516722567e7d73936192,3,54),(0x213bc5b624873ca00df55c17c8,12,14),(0x57429d72c165cf022cc843af60,13,18),(0x112fdf53b5cc0b301df41caf988,13,36),(0x123625c53005634ba62605792,13,56),(0xaeed7bfe44c235a30ce702e690,13,57),(0x368876172bfeb7c6fbb4846718,14,29),(0x5a5327c1c392928cf8abf702f0,14,53),(0xa1d12c034ff0f2e2db668fdb6c,15,56),(0x18f435fb0ee56e7d95b3f2a0c8,15,57),(0x1b32ce2f3ccbeec2b67a657ba8,18,25),(0x4feab9966b0e23c5e2832bd274,18,29),(0x1fd87d28dd1fa3bfc6bf1f31aa8,18,43),(0x28ab363790e36a180e4fa9378e0,18,47),(0x14fe76e3da6cbfa0526b164310,21,53),(0x5c45379d1f62b2b9fcbd12df68,22,24),(0x2b8411af7421373b083d5c7548,22,54),(0x5178e8242ad1cda9b996e3944c,23,43),(0x33a787e4078b7a494fe684dc20,23,55),(0x812c492c2f65c100e9863de28,24,29),(0x1a2e703b1aa1da64493d7feeeb8,24,34),(0xf0b594df112ab26d497df88238,24,36),(0x582568ff69316021fa9b440fa0,24,44),(0x15207ae64a2fda44e404ae7666c,24,46),(0x34f4656f402085ff8090c71498,24,48),(0x57030ab4ea78cd8336c22b7110,24,52),(0x13c43a5b536dd5e5ff9bccc5c68,24,53),(0x1bbdc79b6d6373707901a137188,24,54),(0x24ace943dd2b9dc64500dd8690,24,55),(0xcc105bde9666f5bd3a6dc16a14,25,53),(0x48c25415c58ce19c21f4a20890,25,55),(0x1dc3c39012b0230b640eaa58f50,26,36),(0xec99c4407177031a720ceae4c,26,56),(0x4a9781938390db9b23126f1de8,27,55),(0x1f36568fa5fea963804595db80,29,31),(0x1acaf7a54fccdf1303a99118b8,29,43),(0x16384aec3624d917cd8a80fd350,29,46),(0x84e2cc97c32fd4c9c4a106ac34,29,48),(0xac832c437a87a0ba51e5b2992,29,52),(0x4c55be96a011f824d2a3e105aa,29,54),(0xe07e1b7e38b00785e1e66badf0,29,55),(0xcd315b247e8dd5721d5a6f6928,29,56),(0xd9f9c7b12e1b371bb0a9c856c,31,54),(0x3a85bc42947d38ef5067edb5ec,31,55),(0x269c945b0504fdfcc128f634520,32,36),(0x2670da4f2ec154ea8e18173d600,33,36),(0x9e65aa66fd4cc5077037b45dd8,33,53),(0x4bab394d9b3cadefb6274cf595c,34,56),(0x24c61e8605245636991ee06bfc,36,38),(0x9dd6ae4cd4c960ea62b92e14a20,36,47),(0x301bda5a46810ee4967951df240,36,50),(0x838861ecef7d5e846e3f05c41,40,48),(0x34163e719828a028353b23ed0a,40,55),(0x54b045a803931bd83ffd1b822,42,48),(0xcf84596bc1cd738a5137d29f1d,43,48),(0x119cc5948514ba21ba0e76d2a52,43,55),(0x1a236412d8e35b0c3d870b04761,43,56),(0x1656211dd0a1eec55f463b71da6,43,57),(0x2d2fa38124f3686d985229b7cb8,44,55),(0x12356675c7e1ec97150fbf69926,45,53),(0x3bf878c35533c82538323f30918,45,54),(0x4767c96fe2b6179ef7b164124e,46,47),(0x804ddc1974df091f5bc98b5690,46,49),(0xf8c626b3f3d682e8675bc7226,47,52),(0x183faaaebb1a3df9a6137385ee0,47,53),(0x3513bb51eaf2389592e5719a980,47,56),(0xb95fc2fd52b73b96fa419b9190,47,57),(0x2b1b3db9d0dc49249a8be4f4142,48,52),(0x69c4c6bb0fccff96ac4c76463b,48,53),(0x657134fd06f194ff0af42969a1,49,54),(0x3a7450eb4ce3e79a275b67e3fd,53,56),(0xee617df37d9da6e76b6b415234,54,55),(0x46fa046976889903b3fe6cd837e,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21636b62652d5c6f16a92bfbb8,![0,4,0,3,2,-4,-3,1,0,0,0,2,1]),(0x176c932c72dac68dc92cfa9c10,![1,-4,3,0,-3,3,0,-3,-1,-1,3,1,3]),(0xe936627e658e97ace2f3cead0,![0,1,-1,0,1,-3,0,4,0,0,-3,3,0]),(0x2f434b03b367e2be6ad872f0e0,![3,0,-2,-3,1,2,3,-1,0,0,-4,-2,-1]),(0x1e751daf79bafd9f766906a1f0,![4,-2,1,2,0,1,-2,3,-1,-1,0,-2,-2]),(0xc7c2166ca7f6db75352c4638,![11,11,-37,-34,14,-7,23,29,7,5,-40,0,-27]),(0x4db324a46511169653868fb8,![20,-31,-7,-12,-5,40,-1,-6,5,-10,6,-31,-9]),(0x790454593238c316dc360e10,![24,7,24,-3,-19,-23,6,40,-6,-23,22,-15,-12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4584

namespace W113Vega13.C00.N4589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8bf810040dda2a22de,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013b020004]⟩,⟨2,0x3d4040729b8dd3875a,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013b02]⟩,⟨2,0x1fbbf96c665132f608,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0203903a7d3902de347d2e01af2c072a0229102802de23018c1d02ac1901d21601fa150bdc1b]⟩,⟨2,0x430f9ff1a9d5f86232,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34b2c1bd2a7e83fe08,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020004013702]⟩,⟨2,0x2236ffd48461ab7b26,0x1001010111201,[.raw 2 0x1f7757d 8 0x13b020004013002]⟩,⟨2,0x13ed19e00e52bac2d8,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340a31052c052b142414230221061c02191913013702]⟩,⟨2,0x52657714f7703f1aa6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x21f912d3a1ae296cdc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x985b417e6237219b02,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1370205340a31052c052b142414230221061c02191913]⟩,⟨2,0xdb30aef5a6b8287e4,0x1001010100210,[.raw 2 0x1f777f7 8 0x137020138020004]⟩,⟨2,0x258a850f99074c0620,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0xa31adb5eb5d388524,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4589.length) := [(0x1d4d79876fd4cb2436,0,38),(0x4b4fc843761b0f52a2,0,40),(0x331bd16c24d8caa9e,0,42),(0x3258df08b9b77c5fbbc,3,13),(0x1d88299760b9ad5cde,3,41),(0x2d1e3a57ce1bc5f628,13,26),(0x19e68e5d5ac5e34180,14,31),(0xb9380377e3dfab9b88,14,34),(0xc032d38bcdb8e26aac,14,44),(0x8718df73d9314ef608,14,50),(0x176c609eb245db1e7c,14,55),(0xd551e63e4642b3f22a,14,58),(0x4bedeacb5192de2f0,15,49),(0x8017e0cd0e0a617480,16,59),(0x44b911ceb076deb566,17,43),(0x2d08f210bc4cd36954,17,46),(0xb4563f17434fd67484,17,52),(0x77a6510ae83d3fc858,17,58),(0x1b4f1eaf6b822d1fcc,18,28),(0x529c5d50ec202c1818,18,29),(0x327277d26d5cf84ec,18,32),(0x12cc54717bb292d3c9c,18,35),(0x98e03976ef95380bfe,18,43),(0x367a723cb30105be28,18,46),(0xfdfe7c26c5c29a991c,18,57),(0x1278c259e8fd1aa210,21,52),(0x2a4697ab5bc534043e,21,57),(0x19c9aa49450f63c452,21,58),(0x279339d57d8b74bfb0,22,22),(0x7de7137f0193514456,22,55),(0xb0c914e9e570a56058,23,52),(0x3b5914898ed166d64e,23,54),(0x45d8e55831f6302bb6,24,53),(0x5ff6e8b4f131e3332c,24,54),(0x7b7f80f389e89f8436,25,56),(0xe08c75b7d4a22bea8c,25,57),(0x2822332c289461d9d0,26,26),(0x373004f90ea0a5017c,26,58),(0x7c84e88c581629f1f0,26,59),(0x145c71e5881493278,28,28),(0x206eb38196c44b4082,28,52),(0x32f8648d98d21a99b4,29,35),(0xef4fcd9ed61434326,29,40),(0xe484c476318c2ef9de,29,46),(0x38f47fb03134fbe948,29,54),(0x1a179fa742bed8b444,29,56),(0x982b9404e965f5f4,29,59),(0x58d2f9c5cd9fcea272,31,43),(0x51e95041fc821eb5b2,31,50),(0x5b8d7865bb2f83adc2,31,52),(0x4dcff3479c8c581f70,32,36),(0x10ffddc3fa1dfd2f48c,32,52),(0x3fda8a573a0652a30a,32,57),(0x46ed413b7b01c651d8,32,58),(0x80d1a95a891fccfc64,33,35),(0x10b0d78abe0f320f190,33,43),(0xdd9d08df700ff6353c,33,57),(0xf5c92284122a5e9e24,33,58),(0x64a778e0c755f976d96,34,59),(0x30b27dd1cf8fd39dc,36,38),(0x13c10abb4ec406a045c,36,47),(0x517c0072cdb4a918de6,36,59),(0x18d808ab841df4d0f,38,52),(0xd9087017364a26d32,38,58),(0x95ce06dfac50514a5,39,58),(0xf9e1dde2285df7da2,40,52),(0x17fe7c805e27e1e0d1,40,56),(0xc15638e3b62076348,40,57),(0x16b27b05d3fbff497f,41,59),(0x1b09a6c3214471eb09,42,43),(0x11a37ecb3599eafe90,42,52),(0x185dd2bf28ce300595,42,57),(0x18cadadcafef6fd0364,46,46),(0x1ede41c87a72aa79e25,46,48),(0x8296a9463909d8a7d9,48,48),(0x4d9484dd8d1a546f0b9,53,59),(0x6bc17c67c27c2a1516,55,58),(0x686c8d1505f55ed496,57,57),(0x154dd54cbbc34bcf9cd,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4589

namespace W113Vega13.C00.N4590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd4ace6fda2128d266796,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1c4b4ab099aec7ff265e,0x110101000021,[.raw 2 0x35ddffd 27 0x13b020a3a05370f360530052f052b0420101a02190618020d2317]⟩,⟨2,0x2cadfe0f459342798648,0x110101011200,[.raw 2 0x35ddd7f 8 0x138020137020004]⟩,⟨2,0xf90fe6461966efd76bce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x239b4f8b6b20527a067a,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0203c23b03903a01e13601c834192f01e12e102922285020501d03a41903a41603f41513dd1b]⟩,⟨2,0x19a6f86ecb2195c9e076,0x110101001021,[.raw 2 0x35ddf7d 10 0x13b0203040137020404]⟩,⟨2,0x12214903cb1fcf3910aa,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0204040137020304]⟩,⟨2,0x34d87f0ce40beb3c23a2,0x110101210001,[.raw 2 0x35dddfd 27 0x53b0f3905370a3405320a2b0a23021d041c041914150137020304]⟩,⟨2,0x2c5eb15e9e80e4c26b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d532acedf3bb8ef1de0,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x13c41735d7b8a7e6b798,0x1001210110100,[.raw 2 0x1f775df 25 0xf39143705340a32052b041d021c02190c181913013b020304]⟩,⟨2,0x4949c4a89b73490c0608,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13702193b05340531052b01280a2302210820021c081a02192317]⟩,⟨2,0xd732510c26b85d9fe6,0x1001010201110,[.raw 2 0x1f77f57 27 0x137020304053b0f3905370a3405320a2b0a23021d041c04191415]⟩,⟨2,0x40c8264ee64f06319c66,0x1001010101120,[.raw 2 0x1f7775f 10 0x137020304013b020404]⟩,⟨2,0x23859530061efc573a12,0x1001012100011,[.raw 2 0x1f777f5 8 0x12e020004013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4590.length) := [(0x561bea3b8cd4ff0dd6f0,0,40),(0x261dae4b8c20b998d93c,13,13),(0x13a40c7f30e06a8e4170,13,31),(0x13a423fdbc0bbcbd91ad0,13,49),(0xe46ec1e497e5e042fdee,13,54),(0x7133bebd2d6a0f8704c0,14,14),(0x18866ea8d43375a7f400,14,22),(0x12d9c56275dfef9b15c8,14,53),(0xef1898ff9e1a59e17456,14,58),(0x488e02d47b4eb3437166,14,59),(0x219d65798941427d374,15,24),(0x2b8631d566ec05ba3c98,15,43),(0xe01d51e0dcfec21e0e,16,56),(0x4f2912ae915fdca051fc,17,46),(0x2947f17ad73d3971c038,18,28),(0x4570dacc6c425fd7eae0,18,32),(0xb0dab4d44cb97c4d39dc,18,47),(0x3a02045025307dfc22d2,20,58),(0x1eaa862c0e983e52477e,21,46),(0xffdc1a16617edce907cc,21,52),(0x2ac4b6bbdf2b9ffcd580,21,59),(0xdc6563f47bb5b90ab00,22,22),(0x1a8a92eae487a5afeef4,22,31),(0x10fdd9dffe508d9ea5e,22,40),(0x1b984a12462a99c37fca,22,51),(0xc13aa082e2fb1553f170,23,35),(0x73eab23ae054512315a,23,47),(0xebfde35ef9012cae1034,23,54),(0xf393b14b776c8adfa67c,23,57),(0x1873528b08fc83887102,24,38),(0xdfc966bc881a851975a,24,40),(0x88011db2be93c52a957e,24,46),(0x20a874f7989299471f36,24,51),(0x15f0545bbcd373b2d17b0,24,54),(0xd9fb8dd08bbd2d5e9138,24,58),(0x27ae40901ee772c30db0,25,25),(0x205d20de39e252fca55e,25,57),(0x9122603df0e071222d0,26,40),(0xba917ee9c8934a04c4a4,26,43),(0x1382b8d708e23d4a54b8,26,50),(0x64a23421b9ac97de0440,26,54),(0x262a79e331d42b99f8c0,26,58),(0x1f92bc942e315aab734c,27,43),(0x915e9e81e0dcea60bdec,27,57),(0xa31882f47a568e911c6,27,59),(0x3b0c2bbf117a378c8ad0,28,35),(0x3dab28456fa821cd600,29,40),(0x852cd5926932fa8e7938,29,46),(0x13db02ecf98074a9537fc,29,54),(0x9610c667e2e750a2b72e,29,57),(0x863327842bac815014a,29,58),(0x976c18b5da1206b0b340,29,59),(0xa66cf390b8b44ff60dac,31,50),(0x55955cce3fc4c52ca634,31,54),(0x35de3c8d62d3aa06ddf8,32,32),(0x33dc2bbb30a173978dda,32,43),(0x26ac20331073b31696f0,32,47),(0x3c9c362a96849d22bb94,32,52),(0x2fb39765323c2357c3b4,33,35),(0x6264429e2a8d765d95d2,33,43),(0x3ee68f0e2759a66f7950,33,50),(0x105df56ab901d01a9cac2,33,58),(0x1462bd176131dd87a9644,33,59),(0x1a8db6d742fd20940251,38,43),(0x136abe3f1fa4b0542033,38,52),(0xd8e792abbe251a0762b,38,55),(0xaedcb085f134ac7d8fe,38,58),(0x2733c8573e530099d840,38,59),(0x316c8df30c07fdff757,39,55),(0x37dabc1f94195b42fdfb,40,56),(0x6aa8379db582accd401,41,56),(0xfdc4ccefb1a90609826,42,43),(0x5bb266eb36e58cd768b,42,52),(0x67446dd231399f43927,42,57),(0xb9a82c65422cf92f132,46,46),(0xf4d4ba3d1502b66815ca,46,47),(0x5c7d90f0576918bee1e4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4590

namespace W113Vega13.C00.N4591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24438,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2124b,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013a020c020306]⟩,⟨2,0x1dcbf,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013a0131012e020308]⟩,⟨2,52014,0x110101001210,[.raw 2 0x35ddf77 8 0x12d02013a020c04]⟩,⟨2,8258,0x110101011200,[.raw 2 0x35ddd7f 8 0x138020137020004]⟩,⟨2,67481,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020004013702]⟩,⟨2,0x1afa2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,6230,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340a31052b0a241423021f021d041c02191413013702]⟩,⟨2,18164,0x110101210001,[.raw 2 0x35dddfd 29 0xa3a143905340530052e052c052b28242823041d061c23170137020304]⟩,⟨2,40099,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3905340f2e052c021e021d021c0419081602151e15]⟩,⟨2,60772,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1370205340a31052b0a241423021f021d041c02191413]⟩,⟨2,0x21c6f,0x1001010101210,[.raw 2 0x1f77777 17 0x137020304013a0139013801300200020b]⟩,⟨2,55513,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,33163,0x1100101211000,[.raw 2 0x17ddd7f 25 0x131012e012b060a3a053405320530052e0a22041d06161411]⟩,⟨2,3119,0x11010200111,[.raw 2 0x3d77fd5 25 0xa3a053405320530052e0a22041d061614110131012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4591.length) := [(12985,0,0),(25059,0,1),(25454,0,2),(25176,0,3),(25307,0,4),(24392,0,5),(24555,0,6),(26007,0,7),(25218,0,8),(25528,0,9),(25131,0,10),(25672,0,11),(24887,0,12),(0xfe0ed,0,43),(0x12686f,0,56),(12654,1,1),(25625,1,2),(25207,1,3),(24606,1,4),(25245,1,5),(25096,1,6),(24747,1,7),(25285,1,8),(25231,1,9),(25300,1,10),(25386,1,11),(25564,1,12),(13157,2,2),(25196,2,3),(24770,2,4),(24363,2,5),(23815,2,6),(25568,2,7),(25067,2,8),(25036,2,9),(25389,2,10),(26247,2,11),(26275,2,12),(12574,3,3),(25172,3,4),(25125,3,5),(25160,3,6),(25165,3,7),(25173,3,8),(25192,3,9),(25170,3,10),(25190,3,11),(25143,3,12),(0x11ee28,3,13),(0x25aa5,3,15),(0x270c4,3,16),(0x1de05,3,22),(0x1ac3f,3,47),(12470,4,4),(25840,4,5),(26146,4,6),(24399,4,7),(25449,4,8),(25739,4,9),(25154,4,10),(24457,4,11),(24341,4,12),(13049,5,5),(25633,5,6),(24896,5,7),(24763,5,8),(24544,5,9),(25149,5,10),(24294,5,11),(25410,5,12),(13115,6,6),(25556,6,7),(25019,6,8),(24773,6,9),(24798,6,10),(24329,6,11),(24304,6,12),(12411,7,7),(25724,7,8),(26119,7,9),(25217,7,10),(25286,7,11),(24242,7,12),(12558,8,8),(25068,8,9),(25073,8,10),(25418,8,11),(25104,8,12),(12526,9,9),(25027,9,10),(25482,9,11),(24939,9,12),(12645,10,10),(25344,10,11),(25654,10,12),(13147,11,11),(25683,11,12),(13404,12,12),(0x75cfd,13,49),(33047,14,29),(98462,14,47),(99490,14,52),(75236,17,52),(16997,18,23),(80008,18,29),(0x1df16,18,43),(0x71bdf,18,52),(0x7ae02,18,56),(0x2d7b9,18,57),(0x23aa4,22,43),(40740,22,54),(19680,23,57),(0x1b8ca2,24,34),(29545,24,46),(0x6fcc5,24,53),(0x87637,24,54),(2923,28,52),(0x4f41a,29,35),(2836,29,40),(92378,29,43),(0x18fec,29,46),(68904,29,49),(0x2b182,29,54),(0x2f14a,29,57),(39233,30,52),(23518,30,57),(0x41b2e,31,57),(0x289c6,32,52),(0x1eae9,32,57),(40407,33,52),(0xb0c14,33,54),(0x4fa5d,33,57),(0x75eb6,34,43),(0xeaf5d,34,49),(0x11a677,34,58),(0x2cc2a8,35,36),(0x77f8b,35,52),(0xeaa64,35,53),(0x2ff12d,36,49),(0x31eeaa,36,56),(0x5deaf0,36,58),(0x13f42e,43,45),(0x63908,43,46),(0x144920,43,49),(0x5621b,43,52),(41644,43,57),(60369,44,56),(0x1801d5,45,52),(0xc78b4,45,55),(0x107ca5,45,57),(0x177757,46,53),(0x13fa47,46,57),(7346,48,48),(0xb73fa,48,55),(0x13f626,49,53),(0x22490,50,52),(12811,53,56),(0xfbb8d,53,58),(0xd44f9,54,54),(0x65a90,54,57),(0x13a148,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(262,![12,-14,15,0,-36,13,19,-40,17,27,7,-5,-12]),(47392,![1,1,4,0,-2,-3,-4,0,0,0,1,4,3]),(344,![15,10,40,0,-23,-26,-38,3,3,5,9,36,30]),(860,![29,-10,-3,0,4,-28,4,28,9,20,-8,9,-40]),(1863,![40,-35,3,0,24,27,-35,0,-17,15,12,-27,13]),(0x23445,![1,1,1,0,3,1,-1,-4,-3,1,-3,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t4591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4591

namespace W113Vega13.C00.N4593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,26854,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020004013702]⟩,⟨2,66807,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340a31052b0a241423021f021d041c02191413013702]⟩,⟨2,0x4715a,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013a020004]⟩,⟨2,43516,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013a02]⟩,⟨2,0x19c0a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ad12,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,59760,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310a2e052c0a22021d0219021604151413]⟩,⟨2,42859,0x1001010100210,[.raw 2 0x1f777f7 8 0x137020138020004]⟩,⟨2,0x231be,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1370205340a31052b0a241423021f021d041c02191413]⟩,⟨2,42348,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,67565,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4593.length) := [(17582,0,0),(35021,0,1),(34614,0,2),(35035,0,3),(35354,0,4),(35218,0,5),(34695,0,6),(34518,0,7),(34671,0,8),(34859,0,9),(34767,0,10),(34754,0,11),(34654,0,12),(0x296f2b,0,43),(0x4969a,0,48),(0x1dd298,0,49),(0x331057,0,52),(0x270835,0,54),(17040,1,1),(35536,1,2),(34081,1,3),(33959,1,4),(34996,1,5),(35186,1,6),(35174,1,7),(35446,1,8),(34874,1,9),(35054,1,10),(34879,1,11),(35250,1,12),(16950,2,2),(35338,2,3),(35960,2,4),(35457,2,5),(34997,2,6),(34144,2,7),(34201,2,8),(34917,2,9),(34644,2,10),(34286,2,11),(34093,2,12),(0x32673c,2,49),(17081,3,3),(34187,3,4),(35070,3,5),(35184,3,6),(35012,3,7),(35479,3,8),(34884,3,9),(35095,3,10),(34879,3,11),(35139,3,12),(0xc48b0,3,13),(0x9d5b0,3,14),(0x136103,3,35),(0x189916,3,47),(0x153abc,3,58),(16879,4,4),(34626,4,5),(34767,4,6),(35498,4,7),(35701,4,8),(34837,4,9),(35083,4,10),(35324,4,11),(35622,4,12),(17184,5,5),(34221,5,6),(35361,5,7),(34986,5,8),(34814,5,9),(34840,5,10),(35370,5,11),(35286,5,12),(17388,6,6),(35281,6,7),(34822,6,8),(34860,6,9),(34942,6,10),(35267,6,11),(35085,6,12),(17133,7,7),(34526,7,8),(34918,7,9),(34806,7,10),(34374,7,11),(34337,7,12),(17197,8,8),(34909,8,9),(34748,8,10),(34730,8,11),(34485,8,12),(17437,9,9),(34896,9,10),(34936,9,11),(34945,9,12),(17430,10,10),(34887,10,11),(34782,10,12),(17257,11,11),(34476,11,12),(17165,12,12),(10014,14,36),(42983,14,52),(0x191eb,14,54),(62556,14,57),(91483,18,29),(46361,18,36),(0x81c73,18,43),(0x43ca9,18,48),(0x3c29c,18,49),(0x6f30c,18,52),(29761,18,53),(52126,22,43),(1518,22,50),(0x31d8d,23,36),(43337,23,49),(4928,23,53),(0x2e8c6,23,54),(0x41382,24,34),(0x302bf,24,46),(0x3922a,24,52),(22913,24,53),(0x33a31,25,49),(29754,25,52),(56055,25,53),(21727,25,54),(31133,26,49),(0x1a16b,28,49),(0x63b94,29,35),(22845,29,40),(0x2aa4f,29,46),(79622,32,36),(0x1e1dc,32,52),(0x609d3,34,49),(0x4dbb5a,34,58),(0x357261,35,36),(0xca4ae,35,45),(0x3ec3e,35,49),(17863,36,40),(0x6524a,36,46),(0x8e6b7,36,50),(0x4aed58,36,56),(0x1a642f,36,58),(44978,40,49),(9878,40,53),(0x45606,43,45),(0x26ba0,43,46),(0x2c585,43,48),(0x4caa3,43,52),(0x59151,46,46),(0x70ba5,46,47),(0x68a55,46,53),(0x577d9,47,49),(0x26f5b,47,52),(0x48a2f,47,53),(0x52749,48,48),(0x307f0,48,50),(0xbfb0d,48,52),(0x45231,49,50),(0xa8100,52,52),(0x972cb,53,56),(0x11faeb,53,58),(0x234bed,54,56),(0xa228e,54,57),(15774,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(665,![1,36,10,38,10,-40,-37,24,-17,-3,-7,27,12]),(227,![12,-26,38,-21,-40,-15,-5,25,25,-2,7,17,26]),(63772,![2,-1,-4,-2,1,-1,-1,4,2,1,-1,1,-4]),(21192,![0,2,0,-2,1,0,2,0,0,-4,-3,1,1]),(1192,![40,-7,11,0,13,24,-34,-13,2,-4,-10,0,0])]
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
theorem conclusion : AffineWireTree.Solves t4593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4593

namespace W113Vega13.C00.N4594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2286edaa276b8b9b988,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7216379fffdf7efe2a,0x110101011200,[.raw 2 0x35ddd7f 8 0x138020137020004]⟩,⟨2,0xab9ac5e9948456b08a,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02323a1436142f0228012702201e19141614150214020d7d17]⟩,⟨2,0x15fb66e343872437fe2,0x110101000021,[.raw 2 0x35ddffd 21 0x13a020536052f052e052d052b061a0218020d0f11]⟩,⟨2,0x1a53a111841a9b2c0a6,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3f9897c55bd79b21c6,0x110101211001,[.raw 2 0x35ddd7d 27 0xf3a053405310f2b01280a2306210420021c061904162317013702]⟩,⟨2,0x38a51bd827ee6bd5b8,0x110101001021,[.raw 2 0x35ddf7d 10 0x13a0203040137020404]⟩,⟨2,0x753d8e1efa05709aea,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x39d527227b54383682,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x130b2f782782763288,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040139020c04]⟩,⟨2,0x481517fd4c7155541c,0x1001010200110,[.raw 2 0x1f77fd7 27 0x137020f3a053405310f2b01280a2306210420021c061904162317]⟩,⟨2,0x57e23d5b75143f8354,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0204020306]⟩,⟨2,0xb07104993b903549b4,0x1001010101120,[.raw 2 0x1f7775f 10 0x139020c04013a020404]⟩,⟨2,0x636a5ebd460dd494c2,0x110102011100,[.raw 2 0x35dfd5f 8 0x13802012e020004]⟩,⟨2,0x215af7992613f19e88,0x1011011200011,[.raw 2 0x1d75ff5 27 0x323a1436142f0228012702201e19141614150214020d7d17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4594.length) := [(0xb329c73b0117894d4,0,40),(0x232727a6090a505318,13,31),(0x3c1a1fa93eea65b5830,13,49),(0x37ea71edce2f92185da,13,54),(0xdbd54b16a7c0d2b8bc,14,14),(0x61b3e4c8cf6e0b2740,14,18),(0x5323831a8ef7cc6e34,14,22),(0x3ee69e31d1e236ffac,14,31),(0xd5083a7fa9f6d0556,14,49),(0x13d713b39142e83b95c,14,51),(0xac105d9ddf3ed491e6,14,53),(0x15059aa453d7a3dd5ae,15,57),(0x155b061828cb37522e2,16,43),(0x174bea2e96adf8972da,16,49),(0x3ebfd085c3f6a170ca,16,56),(0x78973b5b4c49e85ef4,16,57),(0x665c44e5bf1f216f80,17,18),(0x5dd2ddfeacc6a6d972,17,43),(0xb321c9b68428b34c94,17,47),(0x22a9c552538ebad810,18,18),(0x323ebc990b049e8920,18,47),(0x87a996c6c7c0e896b4,20,49),(0x1e31b5dfd5faa32cc00,21,46),(0x1e1fa0f6389549a0f3c,21,52),(0xecd221b854d40f5290,21,58),(0xb103bd13a167d4bc08,22,22),(0x33facba0d000afcd94,22,31),(0xeeabdc717b670fa818,22,43),(0x2202b110104956b2710,22,49),(0x79ab3acc400199e86,22,50),(0x312af680a8f6337594,22,51),(0x1438036d375f7f87e92,22,57),(0x2315ccd3bc213719da0,23,35),(0x1132c5fcf1a83c4828,23,40),(0x202334e3136ded1fdaa,23,47),(0x176f1486156e01c1e6c,23,54),(0x1c7e933de1a42b967c,24,38),(0x387cfe461c55058172,24,40),(0x6f0d37eb82aa88686,24,53),(0x42c277ebcff67c5ccaa,24,54),(0x5000619f16a4b3d830,25,25),(0x1520a39e34ca39a1ea,25,54),(0x3e492798a4f54b55a3c,26,35),(0x235bd614c4834b036c2,26,43),(0x1b44adef9b82ce7cbca,26,49),(0x190828b6cfc660a0702,26,50),(0x4e9f638f8ac8adc199e,26,54),(0x16156d645659b4c4ff2,27,49),(0x37d4292febb5163cf34,27,58),(0x2faf9bfcded70674728,28,35),(0x607423e156e54267d6,28,58),(0xcfc58815edbedf2a2,29,40),(0x2b20d2589d0709ceefe,29,46),(0x283ea1c7a5edee6005c,29,54),(0x24267cc139d21601b9e,29,58),(0x97a0d1fe66a3d218d4,31,49),(0xa0dbece025227031c2,31,50),(0x28789a5cf33fd01c584,31,54),(0x1fcd62f659e05158b48,32,43),(0x15b4f7beb3036804570,32,52),(0x17f92f2c95b2b8035bc,33,35),(0x70bc4d4f3867437eb6,33,43),(0x434e01ba2f30ab33272,33,49),(0x17c42926357076ef884,33,58),(0x2cdda0aab1cb1ae3b6,38,43),(0x26cb380ff2484e367,38,46),(0x7bc6170faeaec8bf7,38,52),(0x7c41730deaa882dc47,38,58),(0x25554ce5d6e41f5fa,39,43),(0x56daca065dff53e706,39,55),(0x88294b895ce58ea26f,39,56),(0x72213a196fd2f5531a,40,56),(0x3202b7db888138fec9,41,49),(0x17e1f502dce9021504,42,43),(0x2d889b5614a98f534e,42,52),(0x3a5af352f8e0563c7ed,46,47),(0xcef5e07463af4654c4,51,51)]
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
theorem conclusion : AffineWireTree.Solves t4594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4594

namespace W113Vega13.C00.N4597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xddebaf77d87bf5bedc,0x110101000210,[.raw 2 0x35ddff7 8 0x13002013a020004]⟩,⟨2,0x1a42f7f07cf682809a,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201380204020306]⟩,⟨2,0x96ff8b7ddba479993e,0x110201000110,[.raw 2 0x35fdfd7 23 0x130020a3805340a31052c052b021d021a041802170f13]⟩,⟨2,0x126f5ab0ce7ccec3aa0,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a3805340a31052c052b02210420021c02190f13]⟩,⟨2,0x1000ba2301f63e1895a,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3805361e31192c01270c0e0a0d550f]⟩,⟨2,0x1644681f2f5e7f2dce,0x1001210111001,[.raw 2 0x1f7757d 23 0xa3805340a31052c052b021d021a041802170f13013002]⟩,⟨2,0x27feba1ae496cb6866,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020138020404]⟩,⟨2,0x7b52b197e4909012fc,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020130020004]⟩,⟨2,0x1103de39c5729fe8e8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x73aac4ff3ca591055e,0x110101211001,[.raw 2 0x35ddd7d 23 0xa3805340a31052c052b02210420021c02190f13013702]⟩,⟨2,0x1841284e2100e2f650,0x210101000110,[.raw 2 0x3dddfd7 14 0x13002013a01380131012c012b0a]⟩,⟨2,0x109890ce1f5c23e282e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x1f34a3a77dbcdbda58,0x1001010101021,[.raw 2 0x1f7777d 25 0x13802030405390a30052f052b0221021d02190218020d0f13]⟩,⟨2,0x248c0366f8fed17b5c,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020404012d02]⟩,⟨2,0x1fceda7bee7d571906,0x210011000111,[.raw 2 0x3df5fd5 6 0x13202013502]⟩,⟨2,0x2d51b0b522f5ff9926,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e3805361e31192c01270c0e0a0d550f012b02]⟩,⟨2,0x1cba22cb626de8edb2,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0x6f6dc14ce7296d8274,0x1011011200011,[.raw 2 0x1d75ff5 34 0x191385536553401c3316e2e022918200a1e221d0a1c2c193616581503b81b012b02]⟩,⟨2,0xe04997f3d06a8685e,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x2699c40b98d2655c4,0x201010100110,[.raw 2 0x3f777d7 10 0x137012c012b06013102]⟩,⟨2,0xabef5a1c48bb46f52,0x1210101011001,[.raw 2 0x1dddd7d 10 0x131020137012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4597.length) := [(0x5d0af29d413830bb70,0,40),(0x787de5030beaef20688,3,13),(0xf370ebafa1b614a50c,3,26),(0x155c03b41afc24de60,14,14),(0x10ee86d6c9f2bbdbb8,14,22),(0x92b70ca86e9b28abb0,14,29),(0x1311347c938874b99d0,14,31),(0x2a75b4ae31b8600012a,14,49),(0x14862b02729d474830e,14,54),(0x687d4a3b361c8d0e542,14,56),(0xbbcc7482c0b5191e1e,15,49),(0x318178ea4293ddcd22,16,45),(0x214f6009eb9a60a440,16,47),(0x40024eec5a90671eb34,16,58),(0x23f623c3985cc999c36,17,56),(0x13ac5ac9c073ed16c4,18,23),(0x4b850f3a4a2a898c94,18,29),(0xb7d3e50f3a39d53004,18,32),(0x4cdcd2d2080ac4310,18,40),(0x14873b817e0c4b55c84,18,52),(0x5d2ac9a728c38160b6,19,47),(0x900980df1553eeaea,21,52),(0x3b03dcb3d6e24abd74,22,22),(0x221c9a8f3babe05944,22,24),(0x28f2ca4e09a5901318,22,31),(0x794d2678e98e4fb3a6,22,49),(0x245e51f52303a8b46a2,22,57),(0x264348ea3484f5fa1c,23,28),(0x112ef14d24e926fb2c,23,32),(0x73ec9840aa9be0cdf4,23,52),(0x699e19125a0c0136b8,24,24),(0x102ed05425732935e1a,24,53),(0x15f476d98872f9f5a24,24,56),(0x26c836958fc2fd780a4,25,47),(0x1c534345b5554033728,25,54),(0x1cd2d08affa138ccbe,26,45),(0x192a24f62720b1a378a,26,47),(0x36e5c6c6d3790bd2c42,26,56),(0xd7b9cb6f6c497bd24,28,40),(0xc035b730e4fb1eedc6,28,49),(0xdacef4eb3498a9523e,28,52),(0x298671efb9820d3318,29,32),(0x2acd3fbd295c809ad8,29,35),(0xb48daf6744bf428a4,29,40),(0x309eb122a9602a1c454,29,46),(0x14bdffdcb7d43b265d6,29,58),(0x818aece54042f478d6,31,43),(0x226af0a4b0cad9afba,32,56),(0xb09004124337010dd4,33,47),(0x1df1cbe7cd68a5d190e,33,49),(0xee563a385a083dd71c,33,51),(0x17bc06be9ccc6380b64,33,53),(0x1627de3bbc7f1d02b9c,33,56),(0x1d762e7b84f1357fa92,36,47),(0x2940704e40a7cda77a,38,49),(0x4e847abd9cdb9f6fd,40,49),(0x9d80f64fbe1e3a333,41,49),(0x39c0221efcae42190a,42,43),(0x1797b26db056a8e4c4,42,48),(0x2b441aa82e95a20bfb,42,49),(0x37f2c79c166bb01b0b,42,52),(0x2342d03f2ab47e18b3c,43,43),(0x6032aa58d7c4d46e085,45,45),(0x16cb83775382a081b07,45,55),(0x311a7d7eab8435d49cf,45,57),(0x33caeec4e9e3df7536e,46,46),(0x1667560655e584e977,47,47),(0x15291ec5f28fe8eeb6e,48,48),(0x5bcfa3b1f05d18ad7aa,52,52),(0x700b71734d9c015d877,53,58),(0x2ed366195c8d6984ab,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4597

namespace W113Vega13.C00.N4598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5beefcf0b9e7510a,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02193a5a3841364131012802270a1f0a160a122e0e280d029817]⟩,⟨2,0xfee2ba6436e1cf0,0x110201000110,[.raw 2 0x35fdfd7 23 0x130020a3805340a31052c052b021d021a041802170f13]⟩,⟨2,0x1c6630d20eaccaba,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0xa70eecce0de10cc,0x1001010101120,[.raw 2 0x1f7775f 10 0x137020304013a020404]⟩,⟨2,0x2cbd2a0f2d4d1b90,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0204020306]⟩,⟨2,0x5a54d7a2d24b0bec,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x755bbb2b1427e28,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0xdb1049e27869b32,0x1001010111021,[.raw 2 0x1f7757d 10 0x1380204020306013002]⟩,⟨2,0x1be6ec9fa5c09b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x189c73e5d396b47a,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0204040137020304]⟩,⟨2,0x22c5c2427cda7ec2,0x1211011000011,[.raw 2 0x1d75ff5 28 0x193a5a3841364131012802270a1f0a160a122e0e280d029817012b02]⟩,⟨2,0x398e124ca00e98c,0x1210011000011,[.raw 2 0x1df5ff5 12 0x1390138013106012b020904]⟩,⟨2,0x8245f63b409b0a8,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020404012d02]⟩,⟨2,0x87a7c2ff8d894ae,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x475cc368fe7da68,0x1011010200011,[.raw 2 0x1d77ff5 12 0x138012f012c06012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4598.length) := [(0x207e56c89b7ef64,0,40),(0x8202aa6790e40904,3,13),(0x2020ee2627b6a6bc,3,16),(0x7e21446eac9042d8,3,22),(0x753f84ad51d128a,3,39),(0x238552729bf05b64,9,46),(0xb6eeddb5c0169e92,13,49),(0x593c273d6b124d36,13,54),(0x201a4288101c0f50,14,14),(0x1208bd484a4ff040,14,18),(0x20366ea0240615ec,14,31),(0x43a999ba2528fe2,14,39),(0xcf4b5350938984e,14,43),(0x1c7249b9d2bb1b4c,14,51),(0x21baee48f112c96a,14,52),(0x7f2a9f218a68304,14,53),(0xe747716b8577524,14,56),(0x65a3db6f2a5ca3f4,14,58),(0x12b2e5025c130bba,16,57),(0x3530571477f7ebe2,17,47),(0x36b327538d252354,18,32),(0x4e534357b0a5c20,18,35),(0x275b697c7b216fae,18,47),(0x68a776ae9405a7c,21,52),(0xa0704fd879b0d54,22,31),(0x21fc4dfcf45fd04a,22,43),(0x68194fcd1e43424,22,49),(0x1da83bb0e38bd00e,22,52),(0x2fcef344343ca400,22,57),(0x428e343618f5154c,23,35),(0x4acff22b4322c8bc,23,54),(0x7160d0b83c2a9c,24,38),(0x168ab7c4a69cd39e,24,40),(0x61d333a42e629a4a,24,46),(0xb9e9a1f54396f4dc,24,48),(0x22b8fe5b5cd4d41a,24,49),(0x44fb1465b1931cf8,24,53),(0x436cc7cd59ebcac8,24,54),(0x85c8c760d8c7154,25,28),(0x218e1650b30f93c0,25,29),(0x3b1aa640c96985ec,25,35),(0x6a0ae7f4383b34c0,26,35),(0x3849f5d087eef320,26,43),(0x50933989fb5b184e,26,49),(0x1d0cb173f0df6d6e,26,56),(0x480971b97c1b6464,28,35),(0x57b2c2a7f4c2c34,29,40),(0xe996eab6abe3b16,29,46),(0xdb0875663bad66a,29,54),(0x326d6258bc53dc4a,29,57),(0x7fa1ee62d983268c,29,58),(0x3c84566cb2734dc2,31,49),(0x71eecb4c7d753c8,31,57),(0x7d5b92f5ff220e4,32,32),(0xd22ac0f29d622606,32,43),(0x62fd1dfdff34474a,32,46),(0x8ea54b77816ff338,32,52),(0xa73c4f4906cf0e4,32,56),(0x7da5e451db0d65b2,32,58),(0x3f1a0fcbc45554a8,33,43),(0xd22fc36c3255114e,33,49),(0xc2acb24c6a91b404,33,54),(0x23d9bdbae2cb24ee,33,56),(0xa2142b1eaf3e70e2,33,58),(0x2939342eab2b3ca,38,54),(0x94fd107b7c3792,39,47),(0x7a4f697854c2fe7,40,49),(0x5a60e51b31651be7,44,49),(0x449c986d1bcea683,46,47),(0xd7196cf25304e28e,47,52),(0xea00bae6f7222b33,50,52),(0x427c7054f67dcace,52,52),(0x580633046cf99438,53,57),(0x7aeaf9ebce9be44c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4598

namespace W113Vega13.C00.N4600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x8e8018b4ce2c,0x1001210111000,[.raw 2 0x1f7757f 14 0x13a013901360204080130020004]⟩,⟨2,0xf1620260a84,0x110201000110,[.raw 2 0x35fdfd7 21 0x130020a3905380534052b021f02180217040d0f11]⟩,⟨2,0x17db4bbbbd5c,0x110101011120,[.raw 2 0x35ddd5f 21 0x536052f0a2d052b042102190218020d0f11013802]⟩,⟨2,0x21e17cf2362c,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201380204020306]⟩,⟨2,0x5ff21795bdc,0x1001210111001,[.raw 2 0x1f7757d 21 0xa3905380534052b021f02180217040d0f11013002]⟩,⟨2,0x16e7b635e330,0x110201000111,[.raw 2 0x35fdfd5 14 0x130020004013a01390136020408]⟩,⟨2,0xe998d0179344,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3805361e31192c01270c0e0a0d550f]⟩,⟨2,0x10ac531d1470,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a3805340a31052c052b02210420021c02190f13]⟩,⟨2,0x33c8629055cc,0x1001010111021,[.raw 2 0x1f7757d 10 0x1380204020306013002]⟩,⟨2,0x26610560bb34,0x110101211001,[.raw 2 0x35ddd7d 23 0xa3805340a31052c052b02210420021c02190f13013702]⟩,⟨2,0x6331ecc9aa20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x6a2bcc90fa74,0x1001010100021,[.raw 2 0x1f777fd 21 0x138020536052f0a2d052b042102190218020d0f11]⟩,⟨2,0x9eee2124dc04,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x206cd3580244,0x110101010120,[.raw 2 0x35ddddf 10 0x1300204040138020304]⟩,⟨2,0x3ffe1fc241dc,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x363ea4fb18e8,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013a02]⟩,⟨2,0x2d875d356c60,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x4b5c4c99b780,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e3805361e31192c01270c0e0a0d550f012b02]⟩,⟨2,0x5e97dc0ce0c,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020404012d02]⟩,⟨2,0x6ef8fc2a9b24,0x110021000111,[.raw 2 0x35fdfd5 12 0x13202013a01390136020408]⟩,⟨2,0xfc98e13863c,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4600.length) := [(0x6760963e64680,3,13),(0xdf89ccfd1f98,3,15),(0x1a5e63b0273f8,3,22),(0x10fdd0c825ee8,3,26),(0x56b08b95abb8,3,31),(0x7503a705a710,13,26),(0x1c65598403ca0,13,49),(0x56406c78b558,14,14),(0x1588fb31ec08,14,22),(0x46a5a4024e18,14,33),(0x160591b95210,14,45),(0x8452ea4b1768,14,54),(0x189d507811b74,14,56),(0x29eccca28ae0,15,47),(0x40832a18d31c,17,54),(0x4fc379398468,21,29),(0x125806d8eebd0,21,54),(0x6ae67a3771a4,21,57),(0x3a7aeaa6a810,22,26),(0x2b6e809767c30,22,58),(0x3de93c6d5eee,23,54),(0x1945553b9dd2,23,57),(0x95dccc22d648,24,24),(0x125c34aef6f94,24,46),(0xe19fe0489204,24,47),(0x880591dd5c74,24,53),(0x44187eb3277c,24,54),(0xe329b3493188,24,56),(0x284aa78ccdc16,24,57),(0x13b7b72242640,25,35),(0x7fe08289f638,25,47),(0x280cfcfb26372,25,54),(0x3600daa3b9eba,25,57),(0x1398f467637ec,26,49),(0x9dbdb9121320,26,53),(0xc729d32efaa8,26,54),(0x2e97426012f1c,26,56),(0x40c73e38978a,26,57),(0x18c2c131a498,29,29),(0x2375ace59e18,29,48),(0xd6a25e6572e6,29,57),(0x898414455f02,31,54),(0x2f3fbd887688,32,32),(0x358efe31a67e0,32,35),(0xc8e041c5205c,32,43),(0x2b2288b30d3c,32,46),(0x240b963b713a8,32,57),(0xaa8ad83e129c,32,58),(0x1d1b78d1b9780,33,45),(0xce5624b1cd0,33,49),(0x29aaf5fdb7e4,33,53),(0x2f99ab079fe4,33,54),(0x1588102b9dcaa,33,57),(0xdbf795671100,33,58),(0x2958a1c5972,38,47),(0x257845e43f5d,38,54),(0x255e96047576,40,49),(0x1059716c0518,40,52),(0x6d0da1fa0d72,45,54),(0x67831c6fddb0,46,47),(0x13e6463326a0c,47,53),(0x2869b2f37d1bc,47,58),(0x26df39fe023e9,50,57),(0x13e6463326a0c,52,52),(0x17aab9649ae86,52,58),(0x151105928a6f2,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4600

namespace W113Vega13.C00.N4601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4ca03f40419aabf8e,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3805361e31192c01270c0e0a0d550f]⟩,⟨2,0x3557f1333a8522daa,0x110201000110,[.raw 2 0x35fdfd7 21 0x130020a3905380534052b021f02180217040d0f11]⟩,⟨2,0x19957185c5b4fa1c,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b020191385536553401c3316e2e022918200a1e221d0a1c2c193616581503b81b]⟩,⟨2,0x1b03577506d62ef50,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0224020306]⟩,⟨2,0x5c9b545a3b9a3ce2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x26d387398d5ccd06,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013a02]⟩,⟨2,0x10283eec6fd7ca5c6,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040137020304]⟩,⟨2,0x17129c8ac2aa3139a,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013702]⟩,⟨2,0x13b536ef53e1b1980,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020404012d02]⟩,⟨2,0x535493eb45bcabc6,0x1001210111001,[.raw 2 0x1f7757d 21 0xa3905380534052b021f02180217040d0f11013002]⟩,⟨2,0x18b4d4bb916a29fc8,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e3805361e31192c01270c0e0a0d550f012b02]⟩,⟨2,0x930c1c46c344475e,0x1001010111021,[.raw 2 0x1f7757d 10 0x1380204020306013002]⟩,⟨2,0x272ba48d34e20dd4,0x110011000112,[.raw 2 0x35f5fd7 6 0x13202013902]⟩,⟨2,0x85a298b1a95ba380,0x1011011200011,[.raw 2 0x1d75ff5 34 0x191385536553401c3316e2e022918200a1e221d0a1c2c193616581503b81b012b02]⟩,⟨2,0xb67fc7d394d183b2,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013302]⟩,⟨2,0x84b5312389ec80a2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13902013202]⟩,⟨2,0x4a2b22a0e6960144,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4601.length) := [(0x5bbc562a762978e14,3,13),(0x84b0c1456f4fd1b0,3,16),(0x6695623807c015fdc,3,22),(0x9793e55edd46c38,3,39),(0x1d4e99edde740d0c,13,14),(0x4c69b0541af9a4a0,13,33),(0x394ffd4a3b4d37ca4,13,49),(0x16ba42acd8c890040,14,14),(0xc74c8429f260b5e4,14,26),(0x1e106b439404e2c14,14,31),(0x1ab45b4ed6adf4aa4,14,54),(0x8051af8d0cfece684,14,56),(0xb2c4aba6215d4fea,15,50),(0x20ed6982929f39ef0,17,47),(0x1ff6d28bb8cd1b27e,17,48),(0x28b1131df8cdaa548,18,24),(0x20ed6982929f39ef0,18,58),(0x247eb5ba5584c13bc,21,52),(0x19e582e0b5878a562,22,50),(0x1b9d0d84adcf07c34,22,55),(0x10d16480e38253688,23,29),(0x284d4407d3a6bcd14,23,52),(0x390e7fa39bc7a384a,23,54),(0x566cfb57279764508,23,58),(0x9b83cc08a9c60a28,24,28),(0x96273c1d228d41e8,24,29),(0x29d824b3491c2e024,24,31),(0x96d941bfba2c5e56,24,40),(0x4efc7d14a692a96,24,42),(0x26b78cbd99e33f692,24,44),(0x337ae015e9c2f3b56,24,49),(0x10c161aa9724043ae6,24,56),(0x23f19682f71a80d0,25,29),(0x30a0319b964a1781c,25,32),(0x27666b85946d4673c,25,35),(0x11b98b080f5ba4ba,25,40),(0xe743d5f614a36428,25,52),(0x80df9cc9a932d4a38,25,57),(0x446189af5554d2ebe,25,58),(0x534183a7bcad2626c,26,43),(0x403b5637f51d0fa5c,26,49),(0xd4199a996263374,26,54),(0x18af3b2949705470,26,55),(0x29acede2fe5d4b610,26,56),(0xfd9f32f9e8007730,29,29),(0x1a1f9965ee5b0459c,29,48),(0x1e9ba1fb649f43200,29,49),(0x59b6d4f7da6204c76,29,50),(0x673f17ed8b503304,29,58),(0x1226fd0bad021d42a,31,47),(0x711d502b886b37aa2,31,49),(0xeb51324bc033eb8e4,32,43),(0x2cd496273ce59408,32,46),(0x1d7e89822b56e8cf0,32,48),(0x6a720e9e4b0fd66a8,32,52),(0x9a3c784bf80a0c93e,32,56),(0x750e9e615547fbb1a,32,57),(0x5c6844f320f3ed33a,33,49),(0x93d3276ec554a8f04,33,54),(0xe84c9a5892a09cd,38,57),(0x2b36127f9e0d1191,39,47),(0xe90db13037cf5c5a,40,49),(0x3242b542d09d3e23,40,58),(0xb4080bd127c9059e9,45,45),(0x1776139b0243e9972,45,47),(0x7c63c7fb4ec4fb21e,46,46),(0x14a70622c363b37d0,46,47),(0x183c9e744262e457d,48,48),(0x231d41b22ac4c693,49,57),(0x53e1c3e79aad67173,50,52),(0xe106d12eb2b4818db,50,56),(0x7378896fe78728e20,52,52),(0xae9824c524d817a5b,54,54),(0x1ffb54315b9608434,54,58),(0x4f1c9acd7c569375,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4601

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4601 : AffineWireTree.Solves t4601 goal := N4601.conclusion
theorem solve4600 : AffineWireTree.Solves t4600 goal := N4600.conclusion
theorem solve4599 : AffineWireTree.Solves t4599 goal := AffineWireTree.combine t4599 l4599 goal solve4600 solve4601
theorem solve4598 : AffineWireTree.Solves t4598 goal := N4598.conclusion
theorem solve4597 : AffineWireTree.Solves t4597 goal := N4597.conclusion
theorem solve4596 : AffineWireTree.Solves t4596 goal := AffineWireTree.combine t4596 l4596 goal solve4597 solve4598
theorem solve4595 : AffineWireTree.Solves t4595 goal := AffineWireTree.combine t4595 l4595 goal solve4596 solve4599
theorem solve4594 : AffineWireTree.Solves t4594 goal := N4594.conclusion
theorem solve4593 : AffineWireTree.Solves t4593 goal := N4593.conclusion
theorem solve4592 : AffineWireTree.Solves t4592 goal := AffineWireTree.combine t4592 l4592 goal solve4593 solve4594
theorem solve4591 : AffineWireTree.Solves t4591 goal := N4591.conclusion
theorem solve4590 : AffineWireTree.Solves t4590 goal := N4590.conclusion
theorem solve4589 : AffineWireTree.Solves t4589 goal := N4589.conclusion
theorem solve4588 : AffineWireTree.Solves t4588 goal := AffineWireTree.combine t4588 l4588 goal solve4589 solve4590
theorem solve4587 : AffineWireTree.Solves t4587 goal := AffineWireTree.combine t4587 l4587 goal solve4588 solve4591
theorem solve4586 : AffineWireTree.Solves t4586 goal := AffineWireTree.combine t4586 l4586 goal solve4587 solve4592
theorem solve4585 : AffineWireTree.Solves t4585 goal := AffineWireTree.combine t4585 l4585 goal solve4586 solve4595
theorem solve4584 : AffineWireTree.Solves t4584 goal := N4584.conclusion
theorem solve4583 : AffineWireTree.Solves t4583 goal := N4583.conclusion
theorem solve4582 : AffineWireTree.Solves t4582 goal := AffineWireTree.combine t4582 l4582 goal solve4583 solve4584
theorem solve4581 : AffineWireTree.Solves t4581 goal := N4581.conclusion
theorem solve4580 : AffineWireTree.Solves t4580 goal := N4580.conclusion
theorem solve4579 : AffineWireTree.Solves t4579 goal := N4579.conclusion
theorem solve4578 : AffineWireTree.Solves t4578 goal := AffineWireTree.combine t4578 l4578 goal solve4579 solve4580
theorem solve4577 : AffineWireTree.Solves t4577 goal := AffineWireTree.combine t4577 l4577 goal solve4578 solve4581
theorem solve4576 : AffineWireTree.Solves t4576 goal := N4576.conclusion
theorem solve4575 : AffineWireTree.Solves t4575 goal := N4575.conclusion
theorem solve4574 : AffineWireTree.Solves t4574 goal := AffineWireTree.combine t4574 l4574 goal solve4575 solve4576
theorem solve4573 : AffineWireTree.Solves t4573 goal := N4573.conclusion
theorem solve4572 : AffineWireTree.Solves t4572 goal := N4572.conclusion
theorem solve4571 : AffineWireTree.Solves t4571 goal := AffineWireTree.combine t4571 l4571 goal solve4572 solve4573
theorem solve4570 : AffineWireTree.Solves t4570 goal := AffineWireTree.combine t4570 l4570 goal solve4571 solve4574
theorem solve4569 : AffineWireTree.Solves t4569 goal := N4569.conclusion
theorem solve4568 : AffineWireTree.Solves t4568 goal := N4568.conclusion
theorem solve4567 : AffineWireTree.Solves t4567 goal := AffineWireTree.combine t4567 l4567 goal solve4568 solve4569
theorem solve4566 : AffineWireTree.Solves t4566 goal := AffineWireTree.combine t4566 l4566 goal solve4567 solve4570
theorem solve4565 : AffineWireTree.Solves t4565 goal := AffineWireTree.combine t4565 l4565 goal solve4566 solve4577
theorem solve4564 : AffineWireTree.Solves t4564 goal := AffineWireTree.combine t4564 l4564 goal solve4565 solve4582
theorem solve4563 : AffineWireTree.Solves t4563 goal := AffineWireTree.combine t4563 l4563 goal solve4564 solve4585
theorem solve4562 : AffineWireTree.Solves t4562 goal := N4562.conclusion
theorem solve4561 : AffineWireTree.Solves t4561 goal := N4561.conclusion
theorem solve4560 : AffineWireTree.Solves t4560 goal := AffineWireTree.combine t4560 l4560 goal solve4561 solve4562
theorem solve4559 : AffineWireTree.Solves t4559 goal := N4559.conclusion
theorem solve4558 : AffineWireTree.Solves t4558 goal := AffineWireTree.combine t4558 l4558 goal solve4559 solve4560
theorem solve4557 : AffineWireTree.Solves t4557 goal := N4557.conclusion
theorem solve4556 : AffineWireTree.Solves t4556 goal := N4556.conclusion
theorem solve4555 : AffineWireTree.Solves t4555 goal := AffineWireTree.combine t4555 l4555 goal solve4556 solve4557
theorem solve4554 : AffineWireTree.Solves t4554 goal := N4554.conclusion
theorem solve4553 : AffineWireTree.Solves t4553 goal := AffineWireTree.combine t4553 l4553 goal solve4554 solve4555
theorem solve4552 : AffineWireTree.Solves t4552 goal := AffineWireTree.combine t4552 l4552 goal solve4553 solve4558
theorem solve4551 : AffineWireTree.Solves t4551 goal := N4551.conclusion
theorem solve4550 : AffineWireTree.Solves t4550 goal := N4550.conclusion
theorem solve4549 : AffineWireTree.Solves t4549 goal := AffineWireTree.combine t4549 l4549 goal solve4550 solve4551
theorem solve4548 : AffineWireTree.Solves t4548 goal := AffineWireTree.combine t4548 l4548 goal solve4549 solve4552
theorem solve4547 : AffineWireTree.Solves t4547 goal := N4547.conclusion
theorem solve4546 : AffineWireTree.Solves t4546 goal := N4546.conclusion
theorem solve4545 : AffineWireTree.Solves t4545 goal := N4545.conclusion
theorem solve4544 : AffineWireTree.Solves t4544 goal := N4544.conclusion
theorem solve4543 : AffineWireTree.Solves t4543 goal := AffineWireTree.combine t4543 l4543 goal solve4544 solve4545
theorem solve4542 : AffineWireTree.Solves t4542 goal := N4542.conclusion
theorem solve4541 : AffineWireTree.Solves t4541 goal := N4541.conclusion
theorem solve4540 : AffineWireTree.Solves t4540 goal := AffineWireTree.combine t4540 l4540 goal solve4541 solve4542
theorem solve4539 : AffineWireTree.Solves t4539 goal := AffineWireTree.combine t4539 l4539 goal solve4540 solve4543
theorem solve4538 : AffineWireTree.Solves t4538 goal := AffineWireTree.combine t4538 l4538 goal solve4539 solve4546
theorem solve4537 : AffineWireTree.Solves t4537 goal := AffineWireTree.combine t4537 l4537 goal solve4538 solve4547
theorem solve4536 : AffineWireTree.Solves t4536 goal := N4536.conclusion
theorem solve4535 : AffineWireTree.Solves t4535 goal := N4535.conclusion
theorem solve4534 : AffineWireTree.Solves t4534 goal := N4534.conclusion
theorem solve4533 : AffineWireTree.Solves t4533 goal := AffineWireTree.combine t4533 l4533 goal solve4534 solve4535
theorem solve4532 : AffineWireTree.Solves t4532 goal := N4532.conclusion
theorem solve4531 : AffineWireTree.Solves t4531 goal := N4531.conclusion
theorem solve4530 : AffineWireTree.Solves t4530 goal := AffineWireTree.combine t4530 l4530 goal solve4531 solve4532
theorem solve4529 : AffineWireTree.Solves t4529 goal := AffineWireTree.combine t4529 l4529 goal solve4530 solve4533
theorem solve4528 : AffineWireTree.Solves t4528 goal := AffineWireTree.combine t4528 l4528 goal solve4529 solve4536
theorem solve4527 : AffineWireTree.Solves t4527 goal := N4527.conclusion
theorem solve4526 : AffineWireTree.Solves t4526 goal := N4526.conclusion
theorem solve4525 : AffineWireTree.Solves t4525 goal := AffineWireTree.combine t4525 l4525 goal solve4526 solve4527
theorem solve4524 : AffineWireTree.Solves t4524 goal := N4524.conclusion
theorem solve4523 : AffineWireTree.Solves t4523 goal := N4523.conclusion
theorem solve4522 : AffineWireTree.Solves t4522 goal := N4522.conclusion
theorem solve4521 : AffineWireTree.Solves t4521 goal := AffineWireTree.combine t4521 l4521 goal solve4522 solve4523
theorem solve4520 : AffineWireTree.Solves t4520 goal := AffineWireTree.combine t4520 l4520 goal solve4521 solve4524
theorem solve4519 : AffineWireTree.Solves t4519 goal := AffineWireTree.combine t4519 l4519 goal solve4520 solve4525
theorem solve4518 : AffineWireTree.Solves t4518 goal := AffineWireTree.combine t4518 l4518 goal solve4519 solve4528
theorem solve4517 : AffineWireTree.Solves t4517 goal := AffineWireTree.combine t4517 l4517 goal solve4518 solve4537
theorem solve4516 : AffineWireTree.Solves t4516 goal := AffineWireTree.combine t4516 l4516 goal solve4517 solve4548
theorem solve4515 : AffineWireTree.Solves t4515 goal := AffineWireTree.combine t4515 l4515 goal solve4516 solve4563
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v4451 : Valid t4451 x := by
      refine push_valid 38 t4450 ⟨l4450, false⟩ x v4450 ?_
      change 0 ≤ evalLinear l4450 x
      rw [e4450]
      exact hpos 5436 (by decide)
    have e4451 : evalLinear l4451 x = signedMass w 3398 := eval_mask w 3398 l4451 (by decide +kernel)
    have v4452 : Valid t4452 x := by
      refine push_valid 38 t4451 ⟨l4451, false⟩ x v4451 ?_
      change 0 ≤ evalLinear l4451 x
      rw [e4451]
      exact hpos 3398 (by decide)
    have e4452 : evalLinear l4452 x = signedMass w 7513 := eval_mask w 7513 l4452 (by decide +kernel)
    have v4453 : Valid t4453 x := by
      refine push_valid 38 t4452 ⟨l4452, false⟩ x v4452 ?_
      change 0 ≤ evalLinear l4452 x
      rw [e4452]
      exact hpos 7513 (by decide)
    have e4453 : evalLinear l4453 x = signedMass w 4920 := eval_mask w 4920 l4453 (by decide +kernel)
    have v4467 : Valid t4467 x := by
      refine push_valid 38 t4453 ⟨negLinear l4453, true⟩ x v4453 ?_
      change 0 < evalLinear (negLinear l4453) x
      rw [evalLinear_neg, e4453]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e4467 : evalLinear l4467 x = signedMass w 2643 := eval_mask w 2643 l4467 (by decide +kernel)
    have v4513 : Valid t4513 x := by
      refine push_valid 38 t4467 ⟨negLinear l4467, true⟩ x v4467 ?_
      change 0 < evalLinear (negLinear l4467) x
      rw [evalLinear_neg, e4467]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e4513 : evalLinear l4513 x = signedMass w 1452 := eval_mask w 1452 l4513 (by decide +kernel)
    have v4514 : Valid t4514 x := by
      refine push_valid 38 t4513 ⟨l4513, false⟩ x v4513 ?_
      change 0 ≤ evalLinear l4513 x
      rw [e4513]
      exact hpos 1452 (by decide)
    have e4514 : evalLinear l4514 x = signedMass w 6968 := eval_mask w 6968 l4514 (by decide +kernel)
    have v4515 : Valid t4515 x := by
      refine push_valid 38 t4514 ⟨l4514, false⟩ x v4514 ?_
      change 0 ≤ evalLinear l4514 x
      rw [e4514]
      exact hpos 6968 (by decide)
    exact solve4515 x (fun j => hw.nonneg _) (weights_mass w hw) v4515
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
