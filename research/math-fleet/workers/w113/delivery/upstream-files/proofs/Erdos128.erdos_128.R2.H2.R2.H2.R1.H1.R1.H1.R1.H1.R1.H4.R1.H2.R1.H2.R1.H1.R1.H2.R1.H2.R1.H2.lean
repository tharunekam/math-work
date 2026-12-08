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
def t4602 := AffineClosure.negative t4514 l4514
def l4602 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t4603 := AffineClosure.positive t4602 l4602
def l4603 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4604 := AffineClosure.positive t4603 l4603
def l4604 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4605 := AffineClosure.positive t4604 l4604
def t4606 := AffineClosure.negative t4604 l4604
def t4607 := AffineClosure.negative t4603 l4603
def l4607 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4608 := AffineClosure.positive t4607 l4607
def l4608 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t4609 := AffineClosure.positive t4608 l4608
def l4609 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4610 := AffineClosure.positive t4609 l4609
def t4611 := AffineClosure.negative t4609 l4609
def t4612 := AffineClosure.negative t4608 l4608
def l4612 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4613 := AffineClosure.positive t4612 l4612
def t4614 := AffineClosure.negative t4612 l4612
def t4615 := AffineClosure.negative t4607 l4607
def l4615 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4616 := AffineClosure.positive t4615 l4615
def l4616 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4617 := AffineClosure.positive t4616 l4616
def t4618 := AffineClosure.negative t4616 l4616
def l4618 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4619 := AffineClosure.positive t4618 l4618
def l4619 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4620 := AffineClosure.positive t4619 l4619
def l4620 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4621 := AffineClosure.positive t4620 l4620
def t4622 := AffineClosure.negative t4620 l4620
def t4623 := AffineClosure.negative t4619 l4619
def l4623 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4624 := AffineClosure.positive t4623 l4623
def l4624 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4625 := AffineClosure.positive t4624 l4624
def t4626 := AffineClosure.negative t4624 l4624
def t4627 := AffineClosure.negative t4623 l4623
def t4628 := AffineClosure.negative t4618 l4618
def t4629 := AffineClosure.negative t4615 l4615
def t4630 := AffineClosure.negative t4602 l4602
def l4630 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t4631 := AffineClosure.positive t4630 l4630
def t4632 := AffineClosure.negative t4630 l4630
def l4632 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4633 := AffineClosure.positive t4632 l4632
def l4633 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4634 := AffineClosure.positive t4633 l4633
def l4634 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4635 := AffineClosure.positive t4634 l4634
def t4636 := AffineClosure.negative t4634 l4634
def l4636 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4637 := AffineClosure.positive t4636 l4636
def t4638 := AffineClosure.negative t4636 l4636
def l4638 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t4639 := AffineClosure.positive t4638 l4638
def t4640 := AffineClosure.negative t4638 l4638
def l4640 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4641 := AffineClosure.positive t4640 l4640
def t4642 := AffineClosure.negative t4640 l4640
def t4643 := AffineClosure.negative t4633 l4633
def l4643 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4644 := AffineClosure.positive t4643 l4643
def t4645 := AffineClosure.negative t4643 l4643
def t4646 := AffineClosure.negative t4632 l4632
def l4646 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4647 := AffineClosure.positive t4646 l4646
def l4647 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4648 := AffineClosure.positive t4647 l4647
def t4649 := AffineClosure.negative t4647 l4647
def t4650 := AffineClosure.negative t4646 l4646
def l4650 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4651 := AffineClosure.positive t4650 l4650
def t4652 := AffineClosure.negative t4650 l4650
def l4652 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4653 := AffineClosure.positive t4652 l4652
def t4654 := AffineClosure.negative t4652 l4652
end W113Vega13.C00

namespace W113Vega13.C00.N4605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6a76a,0x110102010001,[.raw 2 0x35dfdfd 27 0x1370223352d2e052d052b01270c1a021802160e11020e50034b17]⟩,⟨2,0x2990c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,7572,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a37193519313c2e02290a1c18160a156e11]⟩,⟨2,0x21be3,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x26034,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,3587,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110137012e012b06]⟩,⟨2,88604,0x101101210000,[.raw 2 0x375ddff 20 0x1380137012e012c012b0a01350222020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4605.length) := [(3076,0,0),(5874,0,1),(6264,0,2),(5977,0,3),(5769,0,4),(6127,0,5),(5960,0,6),(6009,0,7),(5845,0,8),(6108,0,9),(6098,0,10),(6035,0,11),(6269,0,12),(3753,1,1),(4966,1,2),(6035,1,3),(7137,1,4),(5819,1,5),(5126,1,6),(6587,1,7),(6867,1,8),(5874,1,9),(6010,1,10),(5019,1,11),(5147,1,12),(0x2330f9,1,43),(3583,2,2),(6022,2,3),(5134,2,4),(6388,2,5),(6009,2,6),(5727,2,7),(5230,2,8),(6183,2,9),(6168,2,10),(6341,2,11),(7023,2,12),(3042,3,3),(6050,3,4),(6011,3,5),(6003,3,6),(5962,3,7),(0x7b0146,3,8),(5967,3,9),(5992,3,10),(6033,3,11),(5966,3,12),(0x8921f,3,16),(0x3b43f,3,23),(0x26be5,3,24),(0x57b11,3,26),(0x20c92,3,27),(0x2dbf3c,3,36),(28356,3,42),(0x322d24,3,54),(3472,4,4),(5809,4,5),(5483,4,6),(6420,4,7),(6793,4,8),(5823,4,9),(6009,4,10),(5395,4,11),(5224,4,12),(3085,5,5),(5763,5,6),(5997,5,7),(5821,5,8),(6053,5,9),(6081,5,10),(5913,5,11),(6357,5,12),(3790,6,6),(5513,6,7),(5683,6,8),(6088,6,9),(5800,6,10),(7185,6,11),(5975,6,12),(3133,7,7),(6337,7,8),(5983,7,9),(6055,7,10),(5549,7,11),(5790,7,12),(3302,8,8),(5899,8,9),(5961,8,10),(5529,8,11),(5393,8,12),(3024,9,9),(6034,9,10),(6094,9,11),(6175,9,12),(3041,10,10),(5895,10,11),(6155,10,12),(3495,11,11),(6263,11,12),(3459,12,12),(0x20add,13,22),(0x6a89c,13,34),(0x18586f,13,36),(0x949f3,13,46),(59332,13,52),(0x155d28,13,54),(93304,16,53),(0x555b1,17,43),(0x62815,19,43),(0x50855,19,46),(0x19bad,20,43),(5583,20,53),(0x19bd1,22,24),(0x16f969,22,35),(2259,22,38),(0x2f927,22,45),(0xfc4fe,22,47),(0xafaf2,22,53),(0x6225d,23,43),(0x5358e,23,46),(0x1dd2d,24,29),(0x3eeb9,24,34),(0xb1053,24,36),(0xfb93d,24,43),(0xad622,24,46),(0x87cc0,24,52),(79356,24,54),(0x2cc64,25,46),(0x311c7,26,43),(14346,26,46),(0x76e9a,27,46),(94077,29,29),(65860,29,46),(0x37944,29,52),(0x32372,29,54),(0x25567,29,55),(49941,31,53),(0x8e53c,33,43),(0xba20f,33,46),(9421,34,38),(0x9bb54,34,45),(0x30c66,34,53),(0x3dfa7c,35,36),(0x35571,35,48),(0x125acc,35,54),(0x20439a,36,43),(0xead1c,36,45),(0x2825e3,36,47),(0x2441f,36,52),(0x367dc8,36,53),(26175,38,46),(26799,41,43),(14648,41,46),(38665,42,43),(8012,42,45),(0x39e59,43,47),(0x254de7,43,49),(0x27c0e,45,52),(0x22da90,46,47),(11932,47,52),(0x267c70,47,54),(0xad209,48,48),(0xa37f0,48,51),(0xc6511,48,52),(0x28336,48,53),(0x4119c,48,55),(0x2fbd1,48,56),(0x23678,52,52),(0x10f3d6,52,55),(0x294e53,53,54),(0x12eed3,54,56),(0x6915c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(757,![6,-40,30,0,-32,6,23,-15,-25,5,1,26,25]),(1649,![5,0,24,0,-3,14,-40,8,-6,3,9,-23,22])]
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
theorem conclusion : AffineWireTree.Solves t4605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4605

namespace W113Vega13.C00.N4606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x693dce688f5eb48c,0x110102010001,[.raw 2 0x35dfdfd 27 0x1370223352d2e052d052b01270c1a021802160e11020e50034b17]⟩,⟨2,0x149d7d267b98658c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd0a62e0c8442d28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24c1f839996334f4,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a37193519313c2e02290a1c18160a156e11]⟩,⟨2,0x1f98b42085fcab84,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xbc30c4f15bbddc,0x1001102111100,[.raw 2 0x1f5f55f 16 0x1360135012f012e012b02090c013802]⟩,⟨2,0x55c3ace7a67410d8,0x110102000110,[.raw 2 0x35dffd7 25 0x1300205380a370a360535052e142302190618021614030f15]⟩,⟨2,0x1a86dbe3d6a6038,0x1010010201111,[.raw 2 0x1df7f55 31 0xa3805350531052f052e0a2b0a24021a08160a0c14150137012e012b020908]⟩,⟨2,0x34248c1ccf2d75c8,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a3805350531052f052e0a2b0a24021a08180a0c1415]⟩,⟨2,0x2b65d3740b2b7f78,0x101101210000,[.raw 2 0x375ddff 31 0x137012e012b0209080a3805350531052f052e0a2b0a24021a08160a0c1415]⟩,⟨2,0x114e9c13135f781c,0x101101211000,[.raw 2 0x375dd7f 18 0x137012e012b020902030a01350222020c06]⟩,⟨2,0x39ec3ae6de69480,0x1001120110100,[.raw 2 0x1f5f5df 19 0x53705300a2202190618020e0a0d0138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4606.length) := [(0x31443910cef8fe48,1,13),(0x10f59ba274c47990,1,26),(0x58b5a47aab683930,3,13),(0x1e93d7969522a280,3,25),(0x11fc505615aa0147c,3,26),(0x73b152ac32d294d8,3,30),(0x9b5da169c08bb900,3,31),(0xd715a2e45a9b38,3,39),(0xf4750b86d7a0bf6,3,40),(0x263231b2fda5d130,3,41),(0x14479d03a4677600,13,22),(0x124c39465cc336f0,13,26),(0x117c491160bba5a10,13,34),(0x13bfb9f9af5917630,13,36),(0x4027eefb6e2c0acc,13,46),(0x1159048131785c9d8,13,54),(0x62875c6305206b34,13,56),(0x136926dce302a3f56,14,48),(0x1366d4b3bfea49c8,15,43),(0xf1fd9a6c05faa00,16,24),(0xfd8bf3d8e7457778,16,43),(0x20aa9955529ea8c,16,53),(0x19f6bc8e6028538c,17,52),(0x72b10061f0f52cd0,19,43),(0x69ccff8388f86028,20,46),(0x8405aa167e7b1060,20,47),(0x5e40ee8419d1349c,20,53),(0x18f5686522b45ba8,22,22),(0x7b594be89e507218,22,35),(0x730ec1c86c493b08,22,47),(0x35673c9fbe035980,24,24),(0xe21babafbb1a32d0,24,36),(0x2009e5627dea4130,24,43),(0x45d7f455c188673c,24,46),(0x175088b61dd5bf4c,24,48),(0x4a33df1a5ed71e70,25,29),(0x5bed454618b955e0,25,46),(0x718a23b4751aab00,26,34),(0x5120aa8579206b72,26,46),(0x1a9fc972594d1d28,26,56),(0x1cdafb199b6a8300,29,32),(0x6340989d3038bac,29,38),(0xfbf0e17499b13910,29,43),(0xbbf48aaed27d262c,29,46),(0x1a66c4f8a77df4fc,29,49),(0x6b2ffb43e2636638,29,53),(0x44404eafd9b956d4,29,54),(0x26dbf9b7443e9d68,31,45),(0x58d314afa0c1e630,32,34),(0x6e2033b4d7065718,32,43),(0xc64e4ae5194c8f20,32,46),(0x5be7c1525c46e584,32,48),(0x1092192f46c72fce4,32,54),(0xbd0130a2fdc4614,33,43),(0x14c5150cf2c86340,33,45),(0x23dfe90c0347ff80,33,56),(0xd663048e003eec8,34,38),(0x1a33949527e311c38,34,47),(0x3ff30046f2218a3bc,34,53),(0x375aa1cc843482f60,35,36),(0x72d94248b616fb38,35,54),(0x477382610414aa8,36,38),(0x28763119d5757b398,36,47),(0x6d4345829832e7c,38,46),(0x30b62403a02965e,38,54),(0xc4a934606ca561c,38,56),(0x7fbf69096065876,39,53),(0xd3f942a626edcbf,40,46),(0x4d0899c777c7aa,42,48),(0x3ffb266e03867856,43,43),(0x1dca00a71ac9b900,44,56),(0x300df632855c9e6e,46,47),(0x90da75daf661a578,47,54),(0x42b4f95ac6669e43,48,48),(0xa88893836725576f,48,52),(0x1e699d6b8eb280d5,48,53),(0xa21f548f2d28c968,52,52),(0x4963706fcdd7d8f4,52,54),(0x1adcb1797c3805858,52,55),(0x44697ac151d43c86,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4606

namespace W113Vega13.C00.N4610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2d992,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,14310,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0219394b3532317d2e042901280a1d141c321614150a1201fa17]⟩,⟨2,0x3f804,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205360a35052f052e021d02180216040e0f11]⟩,⟨2,2956,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x35421,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3776a,0x1010010200110,[.raw 2 0x1df7fd7 21 0x1390205370535052c0a2b021d021c021704120f11]⟩,⟨2,90540,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4610.length) := [(25632,0,0),(51324,0,1),(51258,0,2),(51241,0,3),(51293,0,4),(51242,0,5),(51242,0,6),(51313,0,7),(51258,0,8),(51241,0,9),(51272,0,10),(51280,0,11),(51305,0,12),(25246,1,1),(51254,1,2),(51279,1,3),(50753,1,4),(51892,1,5),(51802,1,6),(50989,1,7),(51362,1,8),(51729,1,9),(51376,1,10),(50970,1,11),(50867,1,12),(25600,2,2),(51286,2,3),(51409,2,4),(51177,2,5),(51164,2,6),(51417,2,7),(51218,2,8),(51125,2,9),(51204,2,10),(51405,2,11),(51397,2,12),(25643,3,3),(51271,3,4),(51259,3,5),(51256,3,6),(51251,3,7),(51273,3,8),(51266,3,9),(51265,3,10),(51278,3,11),(51273,3,12),(0x30915,3,15),(0xbaaf7,3,26),(93858,3,38),(14782,3,40),(89713,3,41),(0x1bf7ae,3,47),(0xc1835,3,51),(0x2d862,3,52),(25292,4,4),(51904,4,5),(51868,4,6),(50696,4,7),(51491,4,8),(51962,4,9),(51463,4,10),(50731,4,11),(50700,4,12),(25290,5,5),(50666,5,6),(51806,5,7),(51031,5,8),(50598,5,9),(51120,5,10),(51775,5,11),(51826,5,12),(25358,6,6),(51803,6,7),(51053,6,8),(50646,6,9),(51130,6,10),(51754,6,11),(51801,6,12),(25267,7,7),(51629,7,8),(52004,7,9),(51439,7,10),(50708,7,11),(50678,7,12),(25539,8,8),(50929,8,9),(51208,8,10),(51512,8,11),(51515,8,12),(25229,9,9),(51097,9,10),(51883,9,11),(51890,9,12),(0x24cce9,9,29),(0x1a94ee,9,54),(25604,10,10),(51412,10,11),(51435,10,12),(25383,11,11),(50756,11,12),(25363,12,12),(0x19ab50,12,45),(0x32639,13,58),(0x4facc,14,55),(0xe1526,14,58),(12103,15,43),(91399,16,53),(310,17,54),(60426,18,24),(0x35748,18,43),(0x495f2,18,53),(0x7465e,18,54),(88447,20,53),(0x1954b,22,29),(0x98a19,22,53),(0x5ea07,22,55),(0x1ff96,22,56),(0x42d03,22,58),(0x77f5c,23,43),(17006,24,25),(0x18e5b,24,29),(0x57a23,24,34),(0x1f5b6c,24,35),(0x68328,24,43),(0x45693,24,44),(0x2ca17,24,46),(0x1ee8d3,24,58),(0x1d033,26,47),(31365,27,43),(0x1efa7,27,54),(0x4a00e,28,43),(0x6ee48,28,53),(0x18c6c,28,56),(0x485be,29,43),(0x8f270,29,47),(0x2eb27,29,52),(0x38c54,29,53),(61842,29,54),(0x1a306,29,56),(0x249ef,29,58),(0x5177f,31,43),(0x259f7,31,53),(0x3214b,33,58),(0x13fc20,34,47),(25963,34,56),(57605,35,46),(0x145ce0,35,56),(31660,40,53),(53483,42,53),(0xc58c9,43,45),(0xbbae7,43,56),(0x906df,44,47),(0xa9b42,44,53),(0x142440,44,54),(0x18335c,44,55),(0xe5a23,45,53),(0xaedca,45,55),(0xaaa12,45,57),(0xc3000,46,46),(0xd4e4e,46,52),(0x1b806f,46,56),(0x16160c,47,58),(64103,48,48),(0x48249,48,55),(0x2fb94,49,55),(0x13951d,49,58),(0xbf3fc,53,54),(0x82f25,53,58),(0xc2ecb,54,54),(0xc6823,54,55),(0x3b1bb,54,58),(0x58b72,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(489,![2,-28,7,0,-37,36,34,-35,15,40,10,-31,-33]),(46458,![1,-1,4,0,-3,-1,-2,-2,0,1,2,3,3]),(678,![3,-40,-8,0,-7,12,9,25,-17,-12,1,10,4])]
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
theorem conclusion : AffineWireTree.Solves t4610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4610

namespace W113Vega13.C00.N4611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25a33,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x47fbc,0x20110101100,[.raw 2 0x3fd775f 8 0x13402013a020c04]⟩,⟨2,86624,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205360a35052f052e021d02180216040e0f11]⟩,⟨2,0x1e22b,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404013702]⟩,⟨2,0x1eeba,0x1001010101120,[.raw 2 0x1f7775f 8 0x13702013a022404]⟩,⟨2,82299,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,18056,0x1010012000111,[.raw 2 0x1df7fd5 16 0x135020c04013a01360134012e012b0a]⟩,⟨2,88171,0x101101211001,[.raw 2 0x375dd7d 21 0x5370535052c0a2b021d021c021704120f11013902]⟩,⟨2,25760,0x1010010200111,[.raw 2 0x1df7fd5 18 0x1390138012c06013a01360134012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4611.length) := [(10107,0,0),(20526,0,1),(20308,0,2),(20322,0,3),(20458,0,4),(20321,0,5),(20616,0,6),(20522,0,7),(20277,0,8),(20683,0,9),(20410,0,10),(20852,0,11),(20081,0,12),(10217,1,1),(20472,1,2),(20448,1,3),(20438,1,4),(20467,1,5),(20414,1,6),(20420,1,7),(20497,1,8),(20423,1,9),(20458,1,10),(20288,1,11),(20489,1,12),(10392,2,2),(20598,2,3),(20084,2,4),(20362,2,5),(20470,2,6),(20430,2,7),(20157,2,8),(20332,2,9),(20502,2,10),(21054,2,11),(20887,2,12),(10227,3,3),(20217,3,4),(20447,3,5),(20510,3,6),(20376,3,7),(20366,3,8),(20516,3,9),(20450,3,10),(20732,3,11),(0x474b3,3,12),(0x15709f,3,14),(0x1a301c,3,36),(90294,3,40),(0x233b16,3,43),(0x333ad6,3,55),(10353,4,4),(20518,4,5),(20560,4,6),(20390,4,7),(20713,4,8),(20706,4,9),(20354,4,10),(20094,4,11),(19821,4,12),(10215,5,5),(20459,5,6),(20552,5,7),(20357,5,8),(20454,5,9),(20415,5,10),(20581,5,11),(20327,5,12),(0x296898,5,43),(10182,6,6),(20458,6,7),(20518,6,8),(20300,6,9),(20458,6,10),(20250,6,11),(20629,6,12),(10155,7,7),(20584,7,8),(20595,7,9),(20422,7,10),(20170,7,11),(20329,7,12),(0x61d0a,7,53),(10208,8,8),(20490,8,9),(20448,8,10),(20604,8,11),(20051,8,12),(10106,9,9),(20466,9,10),(20048,9,11),(20608,9,12),(0x174a78,9,46),(0xe3acf,9,53),(10234,10,10),(20520,10,11),(20471,10,12),(10071,11,11),(21403,11,12),(10378,12,12),(0x34a59,12,56),(0x2e64f,13,53),(0x3e89e,14,53),(3305,16,43),(0x53170,18,24),(0x3c2e3,18,43),(0x60b67,18,46),(0xc1b94,18,53),(0x3e8d5,18,54),(0x2ceab,19,53),(67804,20,43),(5196,22,43),(0x46bd3,22,53),(0x3f1cf,23,43),(0x37153,24,35),(0x8170b,24,44),(0x2c07d,24,48),(0x26145,24,49),(24153,25,43),(46056,28,53),(0x1c6a1,29,44),(32672,29,48),(0x2c891,29,52),(0x9a656,29,54),(7924,30,53),(0x3f6f2,31,43),(0x6174a,31,53),(0xb76b9,32,36),(56286,34,43),(0x13070a,34,52),(0x270fc9,34,54),(0x463ab,35,46),(0x2592b7,35,52),(0x2ea248,35,54),(0x80a70,35,55),(0x67251,36,45),(0x14aedb,36,47),(49118,36,52),(0x6c802,36,54),(0x29f4aa,36,58),(26204,40,53),(24250,43,46),(53499,43,55),(0x1440fa,43,56),(0x1d045,44,44),(34749,44,53),(0x4cdb9,45,52),(0x23b03,45,54),(0x24124,46,46),(0x2a4a3,46,48),(0x15d5eb,46,52),(0xd8956,46,55),(0x100739,46,56),(0x786ec,47,52),(0x573d2,48,48),(0x4e521,48,52),(0xa6396,48,54),(0x1e0fea,49,54),(0xcaa27,49,55),(24652,49,56),(0xec9dc,51,56),(0x86a08,52,52),(0x5b701,52,57),(0x600c1,55,56),(0xc3863,55,57),(0x8db02,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(590,![1,-6,21,-17,-40,17,16,-40,25,37,-6,-18,-16]),(81025,![0,0,3,1,-3,0,0,-1,-1,-1,0,3,4]),(60,![3,1,-32,-11,31,3,0,7,14,8,-4,-31,-40]),(90146,![3,-2,0,4,-1,2,-1,2,-2,2,0,0,-2]),(18577,![1,0,0,-2,1,3,2,0,-3,-1,-4,0,1]),(819,![24,-7,9,9,5,10,-14,-6,15,-19,2,-40,28])]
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
theorem conclusion : AffineWireTree.Solves t4611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4611

namespace W113Vega13.C00.N4613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x757bf4360f31247aa20,0x1000120101100,[.raw 2 0x1fdf75f 27 0x13a02053505340f2c0a2b0220041d021a02190218080d0a031917]⟩,⟨2,0x2374d1306cc1b82a140,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x8ff5b1c54699d03dcc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e59aeeca79bc97953e,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b02193801fa3501c831192f03db2e022a0e2904286423281d3c1c01b4163c1506eb1b]⟩,⟨2,0x760ed7999c24faa0916,0x1010010100112,[.raw 2 0x1df77d7 10 0x1350222020c06013902]⟩,⟨2,0x46f19ac9e67a9e2b960,0x100200111100,[.raw 2 0x37ff55f 21 0x12b020a3a053605350533052e061d0216020d0a11]⟩,⟨2,0x1a9e1a3f761f9f8f7d2,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0x3fa8fdff9f9f5d5eb24,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a02322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x1c9c66cc737c7044200,0x1010210100110,[.raw 2 0x1df77d7 23 0xf3a05350a30052f1422021d02190214040d0f13013902]⟩,⟨2,0x26aa5bd5312bd42d316,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x41d71f2ab89cb9f098c,0x111021010011,[.raw 2 0x357ddf5 27 0x53505340f2c0a2b0220041d021a02190218080d0a031917013a02]⟩,⟨2,0x3da030a41269b11269c,0x1010010200111,[.raw 2 0x1df7fd5 38 0x1350222020c060196391934192f01af2e01af2b0128012703266423321d0a1c019603029319]⟩,⟨2,0xfc4f921f6cba77b528,0x1001102111000,[.raw 2 0x1f5f57f 10 0x139012f012e06013202]⟩,⟨2,0x2781aa3a1286b5b2c4a,0x101201011001,[.raw 2 0x377dd7d 23 0x139020f3a05350a30052f1422021d02190214040d0f13]⟩,⟨2,0x3fc53c73fbf3a870ac,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x454624bde2dcb38408,0x1012100110,[.raw 2 0x3f777d7 12 0x135012e012b020908013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4613.length) := [(0x2dbdd157fdf4e501a97c,3,13),(0x10c0620f9a26174050c8,3,31),(0x1c879dc894e8c1714,3,38),(0xc11a22ecd5d8cecfcfc,13,13),(0x901e49c6845346e6b4,13,35),(0x2c8b7bbad6156191bfa,13,45),(0x98ef5bf9ea8112feed2,13,49),(0x72cbe82a17054969e18,13,50),(0x18d00fbaf642776f4b0,14,14),(0x2725138c4ff13367344,14,45),(0x22f031aa458e77a7140,14,48),(0x7dfc902307ac86febe2,14,55),(0x16f5d674d5bd3f864d48,15,43),(0x761a6c8fcd769875364,15,53),(0x6643733aa7b3a483a02,15,58),(0x287174c594cd6e03882,16,49),(0x92c0b08adece13e03f4,16,55),(0xa7afc8eb34b203f0802,17,46),(0x3a1ab7667cca8e3de94,18,47),(0x3b85ec7511aef9aa974,18,55),(0xa196233d8522f91afce,19,56),(0x6c0d5ec84e233f036aa,21,43),(0x729d51020db5f3fce08,22,24),(0x3adaeb12b45c355b094,22,26),(0x169204fa66888ca7766e,22,53),(0x18e58a88884f55a27c0c,24,34),(0xed10ff6dbde3ee5da4c,24,35),(0x285241b8cce7ae0a4ea2,24,46),(0x18ad597a24f7cb5b8ca,24,52),(0xc7f3876b8b81f9bec16,24,57),(0x15eb8ddbb4c8735ba9e,24,58),(0x219b7f58a08d3abf8ba8,25,35),(0xa8aceaa05d0ce726fc,25,46),(0xb41f94e9d5a92f8d5bc,26,49),(0x19636fc0c0640bc1d90,26,58),(0x1f6313c92300a46678c,28,29),(0x7390501d6ff945591ee,28,53),(0x674fefa01eefe9d7c1e,28,56),(0x2421d86020f77a5a36c,29,29),(0x9c59155fca3eb3c309c,29,46),(0xf33de654d17de0ef226,29,52),(0x1bb7173a84deb70296e6,29,57),(0x4c089bdc80ea36fbe28,30,47),(0xbd2a4ece84e546e253a,30,53),(0x2bf1f53da0538f6729a,31,47),(0x50d7575695ff268c8fc,31,55),(0x5a56c136fa72a9542da,33,43),(0x4f983dd79bd13e78944,33,45),(0x111997957e43984c724e,33,55),(0x2934d88fbe877065d2a,35,38),(0x17c93524c8e04010706,35,41),(0xbc388b1dc2dbfae7a,38,43),(0x7a9446290b2bdfa30d,38,53),(0x1805125a5bc28a7d929,38,57),(0x9439042c4c58d84f26,38,58),(0xda7f64304aaa50c6ef,39,43),(0x61a74f23c3e07f88fb,39,53),(0xab69bd5c5a68659a4,39,56),(0x1221c0b916e880d26f5,40,43),(0x85ccdf749c1e7f4db0,40,53),(0x140277d6ca795f766e,40,55),(0x158f8d3c5e7bcdfc790,40,57),(0xf6b71f23a0be37ed49,40,58),(0x1347072e89449beca75,41,43),(0x1f9b901ed154d297426,41,53),(0x16668a00ae32c6abdf,42,43),(0xc73d6db3ef70ccfa34,42,47),(0x12388dfef781b187300,42,48),(0x2982f54012e07fe1918,42,53),(0x1e13244948667d6c47d,42,55),(0x6b66357f22dd772181,42,56),(0xc0442b57ff6487c1f98,46,47),(0x21db4a4d5c3189085a88,47,52),(0x94e6b580cbba767eb04,47,58),(0xecae4aee7e1e31d3f7,49,55),(0x7892361048287245ea5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4613

namespace W113Vega13.C00.N4614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x71aa4230e94cb5848572,0x20110101100,[.raw 2 0x3fd775f 8 0x13402013a020c04]⟩,⟨2,0x67631a9faa4a3d3ada0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013a02]⟩,⟨2,0x2dc933eb61151e69ec30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11c65f1c9c15ff239f48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x316d56adcc5f40940bbe,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205360a35052f052e021d02180216040e0f11]⟩,⟨2,0x11b8566fa666de2ca94,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b02193801fa3501c831192f03db2e022a0e2904286423281d3c1c01b4163c1506eb1b]⟩,⟨2,0x214a0a573e8cf5fbc402,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404013702]⟩,⟨2,0x2459237727243c1b5536,0x1001010101120,[.raw 2 0x1f7775f 8 0x13702013a022404]⟩,⟨2,0x25c57b298dc56490cfa0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x139012f012e06013202]⟩,⟨2,0x35c7aca4ff16a351aaba,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013302]⟩,⟨2,0x3a87d448515d1b3fa16,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x157bf4e0a7a6c9bbbd6,0x1101001210011,[.raw 2 0x177ddf5 12 0x13a0138012e020b08013402]⟩,⟨2,0x2b03e04a3ef7638c3590,0x101101011002,[.raw 2 0x375dd7f 10 0x1390201350222020c06]⟩,⟨2,0x5307f3b93fd4383e944,0x1011011200011,[.raw 2 0x1d75ff5 36 0x193801fa3501c831192f03db2e022a0e2904286423281d3c1c01b4163c1506eb1b012b02]⟩,⟨2,0x527f1a57e70267305d0,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x5d8e8125204cb0d58f4,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020139012f012e06]⟩,⟨2,0x27de02d6a18d1d96660,0x110010200111,[.raw 2 0x35f7fd5 12 0x1320222040139012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4614.length) := [(0x8f0d13daa88e116c0f0c,3,16),(0x16917dfc38183e1dc5530,3,31),(0xa039059ed75b1d6bf08,3,40),(0x46b6ef51bd9b9c8b04e4,13,13),(0x4fa8c4d5cdb0858d95dc,13,49),(0x20df288811790cca0110,13,53),(0xc5950e4f9f366e1bb280,13,57),(0x3664c332a12d40ea3e96,14,55),(0x21d90158c69938a6ee0a,15,43),(0x65d2392b36708241aee,16,43),(0x5976809ed64658161cf0,16,49),(0x5e7afaa87bb1fbfeb82,17,46),(0xf69ca9afe546625580e,17,57),(0x47b9a48e836321605324,18,47),(0x76977ea603dbb1e7011c,18,55),(0xbab6a4eb2993e4aa3108,18,56),(0xad50300e67c4bce17aba,20,46),(0x56afd4f6148b610a344e,20,56),(0x1807ae7b5a5cc4840e58,21,46),(0x76b7627d83b367d9528,22,22),(0x10db8339b74bb83a82c,22,46),(0xfd46c2f158e1619c6e6,22,51),(0x9246997bdad153bf73f2,23,43),(0x83dae40f8130bdf3c4f8,23,46),(0x1838ae6295492f043504,24,29),(0x13b80d539b7e0c738db60,24,34),(0x291b98436f8f89a72dc44,24,35),(0xe967657db02f09d62,24,45),(0x45d7406a2f318ee517ec,24,46),(0x5c7f76356ba4529502ba,24,48),(0x77494c08577992c141ca,24,49),(0x87877a7f2bf33c5a4d76,24,57),(0x426e35c33f6b9c3ed0c,25,25),(0x4c637864f179e2a0238e,25,43),(0x4354ffeb92319f788c28,25,57),(0x5305b624757422ca9de4,26,43),(0x9b9a08b1f2e779353e02,26,53),(0x89aed54e73dc877ad77e,27,53),(0xc83cf0ee91b4eba2f3d4,28,46),(0xb5724df38a344b77f812,28,52),(0x6c2a74ade3735d1a4100,28,56),(0x39481ac73609b8c18eb0,29,29),(0x218adb894e4b370636aa,29,52),(0x1535dca5510c7ae531fd0,29,57),(0x420d211a88e4fc3a3b0e,30,43),(0x7760c8d30036ed2808a,30,53),(0xb595eb76f66465c181e4,31,35),(0xaa54be5791570b93b26a,31,43),(0x66183e0dceb81e3ba,31,53),(0x1a9677c16711eca19b3c,32,34),(0x8fe1e8a0111e8b57bcb8,32,36),(0x2e0a9917548f97de2dd0,32,56),(0x4e69b9f7cddeb4d12840,33,57),(0xb8621cef0a534d9e44,34,38),(0x1a6ce854ba7fc9192bb48,36,47),(0xad950b6828395261273,38,57),(0x1397a21a83893d81dab,39,46),(0x6915f21820517b05785,39,56),(0x860893f49b4e0ee1101,40,43),(0x13a84b585f080fa1c253,40,53),(0xd95ec38403b7fc4f89,40,56),(0x3fa801aac19678c0360,40,58),(0x13266226541eb2aaf7f1,41,43),(0x633cb87e3e0098129c5,41,53),(0x1197d8338a7376df529,42,47),(0x696899a633045292b53,42,48),(0x14e5cb1db1679b1c737b,42,53),(0x16d2435eef8c7b4b162,42,58),(0x965401318627ff60923d,43,43),(0x26b467ed4c0f180e1f7f,45,51),(0x8001838e8fdee0e6c02,45,55),(0x10791a0e75d4b84d3484e,48,48),(0xc793efed294e5786e1c6,49,54),(0x13237bcbb161d22540b4,50,53),(0x25d061c2d0f5d4fd97cd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4614

namespace W113Vega13.C00.N4617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x86f232d6d3cd5d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe374668ac6d2eba,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013702]⟩,⟨2,0x8c3172799f89e8,0x110102011001,[.raw 2 0x35dfd7d 23 0x13a02053505300f2e052b021a021802150211020e1413]⟩,⟨2,0x32275442c4dfa4a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4337badcfbfdc28,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0x4a1f676f1b0b116,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013a02]⟩,⟨2,0x4d4401f92972de,0x101101211000,[.raw 2 0x375dd7f 16 0x13a012e012b02090801350222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4617.length) := [(0x3e82ddcb8fc7fd54,0,57),(0x860e2ebbbc0920,12,22),(0xbfcb2f94992e6ce,12,55),(0x191f57f037a0f764,13,36),(0x2350182f3d70b4f6,13,54),(0x6c3c0928cda252e,13,55),(0x36198b80b10acdc,14,48),(0x5997e6ea3c1b798,14,53),(0x5cb81ff63c4c2e,15,54),(0xddaba8c00798c7a,16,55),(0x50784112cae6c62,16,56),(0x6135ec0b8bc4028,18,18),(0x807431f9ad04f6,18,40),(0x759e2de06f0e9d4,18,52),(0x1dcfdb6d106814ec,18,53),(0x150c0e4d61cfb664,18,57),(0x3dab858295d46a8,18,58),(0x3e96522e2d011fc,22,22),(0x7db2544a7c7a490,23,43),(0x536585f9c5d05658,24,34),(0x337ff2eede40fb3c,24,36),(0xcdada6cf968f8f8,24,43),(0x32c02a09ac533d6,24,45),(0x1ba613dfc216976c,24,46),(0x24f06ca7cccf878,24,48),(0x1b67a9ab41e5a470,24,54),(0x1a281b2e04225774,24,55),(0x24c872be73ffcdd2,24,56),(0x1dd511a3f58e8c24,25,36),(0x13ad027a75cbd786,25,43),(0xaec33ded5f80a46,25,46),(0x2de4e75b35ae008,25,53),(0x6ca02321039b628,25,58),(0x31355e893e2f8668,26,36),(0xaac286904ea15d6,26,56),(0x3ef2cdea2e469c0,28,34),(0x9a8803f252e5bc,29,29),(0x10b5112d3cd7f38,29,36),(0x71db43763839ac8,29,43),(0x135f5eab4ff44cde,29,44),(0x1df26188e9c9aa16,29,46),(0x396efe64e7d2a08,29,52),(0xb6338abe82a6198,29,54),(0xb18046a570f8e6a,29,55),(0x718d8b4d7ee3ac,31,43),(0xf0e663a828ef59a,31,56),(0x2a66a7c2efbaaa78,32,34),(0x16059a0645153b68,32,36),(0xf3f39952936fb0a,32,54),(0x1e006449b9eb9fd0,33,36),(0x1a268370ee905c90,33,43),(0x7c2a053f24e1564,33,54),(0xf8aeb81c9f49b08,34,46),(0x38a68537dbc2e30,34,47),(0x128303b899662d22,36,47),(0x4a7164522d7becde,36,56),(0x1dbcb14919f310e0,36,57),(0x42153b2217a00fb6,36,58),(0x37210317b9fe04,38,43),(0xcf9bfca8f32ac1,38,54),(0x17e46f4521d9f2f,40,43),(0x8a77e48dbc7df1,40,46),(0x44fd28acb7a4fa9,40,53),(0x1edef58e741de34,40,58),(0xf5ecb38637862,41,43),(0x902d2e3ff24948,42,52),(0x1097e5a54c9951,42,53),(0x139f6bf30ac1fbd,42,58),(0x2cb4fc802eb4ef6,43,43),(0x2285651bc6183a5,43,57),(0x34ce850b5aa19f26,46,47),(0x185c617a6e4f8080,46,57),(0x237734a911531b4e,47,52),(0x25e0d41338ed358e,47,54),(0x2cd9b9069d8d5857,48,48),(0x10141be1acb37ac7,48,51),(0x20883dd52cc3396b,48,52),(0x16a9bde3108997db,52,52),(0x1c1d4c3e67d3a03d,52,54),(0x1fe6563bc7d2d93a,52,57),(0x2754438354b06b02,53,53),(0x24fdb3d7eda1b6ed,53,57),(0x8a2e9a783b6e8d2,54,56),(0x9ad8c83970f8751,55,56),(0x1cd29ade79e5aa74,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4617

namespace W113Vega13.C00.N4621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8a8a48b69bdc79ea52058,0x1001010100210,[.raw 2 0x1f777f7 27 0x13a02053d053c05390a360a35052b02210220021c021802161417]⟩,⟨2,0x1639fbd35b330d48b5de4,0x1001010100120,[.raw 2 0x1f777df 25 0x13a020a3d05350a31052f0a2e0a2b0a24081d02191e031415]⟩,⟨2,0xf7fffe73fbbd3d5341eba,0x210010001111,[.raw 2 0x3df7f55 34 0x13d0201af3c01c83a32393238192f01af2e01af2b012804263c1d0a185a1202f719]⟩,⟨2,0x5b54e2ad11044bb5640b8,0x110020001111,[.raw 2 0x35fff55 28 0x13d0201e13901fa2e012a052904286424141d1e196e183c1703db15]⟩,⟨2,0x7b953ba9818a8d6798b92,0x1001010101120,[.raw 2 0x1f7775f 25 0x137020a3d053c05350531052f0a2e0a2b0a24081d02191415]⟩,⟨2,0x1a177cfab9397844d5dec,0x110101011200,[.raw 2 0x35ddd7f 10 0x139020304013a020004]⟩,⟨2,0xcf8553778e7b5d89134a,0x110101211001,[.raw 2 0x35ddd7d 19 0x53d053114240a230220061c0219140f013a02]⟩,⟨2,0x108e5d27c2bcb2f5c08a,0x10210101100,[.raw 2 0x3df775f 25 0x13402053d0a3c143a19360530052b0a24061d041914011e15]⟩,⟨2,0x84407b9f4df331df28bb8,0x10120101100,[.raw 2 0x3ddf75f 23 0x134020a3d0a3a053905380f36052b0a240619040d1413]⟩,⟨2,0x539fdc661f497deb5c08c,0x110010001121,[.raw 2 0x35f7f5d 23 0x13d02053a0a3605350f2f192e0a2b0a24081d021a1413]⟩,⟨2,0x6d0cfe26c9d2fc6e125ec,0x110101010021,[.raw 2 0x35dddfd 25 0xa3d053c05350531052f0a2e0a2b0a24081d02191415013702]⟩,⟨2,0x115e647c51730c6beb226,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b021e3d233c053a1e381e361e2e052c01290c160a0e5a15]⟩,⟨2,0x19a3aa242ffccdce837fa8,0x100200111100,[.raw 2 0x37ff55f 39 0x12b0201af3c03a93b01963a01e13601af3501e13403a92e032a072804d82401be1d1e1804d819]⟩,⟨2,0x2aae35d286dbed6cb8734,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053b053805350531052f021d04190218020d0f13]⟩,⟨2,0x6d0365ad58aca0d9b24,0x1001010100211,[.raw 2 0x1f777f5 10 0x13a0200040139020304]⟩,⟨2,0x2b2e05de2562005da40c0,0x1001210101100,[.raw 2 0x1f7775f 29 0x13a01360134060a3d053c05350531052f0a2e0a2b0a24081d02191415]⟩,⟨2,0xb8cc3ee48083dcb69ab56,0x110201010011,[.raw 2 0x35fddf5 29 0xa3d053c05350531052f0a2e0a2b0a24081d02191415013a0136013406]⟩,⟨2,0xa086ccc2c34f2c39486,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x11d9404b58c7208d2bf72,0x1101201010011,[.raw 2 0x177ddf5 25 0x53d0a3c143a19360530052b0a24061d041914011e15013402]⟩,⟨2,0x1cbaa87078b0415cc0222,0x1101101011002,[.raw 2 0x175dd7f 8 0x136020135022204]⟩,⟨2,0x1e0343bac3a98c637ec44,0x210011000110,[.raw 2 0x3df5fd7 12 0x13d0139012e060136022204]⟩,⟨2,0x7b01d291a7b554f8c1abc,0x1101021010011,[.raw 2 0x177ddf5 23 0xa3d0a3a053905380f36052b0a240619040d1413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4621.length) := [(0xe2c807ea748272fd17fe8,3,38),(0x35d6d252217ebe917e1e10,13,54),(0x2c9678d14efbfb595d8b74,13,61),(0xf6adda21bbcfb176c1f4e,14,61),(0x363de144897c92d0c06cc,15,61),(0x4d5a0917b25affee9e8ae,16,59),(0x2b0efb0bbb9996114dfa2,17,43),(0x30f019ce7be37ed4354ec,17,46),(0x1db76c827a0b57c7f074,18,18),(0x39e6f2e25f983deb2f3e8,18,43),(0x4a376717e48a741180210,19,60),(0x144c7a675c83387c4831aa,20,52),(0x8c675d292dac92afbad74,21,46),(0x5d86302676ea9a1838a4,22,42),(0x12d30663c660a5eb2d048a,22,46),(0x2864def3d46b33eebfbaa,22,53),(0xefde3512b077b5a61db38,22,58),(0x186ecf8c0f4ce6c1c0594,23,29),(0xca04db7115c2098ee54bc,23,35),(0x2be888fb90b78d074542,24,40),(0x7352e822afbcd3b5214be,24,47),(0x121846bb35d190b8ef1164,24,52),(0x68ce12c7d8c4eed0fd2f0,25,25),(0x2a225e896df2d1639e9fc,25,26),(0x14606b1822c012a87e90a,26,40),(0x30cbe9d83a6ec7f2b00f00,26,46),(0x1f1bbb094cf5761871b946,26,60),(0x159df3fc57ea9b09fdebae,26,61),(0x321679238463f49a855a,28,40),(0x123681a0339a41ada9d8b0,28,46),(0x10d6e3d38d3d5563a14a6,28,60),(0x6bc5b216bb22227da1dc,29,29),(0x2485a11d974e2ebbf2256,29,41),(0x1b9712ef976537b73e8b4,29,42),(0x1b931a65d747ea3dda6022,29,46),(0xf727546c931630a749f0,30,43),(0x35224b5a8480dd015dd5be,30,53),(0x19e5ae53df83eb9ca240e4,31,61),(0x575882e12fc0aa4eb7ec4,32,36),(0x33c347f3b2c6569560c70e,32,54),(0x986e29f7c82547ee7ee4,33,36),(0x14d5e0c9303217f9f5bf10,33,43),(0x1f9b7a6ec78b5397222860,33,60),(0x97bba2506734d64386,35,40),(0x19f3164563e959c2836c2,35,42),(0x272940682ed29724d072c,36,38),(0x6d6005c721021d09abfc,36,41),(0x6548f7dda0c3127b4c066,38,46),(0x65127b46dc9d090b59e3,38,52),(0x4f1a531668d5eb237b712,39,43),(0x34c09b8edce7a1351cee8,39,48),(0xd7388b5e816392fbb43d,39,53),(0x3336ec383729e731d02ac,39,54),(0x33c759b2642d6e8ca19f8,39,58),(0x4810f56b15570fcc97dae,39,59),(0x1baa533b52d19f156ac0c,39,60),(0x259c1b2a530c074721ee9,40,47),(0x474cb102690c73db0b507,40,52),(0x8820e43ade66b209ec04,40,53),(0x26dbbd6e54a1663a72c17,40,59),(0x577724de96404d3055a1b,41,53),(0x53ca8a5726ecac0dbef38,41,54),(0x4b5c320cacad580fe0a4,41,59),(0x1c988f2150f251badc901,41,60),(0x3ba10eeb3905ad70c454e,42,46),(0x5b15542a893429289ac3d,42,47),(0x4369cd7cc36fc5204d89,42,48),(0x92c0cce95ad07b7213d3,42,53),(0x1829b9c532463c4b0c7e,42,58),(0x168a5015e6d24d0a3fad2e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4621

namespace W113Vega13.C00.N4622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x307cea70916ae648,0x110101010201,[.raw 2 0x35dddfd 8 0x139020004013702]⟩,⟨2,0x3d0d443fd1b65740,0x110101010200,[.raw 2 0x35dddff 8 0x139020137020004]⟩,⟨2,0x467628a8b464648e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0137012b06012c02]⟩,⟨2,0x243591ef0ecf58be,0x110210001110,[.raw 2 0x35f7f57 14 0x13b0138012b022408013d020004]⟩,⟨2,0x5139d2d134fafdd0,0x110101211001,[.raw 2 0x35ddd7d 25 0x5350531052b01283c243c230821021d0c1c0a033c15013a02]⟩,⟨2,0x36fa6c8632019dc4,0x100200111100,[.raw 2 0x37ff55f 39 0x12b0201af3c03a93b01963a01e13601af3501e13403a92e032a072804d82401be1d1e1804d819]⟩,⟨2,0x11d275dd1cf5f086,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053c0f350a311e2e0129061c0c1604153711]⟩,⟨2,0x13d7693a590868a2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0137012c06]⟩,⟨2,0x1b3165989b84d46c,0x110210001111,[.raw 2 0x35f7f55 12 0x13b012c012b022408013d02]⟩,⟨2,0x43eecaf02b6ebf16,0x1001010201110,[.raw 2 0x1f77f57 29 0x1370202933c02933501962e02932b0429012802ac220a1d641c039013]⟩,⟨2,0x68d09741a9f6c962,0x1001010100210,[.raw 2 0x1f777f7 27 0x13a02053c0a3b19391e362335232b01280a210220021c08164117]⟩,⟨2,0x20b0d35cc7dacb0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013b012b06013202]⟩,⟨2,0x159581ecd1ab08a,0x10110200110,[.raw 2 0x3dd7fd7 29 0xf3a05380a350f34052f052b14240a22061d0219021019170136022304]⟩,⟨2,0x5a7f558ceb5b6f06,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013d020304]⟩,⟨2,0xa1cc7a244f6e60e,0x1010010201111,[.raw 2 0x1df7f55 14 0x13b0224022306013d012c012b06]⟩,⟨2,0x14649209b8250716,0x101101210000,[.raw 2 0x375ddff 14 0x13d012c012b06013b0224022306]⟩,⟨2,0x13af5e6bffff3c88,0x101101211000,[.raw 2 0x375dd7f 40 0xa3d0f3805370a3605350a2e1e2b021d061c021714032317013c013b013a0135022402230222020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4622.length) := [(0x87e17ca46d856b08,3,27),(0x141718f58754a962,3,38),(0x9964eb1bf7a6ab8,3,40),(0x289cf509e9cd92b8,13,26),(0x4823725d5f1f5c080,13,36),(0x19075b4db65e37b8,13,43),(0x15383d240606c4eea,13,53),(0x24ec924415230e86,13,54),(0xf59a9e935da0333e,13,56),(0x229f4cf5538f4aba,15,43),(0x1cbb5decf3f186fbc,16,59),(0x48d3406dd3f1d9f0,18,35),(0x867898cc6b6b7036,18,49),(0x154ac4b3c030a862e,18,52),(0x1ced81e970b8186ca,18,60),(0x261436526495451c,21,60),(0xd0fdb3853a41f4d2,22,52),(0xb2de55a8bdc94e04,22,60),(0x5f7f4bb8ac2ccdda,23,56),(0x1cc14a321395c2328,24,34),(0x4d8d13a8cb6ce99d4,24,36),(0x192437528333af47e,24,56),(0x17cd32b1f164b6b56,25,43),(0xf354de528f4052a0,25,54),(0x8af08fdee3dadef0,25,56),(0x824b111b1e7c320c,25,59),(0xe008fff7f39946f0,26,36),(0xca55dabd08ecfa0c,26,56),(0x532e5fba1c4cf3bc,26,59),(0x39731b9f545f611a,26,60),(0x14f6b73467b7c0fe,29,40),(0xa736684d7ce09402,29,44),(0x5ba02c0ca86de7dc,29,46),(0x56398dc1b4f8b4be,29,53),(0x4a1ff17d001716ae,29,56),(0x10f3e9781b6192526,30,43),(0xa6f1b00657cb7248,30,60),(0x283198ef5289835d2,31,43),(0xc82227dcaade690,31,49),(0xc6ec2b54dc69d376,31,53),(0x14c1a7ace4617520e,31,56),(0x10c71f7ea4fb8b112,31,59),(0xe982e600883f7560,31,60),(0x99cbf6ab2a8a6c9a,32,43),(0x1f7b8addc52584b82,32,60),(0x3a4ba68cc19c4bc64,33,36),(0x19d140042e713f2e,33,43),(0xddaa9ef65fcc3972,33,56),(0x36f38c679e3502228,34,53),(0xe17c2d39ab410a8,35,40),(0x4576b8bbffea16cfe,35,52),(0x264fbb532cbe86532,35,54),(0x3150c71b52d4eb880,36,36),(0x427a06f2c02e6ee48,36,53),(0x31e90b4126d1c46,38,43),(0x1716d921896b80ad,39,56),(0x6ce5f91401b2fa,40,40),(0x1633f6e9e2c4157b,40,43),(0x236ca2eb72d30767,40,49),(0x46d709b931a8cc96,40,53),(0xd94d30096cd7e147,43,49),(0x66e448e86091b275,44,53),(0x34afc88bd20ba9d6,44,59),(0x1357bb1b2753594e6,46,47),(0xc548adc85f1c919b,46,48),(0x37d9c4c07968977ac,46,52),(0x21a2b6f27564b0332,46,61),(0x251ecbf82e3d59abf,47,54),(0x27b79ab3914b804cb,48,48),(0x18787cc0251ba2982,48,52),(0xa09f4383155c726f,49,50),(0x3206c65fab738ce60,52,52),(0x3ddb960c9ec359df3,53,53),(0x21ac0abb2ccd24233,54,56),(0x5029ff554b281017,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4622

namespace W113Vega13.C00.N4625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xfd4933db253b2b6aeb6bf2,0x1000120101100,[.raw 2 0x1fdf75f 32 0x13e024b3c2d351e322d2b03280820041f261d081a04190418040f380d01a01b]⟩,⟨2,0x197101ee700fa638ed6ad4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x485463a237d2debcb47d698,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x12805dc885d8d783f2527d2,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a02053c05350a31052b01283c243c230821021d0c1c3c15]⟩,⟨2,0xc064642b378955c8d39314,0x1001010100211,[.raw 2 0x1f777f5 12 0x13a020004013c0139013106]⟩,⟨2,0x1acbe068174643bf7bfe802,0x100200111100,[.raw 2 0x37ff55f 32 0x12b0202ac3e7d3d7d3b7d357d317d2e052a0329022801aa1d14191e1702f719]⟩,⟨2,0x11bcb5e4f6f2f128d2c2aa8,0x10010201111,[.raw 2 0x3df7f55 18 0x13c0135013102220801390136012e022208]⟩,⟨2,0x17543436a325bf2f28f6954,0x20010100111,[.raw 2 0x3ff77d5 12 0x13502220401380136012f06]⟩,⟨2,0xe971a15257ba1267b5a862,0x10210100110,[.raw 2 0x3df77d7 27 0xf3a05380a350f34052f052b14240a22061d021902101917013602]⟩,⟨2,0x167cd8ce76086e1994103e,0x110101010200,[.raw 2 0x35dddff 8 0x139020137020004]⟩,⟨2,0xc92aa0b49bdd80e81dc4d8,0x110101010201,[.raw 2 0x35dddfd 8 0x139020004013702]⟩,⟨2,0x9e5b790e04eaca0caf9244,0x110102010100,[.raw 2 0x35dfddf 12 0x13902013c0131012e020008]⟩,⟨2,0xaa521cc2f3f915876eb0d4,0x111001210011,[.raw 2 0x357ddf5 29 0x193c193201290284231e203e1d0a1c0a1a14161413140d01cd17013e02]⟩,⟨2,0x4d518c774327d3219c0dfe,0x1011010001211,[.raw 2 0x1d77f75 27 0x13b02053e053a19390f350a2e052c192b0a220219021306121e17]⟩,⟨2,0xcb814c39e8a76f0b4f8d68,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x118a191c98a14ec18acc6a,0x1101101011002,[.raw 2 0x175dd7f 8 0x136020135022204]⟩,⟨2,0x220bb81e347ad66adab81e,0x1101101010200,[.raw 2 0x175ddff 16 0x13a0139013606013c01350131022208]⟩,⟨2,0x95198c8c8236a00a71bd0,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053e053d053505310a2b0a2404190418020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4625.length) := [(0xbc3e637d9d4267a1831304,3,38),(0x2ec9744dbfadf90f59f97e8,13,13),(0xa3b0767ec56847ece2e11c,13,49),(0x17ca11da158eabb3e3f0f0,14,31),(0x4385768310c8453a7c0978,14,49),(0x1252662dc73876c58f71f2a,14,56),(0x723bcbd52713ec2eb311f0,15,49),(0x2296e713cbc395f951504,16,26),(0x50ed395f65e77967a8d42e4,16,59),(0x182fabaccc4b3d495d62c6e,17,46),(0xd6eca444d59fdd90231492,17,48),(0xa265935c40f461cd2ae570,18,24),(0x4cace6915514627c16892,18,38),(0x25246c59bed1f9d179cb2e,18,40),(0x14eefafc95f8d9dae519a9a,20,60),(0x15afb8aa61b862176b6616,22,40),(0x58af8d78d2beb5cc1dcd548,22,53),(0x1806b2101736849a668d0b4,22,60),(0x110488e249f139e8437c922,22,62),(0x2267c815e5d41ea3c60938,23,28),(0xb935c13de1b3bc708202e8,23,35),(0x5c9ae09ef0d9de38410174,23,47),(0x240e393f9cacad6235e53d8,24,60),(0x327b78a0b0a5a346e43376,26,40),(0x1d0b3f49d78f0fcd1a3ec42,26,56),(0x287a9116b6461faa45d5cb8,26,60),(0x1322b8f7c2d40c3f5ebe24a,26,61),(0xdc2146f26229e373998cf6,26,62),(0xdc769195f9dde81b616de4,27,35),(0x4510fc81ef85b0e94b029e8,28,29),(0x3669183f099a797c0f5d8b4,29,29),(0x193d1411850ad394d34d430,29,32),(0x1518c91f2f6dfb573d4bee,29,38),(0x111416c22ca4d643669a50,29,42),(0x4187b4273b94edcf6876e54,29,46),(0x2dd1018b55dcb0ef3951882,29,56),(0x706f0d26e375038f9908ad2,30,43),(0x888bea3bd41e7873f1a0cf2,30,53),(0x21a900a0b842f54be6dcf30,31,35),(0xbeae9a4f8283b7bc6afec4,31,43),(0x513db3e27ff177945d1784,31,57),(0x24164c90b228367ce606a96,31,59),(0x3358a7b161295075cf16300,31,61),(0x1d7c6fc8e566fab134fd56c,33,49),(0x128e4d48fd84b1d90acf99c,33,50),(0x15e488fb8a82597d616190e,35,38),(0x8197253f2ca7d69a2b1700,35,40),(0xea8f12bf3a59d612b4965a,35,41),(0xbf253c03a9c3a7eca4b575,38,43),(0x190c08158fe30d93d1746d,38,45),(0x6448467ad49a3192ffb801,38,46),(0x88e56df25f94fc1be88818,38,49),(0x5d7fc1507d0716b645228a,38,53),(0x6724ddb61bceef8fc3c5ba,38,56),(0x19f10bcd272716cdc06677a,38,62),(0x27c5fffaeec6fc1ab608fa,39,43),(0x63bd610ea46661b24ac4c3,39,54),(0x3ed36c36c68ee58bce35d0,39,57),(0x3a174cefc2f27aeb725bce,39,58),(0x67c9aad747e59122953104,39,61),(0x45aec05722aceb63348a7,40,40),(0x3488eb4fc2e342e7c6ede6,40,49),(0x663654771ddd75bc06ff8c,40,53),(0x6d021709298e0bfb2bb58,40,54),(0xbe61d54dd8d8e67be0329f,41,43),(0xd74e99b54f989adacce732,41,53),(0x5f0f9fa9ed49217e8b8ab,41,54),(0xbdc7cf1f331084805b11ae,41,60),(0x30ec8036b13fe95631f975,41,61),(0x1b69cfc63f9220d9bd7d6f5,41,62),(0x1cfb3554f6def4ededd055,42,53),(0x725b540c98510a4e43817,42,56),(0x1b28007be2250d2456c41f,42,61)]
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
theorem conclusion : AffineWireTree.Solves t4625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4625

namespace W113Vega13.C00.N4626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3f3e796742bb31671e68,0x10210101100,[.raw 2 0x3df775f 12 0x13402013e013a0136022408]⟩,⟨2,0x2ff2b938fb8cf47c308,0x110101011201,[.raw 2 0x35ddd7d 25 0x1e3b1e39053623350531232b01280a21021c0a124115013a02]⟩,⟨2,0x20a14888859e654d2e4,0x110101011200,[.raw 2 0x35ddd7f 12 0x13c0139013106013a020004]⟩,⟨2,0x4597297bc3c20b61bf0,0x100100111200,[.raw 2 0x37df57f 33 0x12b0201e13d323a01fa3602f7357d2f042a0128321d281928185a155a0e05bc19]⟩,⟨2,0x236bf6839151b3a5c5a4,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053d0535052f021d02190217040d0f0f]⟩,⟨2,0x8388e02b03d948dadfc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15164fe67962d577bb44,0x110101211001,[.raw 2 0x35ddd7d 25 0x53c05350a31052b01283c243c230821021d0c1c3c15013a02]⟩,⟨2,0x8310a6bbef23fe87648,0x1001010100211,[.raw 2 0x1f777f5 12 0x13a020004013c0139013106]⟩,⟨2,0x1973d066238a724ddda4,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13a02013e0136013406]⟩,⟨2,0x7d78b266de6851170dc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a02053c05350a31052b01283c243c230821021d0c1c3c15]⟩,⟨2,0x83ff070bade66274de0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13702013e022404]⟩,⟨2,0x4b9141d4195a49f77c4,0x10010201111,[.raw 2 0x3df7f55 18 0x13c0135013102220801390136012e022208]⟩,⟨2,0xa19a334b3c84cbb3458,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0xad2a33c9d937f426c6c,0x110101010021,[.raw 2 0x35dddfd 8 0x13e022404013702]⟩,⟨2,0xe453e1ed3703f543174,0x10112000110,[.raw 2 0x3dd7fd7 29 0x53d053905381435053405300a2e052d1e24041d06181e170136022304]⟩,⟨2,0x25c9d572ac55fa612d4,0x110101211000,[.raw 2 0x35ddd7f 16 0x13e01340131012e012b0a013a020004]⟩,⟨2,0x21cc7bf69a24356109c,0x121001010011,[.raw 2 0x377ddf5 6 0x13e02013302]⟩,⟨2,0xc20fb0478e2f27ce33c,0x1121001010011,[.raw 2 0x177ddf5 8 0x13e020c04013402]⟩,⟨2,0x5ff75485d58bb541d84,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1acef26fa06ad77874c,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x1f686d1d7561a13c860,0x1101101210000,[.raw 2 0x175ddff 18 0x1390136012e022208013c01350131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4626.length) := [(0xe9984d915cf8bfd34d0,3,40),(0x9a3aab6c7a3fe298ab00,13,49),(0x27cd768bee3c2622e258,13,54),(0x17a09f8d15906f48770,13,56),(0x56daffe2999b6bd5fd7c,13,60),(0x215f29e182465ad0fa8,15,36),(0x819879ca6bdb473a8c9c,15,43),(0x1f622e3678559c8b3bac,15,53),(0x23fad3210d13b70e8964,16,53),(0x304e0ff5f4d2a3d9d318,16,54),(0x435553a1cbc395bfdd0,16,59),(0x55bf85544ecde25d553c,16,61),(0x1cda225ec1fcf224fc9c,17,46),(0x371232e58c0ed2045984,18,18),(0x30bc3261fd7f2dc7ce20,18,48),(0x1ac12ab2ebe6e6073664,19,54),(0x1200ae6b19c79c853820,22,36),(0x3beec6f8cd278aab7368,22,54),(0x7c76f0e5cce3e7418f18,23,34),(0xf57efa7d358ebc2cc78,24,34),(0x7e3edeb14021e2a7c718,24,35),(0x4f0d2e92799bc3ed96e4,24,46),(0x149092f6edd701a05434,24,52),(0xbe6dd0ed403319f8ae0,26,31),(0x34cad87673bef156a50,26,44),(0x7deb9e8570565f06ce4,26,53),(0xc77605a7d5109e7276c,26,56),(0xb8efee8a3b77fc7081c8,28,36),(0x2887c05699ef028701fc,28,54),(0x5818d1150d9086aa098,29,46),(0x5a7a4a6ea82fae9d6e8,29,52),(0x6edd73b7393a02120e0c,29,54),(0x6a14f9d28910948e2c08,29,56),(0x177c5ca1caca8ce1a6b4,30,43),(0x7b05c9d29dd779173f84,30,53),(0xb32c54949d70222c42d4,31,43),(0x44f1061ffca2309eb198,31,53),(0x5c560356a3b25f7630b0,31,61),(0x1df0e5294ad5bc435658,32,36),(0x1c6bb72ad5c4cd9c6e00,32,46),(0x627b8bc9af8373a6b358,32,54),(0x17698caed0ed0bde258,32,58),(0x17ef06bd96ab704a2f98,36,38),(0x3088dfdd70197f701dc,36,40),(0x24ec02416c18979b924,36,41),(0x832654511126d9fabd3c,36,47),(0x8adb3efba3978d08118,38,43),(0x9b4d3e43cade0122dc,38,46),(0x5e4f75739729db09136,38,60),(0xfe7f23cfb0e64fba7a,39,54),(0x49b49eb52f33b401934,39,61),(0xfb4368ebab0d09e430,40,40),(0x12cbac7359d721c2f058,40,43),(0x245315c75fc2abd6f5d2,40,53),(0x10d29b421dad7f7f83f6,40,56),(0x3b1a78f013e8e1dfd5a,40,60),(0x128cd387f21adf672666,40,61),(0x34c1dab291d125e3828,41,49),(0x324c38b74eb58336a72,41,52),(0x50ab01afe2b57a5bcd2,41,54),(0x480a29f6f55aeda890e,42,52),(0x5966b08d52f81071884,42,53),(0x14ada34acda627f9448a,46,47),(0xecafd91bd277fb057b34,47,54),(0x6c4195878e0647ab8267,48,48),(0x11183977c806a0f71be4,49,54),(0x28f08fc257320aed77be,50,53),(0x1f957113cf30bbef273f,52,52),(0x58b72c9da6e1cf10de7,56,56),(0x6061576944c0af5cb36d,60,60),(0x1b6dc148c28f09d65ec8,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4626

namespace W113Vega13.C00.N4627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x100c3d8f,0x110101011201,[.raw 2 0x35ddd7d 25 0x53b1e391e3623350531232b01280a21021c0a164115013a02]⟩,⟨2,0x48532c8,0x110101211001,[.raw 2 0x35ddd7d 28 0x373d3734373101286e2314210c1d141c0a190a103c0301a017013a02]⟩,⟨2,0x22a0f9d,0x100100111200,[.raw 2 0x37df57f 23 0x12b02053b05360a35052f052e021d02180215040e1413]⟩,⟨2,0x840eedc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131012b06012c02]⟩,⟨2,0x93c90c4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a0131012c06]⟩,⟨2,0x10b956d7,0x1001010200110,[.raw 2 0x1f77fd7 28 0x13a02373d3734373101286e2314210c1d141c0a190a103c0301a017]⟩,⟨2,0x3eb437,0x1011011000211,[.raw 2 0x1d75ff5 23 0x53b05360a35052f052e021d02180215040e1413012b02]⟩,⟨2,0x269bf5e,0x101101211000,[.raw 2 0x375dd7f 20 0x13d013c01380136012f0a013a01350131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4627.length) := [(0x663a6,0,0),(0xccd19,0,1),(0xcca4c,0,2),(0xcca18,0,3),(0xcc948,0,4),(0xcc85c,0,5),(0xcc8d7,0,6),(0xcc9bd,0,7),(0xccb1f,0,8),(0xcc8e8,0,9),(0xcc8c3,0,10),(0xccac2,0,11),(0xcccbc,0,12),(0x1f4aac45,0,49),(0x909ddeab,0,53),(0x33b8b229,0,56),(0x66299,1,1),(0xcc901,1,2),(0xcca7f,1,3),(0xcca99,1,4),(0xccbbb,1,5),(0xcca6e,1,6),(0xccb00,1,7),(0xcc7c9,1,8),(0xccb8e,1,9),(0xccbb4,1,10),(0xcc7e9,1,11),(0xcc67f,1,12),(0x1779439,1,54),(0x6650b,2,2),(0xcca3c,2,3),(0xcc970,2,4),(0xcca46,2,5),(0xcc9ed,2,6),(0xcc981,2,7),(0xcc9b6,2,8),(0xcca37,2,9),(0xcca57,2,10),(0xcc97a,2,11),(0xcc9d4,2,12),(0x66404,3,3),(0xcca88,3,4),(0xcc9dc,3,5),(0xccac5,3,6),(0xcc8d3,3,7),(0xcca4c,3,8),(0xcc849,3,9),(0xcc83b,3,10),(0xccac0,3,11),(0xcc824,3,12),(0x2a176c51,3,36),(0x6656b,4,4),(0xcc90c,4,5),(0xcc90f,4,6),(0xccb23,4,7),(0xcc9ad,4,8),(0xcc97e,4,9),(0xcc97b,4,10),(0xcc9a6,4,11),(0xcca4a,4,12),(0x2c4dd204,4,36),(0x66480,5,5),(0xcc981,5,6),(0xcc94f,5,7),(0xccab2,5,8),(0xcc98b,5,9),(0xcc97b,5,10),(0xcca80,5,11),(0xccbc4,5,12),(0x66486,6,6),(0xcca2c,6,7),(0xcc9f2,6,8),(0xcca83,6,9),(0xcca4c,6,10),(0xcc99d,6,11),(0xccbab,6,12),(0x66518,7,7),(0xcca0f,7,8),(0xcc880,7,9),(0xcc880,7,10),(0xcca87,7,11),(0xcc8f1,7,12),(0x66484,8,8),(0xccad4,8,9),(0xccad2,8,10),(0xcc8e7,8,11),(0xcc8cc,8,12),(0x66452,9,9),(0xcc8b7,9,10),(0xccb3a,9,11),(0xcca27,9,12),(0x6644f,10,10),(0xccb1b,10,11),(0xcca31,10,12),(0x66459,11,11),(0xcc968,11,12),(0x66292,12,12),(0x1fd3376f8,12,52),(0x46488821,13,54),(0x41fdec6,13,61),(0x6a0106,14,46),(0x662a223,19,54),(0x1751e546,22,43),(0x1b6eb9c,23,49),(0xadde151,23,56),(0x2d2d2b5e,24,34),(0xbabe2e4a,24,36),(0x10ad2b6c,24,49),(0xa69e054,24,54),(0x2c9936c3,24,56),(0x60f21295,24,60),(0x45740623,24,61),(0x5d89a45,25,54),(0x36d7ce25,26,49),(0x63a622c,26,56),(0x24e1bf5e,27,49),(0xa40bc38,27,56),(0x351dd003,28,36),(0xe42cc57,28,43),(0x34fae4c2,29,36),(0xb5fe16,29,40),(0x256b424,29,49),(0xb42c7d5,29,52),(0x412f422,29,54),(0x262b6904,29,56),(0x1ec61de8,29,60),(0xed7fe36,29,61),(0x1f8d8178,31,43),(0x11a9c1c8,31,56),(0x26d7d52,33,43),(0x553fbc2c,34,46),(0x3aacd5ac,34,52),(0x1ba19a79,34,53),(0x1b205b04f,35,36),(0x32f41d47,35,43),(0xf5313d2f,36,53),(0x2636c45c,36,54),(0x47c91d6a,36,57),(0x5901b666,36,59),(0x4556e138,36,60),(0xbb0e5b0,40,49),(0x8242d59,40,60),(0x254eea,40,61),(0x37731a,41,56),(0x3a93f20e,43,43),(0x5a17e349,43,44),(0x31f45404,43,49),(0x15097d,43,50),(0x1cf88634,43,53),(0xa78686c,43,59),(0x78ea3f2b,44,53),(0x278bb15c,44,56),(0x14aed0e2,45,53),(0x5a0ff759,46,57),(0xa05d54f,47,52),(0x559f4cad,47,54),(0x46600690,48,52),(0x12714acb,48,53),(0x4394e979,48,54),(0x21ef2439,49,53),(0xf77b44f,49,54),(0x9be15cf7,49,57),(0x7ef82bff,49,61),(0x260e81ed,52,56),(0x433a4d19,52,57),(0x48cf1dc,53,61),(0x10cd0126,54,57),(0x860270f,56,59),(0x1ca3f568,57,60),(0x3a560b7f,57,61),(0x3219bdf3,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9808e,![3,10,-17,8,40,-16,-10,37,-9,-16,-16,-5,-12]),(0x3e7d97,![28,-40,-5,2,5,18,7,5,-16,14,14,-15,-32]),(0xe5ae4,![7,7,4,-40,10,5,24,-23,9,-26,-26,21,-37])]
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
theorem conclusion : AffineWireTree.Solves t4627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4627

namespace W113Vega13.C00.N4628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4bb7d,0x110101011201,[.raw 2 0x35ddd7d 25 0x1e391e3623350531232b01280821021d0c160a033c15013a02]⟩,⟨2,0x40638,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,92200,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205360a35052f052e021d02180216040e0f11]⟩,⟨2,0x3c576,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a021e3b0535053101280a220a21021c0a160a032313]⟩,⟨2,24417,0x1101201011001,[.raw 2 0x177dd7d 27 0x13602053b0f3a05380a350f34052f14240a22061d021a02101917]⟩,⟨2,62348,0x101101210000,[.raw 2 0x375ddff 14 0x13b020904013701350131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4628.length) := [(18343,0,0),(37210,0,1),(36288,0,2),(38468,0,3),(37937,0,4),(38473,0,5),(36138,0,6),(37144,0,7),(36847,0,8),(38002,0,9),(38465,0,10),(38084,0,11),(38036,0,12),(0xdcf64,0,43),(0x612e87,0,49),(0x4b3201,0,59),(18910,1,1),(37364,1,2),(37582,1,3),(37713,1,4),(37275,1,5),(37204,1,6),(37774,1,7),(37347,1,8),(37048,1,9),(37097,1,10),(37574,1,11),(37618,1,12),(18511,2,2),(38240,2,3),(37335,2,4),(38303,2,5),(36526,2,6),(36892,2,7),(37028,2,8),(37731,2,9),(38233,2,10),(38004,2,11),(38448,2,12),(18194,3,3),(37234,3,4),(36355,3,5),(38576,3,6),(37860,3,7),(37912,3,8),(36941,3,9),(36411,3,10),(36764,3,11),(36500,3,12),(0x40025f,3,24),(0x160063,3,29),(0x20b26f,3,36),(97615,3,40),(0x1b1093,3,43),(0x1f8aeb,3,56),(0x15e7f5,3,57),(18948,4,4),(36942,4,5),(37525,4,6),(37951,4,7),(37472,4,8),(37121,4,9),(36938,4,10),(37311,4,11),(36923,4,12),(0xcee70,4,54),(18300,5,5),(38639,5,6),(37593,5,7),(37897,5,8),(37228,5,9),(36742,5,10),(36659,5,11),(36403,5,12),(18074,6,6),(36776,6,7),(36889,6,8),(38022,6,9),(38639,6,10),(38236,6,11),(38640,6,12),(18836,7,7),(37164,7,8),(37345,7,9),(37531,7,10),(37788,7,11),(37588,7,12),(18612,8,8),(37655,8,9),(37928,8,10),(37801,8,11),(37962,8,12),(18779,9,9),(37297,9,10),(36976,9,11),(36939,9,12),(18414,10,10),(36649,10,11),(36481,10,12),(18497,11,11),(36890,11,12),(18505,12,12),(0x199ba8,12,52),(0x12a402,13,54),(0x561f1,14,52),(0x8b3f1,18,49),(84292,18,52),(0x2a3c64,24,34),(0x123934,24,36),(0x69fce,24,49),(0x7d7cb,24,54),(0x7bef6,24,56),(0x15238c,24,59),(0xe25b2,26,36),(20301,28,49),(0x703c1,29,36),(10238,29,40),(0x2682d,29,44),(17231,29,46),(65996,29,52),(0xa545c,29,53),(0x97f43,29,54),(0xb24ca,29,56),(0x48054,29,59),(0xd3022,33,36),(0xc633b,34,47),(0x52415,34,52),(0x235f7b,34,59),(0x3bd1eb,35,49),(65867,36,43),(0x2c6af2,36,47),(0x1a70ce,36,53),(0x97104,36,55),(0x58c9d6,36,56),(0x13c753,36,57),(27955,40,52),(0x2e239,40,53),(40925,40,54),(58026,40,56),(17208,40,59),(8724,42,52),(0x8adf7,43,43),(0x33bed1,43,44),(0x66617,43,45),(0x1c3d30,43,49),(0x25a8c4,43,53),(0x4a0b3,43,54),(0x915b3,43,59),(0xf0595,44,53),(0xa8cb8,46,57),(82614,47,49),(0xfc134,47,52),(0xba8f5,47,54),(0x10e69f,47,59),(0x3e0a6,48,52),(0x297d3,48,58),(0x935bf,49,49),(0x786ce,49,53),(0x6bba0,49,57),(0x6ccaa,49,59),(0x13bff6,52,54),(0x6bbee,52,57),(0xade11,52,58),(0x10d9b9,53,53),(53139,53,54),(0x37cca,53,56),(0x8ee9b,53,57),(0xb9ab4,54,57),(0xfe1a3,54,59),(0xb5a4d,56,56),(0x8d65d,57,59),(0x16a25a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34885,![0,3,-2,1,4,-2,-2,4,-1,-3,-2,1,-1]),(165,![4,33,-20,10,40,-18,-20,36,-6,-25,-24,12,-7]),(1817,![32,-20,-23,0,16,14,-11,7,-8,20,17,-13,-40]),(657,![34,1,29,-34,-10,-32,40,12,17,-14,-31,-24,-30])]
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
theorem conclusion : AffineWireTree.Solves t4628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4628

namespace W113Vega13.C00.N4629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x28dbf756f7d885d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23386cced7f98f2d2,0x110201000110,[.raw 2 0x35fdfd7 29 0x130021e390a350a310a2b012814240a22081d02191418020d28003719]⟩,⟨2,0x464c10d92c1879264,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13ca2bfbbb4328026,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020139020404]⟩,⟨2,0xe196fbdca13527be,0x10110201100,[.raw 2 0x3dd7f5f 23 0x134020539053605300a2b1423041d0419020e140c0f13]⟩,⟨2,0xa60934a2823e7e84,0x111101010020,[.raw 2 0x355ddff 27 0x538052f052e052d052b061d0218020d0f1101390135012b020c08]⟩,⟨2,0xd1b7e35bbca631ba,0x1000010101121,[.raw 2 0x1ff775d 27 0x1390135012b020c080538052f052e052d052b061d0218020d0f11]⟩,⟨2,0x2257d7a2a991c8d6,0x1011011020011,[.raw 2 0x1d75ff5 23 0x539053805360a350a2f021d02190218040d0f13012b02]⟩,⟨2,0x997834bf91bd4ccc,0x1011011200011,[.raw 2 0x1d75ff5 33 0x19397d356431192f01e12e012a072902283223141d1e1c5016281503c21b012b02]⟩,⟨2,0x5bc728f84b6e88ce,0x1012100110,[.raw 2 0x3f777d7 12 0x135012e012b020908013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4629.length) := [(0x76a72a8fcdfc5b14c,12,22),(0x2c36f6fdfd5a6e05a,13,43),(0x94919b263292a468a,13,56),(0xd491341ab11d38fc,14,22),(0x1d8eab4eb1f97e284,14,24),(0x14f7e3878cbae7996,14,47),(0x2a6772d4c53cb9f2a,14,48),(0xb50e22c407353066,14,52),(0x6b59220f3d424f1d0,14,57),(0x21d687219a589f1a8,15,47),(0x31dfcb591065146bc,16,47),(0x30948a3eb3e07aa0e,16,53),(0x1e8559d3f29f99cc4,17,43),(0x182787f9eccfc73bc,17,47),(0x4dd97e3ec433d44,17,57),(0x38381d70d61f874f8,19,43),(0x2710b9101dc1b6686,19,47),(0x1947e57428601bc8,22,24),(0x779eb0e7a7b49ce54,22,48),(0x6d9caadd533948e8,22,51),(0x207f1e38eabd1ebba,22,57),(0x3045812eb8606fbb0,23,56),(0x20d49defd757cddcc,24,28),(0x80de3a47805e6d244,24,34),(0x179daba052287a3fc,24,35),(0x11adafbb913367054,24,48),(0x39ac4d01ff606dbfc,24,52),(0x13634ee3862c29bd4,24,56),(0x2b69b2b23a14b8dd8,25,47),(0x3ae33371b5aad00ca,25,49),(0x21e169841afff5ae0,26,49),(0x6ef9938e4a24fc56e,26,57),(0x1822636379881bc30,28,52),(0x1e310e10dc502c26e,28,53),(0x2bf997df468e486cc,29,29),(0x218856db5fad92cb4,29,36),(0x854a453d0c72582,29,40),(0x1430f128aaccc6e6e,29,43),(0x4ddc7205c85cd83d0,29,46),(0xafce17a5402f6144,29,48),(0x842cd0a709f3ede92,29,52),(0x8a3ec50c6beaf0794,29,53),(0x62c843566f94dacfa,29,54),(0x2b39e533f0da53518,29,56),(0x1b5cf799b4fc39c1e,31,53),(0x3b63da6de2a1aab48,31,56),(0x10f1d26790d35eeca,32,43),(0x267df3e7859106bf8,32,49),(0x974f3bdde5373c42a,32,57),(0x12ccb318915865510,33,43),(0x1d8c6423dc007f522,33,49),(0x558fed1c38d3bf586,33,56),(0x266408f0a238a28d1c,35,36),(0x11ce9e4c45860fa8de,35,47),(0x118f7d8083d9184fa6,35,57),(0xd1d6bfbd1a0d2e994,36,54),(0x1b7be480dae07172,38,57),(0x110978845089a3373,39,43),(0x4ad5eb767c166e4d,39,53),(0x45ea7a8ec5d040bf,39,54),(0x63ed056b152daefd,40,53),(0x9aa791878d8b1044,40,54),(0x1c5d5794ed187b82,40,56),(0x979df10438c5b245,41,43),(0x3000f7f761f2a10a,41,53),(0x1de6db8bec814089,41,54),(0x505a8fe99e62a595,42,43),(0x48e9bc0dbc8d8e16,42,53),(0x41f36561c0674983,42,54),(0xa2b807ed7a9d62a3,43,48),(0x2222cf3159e80c99a,45,45),(0xf15942d26b8d16919,46,46),(0xf1948f572920a6719,46,47),(0x11939f9679fc0443d5,47,49),(0x9626a0a14c7886bbe,48,48),(0x135591b433ce593ac,49,49),(0xd8a5d9ba87496afca,52,52),(0x1e652271248ad8e71,52,53),(0xa58c548348341c72e,53,57),(0xd1363112dfa44783b,54,57),(0x1be133a90d46eea11,56,56),(0x5b2a9e0d50330a7df,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4629

namespace W113Vega13.C00.N4631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc828fb5c9946b966408,0x110010001121,[.raw 2 0x35f7f5d 27 0x137012c012b0605370530052f0a2e052b041d0219021802120a13]⟩,⟨2,0x226f2cf5bdfdc93cf274,0x10012000111,[.raw 2 0x3df7fd5 12 0x135020131012e012b020908]⟩,⟨2,0x83894a9768eecffc178,0x10011000211,[.raw 2 0x3df5ff5 10 0x13502012b020c020906]⟩,⟨2,0x12580c82fe90a026e8b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22647fefbc7f7571dfac,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0232367d357d3101fa2e06290428141d1e1c64163215141303f417]⟩,⟨2,0x6502fac797894b55118,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053705350531052e0a23041d0418020d0a11]⟩,⟨2,0xd16b5d84c65d6e95068,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205370a35052f052e021d02180212040e0a090f13]⟩,⟨2,0xf5779cb574e58433344,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053705350531052e0a2b0a2402190618020f1413]⟩,⟨2,0xae64644a437301301b4,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53705350531052e0a2b0a2402190618020f1413012c02]⟩,⟨2,0x1769c0ee9fae814e4828,0x1001010101120,[.raw 2 0x1f7775f 29 0x137012e012b020908053705360a310530052c0a2b0a24061d04191413]⟩,⟨2,0x14339aff84a7ce0c0bfc,0x10110201100,[.raw 2 0x3dd7f5f 23 0x134020537052e0a2b0a23041d02190212020e0a0c0a13]⟩,⟨2,0x31c28b31da453cc2a468,0x1010020001111,[.raw 2 0x1dfff55 25 0x137020f35192e0a2c282b01280a24081d0818040e020d1915]⟩,⟨2,0xbab222939bf19084a8,0x11010200111,[.raw 2 0x3d77fd5 14 0x13602090200060131012e012b06]⟩,⟨2,0xcfc784c3da31c829004,0x110101010021,[.raw 2 0x35dddfd 29 0x53705360a310530052c0a2b0a24061d041914130137012e012b020908]⟩,⟨2,0xab2b887d1f31fc5ceac,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0x7ae9d81aabbb5fdf5fc,0x1000010101120,[.raw 2 0x1ff775f 26 0x137012e012b06012a01290128012701261421461d141a01af11]⟩,⟨2,0x119e606b8e21b9270544,0x1000010201110,[.raw 2 0x1ff7f57 33 0x137012e012b0619363235192f322b022a03286423321d0a1c141814120a0e7d19]⟩,⟨2,0x76c1c70d1b0a3c2989c,0x1011011020011,[.raw 2 0x1d75ff5 21 0x53705350531052e0a23041d0418020d0a11012b02]⟩,⟨2,0xbc7f2f8303c8dde978,0x111101210001,[.raw 2 0x355ddfd 33 0x19363235192f322b022a03286423321d0a1c141814120a0e7d190137012e012b06]⟩,⟨2,0x2d596b0127fd9afd798,0x1101001210011,[.raw 2 0x177ddf5 23 0x537052e0a2b0a23041d02190212020e0a0c0a13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4631.length) := [(0x8726f2af6534a848bc4,3,38),(0x95e9532096124f011b8,9,40),(0x7a6a0d082bc3fc858f0,13,13),(0x150a49f2020915d233d8,13,31),(0x874621e347f32e90b78,13,55),(0x13d9967063e1b94c1da8,14,31),(0x2a4240f71b57fc4ad08,14,39),(0x20f609f7fca8f678a4d8,14,44),(0x190c64995d557307f578,16,24),(0x1a4fdab250a6f322f484,16,43),(0x19743702b3bb93955438,17,18),(0x1662c754352d94b2405e,17,46),(0x17ea47c1a4991214f64,18,38),(0x7d0a4f55cc32b71eec,18,41),(0x3e525d93edd715b3b972,18,46),(0x131cbe0e1d04cac6f3f8,19,19),(0x13bac562842538c7a010,20,24),(0x331e1c87825f91074640,20,53),(0xbac18c4baea0f9153130,21,46),(0x8b80365ddd3513885250,21,52),(0xbd0f20598e15f423300,22,24),(0x13cf96fe701735f909cc,22,46),(0x19ddc96e334cec0e158c,22,53),(0x1c13364226c6adb58e38,23,29),(0x2bf72848b83e463dab78,23,47),(0xd8557302ebe1b97efd8,23,54),(0x199ad1965fc6e8f11dc,24,39),(0x34456ac43366bae7c42,24,40),(0x62413f228938b51d37c,24,41),(0x3b820fc158a83c0f4e7c,24,54),(0x13d41a123b7a8b3c5dc,25,40),(0x62be1d2f6ef329feacc,25,41),(0x30a7e7cf871ccb01b270,26,36),(0x2342900625ea90b0b444,26,55),(0x231099982ab1d9b78034,27,54),(0x2b5c2d63de9ea358e9a,28,40),(0x574441b7de77b97a360,28,48),(0x3939480ef9ba0ac5b7a0,28,52),(0x604eeedb497485c8d6c,29,38),(0x2800fd01e04d1c943da,29,40),(0x9b905bcc9e9c34fdc40,29,41),(0x41071c56d7527ad34b4,29,42),(0x19a607d4a5741ad98abc,29,46),(0x604c7aa90c42ec01e1fc,29,48),(0x108c274d028b6d874fb8,30,47),(0x76956f03a7f10e8d4e8,30,53),(0x3f554b565eba4e392824,30,55),(0xe692acc836a5e7a7410,31,53),(0x146a881ac60426b68e58,31,54),(0xc686f03c32628bcbff8,31,55),(0x463f4daee27d91d8124c,32,52),(0x29baf4ebc38b981923bc,33,48),(0x12bb43c0ec8b8f56c76c,33,54),(0x15682677753c2b595a90,38,43),(0x25871f78398e4aec170,38,44),(0x78bb8ca396faf71b434,38,45),(0xb09e7423b0dda05ab9d,38,46),(0xedb2673e2df6a7fb8ee,38,55),(0x6b82e9b1ee907f06e90,39,43),(0xd05f6e3c3d9cb444d4,39,55),(0x6bd9686d751f122e1e,40,40),(0x1790095a0c94a8653f7,40,44),(0x79952e6169aeeb3c571,40,53),(0x52ee19d83bd89703b95,40,55),(0x171d4a4b245e7e3eb582,41,43),(0x29eb989486846e6c690,41,49),(0x8eccc15491f712ae170,41,53),(0x1469bd2a67e941701348,41,55),(0x5c7b5df8cfb0c75bfa6,42,48),(0x1eaafc43fe544f4eb0,42,54),(0x70a3ba5cc328568da5a,42,55)]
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
theorem conclusion : AffineWireTree.Solves t4631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4631

namespace W113Vega13.C00.N4635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,51767,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x564eb,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53a053605350a31052e0a2b0a24021908181413012c02]⟩,⟨2,0x61e74,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013702]⟩,⟨2,18431,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13402053a053905380a2e052b1423041d02130212020d1415]⟩,⟨2,0x22ac1,0x101101210001,[.raw 2 0x375ddfd 19 0x1380137012c06013a0136012f012e0203020b]⟩,⟨2,33258,0x1120101011001,[.raw 2 0x17ddd7d 8 0x131020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4635.length) := [(1439,0,0),(3449,0,1),(2936,0,2),(2190,0,3),(2853,0,4),(1655,0,5),(4096,0,6),(2759,0,7),(4071,0,8),(3474,0,9),(4446,0,10),(2040,0,11),(2197,0,12),(2447,1,1),(2027,1,2),(2169,1,3),(4416,1,4),(1200,1,5),(2779,1,6),(4070,1,7),(2900,1,8),(1739,1,9),(3683,1,10),(3185,1,11),(3978,1,12),(1886,2,2),(3527,2,3),(2319,2,4),(3867,2,5),(3100,2,6),(2589,2,7),(2781,2,8),(3680,2,9),(2530,2,10),(3106,2,11),(2779,2,12),(0x250ad2,2,46),(2189,3,3),(3214,3,4),(4508,3,5),(2002,3,6),(2992,3,7),(3102,3,8),(3019,3,9),(1786,3,10),(2892,3,11),(0x998b88,3,12),(0xd82de,3,13),(0x31aab9,3,24),(60312,3,38),(0x303be,3,40),(0x2b1b17,3,48),(0x2a887b,3,49),(0x49cf97,3,54),(0x5fdb90,3,55),(2416,4,4),(2564,4,5),(1773,4,6),(4138,4,7),(2584,4,8),(1383,4,9),(2297,4,10),(3469,4,11),(4668,4,12),(2748,5,5),(2715,5,6),(1728,5,7),(3858,5,8),(3895,5,9),(1823,5,10),(2347,5,11),(2396,5,12),(2157,6,6),(2457,6,7),(2331,6,8),(3712,6,9),(3682,6,10),(3668,6,11),(1745,6,12),(2092,7,7),(3276,7,8),(2169,7,9),(3359,7,10),(2729,7,11),(4154,7,12),(904,8,8),(2839,8,9),(2365,8,10),(4193,8,11),(3496,8,12),(2164,9,9),(3158,9,10),(3122,9,11),(1891,9,12),(2105,10,10),(3592,10,11),(2577,10,12),(1002,11,11),(2547,11,12),(2365,12,12),(0x18bc6,12,36),(0x3541f5,12,54),(0x15751d,12,58),(0x6f361,13,56),(0x24737,14,46),(11692,15,46),(0x3a66e,18,29),(0x4bffe,18,43),(85151,18,54),(0x26d0c,20,43),(0x6b4cb,20,54),(55400,22,43),(0x413a0,24,45),(0x5bbac,24,46),(0x3782d,24,47),(0x460e8,24,49),(0x107b56,24,54),(0x19b463,24,56),(0x37448,24,58),(0x22daa,26,48),(50616,26,49),(8160,27,46),(0x69a36,29,43),(0x35734,29,46),(0x9a119,29,47),(0x3e22a,29,48),(48539,29,49),(0x413e8,29,52),(0xd6996,29,54),(0x1058c5,29,55),(0xf2483,29,56),(0x11db9f,34,43),(0x4a073d,34,53),(0xea790,34,54),(0xa8e4a,36,47),(0x12fb94,36,53),(0x42498,36,54),(0x4a1d7,36,56),(0xea15d,36,57),(45795,40,54),(18107,40,56),(0x19285c,43,47),(0x23f07c,43,48),(0x345e5,43,49),(0x76bae,43,51),(0x1c78f0,43,52),(0xd6949,43,56),(0x26d9a,44,48),(0x10b379,46,47),(0x5b831,46,48),(0xe8889,46,53),(0x8c8fb,46,54),(0x20d785,46,56),(0x22988,46,57),(0x3cabd,46,58),(0x1eecb1,48,53),(0x12f2da,49,53),(0x2355d6,49,56),(0x65e98,49,58),(0x109de7,52,53),(0x2df9c,53,58),(0xc7caa,54,56),(0x35de1,54,58),(0xafa97,56,58),(0x4ce50,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(376,![16,-29,12,1,-40,26,8,-22,-1,32,5,-1,-23]),(538,![2,36,-36,2,32,-22,-40,36,20,-26,15,-11,40]),(62208,![4,-2,-2,-1,1,2,0,0,-1,-2,-1,0,0]),(568,![17,27,2,-1,24,-14,-27,15,-18,-21,-10,5,40]),(683,![17,15,-26,-13,11,40,0,-34,-17,-19,-16,25,-21]),(813,![30,23,-13,-38,-11,-40,26,4,-10,1,33,9,-15]),(320,![14,1,-19,0,24,-9,-13,34,5,-40,-1,-15,25]),(87887,![2,0,-4,-2,2,2,0,-1,0,0,1,-1,-4]),(645,![38,2,-6,-8,-14,16,-10,2,-40,-5,-13,36,6]),(4985,![10,16,1,7,-19,-29,7,20,-18,5,40,-7,-12])]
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
theorem conclusion : AffineWireTree.Solves t4635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4635

namespace W113Vega13.C00.N4637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc64da7a5a7a3a,0x120101010001,[.raw 2 0x37dddfd 12 0x13b020136020c0209020308]⟩,⟨2,0xa6de7f070fe68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x215e777843820,0x100100111200,[.raw 2 0x37df57f 21 0x12b02053a0a35021d02180216040e140c0a030f11]⟩,⟨2,0x338f52a69a40,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0x424c8c4c42f3a,0x101101210001,[.raw 2 0x375ddfd 33 0x193b233a05390f38322c232b012a0a22061a021902180c1246190136020c020306]⟩,⟨2,0x41ca0e8c37990,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0203040132020c04]⟩,⟨2,0x11a570745509c,0x121101010001,[.raw 2 0x375ddfd 12 0x13b0209040136020c020306]⟩,⟨2,0x2771b5ef1af7a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x36dbaf93ad036,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013a020c020306]⟩,⟨2,0x4dab4de91199a,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013a020c04]⟩,⟨2,0x80ecbe6d9af0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c04013a020304]⟩,⟨2,0x52f9897e03e0e,0x1021010101110,[.raw 2 0x1f77757 12 0x136020c0209020308013b02]⟩,⟨2,0x2b4f88c7da4,0x10010201110,[.raw 2 0x3df7f57 29 0x1360203040a3b1e381e37052e012a0a22021802130e12040e0a0d4617]⟩,⟨2,0x11ea6b4f64672,0x1010010201110,[.raw 2 0x1df7f57 33 0x136020c020306193b233a05390f38322c232b012a0a22061a021902180c124619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4637.length) := [(0x7d4d3fbc3971c,3,27),(0x1a5e32afc75218,3,29),(0x1618b05cdefab8,3,31),(0xad6da28759238,3,40),(0x211f782992422,3,42),(0x1617b1ecb7bfda,3,56),(0x4dcb5b3d78102,3,59),(0x34d5b17b92b08,11,26),(0x4e652d0998514,12,26),(0x5627fba78ef1c2,12,46),(0x91a1200ef4c6c,13,18),(0x900906d5e6100,13,29),(0x4bb0510708f300,13,36),(0xd09dfa0f0e10a,13,44),(0xb98d49873bd22,13,56),(0xa8e8ac8c7374,14,14),(0x780ac6ed9d204,14,22),(0x2df370e59918e,14,44),(0x780284620c862,14,45),(0xb1eaae575b1ec,14,46),(0x7f50396148b60,14,48),(0x1141bbf5c05a86,16,45),(0x1982809ff62dc,16,46),(0x26f3d80f6bcfe,16,48),(0x2aa733c6256b4,18,26),(0xd960d25eebda0,18,43),(0x613f5996dd55a,18,46),(0xef870b2be2cf4,18,54),(0x16e842dfc03f98,18,58),(0x6bfe4e14e44f4,19,43),(0xa76d3e0e3823c,20,46),(0x5410d86647950,22,22),(0x5b1eceadd3184,22,24),(0x794af34aced40,22,43),(0x1cfe63b1f68d0,22,48),(0x9a6bdd7d9441a,23,43),(0x2443d087a4ac30,24,34),(0x2f2fe6275c5e10,24,36),(0x1e0ffe9a9b0d0e,24,44),(0x168b18ecbd3976,24,45),(0x1cac44bc107e02,24,46),(0x1003e8a009654,24,52),(0x1a0f4b22f6ec44,24,54),(0xc9f6bf13d745e,24,59),(0x1f2d7879d4ec0,26,48),(0xa654ee89b3c4,27,54),(0x11d4857dce61c,29,29),(0x19bf1189671146,29,43),(0x1365c1b842d702,29,44),(0x28fec28f6ce41c,29,46),(0x1c40acdf093600,29,59),(0x11492c7f8f5916,31,43),(0x2bf5814239e6,31,45),(0x4370947472b84,31,53),(0x473fd0fed040c,32,36),(0x1c6ea23aa64de0,33,36),(0x9ca094cf7c302,33,43),(0x36b80db83ed14,34,46),(0x35f1d1ee64561c,34,54),(0x3cb189c0c7c95e,36,47),(0x4336d1f761586c,36,53),(0x6cf575e8abe026,36,54),(0x27be9957794a2e,36,58),(0x1831e622e22f0,42,43),(0x1ab29297ab8fdc,43,49),(0x2d7512da748611,43,56),(0x851f89aadf6e0b,44,53),(0xc1a659c62ce79,45,48),(0xe530960ba822,46,48),(0x487254f94b05fb,46,56),(0x104b150650796f,47,56),(0x7e5c5f122c2ad,48,48),(0x3418b4f7a79614,49,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbbc3378c8bdc4,![1,-1,1,0,0,1,0,-1,-1,0,-1,1,4]),(0x6b8fc910b5a20,![3,-1,1,0,4,-4,-1,3,0,0,-1,3,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4637

namespace W113Vega13.C00.N4639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x45960,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,90398,0x100100111200,[.raw 2 0x37df57f 23 0x12b02053b053a0a350531021d02180216040e0a0c0f13]⟩,⟨2,13186,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20098,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013b013a013106]⟩,⟨2,65635,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c04013a020304]⟩,⟨2,0x270d6,0x110101210001,[.raw 2 0x35dddfd 12 0x13701350131022208013b02]⟩,⟨2,2996,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013a020c04]⟩,⟨2,93737,0x1110010201111,[.raw 2 0x15f7f55 12 0x13b01320131022208013a02]⟩,⟨2,0x2471c,0x1001010201110,[.raw 2 0x1f77f57 12 0x13b02013701350131022208]⟩,⟨2,72829,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02013b0132013106]⟩,⟨2,10409,0x101101210001,[.raw 2 0x375ddfd 14 0x1380137012c06013b0136013106]⟩,⟨2,28569,0x110210001111,[.raw 2 0x35f7f55 14 0x13c0138012c020308013a020c04]⟩,⟨2,7885,0x110210001110,[.raw 2 0x35f7f57 14 0x13c020304013a0138012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4639.length) := [(5822,0,0),(12708,0,1),(12517,0,2),(12578,0,3),(13136,0,4),(13580,0,5),(11926,0,6),(12493,0,7),(12711,0,8),(12522,0,9),(13266,0,10),(13663,0,11),(13339,0,12),(0x293428,0,49),(65070,0,53),(6126,1,1),(13342,1,2),(12683,1,3),(12272,1,4),(12995,1,5),(12576,1,6),(12570,1,7),(12715,1,8),(13052,1,9),(12980,1,10),(13455,1,11),(13096,1,12),(6508,2,2),(12951,2,3),(12857,2,4),(12908,2,5),(11945,2,6),(13068,2,7),(12304,2,8),(12445,2,9),(13000,2,10),(13580,2,11),(13831,2,12),(6211,3,3),(12959,3,4),(12798,3,5),(12691,3,6),(12487,3,7),(13224,3,8),(12833,3,9),(12507,3,10),(13295,3,11),(0x503058,3,12),(0xb7490,3,13),(0x9ea8f,3,24),(0x1f195d,3,34),(6806,3,40),(22486,3,43),(0xd8db0,3,56),(0x4d2db8,3,60),(6163,4,4),(12956,4,5),(13234,4,6),(12723,4,7),(12710,4,8),(13107,4,9),(13118,4,10),(12395,4,11),(12719,4,12),(6042,5,5),(13570,5,6),(12904,5,7),(13271,5,8),(12962,5,9),(12075,5,10),(12145,5,11),(11953,5,12),(6405,6,6),(12561,6,7),(12973,6,8),(12588,6,9),(13230,6,10),(12325,6,11),(12489,6,12),(6239,7,7),(12996,7,8),(12909,7,9),(12746,7,10),(13454,7,11),(12753,7,12),(6193,8,8),(12717,8,9),(13475,8,10),(12014,8,11),(13104,8,12),(6302,9,9),(12964,9,10),(12827,9,11),(12997,9,12),(5922,10,10),(12777,10,11),(11944,10,12),(6753,11,11),(14070,11,12),(6399,12,12),(0xa03cb,12,54),(0x6e244e,12,56),(0xd913c,13,36),(57982,13,46),(0x9fe15,14,49),(0x419c1,14,54),(19795,15,49),(0x245dd,18,29),(66572,18,43),(0x586e4,18,53),(0x8c5dc,18,54),(0x392e9,20,43),(0x852cd,22,60),(0x4ec0f,23,43),(0xcca52,24,34),(0x14e40f,24,36),(0x7d4d8,24,44),(0xa043a,24,46),(33603,26,60),(0x2e728,27,49),(0x621f8,28,43),(0x32eae,28,49),(0x5d1a4,29,34),(0xaa2f9,29,36),(22006,29,40),(43491,29,43),(0x5b591,29,44),(0x2b604,29,46),(0x1d70f,31,43),(94076,31,49),(0x23943,33,49),(0x6014a,34,43),(0x1ec0ba,34,53),(0x67c7a,34,60),(0x16d3f6,35,56),(0x1489c9,36,43),(0xb9154,36,47),(0x2263cb,36,53),(0x35add,36,57),(68564,40,49),(2064,40,53),(0x2154c6,43,49),(0x81341,43,52),(0xf3eb0,43,56),(0x26c1a9,44,53),(0x642a6,44,60),(0xd67a1,46,47),(0xa5177,46,56),(0x5af62,48,48),(0x2add1,48,54),(0xad74b,49,52),(0x81852,49,53),(18813,49,56),(86941,49,60),(0xb0e36,52,52),(0xbbf3a,52,53),(0x1036f3,52,58),(0xcab97,53,60),(0x172bc2,54,56),(86972,54,59),(0x154c72,54,60),(0x131216,57,60),(0xdad06,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(708,![7,-40,21,-3,-35,12,10,-16,-2,20,16,6,-2]),(95969,![4,-1,-2,0,2,1,-4,1,-1,2,2,1,-3]),(525,![10,13,26,1,-8,-14,-23,7,-12,0,-5,40,29]),(421,![40,5,22,-5,-3,-39,25,3,19,13,-38,-4,-29]),(1781,![31,12,-1,31,-17,-7,14,25,-32,1,18,-40,26])]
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
theorem conclusion : AffineWireTree.Solves t4639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4639

namespace W113Vega13.C00.N4641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x11d099b12cfd5176203c570,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13d02193a193605354b2c1e2b01281221021d0a1a0a18200d0a036919]⟩,⟨2,0x2794fa1b020e66ba0d771ea,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1bc559dc443c0ab408db2e6,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3d05360531052b022102190418020d0f11012c02]⟩,⟨2,0x45f7ab91d6d053daf941e2,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02323c323601e13501e13103c22e022a10290228141d461c01b4164615078419]⟩,⟨2,0x18bb6f62af4a4a1c08c174c,0x100200111100,[.raw 2 0x37ff55f 25 0x12b021e3d0a350f310f2e052c101d04180616020e020d1915]⟩,⟨2,0x18c3dd730fdd381fa4634dc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13d020a390f365a230420041e141d0a1c041a04160613080d4b17]⟩,⟨2,0x11813e8511bd1a673527ac0,0x110101210001,[.raw 2 0x35dddfd 14 0x138013701360131012c0a013b02]⟩,⟨2,0x457726e0cb59e85ae6e6b0,0x1010010201110,[.raw 2 0x1df7f57 14 0x13b013601310601380137012c06]⟩,⟨2,0xf65fdfe7e79a6f1f578c60,0x110102000110,[.raw 2 0x35dffd7 31 0x13002053d1e3c0f350a2e052c0f2b0128041f041a02190618060d0a032d1b]⟩,⟨2,0xfbfa2962e04cf8ea74188,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13a02030401320222020c06]⟩,⟨2,0x191f628aa9c2c88a983d7c,0x1001010201111,[.raw 2 0x1f77f55 14 0x13b0138012c0601370136013106]⟩,⟨2,0xdbb99180a7917c4de951ba,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02013b0132013106]⟩,⟨2,0xe5fa750d20721f76261a16,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0203040132020c04]⟩,⟨2,0x2f37625187015a9efe56,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040132020304]⟩,⟨2,0x1d4e2469fda13110bb43c2,0x1000102110100,[.raw 2 0x1fdf5df 16 0x13d013a0139013601310a012c020304]⟩,⟨2,0xe1bb42b82411004229759c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0xc3b21592a2519f32e63794,0x110101210000,[.raw 2 0x35dddff 14 0x1370136013106013b0138012c06]⟩,⟨2,0x139952ae0dfbdff80e0a166,0x20010100110,[.raw 2 0x3ff77d7 8 0x136020131020904]⟩,⟨2,0x78ba0030df251b1eaa33da,0x1010010201111,[.raw 2 0x1df7f55 14 0x13b013801360131012c0a013702]⟩,⟨2,0x1dbf3af04fb52275716fd4,0x1121101011001,[.raw 2 0x175dd7d 8 0x131020904013602]⟩,⟨2,0x1b1d121a48ae3d7c735b8,0x1011011000211,[.raw 2 0x1d75ff5 19 0x53c0a35021d02180214040e0a0c0f0f012b02]⟩,⟨2,0x26c9d4fadd92708d5086a0,0x1011211000011,[.raw 2 0x1d75ff5 25 0x1e3d0a350f310f2e052c101d04180616020e020d1915012b02]⟩,⟨2,0x62f5867d27980a235ba7e0,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1320222020c06013a020304]⟩,⟨2,0x411ef5fdc085eb731cf0f4,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013b013a013106]⟩,⟨2,0xc66b99b999847a292a638,0x1110012000111,[.raw 2 0x15f7fd5 10 0x132020c04013a020304]⟩,⟨2,0x244001d1b4d841552fb740,0x10011000211,[.raw 2 0x3df5ff5 10 0x13502012b020c020906]⟩,⟨2,0x763787a3a2112a1efb7a8c,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x1fb1b384dd33d224099794,0x1101211001,[.raw 2 0x3f5dd7d 27 0xa3d0f3c053a0534052c052b021f061d021a0f130136020c020b06]⟩,⟨2,0xb5a4393b0c2e72e02985f4,0x1101001010211,[.raw 2 0x177ddf5 6 0x13902013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4641.length) := [(0x2fe387a63257877b84cdee,3,38),(0x15a5abac4d8b9587cedb42,3,39),(0x781cd42a8aa7a501136ee4,3,41),(0x33ad80338d43ec271a2d29c,13,13),(0x758c6b0d4df7bfa83f596c,13,14),(0xbade2be7459814e5383a8,13,39),(0x1b6e42957c566487421656,13,40),(0x221247854ed3d4fb8fe3340,14,14),(0x4f752a2601424db5b5b05c,14,49),(0xeabab86c87c803c50b7104,15,49),(0x73c856fa245bb4061148c8c,15,61),(0x24dc8a8090d61892d3e9d8,16,22),(0x4cf1636973b45e3234fff8,16,24),(0x11bde08a91c61f7084aef5a,16,47),(0x14dfde9ad35c5f045320798,17,29),(0x1d7c789ece5470f1af3b5ac,18,24),(0xe4f8bcfa9784859f141b7c,18,29),(0x15b357d2dbcd962aa96378e,18,57),(0xd525dc154decc5b62792c,19,24),(0x329db2ff6f1c6186b69ef0,20,22),(0x2dba1492a042bfaee3aabc2,20,54),(0x262ad624798027b20a8bc8,22,22),(0x8ee26faf5ea7fc353e858c,22,23),(0x276b8844152b455f8fbb2,22,41),(0x355c04b716dd145077ebc54,23,60),(0x51bcad83b4c3cea079b51bc,24,46),(0x14b575f5a2cea8601ee90ac,26,26),(0x276343187ef072fd7a77d4,26,31),(0x1bf0301415f9d2a9c7dbf8,26,33),(0x23d0d93cb7340f426a741ce,27,43),(0x361a9e8a84a6cb193de5b8e,27,54),(0x2adec72eb271e502ddf6318,28,29),(0x7f9f25f52bf170957a9e84,29,32),(0x21dbcb2711e4d9a8c2d4d6,29,39),(0x3eb6be25e1e98c9e59bc52,29,42),(0x5d25032fc95fb38d68607c,31,33),(0x2421a86e99bfa90d5fb0b14,33,33),(0xa49b258a55c6ad82ea8bf2,33,43),(0xdb91b3e0f241a742edd4a9,38,43),(0x293328d4a157198051a257,38,44),(0x5df79d4dbd1690ebd909c3,38,45),(0x5efa3c6bc4e643ab55cbe3,38,60),(0xc50a7a0dfa0568e8314afe,38,61),(0x6f2fa104bcda80184e4b1f,39,53),(0x26d1d4dd87776c2f51dd09,39,59),(0x33a9424b575519f6c21a1a,39,60),(0x630dacd5f6f048976d83d6,40,43),(0x844b724871e08cfe6ad223,40,44),(0x9023c5ef67f13204387ba3,40,49),(0x88058b5e9cdcf6b5b4d65e,40,53),(0x807c5e564aa93700226c76,40,54),(0x1d44a520895f433d82b997,40,60),(0x138480bf1db69d0b96fc694,41,43),(0x6701c3aeb83fd9f47903f5,41,53),(0x5d6086d350cb0228062a08,41,54),(0x1033a32d19722548dc8b797,41,60),(0x3aaa8fb31d0dcfbf80efda,41,61),(0x1cfd6095780da1d7fd2492,42,43),(0x227fdb6fc7a86cfe23ce13,42,48),(0x2d1c6ad739d7701accb5c9,42,49),(0x67411bbe2e74f41a5dd70a,42,53),(0x539851a6668b94894b0aa2,42,54),(0x4148bb653c328a04419bf21,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4641

namespace W113Vega13.C00.N4642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2c2be9178262350,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013d02]⟩,⟨2,0x2fcdcd4af23d586,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6607979ecbdc20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ae95d0cdb06aa,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053c0a35021d02180214040e0a0c0f0f]⟩,⟨2,0x13f1ba9799e34f0,0x20110101100,[.raw 2 0x3fd775f 8 0x13402013d020c04]⟩,⟨2,0x163ca10182b73d0,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13402013d013c0139012e02240222020b020f]⟩,⟨2,0x877f27db0b9930,0x101101210001,[.raw 2 0x375ddfd 14 0x1380137012c06013b0136013106]⟩,⟨2,0x148e5b1380c0c80,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040132020304]⟩,⟨2,0x1d1e387e5756cc0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b013a013106013202]⟩,⟨2,0x172c4fb90498dd0,0x101101210000,[.raw 2 0x375ddff 14 0x13702013b013801360131012c0a]⟩,⟨2,0x17ffd7f4673ed0,0x110101010021,[.raw 2 0x35dddfd 8 0x13d022404013b02]⟩,⟨2,0x1454fc53b04b5d0,0x110101210001,[.raw 2 0x35dddfd 14 0x138013701360131012c0a013b02]⟩,⟨2,0x336e4f07d2fcb0,0x1000110101120,[.raw 2 0x1fd775f 8 0x13b022404013d02]⟩,⟨2,0x34be5d559d5a560,0x110102000110,[.raw 2 0x35dffd7 8 0x13002013c020704]⟩,⟨2,0xe655b433dd7510,0x121001010011,[.raw 2 0x377ddf5 6 0x13d02013302]⟩,⟨2,0x2640aabbc25db80,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2abb40a3481fef0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b02013d022404]⟩,⟨2,0x9d5aaeae1b50c0,0x1001010201110,[.raw 2 0x1f77f57 14 0x13b020138013701360131012c0a]⟩,⟨2,0x4ae7abe35d2570,0x1101001210011,[.raw 2 0x177ddf5 19 0x13d013c0139012e02240222020b020f013402]⟩,⟨2,0x719f08ac036490,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013b013a013106]⟩,⟨2,0x82d355ffa3b6f0,0x1110010201111,[.raw 2 0x15f7f55 12 0x13b01320131022208013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4642.length) := [(0x9f34e5e63a5caa0,3,13),(0xc064994fbe8c2e0,3,26),(0x1b50e59bc1c95a0,3,33),(0x7831193028300,3,39),(0x255fed0d2485400,3,40),(0x3654d66c512960,13,29),(0x262fb5a5a3ce460,13,36),(0x109de5a40a971d90,13,44),(0x2bf8a43107e8160,13,49),(0x990e845e8fcac0,14,14),(0x1596776ab6f0640,14,31),(0x2c03bbeb4ff4b70,14,56),(0x254371f3a328ed0,15,56),(0x1716194900cf212,16,43),(0x9245bb18298aa0,16,49),(0x44e1f3c6f12a4e0,16,56),(0x1289d908cacb370,18,54),(0xde2e17371436780,18,58),(0x3e26bf7c0a56c20,18,60),(0xc944ae146a3be0,19,24),(0x4205a4cfe82d272,19,43),(0x434d57985b7f590,20,60),(0x8e2bc71cd0b7520,22,36),(0x18614fface00e50,22,53),(0x2735cb27300bc0,22,59),(0x121147396861980,24,25),(0x9d884c48146f3a0,24,35),(0x53c6db308cc6770,24,44),(0x5ca27e89efee470,24,46),(0x40fec40f6bbac60,24,49),(0xbad7cd10365c930,24,54),(0x12577a416dd5d990,24,61),(0xb28aa92bbe37520,26,36),(0x28a3ada90362d10,26,49),(0x225353e04996d28,27,43),(0x1897672b94f380,27,53),(0x4c5f3bf209d7c0,29,29),(0x13f0ec4b2efc43a,29,43),(0xbac079e0401d180,29,44),(0x11212a33683313d0,29,53),(0xa3072b2cbc5dd9a,31,43),(0x268e194d0b85db0,31,53),(0x74906397871dfa6,33,43),(0x16f16b724d58560,36,38),(0x13d610c43a7d6ce0,36,47),(0x217f894c3cc986c0,36,60),(0x53e729e4e80455,40,43),(0x81e27b9eb6adbd,41,43),(0x45e5d835f42909,42,43),(0x41c8f6ab77b2b0,42,52),(0x762f4633ea85e8,42,56),(0x2c7ddbf935e118b,43,43),(0x4f0d4128b3cc8c0,44,44),(0x1e0d68ccbbf09e18,44,53),(0x4156a8b9ebadd50,45,49),(0x5d331698f366ed0,46,52),(0x16b37ebe47eb7190,48,48),(0x16a47eaace9da78,48,51),(0x773294bd3291b8,48,52),(0x9d77aab72b803e8,49,49),(0x307eae13fbba588,49,57),(0x6d9754699c2b660,49,59),(0x512acd8e6458f20,51,51),(0x1aaaea79bf68d128,52,52),(0x4cab4c063f00a30,52,60),(0x563805a45290dc8,54,56),(0xe4dff2c2bba3968,54,59),(0x1ca713d3f2a69d0,56,56),(0x1912130c6311a4d8,59,59),(0xb4f867f585d4040,59,60)]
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
theorem conclusion : AffineWireTree.Solves t4642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4642

namespace W113Vega13.C00.N4644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa73875043d0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5390a350531052e0f2b0a24021a0618020d140c1415012c02]⟩,⟨2,0xe4c6442258e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c8d5d0dc08,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b020f39143528313c2e0a2c02290a23041d081c041918161615021301911b]⟩,⟨2,0xd2dac47bcce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11cbc845bcd0,0x120101011001,[.raw 2 0x37ddd7d 10 0x13a020136020c020906]⟩,⟨2,0x7cafd9a4514,0x1021010100110,[.raw 2 0x1f777d7 10 0x136020c020906013a02]⟩,⟨2,0xb4d46f1d08,0x101100111200,[.raw 2 0x375f57f 10 0x12b0209040135020c04]⟩,⟨2,0x35d5e251bc4,0x1010010201111,[.raw 2 0x1df7f55 14 0x1380136012c020c02030a013702]⟩,⟨2,0x452f19ad88,0x10012000111,[.raw 2 0x3df7fd5 23 0x135020539052e052b021d02120411020d0a0c0a030f13]⟩,⟨2,0x66b7ae8f562,0x10012001111,[.raw 2 0x3df7f55 10 0x1350203040137020c04]⟩,⟨2,0x52c862bdaf6,0x1010012000111,[.raw 2 0x1df7fd5 10 0x135020c040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4644.length) := [(0x117cb0244e694,3,13),(0x19ccc06a2ca4,3,26),(0x213b393d9fd8,9,22),(0xa5dbc2afa5c,12,13),(0x2f7c79288f8c,12,25),(0xf6f87b87fd0,12,26),(0x76685290d5e,12,49),(0x659f3deb1724,12,58),(0x2f4efec3650,13,29),(0x7d9cc595fd8c,13,36),(0x36b86a1e718,14,14),(0xcbfad951ef0,14,22),(0x38793ef6cfee,14,48),(0x2f41a965530,16,24),(0x689e2974484,16,56),(0xf582d8515b2,17,46),(0x95bf35d1382,17,56),(0x89b2d40b7f0,18,24),(0x1048b0dd82f0,18,43),(0x2a7f1a2eea8c,18,54),(0xe008c9c3638,19,24),(0x8e0fde80aee,19,43),(0x5d21f4657ac,20,24),(0xafeb7c1b5f4,21,46),(0xffb85ecbe00,22,22),(0x47e236f7ad4,22,24),(0xb2f56ab62e8,22,46),(0x3ddc3c4784ec,22,48),(0xf57eb96cce,22,57),(0x2128aad69cc,23,43),(0x46f79738894,24,26),(0x59e73c066bc,24,31),(0x214428eee1ce,24,44),(0x35371f9fccc6,24,45),(0x382e3792746,24,46),(0x379a78ef79ec,24,57),(0x5a45bc1a20,25,29),(0x71fb0427148,25,36),(0x7beda703dc0,26,26),(0x52c3fab0d61c,26,36),(0x25eb0a0163bc,26,57),(0x3dd0aa29384,27,48),(0xcf1b7956180,28,57),(0x1179074549d0,29,29),(0x1103a3d0aacc,29,36),(0x344f3963661a,29,43),(0x40d6064f6114,29,46),(0xe01e99e2c3c,29,57),(0x48f0b354ebf0,29,58),(0x163d49c1a98e,31,48),(0x388262b9128,31,54),(0x325d301d9f38,32,56),(0x13e23602249e,32,57),(0x3dd1c2838f0c,33,43),(0x86ea1b517534,36,47),(0xbf8726d3b4be,36,53),(0x3d491bd780d8,36,54),(0x6265a586e16,39,43),(0xc466cda882,41,43),(0xdaa6307c45,42,43),(0x834debbe75,42,46),(0x7091cb2675,42,56),(0xf5cf7fbe448,43,48),(0x1d3d21257b43,43,49),(0x2113cd3ebabe,43,56),(0x662a5886b1de,43,57),(0x944cda452570,44,53),(0x5172bd8ad938,45,45),(0x799309a9b8d2,45,57),(0x417e139d9860,46,47),(0x70c33add2237,46,48),(0x40bb1ce08c20,46,55),(0x5fb1f55c75cc,46,56),(0x124b852921b4,47,56),(0x11acb0d9a260,48,48),(0x3419a134dd95,48,56),(0x4733b6aec050,53,57),(0x690f0a1feb9,54,57),(0x3a7f653f2b3a,56,56),(0x1dcf0568c07b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4644

namespace W113Vega13.C00.N4645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x42ab96aff0c4ea2b11e,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5390a350531052e0f2b0a24021a0618020d140c1415012c02]⟩,⟨2,0x33fd6a1b99db1608d96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1588943555f0c1499de,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b020f39143528313c2e0a2c02290a23041d081c041918161615021301911b]⟩,⟨2,0x1738393f77efacbbb92,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ab0f7d45ad502f31b2,0x110101011201,[.raw 2 0x35ddd7d 12 0x1350131012b020908013a02]⟩,⟨2,0x200e416ef9990f2fc8,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0201350131012b020908]⟩,⟨2,0x4873bb2418e1283a60,0x1010010201111,[.raw 2 0x1df7f55 14 0x1380136012c020c02030a013702]⟩,⟨2,0xec062d3e218342b14e,0x1001010201110,[.raw 2 0x1f77f57 29 0x13a0203040a390f380f370a360a320a310a23041d0212020e020d1417]⟩,⟨2,0x1a07f5c351ef9a453f0,0x2001010100110,[.raw 2 0x3f777d7 6 0x13a02013102]⟩,⟨2,0x1c4d8360c577232294,0x11010200111,[.raw 2 0x3d77fd5 31 0x53a053905380535052c052b0a23041d02180216020e0a170131012e012b06]⟩,⟨2,0x1133e0fd21c4af261e,0x21010100110,[.raw 2 0x3f777d7 8 0x136020904013102]⟩,⟨2,0xd13ca878815a2434a0,0x110101210001,[.raw 2 0x35dddfd 29 0xa390f380f370a360a320a310a23041d0212020e020d1417013a020304]⟩,⟨2,0x96a3f5d92eec1658e8,0x111021000011,[.raw 2 0x357dff5 25 0x12c0205390a350531052e0f2b0a24021a0618020d140c1415]⟩,⟨2,0x4d8f43b285b87908da,0x1012100110,[.raw 2 0x3f777d7 12 0x135012e012b020908013102]⟩,⟨2,0xa5c75a67b542744340,0x10012000111,[.raw 2 0x3df7fd5 23 0x135020539052e052b021d02120411020d0a0c0a030f13]⟩,⟨2,0xe93eb668b6545783b2,0x1010012000111,[.raw 2 0x1df7fd5 10 0x135020c040137020304]⟩,⟨2,0xe32944a7fc8d0626f0,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131012e012b06]⟩,⟨2,0x31c28acc364dde809e,0x101102111000,[.raw 2 0x375f57f 10 0x1370203040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4645.length) := [(0xbc6d3b0c23c2aa268d4,1,24),(0x860b5820e18c0ff5168,3,13),(0x1fbf23cad365abbd4b4,3,41),(0x16bd49ce0e9ac719794,13,13),(0x9a9c3847d3a71481ba,13,46),(0x979b23304581f8884c8,13,49),(0x3afdb4ba19b1f251d90,14,14),(0x13c0d3f6262fe2466c4,14,22),(0x7736a026d968bb20f0e,14,45),(0x6189c50428f3bbd156,15,45),(0x4bb05bb3b9f7690c528,15,56),(0x1e30ec9b5787301c214,16,24),(0x14d8e6aac3bb929d118,17,18),(0x1bc16d2dfe758e90af0,18,28),(0x4c7354206c7e10a284,18,29),(0x2426c5ed43482f16984,18,32),(0x14fa6443e1d26fcb7e,18,38),(0x14dafe44c5acaf3131c,19,24),(0x1126e669094e3752af4,19,29),(0x243dba04dcd514402cc,19,47),(0x877c67cb0330f7960c,20,43),(0x16f37b082262dc34d34,21,56),(0x184f0eafc16e10a7f8e,22,56),(0x4d85f20fd60fb4feece,22,57),(0x1f7c483badae350dedc,23,29),(0x33bfcb72c39d1e149a,23,53),(0x18f88f9a35a715b4238,24,26),(0x142f4b9e80bf620ca10,24,29),(0x72bb21ab5b457ec4ee0,24,36),(0x57bfb461ef70b1959cc,24,46),(0x12c21aa487fc2df9364,25,25),(0x392f63ef8452e18528,25,29),(0x2d375781e5bed34f226,25,49),(0x3989a5b82d83819fc42,25,53),(0x259edf999faa8849ab4,26,26),(0x99759c5063403c4758c,26,36),(0x3e468b3b83f786c0d30,26,45),(0x50d6f9dca46f28d79a8,26,49),(0x761763065f5d0829214,26,57),(0xdb46a2c5b5b808f19e,27,43),(0x3b4d124b8d50f3a6bdc,27,57),(0x3f0f67bd3aff1ac216,29,41),(0x59f824cb6b51d6547d8,29,46),(0x69dbc7e36ce5ce5b66e,29,57),(0x237793b3d9184e87aa6,32,48),(0x2e35eb3bd546933b09e,32,49),(0xa884ab62266668278,32,53),(0x57e1bde8751b0628688,32,56),(0x4447be189a9606c2b52,32,57),(0x1a37a525b37de550af8,33,33),(0x2f902aa1ef9d2c1774c,33,36),(0x19ea74f96420b569cba,33,43),(0x9fe210c8858748a392a,33,45),(0x36c7e0edaea238afe0,33,49),(0x71057242d0e88d2fcfc,33,57),(0x11ed3d42c642dbcec530,36,47),(0x1c3e93b5732069c952,38,43),(0x4121c3e366f209656f,38,45),(0x14a06506df29554e48,38,56),(0x1b4a5b011255082c6f6,38,57),(0x2f6f7abbb1f2556dfd,39,43),(0xca9e7a3721cee3c3d9,39,58),(0x1a1d2f74c645a464bc,40,43),(0xafc41c64d5f12daa2d,40,53),(0x7a84fa8f0c71ad053b,40,56),(0x11f59a351a49dd4fd83,41,43),(0x437e409cdce6e9580b,41,49),(0x80d7dfb14c827ecbac,42,43),(0x1885795bc64cade671d,42,53),(0x110065b733a9a0aa7822,46,47),(0x20fc4375550cb2424e8,47,48),(0x994582896906174a3cd,47,56),(0x26e6202532857a82d,52,56),(0x878d77e3820f2b75b84,53,57)]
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
theorem conclusion : AffineWireTree.Solves t4645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4645

namespace W113Vega13.C00.N4648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x53cae35912bc,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013702]⟩,⟨2,0x50a80ddf47ba,0x120101011001,[.raw 2 0x37ddd7d 10 0x139020136020c020906]⟩,⟨2,0x22df567a6950,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaf294d05f60,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053a053605350a31052e0a2b0a24021908181413]⟩,⟨2,0x423024ba879c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53a053605350a31052e0a2b0a24021908181413012c02]⟩,⟨2,0x9362ba62a6,0x1010010201111,[.raw 2 0x1df7f55 21 0xa3a0535052f1e241423021908160a031e11013702]⟩,⟨2,0x1b8ca9be2868,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5360a22021d021802160215020e0a0c0a000f130139012e012b06]⟩,⟨2,0x15d68bed8536,0x1021010100110,[.raw 2 0x1f777d7 10 0x136020c020906013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4648.length) := [(0xf6dafc7e3ec4,0,14),(0x1a4bedb40660,0,29),(0x8693f8629b6d4,0,54),(0x1f2efbc1d6dfc,0,55),(0x10ca9ef3f7144,3,13),(0x431219152ec38,3,24),(0xa7def9abad6c,3,29),(0x1c10ccd9e696,3,40),(0x17f5f3892cbca,3,47),(0x4ce48e5338730,3,54),(0x968e28dbcbb0,3,55),(0x28a682b9e1414,3,56),(0x230bde65d86f4,12,18),(0x35c687ff2fbc4,12,26),(0x191c87a559990,12,36),(0x16a0af79b862a,12,45),(0x2b1b73e32a718,12,53),(0x184fea0c6adc0,13,36),(0x70305fbdee8,13,53),(0x45bcba99c6d8,14,45),(0xdceeb165a64e,14,46),(0xedf00d7d6f8,19,43),(0x491e3f4210c,19,46),(0x19836b5234f4,20,24),(0x112da8e92dc4,22,24),(0x6b1449b55de,22,42),(0x4813506c9fc,22,52),(0x5b5c02cdc1f2,22,54),(0x5fd4a310a6da,22,55),(0x79e2bc0165c6,22,56),(0x21c0a6cdd0d4,23,29),(0x5834aaba5762,23,43),(0x4f5a1c614fc,24,34),(0x1e8d19521c360,24,36),(0x1aefd7d2c8ae,24,43),(0x4234e67cfdd2,24,45),(0x2566abae619a,24,46),(0x6cece9e7881a,24,54),(0x537980a2a038,24,58),(0xbd4b3c188f54,25,36),(0xcf731873921c,26,36),(0x46b3c5b6d5b0,29,29),(0xa49b89e7a04,29,31),(0x352b8c4f012c,29,36),(0xe5c49bde4dc6,29,43),(0x8c3996d221a,29,44),(0x5967b71e01d6,29,46),(0x16836da1f3ae,29,53),(0x20431c1dfe00,29,57),(0x5c17508a7fa2,32,43),(0x1c9ebef14bd3c,36,43),(0x341f18fadf4e2,36,47),(0x1fe107e497184,36,53),(0x49250dd3a43e,36,54),(0x6cb592fd8b7,39,43),(0x53f3d6b9ded,40,53),(0x7e1a5d5c13e,41,53),(0x3bbcc79b441,42,46),(0x1e0c9606c64,42,48),(0xb3fbc0a1695c,43,45),(0xfb79de9585fe,43,46),(0x8155271ae476,43,47),(0xa89ad274a9a8,43,48),(0xc303c4fb8fd9,43,49),(0x182781fff328f,43,55),(0x31a8f64fad82,45,54),(0x3e74b9f23318,45,56),(0xc4f131cb3fc6,46,47),(0x17fc80fa5cf91,46,48),(0x1c32b2f64167,46,53),(0x10112c67ea24,46,54),(0x341b48df9fc5,46,55),(0x19705813f6c53,48,48),(0x555f54f13859,48,51),(0x19ef28fa9302c,48,52),(0xcbd582898d10,48,58),(0xd81d0fb76975,49,53),(0x7cc3f211435f,49,58),(0x1be122631860,52,52),(0x1d498a960d98,52,54),(0xeec85adcd2c0,53,56),(0x9da35585d4c8,57,57),(0x71ec0d5baa02,57,58),(0x1bbcad6711f0c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4648

namespace W113Vega13.C00.N4649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f3b436f39fbb66ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfb35134e014d50c44,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25d0bb8f70d4adda,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0232367d357d3101fa2e08290228141d1e1c64163215141203f417]⟩,⟨2,0x1392de88223dc58788,0x120101011001,[.raw 2 0x37ddd7d 23 0x13902053a05380a36052b021d02180416020e1e0c0f13]⟩,⟨2,0x4f4c24266f9c482f0,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0203040132020c04]⟩,⟨2,0x7844fe3df300d1c74,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013a020c020306]⟩,⟨2,0x1a37c438dead78fc4,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013a020c04]⟩,⟨2,0x3f3efa75586e1fe84,0x1021010100110,[.raw 2 0x1f777d7 23 0x53a05380a36052b021d02180416020e1e0c0f13013902]⟩,⟨2,0x10bba63676e1b5994,0x1110010201111,[.raw 2 0x15f7f55 12 0x1320222020c020308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4649.length) := [(0x44cb0f511777736618,0,13),(0x5310fc77be5679fc9c,0,54),(0x15405482d363e476f50,3,12),(0xbef2c45221f1b6568,3,13),(0xf79549393d3129ee0,3,24),(0x1dbfec8c347a932998,3,29),(0x752871fdba5044fb8e,3,43),(0x222b8930d7a1082b4c,3,49),(0xaa401e51670f1adb48,12,18),(0xa624b0ef1842a9108,12,22),(0x1b48b90ec1bcf59138,12,26),(0x1af56f19041507a88,12,31),(0x17d0ff4a7185a71100,12,46),(0x3b312d29fa7ff5c90,13,18),(0x48fabe0417428f4da0,13,36),(0x489ac386bb33cd448,14,14),(0x2a29fc4e3af415458,14,26),(0x1b7c82101a4283bcc0,14,48),(0x1955839792cc0a107a,16,43),(0x6cc5f4b13086cd7c8,17,36),(0x6634140b9e44ea60,18,25),(0x50ccd98c48edcd618,18,26),(0xb9b6237e6b1f4be88,18,29),(0x2af51056c91bdd3964,18,43),(0x708f4c3cf3ab10e50,18,47),(0x3a95c38a9257e2b3e8,18,54),(0x1df7468d2f8e9be7e4,18,58),(0x2b43d086894df7192,19,43),(0x2bd96b626a0647af8,22,24),(0x2acf6a0d1792094fc8,22,34),(0x1c9d35e3393653eb9c,22,56),(0xbf1ffdaecff4342ce,23,43),(0x55c7f9249369ca948,24,31),(0x56b8273d50f55d72d0,24,34),(0x13a61309b9b2eb9fa0,24,36),(0x116aecfda2ab5d7f8c,24,44),(0x207ea93bba1d976304,24,45),(0x27f47a82be5ec62970,24,46),(0xb151733a5bc145d58,24,52),(0x14358d62a1b589d6b4,24,56),(0xfb24476a6366b2660,24,57),(0xd897bad2defabac20,25,36),(0x318087ea4eb06b90e,25,43),(0x1177d0193082902b10,26,34),(0x27e19fd4b0af944278,26,36),(0x6968f6c39362352dc,26,48),(0x1974f9106751eccda4,29,43),(0xafb13956481824828,29,45),(0x2262e7614a43bd82a0,29,46),(0x20c1df189b9230fdd8,29,56),(0x1bcc57f5110d9a2fc4,29,57),(0x13adcb8f1f04b4cff0,31,48),(0x11a9defcc61d342f4,31,56),(0x1388a52ecc2d5bd538,32,36),(0xce785771ebb0e1f134,34,45),(0xababb21db37b7cd5c,34,47),(0x301cdeee413b0a5ff0,34,53),(0x52bd753f25a830d6c0,36,45),(0x75a6f4eccc2b6addbc,36,47),(0x3a870fd67423e7a664,36,48),(0x77d73558ce5106a548,36,53),(0x753d4d7b7ce4bd9804,36,54),(0x522be3204b3bbc2f34,36,58),(0xc8473934696c03b3a,43,45),(0x766c1c2b86557c1c2,43,46),(0x95901e81ce3ba0a0d,43,49),(0x1d04d43acc48b5716b,43,57),(0x1fca494673754d98e4,44,53),(0x3886d29769f88ccac2,45,56),(0x426c98835d8e82d6e,48,48),(0xc18a4bab4a7650b46,48,56),(0x2fde040d64859fd284,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x75f82da98316f4d88,![0,0,3,-2,-4,4,-1,-1,-1,1,0,-2,0]),(0x2f56d917a67e46438,![1,0,2,2,0,-2,1,0,-1,-1,0,2,4]),(0x24691b788c32d4ca8,![2,-2,2,-4,0,1,0,0,0,0,-2,0,0]),(0xee7d1bf4ab77510,![16,-16,19,-40,-5,9,1,3,1,1,-16,5,1]),(0x114bfa5fffca3dc8,![13,14,31,8,-9,-21,-18,37,-7,-7,14,11,-40]),(0xe79197a2c30a47370,![4,-1,-4,0,4,-2,1,0,1,1,-1,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t4649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4649

namespace W113Vega13.C00.N4651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdc580a7ea78b7ba7762,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020137020304]⟩,⟨2,0x3d6343e22e0a1fc8af4,0x1210010001111,[.raw 2 0x1df7f55 8 0x13a020304013702]⟩,⟨2,0x5d38641edc08af1800,0x110101011201,[.raw 2 0x35ddd7d 12 0x1350131012b020908013902]⟩,⟨2,0x3810aacbcf279e6d2c2,0x110101011021,[.raw 2 0x35ddd7d 25 0x53a053605350a31052e0a2b0a24081d021932031415013902]⟩,⟨2,0x6ec1d9c8d330507ad9a,0x110101010021,[.raw 2 0x35dddfd 27 0x53a053605350a31052e0a2b0a24081d02190a0314150139020304]⟩,⟨2,0xe0db79d2a4788991030,0x1001010101120,[.raw 2 0x1f7775f 27 0x139020304053a053605350a31052e0a2b0a24081d02190a031415]⟩,⟨2,0x20077191ddf022b5396,0x10010200110,[.raw 2 0x3df7fd7 22 0x13602012a01290128012701261421141a461201af11]⟩,⟨2,0x4676d1f59ef34fc183c,0x1010010200110,[.raw 2 0x1df7fd7 26 0x13a0136012f012e0209053805350a2b021d0217021604120a0f]⟩,⟨2,0x3178468473c81bb7a3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x20b9d7abdc9cdf395ce,0x1001010100210,[.raw 2 0x1f777f7 12 0x1390201350131012b020908]⟩,⟨2,0x10cdd7724c9ce55aa2e,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040135020904]⟩,⟨2,0x2ccca80b14a79c40490,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0232367d357d3101fa2e08290228141d1e1c64163215141203f417]⟩,⟨2,0x36799f3013eec3dd652,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a053605350a31052e0a2b0a24021908180a031415012c02]⟩,⟨2,0x3416325bb65224842de,0x1100100211100,[.raw 2 0x17dfd5f 27 0x12b020c04053605350534052e052c021d021c0219021602120f15]⟩,⟨2,0x37d23395fb46bc155c2,0x110101210000,[.raw 2 0x35dddff 14 0x137013601310601390203020006]⟩,⟨2,0x8c2acfad4f5fb3f41b6,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053a053605350a31052e0a2b0a24021908180a031415]⟩,⟨2,0xc2d7172da8af457ff4,0x1101102111000,[.raw 2 0x175f57f 21 0x538052f052e052d052b02180612020d0f11013502]⟩,⟨2,0x5b5bb1cbf1c2d12cda,0x1100102111000,[.raw 2 0x17df57f 12 0x131012e012b060135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4651.length) := [(0x1fce9b1ed623504c300,0,40),(0x26c3be40215374e859dc,3,26),(0x651b09b8c46792c4344,3,38),(0x160b69d80daf183ab0a,9,40),(0x1e5c1eb93a5370d14e0,13,29),(0x3eec76786621bf58e40c,13,36),(0x5868a7af92caedf2748,13,49),(0x85aa9efc348f9e1c7fe,13,53),(0x112e6b57e8da7305de92,13,58),(0x1130e25a5fa1df3a43a0,14,46),(0x91cd9b2b4a96a30ac1c,16,24),(0x1998296a4884e4a15a58,16,58),(0x11617b43c937e24550f0,17,46),(0x4cb90e1b361a391ec00,18,18),(0x29aa076be78ba596026c,18,35),(0x29941cede5e2f65486,18,40),(0x75c3f0b487d5a4769d6,19,57),(0x2edee0a9d0d0aae8416,21,53),(0x21b18be60283d482c0,22,22),(0x36bd201e610ea08c1198,22,46),(0x205dd3d20969a6255a84,22,52),(0x6a5aaae9581078e4824,22,53),(0x9fcfbc2cde9d8522ef2,22,56),(0x45895f3054122e1f0d4,23,29),(0x9e22c1eb21f86b1b186,23,47),(0x4091081ad8d185dd9e,23,49),(0xd8dde7d03665ef7e800,24,25),(0x5affddcf563071548b0,24,29),(0x1cebe055e7a055079330,24,34),(0x5bdc9c590ae572bf1748,24,36),(0x406ff85d078b2970816,24,49),(0x793200926b077203f98,24,54),(0x36d7b6fca0f722f77d4,25,29),(0x3037a441a1993b72cc2,25,58),(0x32a3df414ddb208e680,26,26),(0x11ac13a69b9c0147fd28,26,49),(0x13cb2010d1d507d99596,26,58),(0x1557fed37d781a36dd6,27,49),(0x4469773db78f91e77f8,27,56),(0x1ab23ca45b694e0ac9fc,28,43),(0xc603072b5b797ae60e6,28,52),(0x8b33dda318632751d8c,28,56),(0x7b601c1e2c5171affc8,29,29),(0x2716421858fb3603bb38,29,36),(0x50465a8dd40e6d3002,29,40),(0x2e0ed170f1b3ec6785c,29,43),(0x1df1f7481846fd4c833e,29,55),(0x149626cb29842c2a3c32,29,56),(0x5fe2cd9a64ed3247660,30,53),(0x70e32829fda27c439aa,31,47),(0x12830bf778b57dc438f0,31,49),(0xb62623de5717222b880,31,53),(0x711eba3d734446af1f6,31,56),(0x3c59e90d758fa2ffff8,31,58),(0x7b8114233d3262508a6,32,43),(0xfadc87c421d1e2ad742,32,48),(0x29a1d9e94a1a3c687aac,33,36),(0x2813f80148ae55b7c24,33,53),(0xd64cb2c3d4458f469f4,33,58),(0x246d880837f97e3c56b4,36,47),(0x5d6bdeb67763f569d,38,52),(0xe7024a1957a74961ef,38,53),(0x3749cb803661329c199,39,43),(0x3dab23bfc6ea5f7207,39,45),(0xc5b40a0fc74cf3afe9,39,48),(0x204219109412136b88a,39,53),(0x3b2d4b60d2809d731a,41,48),(0xd5cef6b4d8a57426e6,41,49),(0x513d109a63064082ba6,41,53),(0x20419e7dd3ac8799383,43,55),(0xf71ee7682106b0213ed,48,48),(0xe53904ddffb289b2178,49,58),(0x121956f1364cc4571812,52,52),(0xbeab1a651e6399bc0b1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4651

namespace W113Vega13.C00.N4653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x63b990254ddfe36ea4fd6a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14d3219b6a9a1c8e50ed6d80c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x733c64e1cc3c550b25f41dd8,0x110101011201,[.raw 2 0x35ddd7d 12 0x1350131012b020908013902]⟩,⟨2,0x3bc7a316656c0c2f364e9c20,0x110101211001,[.raw 2 0x35ddd7d 19 0xa360a31052b021f041c021902120f0f013902]⟩,⟨2,0x4d6f7194999e340e55a79da8,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02013202]⟩,⟨2,0x8c38742a36045f68e3c49b10,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x10695f2b3f83b50dd4acefe,0x1010010201110,[.raw 2 0x1df7f57 12 0x136020c0203060137020004]⟩,⟨2,0xb9269d80f33039fdc2ce94f8,0x1001010100210,[.raw 2 0x1f777f7 12 0x1390201350131012b020908]⟩,⟨2,0x5b8732b0624e065bb22423fa,0x1001010200110,[.raw 2 0x1f77fd7 19 0x139020a360a31052b021f041c021902120f0f]⟩,⟨2,0x484fc9f5f7ac50c99499b4c8,0x101101210001,[.raw 2 0x375ddfd 12 0x1370200040136020c020306]⟩,⟨2,0x595ae0947c8281bf9a8f928,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x367ec33ce5addabcf39df448,0x101101210000,[.raw 2 0x375ddff 12 0x1370201350222020c020308]⟩,⟨2,0xf3c2f61c760d10d479d4ea82,0x110012000111,[.raw 2 0x35f7fd5 13 0x13202013b013a0131012e0209]⟩,⟨2,0xee34a68649a876aea9ee4d0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4653.length) := [(0x21ef4a43fc5f1330d5d43a14a,0,56),(0x1774894dbbf267eec08328f4,3,14),(0xa8bf7953c1869422c19bfa424,3,24),(0x4a5cac62aadc24f5056eb08a4,3,29),(0x4d39818daf5b35970f2db89d0,3,47),(0x37691014a835699d586c2ef4,3,48),(0x1f94857d40940c9cd18b09452,3,54),(0x2e8824016fca6a8b78d4fa4c0,12,22),(0x93732edc317c52488d9931c,13,34),(0x4292a52422fd36b1742e075a0,13,36),(0x807e4ddd9050d6e6c611ac,14,22),(0x218091bc86ece99d93f2e18,14,31),(0xd1573180b343e6a84f1e5d4c,14,36),(0x5b2e59bb66a234e379341d48,14,52),(0x43b2909fc4cc25222351ba36,16,43),(0x1a3ba1cb7d301cc93d4d93e,17,49),(0x3604ad4a2d5e14cc4fcda588,18,25),(0x4209d005f42e9135bf954900,18,29),(0x2f368e9bf1f811ead3f6c6020,18,43),(0x3ae91f68f538fd01f1d383b0,18,47),(0x3ec203635f595567c6e08c260,18,49),(0x3f636689439fdd33e1dfb6632,18,54),(0x180c55368c6b9ca5e9a268fe4,18,58),(0x7e7a3949700725f1fc64ccc2,20,43),(0x754f06c9dcbeb8cba108dd82,21,49),(0x1a9abcc978e483405bbfd012,22,51),(0xece5feb5b022867d1bfa5b62,22,54),(0xaf22a4a3838c362e4245a9d6,22,57),(0x15b2f58e0651ec1c13ef6acfc,23,49),(0x4f0a152bb45cac22eb50b4c70,24,34),(0x1f563ae6c2d90953095369a14,24,36),(0x7dea5629867d560d0a58eb9e,24,43),(0x9a0e92b108ded04955966dfe,24,45),(0x23a3849e0b484de86bb76fd56,24,46),(0x316465ca20996164b600cbfec,24,54),(0x2b168fc3698e8c4d7046876a,24,56),(0x12f99b4b742bbb173ae0e914,25,29),(0x1d41f25ae7cedd60893e11734,26,34),(0x2eafa78f9cbb01c36da4d6e22,26,49),(0x3cfc803a79910b15ad6bcf70,26,56),(0xde41516e9ef1fabf3bc1d868,29,36),(0x123bf26b24f8fa7cf9220262,29,40),(0x19113c69b4f371615b3ccd4,29,43),(0x1ecc8819445fe745405cc144,29,44),(0x8313d046fb5b98ffd680452a,29,46),(0x231a48955e1272d3ec3d4767a,29,56),(0xbf078fb91bd26d012fa097fe,29,58),(0x13b0d5129b1b607bcaae04e72,31,43),(0x8c0fc92461de35edc7b9b5ae,31,56),(0xb8e7be293ae7aafffa477ef8,32,34),(0x23b1196ac5567f4bf201a37cc,32,49),(0x5e9dc257c4bc7dc5aa74f211c,33,36),(0x541cab7dfc3c5644eaf98259e,34,47),(0x466afb9605be22e8a7f5d73fc,34,53),(0x4a572a1634668f93076032d78,34,58),(0x63bce078c4f05f1c04ec8134e,35,49),(0x392016c12ea30e7d5f51c488,36,38),(0xb217a0d1ecc655d2e3f2c7d1e,36,43),(0x7e04c9d8b22366fc0f8c20e50,36,47),(0x149877bd90941047e97a4da86a,36,53),(0x2785cad5515365f19b9b16a5,40,49),(0x44a4dd6684927f1f0cb63b88,42,43),(0x1f1e3036677067b0e2386d5de,43,48),(0x8a9570bd4bf09bb7eb7a608df,44,53),(0x41b943f035d6d9a1bc4967540,46,59),(0x26267eb9152ae59f5e74e9fc2,48,52),(0xfcd5dce1f0f97aafdb0ec13a,49,52),(0x185bd12a8764ccaf376c2c44f,52,52),(0x2a858304a7d8c635be78d742f,52,53),(0x2e9dc8c9fcea679b15dd31173,52,54),(0x2c3f0f238a74671c3894b7745,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3259a8f081990a2fc82b3030,![3,-3,0,-1,0,0,-1,3,-3,0,2,4,-3]),(0x58d7a13144356a245791d130,![4,1,1,2,1,-2,-2,3,-1,-1,1,1,-3]),(0x30825c719516fb965682e1a4,![3,-4,3,0,-1,1,1,2,-1,-1,-3,-1,3]),(0xdc9751b22dd41cb85a0c33a8,![1,0,-4,0,3,0,-1,2,2,2,-2,-1,-2]),(0x16cf69e80783c06b922fb58,![22,-40,-23,-29,3,23,17,-1,17,17,-22,-16,-18]),(0x10b60a1da21b6db1557c2264,![4,2,0,-1,0,-1,0,1,-1,-1,-1,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t4653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4653

namespace W113Vega13.C00.N4654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x289f05a4baf52ae,0x1001010100120,[.raw 2 0x1f777df 27 0x139020f3b053a0a31052f052b0a240221061d021a1e0314011e17]⟩,⟨2,0x633f5a8ef56a028,0x1001010101120,[.raw 2 0x1f7775f 25 0x139020304053b05360531052b0a240221061d02190a0c1413]⟩,⟨2,0x71257e302c25d2,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053a0a35021d02180216040e140c0f0f]⟩,⟨2,0x4c0d6f3050fba56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x340ffddc105d6aa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x57b8a81fb33fce2,0x110101010021,[.raw 2 0x35dddfd 25 0x53b05360531052b0a240221061d02190a0c14130139020304]⟩,⟨2,0x133829c6093cc3c,0x110101011201,[.raw 2 0x35ddd7d 12 0x1350131012b020908013902]⟩,⟨2,0x6067657fa5cee4e,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013a020c04]⟩,⟨2,0x1d726bea30f486,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩,⟨2,0x7ed93b12b79e36,0x10010201110,[.raw 2 0x3df7f57 12 0x1360203040137020c020006]⟩,⟨2,0x1310482efa81800,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a020132020c04]⟩,⟨2,0x744c9a9b02825c,0x11010200111,[.raw 2 0x3d77fd5 14 0x13502220209060131012e012b06]⟩,⟨2,0x234d9d7ec96a062,0x110101211000,[.raw 2 0x35ddd7f 39 0x4b3b02c53a643801af3602de3101af2b0229032801fa233c201e1d3c100a0d04bf1b0139020004]⟩,⟨2,0x106aa266a227d32,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53b053605350a31052e0a2b0a24021a08180a0c1415012c02]⟩,⟨2,0x51979adcbb84,0x1102111100,[.raw 2 0x3f5f55f 21 0xa3a0a35052b021d0218021604110f0f013b020c04]⟩,⟨2,0x389f58b3b97ba32,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x859b25ae717286,0x110012000110,[.raw 2 0x35f7fd7 16 0x1380135012b020c08013a020c020006]⟩,⟨2,0xf78b71931412ba,0x110101210000,[.raw 2 0x35dddff 14 0x13b0137012f0601390203020006]⟩,⟨2,0xc95cfccd3fdc98,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x41397a3225118c2,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053b053605350a31052e0a2b0a24021a08180a0c1415]⟩,⟨2,0x2e0ec1438412cbc,0x101101210000,[.raw 2 0x375ddff 25 0x137020a3b05350531052f052e0a2b0a24021a08160a0c1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4654.length) := [(0x22433f7521570284,3,22),(0x74b0da5e00a3058,13,36),(0x434bc9e0e930462,13,45),(0xc24bede43a54a90,13,49),(0x51d9bf131137956,14,48),(0x43dff5dd8f159a6,14,49),(0x155192c02b7684fc,14,59),(0xc8aac8675d3150a,16,43),(0xc4e471b3fdc432,16,47),(0x6af887dba4d6e28,16,49),(0x6af1dab3b2470fc,16,53),(0x4093728967f006e,17,43),(0x7edf366d329b328,17,57),(0x76fb788d48d910,18,32),(0x11985724bb695eac,18,35),(0x2ec8c73ecdd3cc,18,38),(0x132e15c9d4dc72,18,40),(0x18676f8afa6a521a,18,47),(0x19e8860d363c3cc,18,56),(0xe3a115ac5a3c02c,18,58),(0x388dd299af5fa6e,19,43),(0x9c749d73e6aff6a,20,47),(0x261425c91c68944,22,26),(0x1bd9956e016ab482,22,57),(0x83fd19335c1db4e,22,59),(0x7fa02faf38cab70,24,26),(0xc93eee60b8f9a8c,24,29),(0x338d2c49ed580934,24,36),(0x7f6eeda85e424e,24,41),(0x20c7950a220a7b8,24,43),(0x91d2283b08a022e,24,54),(0x1242ceeaa9faae26,24,59),(0x6ed0cb321a5213c,25,29),(0x25db9d0c574c9788,26,36),(0x2803b596e0bab96,26,43),(0x8d8e1aa026062aa,26,59),(0x4971dd003bf7ca0,27,53),(0x133f575c4b811644,27,59),(0x560fe1472d80438,29,29),(0x1d93e77379b1ba04,29,36),(0x2abed7e8638d056,29,48),(0xbd8a40d5277e484,29,49),(0x2ae658286fe154,29,53),(0x5a9cf0fab1b8d82,29,55),(0xcfa28a32f2dc8d0,29,59),(0x272bc7f3cde8d74,31,43),(0x4b06ad60b116376,31,47),(0x71e2e1c81fd62ae,31,49),(0x127b7c50f2bffe58,32,36),(0xf30e2476ff15b84,33,36),(0x89240c4bb8ad832,33,43),(0x59383a6f86f3ab8,33,49),(0xf256125fd02f41e,33,59),(0x1d49ca4825693446,34,53),(0xb337ca43d937be,36,38),(0xda8752dc8731ef2,36,47),(0xded22bc35634886,36,53),(0x6d675545787c64,38,48),(0xadb913ad102971,42,43),(0xb7dc687f98bd4b,42,48),(0xafb8074ebf4bc17,45,56),(0x18db589fa9d1232,47,48),(0x10f9b0cc192157eb,47,51),(0x1a4e656ad0fd2187,48,48),(0xd0aea16982df7f2,51,53),(0x16b1414aa2b466f3,52,52),(0x319261feab27757,52,53),(0x9af09125668f3ba,52,54),(0x26c237b318ee87c,52,58),(0x127b5aa9f7d4ee3f,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4654

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4654 : AffineWireTree.Solves t4654 goal := N4654.conclusion
theorem solve4653 : AffineWireTree.Solves t4653 goal := N4653.conclusion
theorem solve4652 : AffineWireTree.Solves t4652 goal := AffineWireTree.combine t4652 l4652 goal solve4653 solve4654
theorem solve4651 : AffineWireTree.Solves t4651 goal := N4651.conclusion
theorem solve4650 : AffineWireTree.Solves t4650 goal := AffineWireTree.combine t4650 l4650 goal solve4651 solve4652
theorem solve4649 : AffineWireTree.Solves t4649 goal := N4649.conclusion
theorem solve4648 : AffineWireTree.Solves t4648 goal := N4648.conclusion
theorem solve4647 : AffineWireTree.Solves t4647 goal := AffineWireTree.combine t4647 l4647 goal solve4648 solve4649
theorem solve4646 : AffineWireTree.Solves t4646 goal := AffineWireTree.combine t4646 l4646 goal solve4647 solve4650
theorem solve4645 : AffineWireTree.Solves t4645 goal := N4645.conclusion
theorem solve4644 : AffineWireTree.Solves t4644 goal := N4644.conclusion
theorem solve4643 : AffineWireTree.Solves t4643 goal := AffineWireTree.combine t4643 l4643 goal solve4644 solve4645
theorem solve4642 : AffineWireTree.Solves t4642 goal := N4642.conclusion
theorem solve4641 : AffineWireTree.Solves t4641 goal := N4641.conclusion
theorem solve4640 : AffineWireTree.Solves t4640 goal := AffineWireTree.combine t4640 l4640 goal solve4641 solve4642
theorem solve4639 : AffineWireTree.Solves t4639 goal := N4639.conclusion
theorem solve4638 : AffineWireTree.Solves t4638 goal := AffineWireTree.combine t4638 l4638 goal solve4639 solve4640
theorem solve4637 : AffineWireTree.Solves t4637 goal := N4637.conclusion
theorem solve4636 : AffineWireTree.Solves t4636 goal := AffineWireTree.combine t4636 l4636 goal solve4637 solve4638
theorem solve4635 : AffineWireTree.Solves t4635 goal := N4635.conclusion
theorem solve4634 : AffineWireTree.Solves t4634 goal := AffineWireTree.combine t4634 l4634 goal solve4635 solve4636
theorem solve4633 : AffineWireTree.Solves t4633 goal := AffineWireTree.combine t4633 l4633 goal solve4634 solve4643
theorem solve4632 : AffineWireTree.Solves t4632 goal := AffineWireTree.combine t4632 l4632 goal solve4633 solve4646
theorem solve4631 : AffineWireTree.Solves t4631 goal := N4631.conclusion
theorem solve4630 : AffineWireTree.Solves t4630 goal := AffineWireTree.combine t4630 l4630 goal solve4631 solve4632
theorem solve4629 : AffineWireTree.Solves t4629 goal := N4629.conclusion
theorem solve4628 : AffineWireTree.Solves t4628 goal := N4628.conclusion
theorem solve4627 : AffineWireTree.Solves t4627 goal := N4627.conclusion
theorem solve4626 : AffineWireTree.Solves t4626 goal := N4626.conclusion
theorem solve4625 : AffineWireTree.Solves t4625 goal := N4625.conclusion
theorem solve4624 : AffineWireTree.Solves t4624 goal := AffineWireTree.combine t4624 l4624 goal solve4625 solve4626
theorem solve4623 : AffineWireTree.Solves t4623 goal := AffineWireTree.combine t4623 l4623 goal solve4624 solve4627
theorem solve4622 : AffineWireTree.Solves t4622 goal := N4622.conclusion
theorem solve4621 : AffineWireTree.Solves t4621 goal := N4621.conclusion
theorem solve4620 : AffineWireTree.Solves t4620 goal := AffineWireTree.combine t4620 l4620 goal solve4621 solve4622
theorem solve4619 : AffineWireTree.Solves t4619 goal := AffineWireTree.combine t4619 l4619 goal solve4620 solve4623
theorem solve4618 : AffineWireTree.Solves t4618 goal := AffineWireTree.combine t4618 l4618 goal solve4619 solve4628
theorem solve4617 : AffineWireTree.Solves t4617 goal := N4617.conclusion
theorem solve4616 : AffineWireTree.Solves t4616 goal := AffineWireTree.combine t4616 l4616 goal solve4617 solve4618
theorem solve4615 : AffineWireTree.Solves t4615 goal := AffineWireTree.combine t4615 l4615 goal solve4616 solve4629
theorem solve4614 : AffineWireTree.Solves t4614 goal := N4614.conclusion
theorem solve4613 : AffineWireTree.Solves t4613 goal := N4613.conclusion
theorem solve4612 : AffineWireTree.Solves t4612 goal := AffineWireTree.combine t4612 l4612 goal solve4613 solve4614
theorem solve4611 : AffineWireTree.Solves t4611 goal := N4611.conclusion
theorem solve4610 : AffineWireTree.Solves t4610 goal := N4610.conclusion
theorem solve4609 : AffineWireTree.Solves t4609 goal := AffineWireTree.combine t4609 l4609 goal solve4610 solve4611
theorem solve4608 : AffineWireTree.Solves t4608 goal := AffineWireTree.combine t4608 l4608 goal solve4609 solve4612
theorem solve4607 : AffineWireTree.Solves t4607 goal := AffineWireTree.combine t4607 l4607 goal solve4608 solve4615
theorem solve4606 : AffineWireTree.Solves t4606 goal := N4606.conclusion
theorem solve4605 : AffineWireTree.Solves t4605 goal := N4605.conclusion
theorem solve4604 : AffineWireTree.Solves t4604 goal := AffineWireTree.combine t4604 l4604 goal solve4605 solve4606
theorem solve4603 : AffineWireTree.Solves t4603 goal := AffineWireTree.combine t4603 l4603 goal solve4604 solve4607
theorem solve4602 : AffineWireTree.Solves t4602 goal := AffineWireTree.combine t4602 l4602 goal solve4603 solve4630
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v4602 : Valid t4602 x := by
      refine push_valid 38 t4514 ⟨negLinear l4514, true⟩ x v4514 ?_
      change 0 < evalLinear (negLinear l4514) x
      rw [evalLinear_neg, e4514]
      exact neg_pos.mpr (hneg 6968 (by decide))
    exact solve4602 x (fun j => hw.nonneg _) (weights_mass w hw) v4602
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
