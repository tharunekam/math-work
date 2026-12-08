import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def t4468 := AffineClosure.positive t4467 l4467
def l4468 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t4469 := AffineClosure.positive t4468 l4468
def l4469 : Linear 13 := ![1,-1,1,1,1,1,1,-1,-1,1,-1,-1,-1]
def t4470 := AffineClosure.positive t4469 l4469
def l4470 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4471 := AffineClosure.positive t4470 l4470
def l4471 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4472 := AffineClosure.positive t4471 l4471
def t4473 := AffineClosure.negative t4471 l4471
def t4474 := AffineClosure.negative t4470 l4470
def l4474 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4475 := AffineClosure.positive t4474 l4474
def l4475 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4476 := AffineClosure.positive t4475 l4475
def t4477 := AffineClosure.negative t4475 l4475
def l4477 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4478 := AffineClosure.positive t4477 l4477
def t4479 := AffineClosure.negative t4477 l4477
def t4480 := AffineClosure.negative t4474 l4474
def l4480 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t4481 := AffineClosure.positive t4480 l4480
def t4482 := AffineClosure.negative t4480 l4480
def l4482 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4483 := AffineClosure.positive t4482 l4482
def l4483 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4484 := AffineClosure.positive t4483 l4483
def t4485 := AffineClosure.negative t4483 l4483
def t4486 := AffineClosure.negative t4482 l4482
def t4487 := AffineClosure.negative t4469 l4469
def l4487 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t4488 := AffineClosure.positive t4487 l4487
def t4489 := AffineClosure.negative t4487 l4487
def l4489 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4490 := AffineClosure.positive t4489 l4489
def t4491 := AffineClosure.negative t4489 l4489
def l4491 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4492 := AffineClosure.positive t4491 l4491
def l4492 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4493 := AffineClosure.positive t4492 l4492
def t4494 := AffineClosure.negative t4492 l4492
def t4495 := AffineClosure.negative t4491 l4491
def t4496 := AffineClosure.negative t4468 l4468
def l4496 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t4497 := AffineClosure.positive t4496 l4496
def l4497 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4498 := AffineClosure.positive t4497 l4497
def l4498 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4499 := AffineClosure.positive t4498 l4498
def l4499 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4500 := AffineClosure.positive t4499 l4499
def t4501 := AffineClosure.negative t4499 l4499
def t4502 := AffineClosure.negative t4498 l4498
def l4502 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4503 := AffineClosure.positive t4502 l4502
def t4504 := AffineClosure.negative t4502 l4502
def t4505 := AffineClosure.negative t4497 l4497
def l4505 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4506 := AffineClosure.positive t4505 l4505
def l4506 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4507 := AffineClosure.positive t4506 l4506
def t4508 := AffineClosure.negative t4506 l4506
def t4509 := AffineClosure.negative t4505 l4505
def t4510 := AffineClosure.negative t4496 l4496
def l4510 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4511 := AffineClosure.positive t4510 l4510
def t4512 := AffineClosure.negative t4510 l4510
end W113Vega13.C00

namespace W113Vega13.C00.N4472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36ce306852a3a6,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201340131012e012c0200020b]⟩,⟨2,0x369596ef1719f2,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020537053605310a2f0f2e0f2c0a240a220219041604151917]⟩,⟨2,0x2f4005458f4e1e,0x110012000111,[.raw 2 0x35f7fd5 12 0x132020136012f012e020308]⟩,⟨2,0x45a03e38ece2de,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0xb02f7e9b5868e,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040136012f012e06]⟩,⟨2,0x29efd670c0bcd6,0x110201011001,[.raw 2 0x35fdd7d 23 0x137020a3605340a300a2e14240a22021a041804160f13]⟩,⟨2,0x9cec3445b7c26,0x110102011001,[.raw 2 0x35dfd7d 27 0x137020a3505320f30052f282e0a2b0a24041a06180215080e2d17]⟩,⟨2,0x362b337d1a93be,0x210101011001,[.raw 2 0x3dddd7d 12 0x137020134012e012b020008]⟩,⟨2,0xf0df92e42f0ca,0x1001102111000,[.raw 2 0x1f5f57f 12 0x136012f012e020308013202]⟩,⟨2,0x59649f1a4964,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1d0c6b932412c,0x1001210100110,[.raw 2 0x1f777d7 23 0xa3605340a300a2e14240a22021a041804160f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4472.length) := [(0x15b7ce6b64bd84c,3,13),(0x18bb74cb3401f20,3,16),(0x768e1fbfc13c8c,3,29),(0x7d7d245bf36be4,7,22),(0x13bc079e88f25aa,12,52),(0x14b48565efca9c,13,22),(0x13007b3f37dd9c8,13,36),(0x75b32583815304,13,54),(0x36e1898860ae76,14,52),(0x221c622cfc134,15,22),(0x73d36cd5c742e4,15,36),(0x1a4c8e0ef34690,16,36),(0xbb252ae6ca7b04,16,43),(0x115a826c5ac925c,16,51),(0x1ea06b120d4c56,17,43),(0xad28512bec0c96,18,47),(0x376c83e990f6b2,18,51),(0xeb831c5b8fd4,19,36),(0x43cbc04b801b26,19,46),(0x2711b520a82d58,20,45),(0x3eea7f9d6fad38,20,46),(0x53013f52cb77e,20,48),(0x57840a67717fbc,21,46),(0x1d3ae5565570f8,22,24),(0x330bd7970c0938,22,29),(0xf3734095c4b1c,22,32),(0xc45f5c35bc4df4,22,44),(0x10cb75e26cfdab6,22,47),(0x4ccc223e506418,22,48),(0x24e229f3a6be44,22,50),(0x407354ca02a58,23,35),(0x2089d9c67522dc,23,50),(0xe8a1285ad7a98,23,51),(0x9a843b7489430,24,24),(0x2c81c760cbc888,24,31),(0x8c3353982673a6,24,43),(0xef7a7b2cf42cd6,24,44),(0x8faea46ce7c918,24,46),(0x9bfc8703d3522,24,50),(0x5072db125ee9ca,24,52),(0x2a6d9d6ce62318,25,46),(0x6cbc50507d9d20,25,54),(0x5e1d5febe04f90,26,36),(0x1da9cf26a9715a,26,43),(0x51b2f82596be42,26,46),(0x15fc3be0e43774,26,52),(0xea68e8e11f3d8,28,46),(0x272deefe8d94fc,29,31),(0x84a4f39790e02,29,45),(0xf5128017253060,29,46),(0xa534395488e3c2,29,54),(0x1a4ee63b9cb32,31,44),(0x1f7fad0fee87b0,31,51),(0x2ca7f814d27c8e,31,52),(0xb65e015029802c,32,36),(0x9e632501c90504,32,54),(0xbb4980730560ec,33,34),(0x156fef8a022822,33,43),(0x2219b0b30969a2,33,54),(0x1a5dd42caa14b40,34,53),(0xe479383b1d648,36,38),(0x18d6a52853b7aa,36,41),(0x90ee7a299384a,39,47),(0xc0effa7560637,39,48),(0xab500b9cc7848,40,47),(0xb562a07ad6f3,40,50),(0x5ccb1f226f02b,42,47),(0xc78a21ef2a3ee,42,50),(0x251caa2cb3d694,43,43),(0x1d179087dd56c5,43,45),(0x65becf3773708c,43,47),(0x10c7af57c8df20d,46,47),(0x35885478f86247,46,53),(0x156cced209741cc,47,54),(0xbddfcfdcdc0ff1,48,48),(0xb912cc0d629553,49,51),(0x84138a245b53f1,49,52),(0x1e3d0526ecb1e31,50,50),(0x6592b8185fe6e1,50,54),(0x27bb6faefb27531,51,51),(0x9de72986fe67a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4472

namespace W113Vega13.C00.N4473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,96650,0x110101010021,[.raw 2 0x35dddfd 14 0x133012f012c0224080137020304]⟩,⟨2,0x20501,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,53810,0x101001010021,[.raw 2 0x377ddfd 14 0x133020137012f012c022402030a]⟩,⟨2,0x35404,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201340131012e012c0200020b]⟩,⟨2,42359,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c022402030a013702]⟩,⟨2,34821,0x110101010201,[.raw 2 0x35dddfd 12 0x1360132012f060137020304]⟩,⟨2,81005,0x1001010100210,[.raw 2 0x1f777f7 12 0x1370201360132012f020308]⟩,⟨2,5441,0x1001010100120,[.raw 2 0x1f777df 14 0x137020133012f012c022402030a]⟩,⟨2,67172,0x1001010101120,[.raw 2 0x1f7775f 14 0x1370203040133012f012c022408]⟩,⟨2,6748,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1370136012f060132020304]⟩,⟨2,20873,0x1001100111200,[.raw 2 0x1f5f57f 12 0x1370136012f020308013202]⟩,⟨2,37907,0x1211011000011,[.raw 2 0x1d75ff5 15 0x1340131012e012c0200020b012b02]⟩,⟨2,37485,0x1001010101210,[.raw 2 0x1f77777 12 0x13702030401360132012f06]⟩,⟨2,80269,0x110012000111,[.raw 2 0x35f7fd5 12 0x132020136012f012e020308]⟩,⟨2,10707,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040136012f012e06]⟩,⟨2,44871,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x136012f012e060132020304]⟩,⟨2,29414,0x1001102111000,[.raw 2 0x1f5f57f 12 0x136012f012e020308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4473.length) := [(6115,0,0),(12748,0,1),(12786,0,2),(12642,0,3),(12571,0,4),(12880,0,5),(12641,0,6),(12449,0,7),(12742,0,8),(12752,0,9),(12454,0,10),(12561,0,11),(12479,0,12),(6377,1,1),(12622,1,2),(12586,1,3),(12673,1,4),(12664,1,5),(12631,1,6),(12775,1,7),(12579,1,8),(12743,1,9),(12470,1,10),(12545,1,11),(12727,1,12),(6398,2,2),(12606,2,3),(12439,2,4),(12838,2,5),(12383,2,6),(12713,2,7),(12392,2,8),(12540,2,9),(11652,2,10),(13071,2,11),(13433,2,12),(6366,3,3),(12687,3,4),(12730,3,5),(12661,3,6),(12629,3,7),(12685,3,8),(12645,3,9),(12664,3,10),(12671,3,11),(12677,3,12),(0x1a61c,3,22),(26913,3,40),(0x29f4a,3,46),(0x1b10cb,3,49),(97265,3,53),(6409,4,4),(12608,4,5),(12832,4,6),(12714,4,7),(12887,4,8),(12798,4,9),(13251,4,10),(12284,4,11),(12104,4,12),(0x400ce2,4,36),(0x129347,4,49),(0x164bdb,4,54),(6232,5,5),(12632,5,6),(12569,5,7),(12513,5,8),(12434,5,9),(13032,5,10),(12846,5,11),(12841,5,12),(6363,6,6),(12860,6,7),(12833,6,8),(12854,6,9),(12729,6,10),(12402,6,11),(12326,6,12),(6248,7,7),(12766,7,8),(12746,7,9),(13459,7,10),(12300,7,11),(12052,7,12),(0x1f792d,7,44),(6424,8,8),(12763,8,9),(13295,8,10),(12393,8,11),(12206,8,12),(6350,9,9),(13279,9,10),(12378,9,11),(12188,9,12),(5814,10,10),(11905,10,11),(11933,10,12),(6699,11,11),(13490,11,12),(6837,12,12),(0x111d14,12,46),(0x1e045,13,49),(0x7b3ed,15,36),(68884,18,47),(48531,20,46),(87845,22,35),(25707,22,43),(60883,22,45),(0x612fb,22,46),(0x70b7f,22,47),(0x663fc,22,50),(0x241a5,23,36),(0x29943,23,44),(0xb9c1e,24,35),(0x2e53f,24,36),(0x2558a,24,44),(1742,25,40),(0x31dc1,25,44),(0x3daa3,25,54),(22922,26,49),(63789,29,46),(2880,31,47),(0x129b01,32,36),(2557,32,40),(46758,32,54),(0x35fad,33,36),(0x1ccffe,35,43),(0x1311e5,35,47),(0x83497,35,49),(0x1009f5,35,53),(70526,35,55),(0xf47b4,36,43),(0x1ce31,36,47),(0x146283,36,49),(97087,36,50),(0x74fa8,36,53),(0x2e27c6,36,54),(58364,40,47),(14104,40,51),(24804,40,53),(0x71d9f,43,53),(45541,44,53),(0x19726e,44,54),(0x33392,45,45),(0x4599b,46,46),(0x10e475,46,47),(0x5ebb7,46,51),(0x104839,46,54),(0x23850,47,49),(0x2a273c,47,54),(43485,48,48),(0x9df00,48,50),(33818,48,52),(26670,48,55),(0x46ce8,49,50),(0x86c05,49,51),(0x7b2bd,49,52),(0x8e5ee,50,50),(0x109f5f,51,51),(0x5952e,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(259,![0,0,25,0,-19,4,-12,-17,-17,-17,-26,33,40]),(22630,![0,4,-2,0,0,-2,0,-3,1,1,0,-1,2]),(16319,![4,0,-1,0,1,-2,0,3,-1,-1,0,1,2]),(1104,![40,-3,-13,0,10,-25,-4,30,-6,-6,1,8,16]),(487,![5,3,14,0,-6,-12,4,-13,-8,-8,40,6,0])]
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
theorem conclusion : AffineWireTree.Solves t4473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4473

namespace W113Vega13.C00.N4476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19ea3dd6140c094b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1aed1518b1a62d674,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012c02]⟩,⟨2,0x6b57f5fbed4aa768c,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0x133e1882d4817d190,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013801370132020308]⟩,⟨2,0x590152ee90ff0caac,0x200100111100,[.raw 2 0x3fdf55f 17 0x12b020138013401320131012e012c020d]⟩,⟨2,0x248e10c69ae12a7d0,0x1001010111201,[.raw 2 0x1f7757d 12 0x13801370132020308013002]⟩,⟨2,0x3da54d457b2910284,0x1001010111021,[.raw 2 0x1f7757d 12 0x13801360133020708013002]⟩,⟨2,0x14c69902e4e6240fc,0x101001010021,[.raw 2 0x377ddfd 19 0x133020536052f0a24021f021904140210140f]⟩,⟨2,0xd42d52e789b43cd0,0x1001010110021,[.raw 2 0x1f775fd 16 0x138013701360133012c02240c012d02]⟩,⟨2,0x1f0686ae050bb0a9c,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380137012d06]⟩,⟨2,0x1f97918dbda00da60,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,0x3a9adf9f9cd277748,0x101101010021,[.raw 2 0x375ddfd 24 0x1938783301276424081f121d0a1b12180813018c13013602]⟩,⟨2,0xb01d30c6c4da8130,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf38053605310f2e142c14240a23021908151e0a2815012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4476.length) := [(0x55da479b9aaeca0d8,3,23),(0x43895206f7b4d5bc,3,40),(0x2e08f459f6795e096c,3,54),(0x18ee9108119c52ca80,12,52),(0x2d52a32dd4d781d38,13,51),(0x10c6fac79be93a448,16,49),(0x254d480a1fc098798,22,36),(0xf57e31c211cb693d0,22,49),(0x4095cec51e9809df0,22,50),(0xe883a70537237364,22,54),(0x223dd7a27c7b0a7770,24,35),(0x60bfc7b5b2c98958,24,40),(0x3faed1ed88fb94c,24,46),(0xd9b9e26c4eace31e2,24,56),(0x82738710ac1da0e40,25,35),(0x4905ef823c1dd3fc,25,40),(0x7355e1ed3c771e3ce,25,56),(0xccd1688254a94cf0,29,32),(0x65120ce9ace1f670,29,40),(0xa63eac9ef276e065c,29,51),(0x5299309cddb7d51f8,31,49),(0xef1007526534cee8,31,56),(0xe1880289ea1993f8,32,32),(0x4d1572001620af9dc,32,47),(0x905960f7675881374,32,51),(0x3a55d17509dd1f564,32,54),(0x2be8d0515890ce792,32,56),(0xbd2beba989ca398,33,35),(0x183e9590dded636058,33,56),(0xd0308a6e9e1e484fc,34,49),(0x1ebc9d7602d26a29e4,34,53),(0x461b34f3f8bf610c0,34,55),(0x5adedf0b787b94ba70,35,36),(0x1cb3ba746f2f01e184,35,43),(0x4648ba973e3c365c58,35,51),(0x7fba13f8e8eb3f73dc,35,54),(0x535e96c06633d1b08,36,40),(0x10bdcc546bf27f860c,36,43),(0x1b83f866dea7a7af74,36,45),(0x35933b09ae0f2d9a54,36,48),(0xbc00ac435856c7050,36,52),(0x64192ca74ff2ba6b0,36,53),(0x45aa3e73eb0538b7a,36,56),(0x4b96aabfe2f8f622,38,46),(0x1cfcb38439358506,40,40),(0xdb3fe3ae25817b1c,40,47),(0x1ebc2e9c67e334ec2,40,51),(0x944ccb8938652e80,40,53),(0x24b4d9fa28ec10276,40,54),(0x5432d2e510a17e68,41,51),(0x12f5a36e02d5f84700,43,43),(0x1254731be0d25370de,43,49),(0xa776132795488d46,43,53),(0x23e33685f5f9b01064,44,53),(0x10f7523fb1a37657ca,44,55),(0x26eff58a2a2f394d20,45,46),(0xf9504b7510150da54,45,54),(0x72a7e08e812010989,45,56),(0x381c7db79e1eff06e,46,46),(0x1bc4e5c47d2d8abb84,46,47),(0x1ed5aa8f11c02d27ce,46,51),(0x22b546a1e33ea91dc,46,52),(0x4531ad07f172b4b7e,46,53),(0x6c6f439d9747d2c4e,47,48),(0xdb14549f0642d1af2,47,51),(0xad5dbe7089b5e3b74,47,54),(0x6c4430c0a124ab1a0,48,48),(0x47aea574c572f9ba8,48,56),(0x1b10e02f6cd9477cba,49,49),(0x3f516fe7defe8c4162,49,51),(0x7c5c06ccb58b3383c,49,54),(0x86bb7caa371dd180e,49,56),(0x2f3190a8f718dc6c58,50,52),(0x1d6dd69bb4a3c497f8,51,51),(0x2733ece6a81e1b511c,51,54),(0x1100323ae04aaef6c0,52,54),(0x710c525f31fae66f3,53,56),(0xfa0b668adb3271f5c,54,56),(0x75949158cbc0ad7408,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4476

namespace W113Vega13.C00.N4478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x23e93a44c41696aa85ffa,0x110102000110,[.raw 2 0x35dffd7 14 0x1300201390137012e020302000a]⟩,⟨2,0x19236615330db5ad3c3f6,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201370203020006]⟩,⟨2,0x5b3e8f30813615c5b98c,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201390137012e020008]⟩,⟨2,0x94fa743ab4fcef9f1d18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10ebe294d1ecc06ea9c02,0x110101021001,[.raw 2 0x35ddf7d 23 0x139020537053605340530052b021d021a041902180f13]⟩,⟨2,0x1aeefea411ae23efd7422,0x101101010021,[.raw 2 0x375ddfd 19 0xa330a24011d011b0118011401120a0f013602]⟩,⟨2,0x729f73e92393051d02b0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012c02]⟩,⟨2,0x1c78f8e21bc1dc4b56f84,0x100101211000,[.raw 2 0x37ddd7f 23 0x139012e012b0605370a240a22021d04160215020e0f0f]⟩,⟨2,0x65992a926581065c06cc,0x110102011001,[.raw 2 0x35dfd7d 34 0x139023737373673352d3201a53002cf2e0a2b022a78242a1a2c181211320e03b81b]⟩,⟨2,0x177d8a3be223b6c3aa480,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fbc54642f53ced66a48e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,0x19cceb7f952fbc0c4f82e,0x110101020011,[.raw 2 0x35ddff5 29 0x539053805360a3305320531052f1e240a22081d02191e170137020304]⟩,⟨2,0x59893c420ae305366844,0x1000110121100,[.raw 2 0x1fd775f 14 0x13702240203060133012f012c06]⟩,⟨2,0x323f58c70b6be908df80,0x1001010121100,[.raw 2 0x1f7775f 29 0x1370203040539053805360a3305320531052f1e240a22081d02191e17]⟩,⟨2,0x42e60030f35a0eb7836e,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1340200040139012e012b06]⟩,⟨2,0x2283fa94d11b078534068,0x1001010120110,[.raw 2 0x1f777d7 23 0x537053605340530052b021d021a041902180f13013902]⟩,⟨2,0x247eacbb81abd96622344,0x200101111000,[.raw 2 0x3fdd57f 12 0x139012e012b060134020004]⟩,⟨2,0x544ff165b0b37be2ee8,0x1201010100110,[.raw 2 0x1f777d7 12 0x134012e012b020008013902]⟩,⟨2,0xf1f16e93b49d41c6362,0x1010110101120,[.raw 2 0x1dd775f 19 0x536052f0a24021f021904140210140f013302]⟩,⟨2,0xc09d55d3ed9364507a2c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5370a240a22021d04160215020e0f0f0139012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4478.length) := [(0x2c6772b1c440c6f052c1e,13,51),(0x1b2a8f250b37694380bae,14,48),(0x32097ac2bfa9d74615856,14,52),(0x4ddd13b64a7c796851278,15,36),(0x1412b362901984b209976,15,51),(0x1df8fa98abb4fda439326,16,43),(0x2e8c33cbd5f7fd0e17352,16,49),(0xaa8add307ed9d40fcf60,16,54),(0x26936e7ce78478af648dc,16,56),(0x1472f6a6a8d110fd6e076,16,57),(0x12b9366a3903c023864c0,18,43),(0x14311303d61584a51135c,18,47),(0x29cf2578d5482dec5d7ae,18,54),(0xbe891f63ef842ecd7e32,18,55),(0x111d1a19fb17f968d7740,18,56),(0xebf256abcc50615921e,20,40),(0x28ab639ea20300906af20,20,55),(0x143c7f12dfa29471d71c10,21,36),(0x20c7941ff08bfd8e268dc,22,22),(0x484e9e7c4ecc4bc6a709c,22,54),(0x1c808a68b1ae8b36cf47a,22,55),(0x1993ecd0af9cf9526119a,22,56),(0x808210ded17e6d8469f94,23,34),(0x7bd8b1eeb3c46a1f1e18,23,52),(0x2fa487411b465c28ebc80,24,24),(0x65b49cb065d18d556078,24,29),(0x3bb92d75f49aae531774,24,40),(0x15f91888e863dfab2364,24,42),(0x222f308448db06442aaf2,24,46),(0x6958321b2962fe8c087c,24,52),(0xb3829a13662b4dd7655f0,25,51),(0x1337c707a9a4e5da71a9d0,26,36),(0x5c9b5e97da5182b952034,26,51),(0xa81df8397fc4227b91738,26,52),(0x2bd8a927bac1ead131af2,27,46),(0x39919d92a9087e93be5be,28,57),(0x2578dedee1cfb4d42174,29,40),(0x21ff646eedb21cb3b22fa,29,53),(0x8a5ef95c953a201fd6e4,29,56),(0x2e9138470473f05d959b6,29,57),(0x24f447a2019f02bf2430,31,34),(0x8e7e4cd7f386e2f4ae578,31,52),(0x678be3141d869bf13bff8,32,36),(0x11878b7e60c999f92fc55a,34,53),(0x1762977dfcd92f18c43248,34,54),(0x2203f700dd41449940dac,36,38),(0x3288c261c58458d09cc,36,40),(0x4972c35f6a98d02db128,36,42),(0xb6ff4358033e210da557,38,46),(0x82f0aaf59eaa54e94d8,38,48),(0x4fe475e028d29ef43d8b,38,51),(0x96a1b8df9994321ff23,39,46),(0xe8562b3d7d55b2590858,39,51),(0x24df0f72d6feac4aba2f,39,52),(0x4f51e7b08f78c6a796b4,40,43),(0x2d90b73283ad83fb6515,40,45),(0x6a99a95549bcd97ad202,40,46),(0x39ede39f1bad078ce68f,40,47),(0xd1f86e7e7ea26e85c45,40,48),(0x13ed2b53901b114c656b6,40,57),(0x68f8d023e07336f2e69b,42,46),(0x1cc5c35adc4c55f1814a,42,48),(0xe0853709e613ffdb2991,42,55),(0x98ee6f05663f8b7f580,42,56),(0x12a271fd36e7a18f6ef46,42,57),(0xf54a5a592afd0f2950583,43,43),(0x16e41db69aacc16c257e3b,48,48),(0x3036f89722946fd055670,48,53),(0x6cb1bc8539ebbf1dbe566,49,49),(0xfb1cabf5c969c242ad9c0,49,51),(0xb6c439825362ad4a18184,49,52),(0x1059ad1184f37732ff597,51,54)]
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
theorem conclusion : AffineWireTree.Solves t4478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4478

namespace W113Vega13.C00.N4479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x43fbd7,0x110101011021,[.raw 2 0x35ddd7d 14 0x133012f012c022402030a013902]⟩,⟨2,0x15652482,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201370203020006]⟩,⟨2,0x4d41cb1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x88683a5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b975fa,0x110101010021,[.raw 2 0x35dddfd 14 0x133012f012c0224080139020304]⟩,⟨2,0xb15fea7,0x1001010100120,[.raw 2 0x1f777df 14 0x139020133012f012c022402030a]⟩,⟨2,0x7d9fdf2,0x101101010021,[.raw 2 0x375ddfd 19 0x5390a330a24021f041d021802120f0f013602]⟩,⟨2,0x3217a1c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xcc1ca2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4479.length) := [(56021,0,0),(0x1b49b,0,1),(0x1b4ed,0,2),(0x1b517,0,3),(0x1b5a2,0,4),(0x1b474,0,5),(0x1b45e,0,6),(0x1b634,0,7),(0x1b6dd,0,8),(0x1b4e3,0,9),(0x1b4e5,0,10),(0x1b589,0,11),(0x1b2a6,0,12),(55881,1,1),(0x1b49e,1,2),(0x1b4d8,1,3),(0x1b583,1,4),(0x1b4fc,1,5),(0x1b587,1,6),(0x1b4d7,1,7),(0x1b5ab,1,8),(0x1b4e8,1,9),(0x1b4da,1,10),(0x1b54a,1,11),(0x1b47f,1,12),(55930,2,2),(0x1b528,2,3),(0x1b59f,2,4),(0x1b4e2,2,5),(0x1b515,2,6),(0x1b4f1,2,7),(0x1b5b7,2,8),(0x1b506,2,9),(0x1b4bc,2,10),(0x1b56e,2,11),(0x1b435,2,12),(55757,3,3),(0x1b4a9,3,4),(0x1b4dc,3,5),(0x1b4d6,3,6),(0x1b623,3,7),(0x1b6d9,3,8),(0x1b3f5,3,9),(0x1b58a,3,10),(0x1b4e0,3,11),(0x1b50b,3,12),(0x53f96726,3,22),(0x531ab200,3,34),(0x3cb508e,3,40),(0x9c241a68,3,51),(0x27334ed9,3,52),(0x2f1f6722,3,54),(0x6060eda2,3,55),(0xd4764af,3,56),(55912,4,4),(0x1b51d,4,5),(0x1b48b,4,6),(0x1b59a,4,7),(0x1b4d6,4,8),(0x1b496,4,9),(0x1b561,4,10),(0x1b505,4,11),(0x1b62a,4,12),(55923,5,5),(0x1b5df,5,6),(0x1b4eb,5,7),(0x1b5c3,5,8),(0x1b568,5,9),(0x1b4da,5,10),(0x1b4ef,5,11),(0x1b412,5,12),(56091,6,6),(0x1b452,6,7),(0x1b3be,6,8),(0x1b553,6,9),(0x1b585,6,10),(0x1b485,6,11),(0x1b77a,6,12),(56003,7,7),(0x1b510,7,8),(0x1b577,7,9),(0x1b4fd,7,10),(0x1b5bf,7,11),(0x1b426,7,12),(55551,8,8),(0x1b5c1,8,9),(0x1b5cd,8,10),(0x1b5a8,8,11),(0x1b815,8,12),(55843,9,9),(0x1b5ac,9,10),(0x1b4c0,9,11),(0x1b60b,9,12),(55918,10,10),(0x1b544,10,11),(0x1b3b5,10,12),(55962,11,11),(0x1b4e5,11,12),(55250,12,12),(0x991befe,13,49),(0xaa9762d,14,34),(0xdad844b,14,36),(0x72c0dc6,15,49),(0xe3b3560,18,34),(0x159eaacf,18,35),(0x8520be0,18,43),(0x7804602,18,47),(0xff4a834,18,54),(0x8ab8b0e,18,56),(0xa961b6,22,40),(0x529d340,22,43),(0xf604cd,23,40),(0x177793b9,23,48),(0xab3383d,23,51),(0x28fe2e3,24,40),(0xc6fafc5,24,49),(0x21fe0f4c,24,51),(0x106cb6,25,40),(0x1fea22e,29,40),(0x164358f,29,49),(0xf2cf8b9,29,51),(0x126b7e88,29,56),(0x3b2027,31,40),(0xdd0a734,31,49),(0x314ab6,33,40),(0x1860d60b,34,50),(0x588d65d3,34,53),(0xd77186ab,34,55),(0x7661b175,34,56),(0x6d4832d,36,40),(0xc8837f82,36,43),(0x326c12ed,36,48),(0x75390f96,36,49),(0x5522cbd7,36,52),(0x9b167f3a,36,53),(0x56267ce0,36,55),(0x44e64367,36,56),(0x146f7c2,39,49),(0x16010e,40,46),(0x1fe2a66,40,49),(0x12d6593,40,51),(0x1087e8f8,43,46),(0xdf3a4b2,43,48),(0xc8ad64,43,52),(0x140ce810,44,53),(0x17346be8,44,55),(0x340a9ec0,44,56),(0x12af9eb0,45,49),(0x40cc7d8,45,51),(0x5fa08dda,45,56),(0x534f0d0,46,46),(0x2a662cd2,46,48),(0x164f0bf,46,51),(0xd534d98,46,55),(0x262dffed,46,56),(0x11a60973,47,51),(0x49ff4988,48,49),(0x2b15e25d,48,53),(0x5f35195a,49,51),(0x86941fb,49,52),(0x2691ec,49,56),(0x2269de45,50,52),(0x3ba599f8,51,51),(0xb2df7ba,51,53),(0x1836d93c,52,53),(0x1a080bbe,52,55),(0x7aa4b21,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b8594a,![3,2,-1,1,2,0,-4,2,-4,-1,0,1,2]),(0x664ff,![31,17,-8,8,22,-5,-40,24,-37,-12,2,9,21]),(0xcdcda,![35,-2,11,10,3,-10,-40,26,12,-8,2,15,-20]),(0x1bfafe,![15,7,6,5,-7,9,-13,2,-29,-2,9,1,40]),(0x21ac8b,![16,26,-21,-20,0,-40,20,20,-16,15,9,3,-4]),(0x6df1d,![4,3,-2,40,14,-1,1,-17,-28,29,-12,9,-19])]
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
theorem conclusion : AffineWireTree.Solves t4479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4479

namespace W113Vega13.C00.N4481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xe6fdd0b95e7de6a6978,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb3ea46f0fe441174606a,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201380222020706]⟩,⟨2,0xa9b8bf9b8e361f61a7dc,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201340131012e012c0200020b]⟩,⟨2,0x2b5f55bb1723aa6fba28,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7f5d990cd010e2b833dc,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0xc3b5a073d2fdeb6046,0x1000100111120,[.raw 2 0x1fdf55f 29 0x19380536053414300a2f052e0f2b28241e22041a021904182319012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4481.length) := [(0x2ecc2b452361279f28300,0,14),(0x25e2c9d2cf1f9892c0bc,0,22),(0x4523e30239611f066a3de,0,43),(0x783b9b8c074d96d4d4bc,7,40),(0x17dc1b683c507f8a896bc,7,51),(0xa8bc2b755443015f8734,12,43),(0x189f6fd5fca7ee6012c,14,22),(0x44e5c7679a6f7015c7f4,14,24),(0xee9085d2c3eff05c1986,14,55),(0x2dd49f9a28c785410b3e,16,43),(0x4d55a7a2dc87b3df2c1c,17,55),(0x8c55c74ca0b7f1c3851c,18,36),(0x3b445dd1e9295cf5326e,18,43),(0xf4fdbf97bcd3340ac26,19,43),(0x31ac8d1f4ba7030afd68,22,22),(0x9114971815e4522b5cb8,22,24),(0x4e3e0529b90c07184f2,22,49),(0x6dcb6fd90c35f632cdae,22,50),(0x9ef2fc15afe77902904,23,53),(0x314a98e3a602b8009c28,24,35),(0x37667ed7baba5ac8292,24,40),(0xfecf27b6e64d8004a6,24,42),(0xcf2ca5508de8cfdc32b8,24,44),(0x2995fe8a6cfebc41f2a6,24,46),(0x237e0648303035478954a,24,48),(0x10965009885be27d81ca6,24,53),(0xaf0b103c7f1d238c16,25,40),(0x345ece10640efde4bd08,25,43),(0xace63ca615b75cb17782,25,51),(0x103d4e5cd7a68032b0170,25,55),(0xccdae29819a1c4e04,29,29),(0x544f5c6ff91c5b89194,29,40),(0x12fb23e4dc06bd7a39e0,29,44),(0x22d95e68a28b37e3577e,29,46),(0x78734124b1d18bc1b21c,29,48),(0xe0059715e2394a1e3f4,29,51),(0xad305b6cb12990bc16d0,29,53),(0x3d68e730f2b33f8ae30c,31,55),(0x150d0eb871d8c7976afa8,32,34),(0x7451974fc471837010a,32,40),(0x8732656789a60323d34,32,51),(0x15bbbfda282628673e00,33,35),(0x141637203dd0b11ed9a62,33,55),(0x11092502a2e103a162f24,34,43),(0x22fc991a50f419822c23c,34,50),(0x451bc2c8eaa9da6e636ae,34,53),(0x471401508f973711d94d8,35,36),(0x21a180eaffa20b8e11a8e,35,43),(0x182b6bfbf7f07fd7ae48,35,47),(0x3ffe3b844f4ed61a7b232,35,54),(0x46fd83dda4f9d9e24366a,35,56),(0x208fa69bf53ef499c864,36,40),(0x146802ba4b4aba4693470,36,43),(0x1326c0b9410647a97dee2,36,48),(0x36d89a3904167598c4936,36,52),(0x1e8dc575554969b232d2e,36,53),(0x2b09adcb53912df484e4,40,47),(0x1208a2fbbcf38d4ed2d8,40,50),(0x24818ede227f4ae864e,40,54),(0x2c9c9a0b33daf12edcd1,40,56),(0x26df435d254acda27fe,42,43),(0xf371f0379e36775676e,42,47),(0x19c6c23b8d3eb36aac8b,42,48),(0x152d272e00a1a9f41ea,42,55),(0xaa965d8a75d1e965b481,43,43),(0x98374399f01a6b0ced60,43,49),(0x181866dd32070dc7b60ad,43,54),(0x24727cee4efbda7a6d1ef,44,44),(0x5715dc3d775542181c9f,44,56),(0x11c7afc89582d56090d68,46,53),(0x3f33381dc93446183add,48,48),(0x37451abf10da5bcad133c,48,55),(0x720aadf44e4fa4ce22ad,49,52),(0x1e3641817506f3b877d0f,50,52),(0xd9f4c036bf5a0d9569f5,50,54),(0x3e5aa86ecf060c99e864,50,56),(0x207c21f826b3e09810eaa,51,51),(0x3528e761bce2231a709c6,51,54),(0xa893df8cceed2c779a6b,52,52),(0x28e93256dc01c6b3939d9,52,56),(0x961fa648c87f62b9c6d5,53,53),(0x1af95ec82a47868ff23b0,53,55),(0x30d36461f846dfb04b0c,54,54),(0xaa3705f36bd999731ae5,54,56),(0x1fdc0af89bf581acf230,55,56),(0x120e6b07ac9add5b1f064,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4481

namespace W113Vega13.C00.N4484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4538c9a5a57bea7754e,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053a053805310a2e021d0219041602150f11]⟩,⟨2,0xb807dc2ca69348c7452,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201340131012e012c0200020b]⟩,⟨2,0x599283096eff8ffb0f6,0x110101021001,[.raw 2 0x35ddf7d 23 0x13a020538053605340a330530052f021a041904180f13]⟩,⟨2,0x23219cb7b4101bc4f0e,0x110102011001,[.raw 2 0x35dfd7d 27 0x13a0205360a350f301e2e0a2b0a24021a021906180215080e2817]⟩,⟨2,0x515c281dbed817e6338,0x110101001021,[.raw 2 0x35ddf7d 23 0x137020538053605340a330530052f021a041904180f13]⟩,⟨2,0xbba32116cdc3e086ca,0x101001010021,[.raw 2 0x377ddfd 19 0x133020536052f0a24021f021904140210140f]⟩,⟨2,0x64b6d9fbab65e8ff9c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x35092e39d2d316f31e4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020138020c020306]⟩,⟨2,0x18a27459d1590d462d8,0x1211010000111,[.raw 2 0x1d77fd5 12 0x134020004013a012e012b06]⟩,⟨2,0xee9dc68277397e25a8,0x210110101100,[.raw 2 0x3dd775f 10 0x1380203040133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4484.length) := [(0x8a24e8ec3936725bb60,12,14),(0x4460ccf07ea9271de8c,13,24),(0xe09b302f076f1306fee,13,51),(0x6d028614f6a5f05b850,14,14),(0x2248c7c6a3c01e8b710,14,36),(0x1479b8b045da327c33ac,15,36),(0x1d79641c9119eceb77c,15,55),(0x3223ec5a59b7999e542,16,43),(0x2ff5252ceca222135ec,16,51),(0x49b8450a15366a80780,18,36),(0x6a0a72276ad1d03ba54,18,47),(0x97f056c6142fcff4fe8,18,48),(0x9a70d3955105a8fe81c,18,51),(0x2d41b0244b7c67d832a,18,54),(0xf67a7c82872f242b20,19,51),(0xbe677525bc672ab93ca,20,55),(0x5c375886e93c96654d0,21,46),(0x689fecaf5392df3187a,21,56),(0x46636e05772021af7a,22,40),(0x93bad437c7a60c22a68,22,58),(0x259d3aeb2a640e55ca0,23,47),(0x24c1ec779c8d24a303c,23,56),(0x69433295e3443d903ec,24,28),(0x128b217386752980460,24,29),(0x8ff138dbc5aa67fc2,24,38),(0x1109b8adc7a8a239060,24,39),(0x140aa2427c6f2ef9e32,24,40),(0xc3d8f88b5f972a991aa,24,46),(0xf87e908fb511669a208,24,51),(0x164c4a1d9f783993b910,24,52),(0x5b3eef8d1865ab2abe4,24,54),(0x151490f7cc2911e1af24,25,36),(0x1080aa9bb7d01f349bc,25,46),(0x4cbb46c826bc705b1a2,25,56),(0x3ed4c822cf44d4ff208,26,34),(0x582823c23d889cd5c82,26,43),(0x660c854c7cb7d5c100e,26,46),(0x11d494e3acffa4370406,29,46),(0x6e8aa24a88f632ecfc6,29,53),(0x15f47f204dc490bf90cc,29,55),(0x38cdfcf408ddc2bf126,29,56),(0xe69bdef1db7ce112bfa,29,58),(0x74967b9c15bda1e8034,31,34),(0x61f38750d0d72af3b2e,31,52),(0x51236b31f03572d7c72,31,55),(0x811974aafb08ad2844a,32,56),(0x8e464d2025fb16af040,33,46),(0x29e5100dd5fa89041ec,34,43),(0x1338c24ad055f439d820,34,53),(0x1af370c8faba02042e1a,34,54),(0x2ff6e1437fbad91912c,36,38),(0x13e1cdefb0a6c5f5012,36,39),(0x251551e42956f3feab8,36,40),(0x1b292541e89d0b01662,36,42),(0x1d02d77b328fac5f3c6,36,46),(0x394ce255d7c5a82207,40,48),(0x352cb4e4de28dd7eb2d,40,51),(0x7f41155c662835833b,40,52),(0x25bc621008188d07f8d,40,54),(0x465912693ec8ca027be,40,58),(0xad997e6aa1a44281a7,42,48),(0x10972ab3c942c49cc1f,42,53),(0x2c06499baa915e5dfb31,43,43),(0x993b2f210739a9c7dee,43,54),(0x1b23146f17fb2dc2deb6,43,55),(0x5f0e46098aa4aace5e,45,56),(0x7b9320793c5d537028e,46,47),(0xb0955313b4b58c23999,46,48),(0xd31c62b2575756e46ec,46,53),(0x5662d99c845a545004d,46,56),(0xedd13de77c9a78cad59,47,53),(0x6fa32891b122e403d1,49,52),(0x10bbd8f508ac6beca6b1,51,51),(0x17ac5978a86e229d1173,52,52),(0x25814ee24beccc5c2e3e,52,55),(0x204f3cdef8f9dca86a29,52,58),(0x91bd2426df2bdb13030,53,53),(0xcf64827e6fa540cd5b1,53,56),(0x2671045346696cf58afb,54,55),(0x45bd08ee34477111f9b3,55,57),(0x9b65d7f65b7ff7cd611,56,57),(0xb5548e75b1b85fe506,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4484

namespace W113Vega13.C00.N4485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30349,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2eeb3,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201340131012e012c0200020b]⟩,⟨2,46234,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,16003,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020404013a02]⟩,⟨2,0x26ecf,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020004013a02]⟩,⟨2,6886,0x110101011200,[.raw 2 0x35ddd7f 8 0x13902013a020004]⟩,⟨2,30567,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,4581,0x110101010021,[.raw 2 0x35dddfd 14 0x133012f012c022408013a020304]⟩,⟨2,0x260ea,0x110101001021,[.raw 2 0x35ddf7d 8 0x13702013a020404]⟩,⟨2,0x1ca8e,0x1211011000011,[.raw 2 0x1d75ff5 15 0x1340131012e012c0200020b012b02]⟩,⟨2,73390,0x1001010101120,[.raw 2 0x1f7775f 14 0x13a0203040133012f012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4485.length) := [(12505,0,0),(26741,0,1),(25489,0,2),(26337,0,3),(26353,0,4),(25812,0,5),(25376,0,6),(26122,0,7),(26095,0,8),(26031,0,9),(25591,0,10),(25859,0,11),(25233,0,12),(0x11d3a8,0,46),(0x597a7,0,55),(0x121bfb,0,57),(12675,1,1),(26186,1,2),(25712,1,3),(25772,1,4),(26415,1,5),(26469,1,6),(25331,1,7),(25849,1,8),(25805,1,9),(26068,1,10),(25938,1,11),(26280,1,12),(12415,2,2),(25958,2,3),(27288,2,4),(24885,2,5),(25487,2,6),(27705,2,7),(26202,2,8),(26138,2,9),(26774,2,10),(25680,2,11),(24664,2,12),(12936,3,3),(25818,3,4),(26803,3,5),(26177,3,6),(25287,3,7),(25731,3,8),(25789,3,9),(25774,3,10),(25692,3,11),(26026,3,12),(0x1c261c,3,55),(12245,4,4),(26799,4,5),(26543,4,6),(24159,4,7),(25843,4,8),(25907,4,9),(25124,4,10),(26228,4,11),(27234,4,12),(33643,4,40),(13551,5,5),(24976,5,6),(25354,5,7),(25276,5,8),(25198,5,9),(25481,5,10),(26093,5,11),(25779,5,12),(12645,6,6),(27222,6,7),(25948,6,8),(25992,6,9),(26249,6,10),(26121,6,11),(25541,6,12),(12739,7,7),(26639,7,8),(26759,7,9),(25777,7,10),(26119,7,11),(27079,7,12),(39197,7,40),(0x46388,7,51),(0x250398,7,55),(12946,8,8),(25993,8,9),(26310,8,10),(26184,8,11),(26286,8,12),(13022,9,9),(26374,9,10),(26112,9,11),(26168,9,12),(12834,10,10),(26106,10,11),(26356,10,12),(0x2b338b,10,55),(12662,11,11),(25124,11,12),(12101,12,12),(57962,13,24),(0x216e7,18,53),(0x27ffa,18,54),(32344,19,36),(0x3c8ff,23,36),(0x429bd,23,47),(0x4240b,23,51),(62202,24,40),(0x60f51,24,46),(0x5b313,24,51),(0x1a1d7,24,52),(0x9f180,24,54),(0xa76fc,24,55),(0x7d9e3,24,56),(63082,25,36),(0x38764,25,51),(15198,29,40),(0x20415,29,46),(0x2778d,29,50),(0x2648c,29,55),(0x37279,29,57),(0x26cc8,31,56),(0xc0807,32,36),(0x18cac,36,40),(31949,36,41),(0xa4fa3,36,43),(0x114b2c,36,47),(0xce5fb,36,48),(0x52926,36,49),(0x3ebddd,36,51),(0x3aab9,36,56),(5172,40,50),(99501,40,51),(10724,40,53),(9046,40,54),(64990,40,57),(0xb618c,43,43),(0x1cc2c5,43,47),(0x7857b,43,53),(0x7b878,43,55),(64248,43,56),(0x9249e,43,58),(0x54ee7,44,51),(0x8096d,44,55),(0x1627b1,46,47),(0x2c1e6,46,48),(46124,46,53),(0x65d59,46,56),(0x9cd32,47,49),(0x65b37,47,53),(85492,48,48),(0x4e664,48,50),(0x4f4ed,48,53),(0x20cf1,48,56),(0x5b53a,49,54),(0x632fc,49,55),(0x1354b7,51,51),(0xfb905,51,57),(94059,53,53),(0xbdc17,53,56),(0x58e52,54,56),(0xaec13,55,56),(0x1469c5,55,57),(0x330e7,56,56),(0x19ef4,56,57),(0x965fe,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![16,-14,38,-8,-40,12,23,-37,1,3,-13,9,37]),(850,![11,-17,-3,-23,2,22,30,-11,16,13,8,-40,-37]),(0x1e491,![1,1,-2,2,1,4,-1,-3,-2,-2,-1,0,0]),(132,![5,6,-18,15,13,40,-14,-32,-16,-19,-15,-1,-3]),(2401,![40,-27,-8,-7,13,3,4,16,-18,-17,26,5,16])]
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
theorem conclusion : AffineWireTree.Solves t4485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4485

namespace W113Vega13.C00.N4486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9899048d65d001af0f0a,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b027d3901af373234322e07280327780e640d04d811]⟩,⟨2,0x1f34d41d7e408dfe9b60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x79f2fd1c4e7368bc0876,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201390204020306]⟩,⟨2,0x4527156342cd51b13cda,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020139020404]⟩,⟨2,0x1cd1811915e05cda4294,0x1001010111021,[.raw 2 0x1f7757d 10 0x1390204020306013002]⟩,⟨2,0x453f14ec2fb855a0cc5c,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0x1952492591272cb91c66,0x101001010021,[.raw 2 0x377ddfd 19 0x133020536052f0a24021f021904140210140f]⟩,⟨2,0x3a7f53a66ed2e0d9231e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x133020138020c020306]⟩,⟨2,0x263680f30a54f12c6412,0x110101011120,[.raw 2 0x35ddd5f 23 0xa360a330f2d0a2404210420021d0618040d1913013902]⟩,⟨2,0x15b20be5d0f12af2ea36,0x1001010110120,[.raw 2 0x1f775df 23 0x538053605340a330530052f021a041904180f13013702]⟩,⟨2,0x3ebda78a992368a2735a,0x1211011000011,[.raw 2 0x1d75ff5 23 0x7d3901af373234322e07280327780e640d04d811012b02]⟩,⟨2,0x16269304768e020cd52,0x100101010021,[.raw 2 0x37dddfd 27 0x1330224040f3605350a34052e021d021c0218021602140a031915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4486.length) := [(0xf9bd1de09378a3c072bc,0,14),(0x50a9fcc8be2c0d97d1f7,4,40),(0x120d548a956a4968c454,7,40),(0x51cc4a622cdb73e3547c,14,24),(0xa62f67af908f398e3046,14,49),(0xbdf35b30ee234a9285a8,14,55),(0x23a3a8fb6bedc1cdb5154,14,57),(0x4fbc92a8ea4c18ed6c0,17,51),(0x19e8a752d987173eac64,17,55),(0x12b0d7336091456b9d984,18,36),(0xb290d7cf52f5c0e0fce2,18,47),(0x93b23cc0a1d1367d6c74,20,53),(0x252c32c86d428b1264ca,22,53),(0x746c887b308d087e872c,23,53),(0xc805ab8168932c547c98,23,55),(0x1d60679785945998832b,24,40),(0x27c40d0dce3e686b08ca,24,46),(0x294a81377648b2617e4ce,24,48),(0x1eab37c221db694cbce28,24,52),(0x16379145a4806cef2d172,24,53),(0x10b552edb9c6d2ca31abe,24,57),(0xb89fe4650a111edde46,25,40),(0x2eca217308cc2bd26eae,26,52),(0x1850961ecc481c8f1f26,26,57),(0x60e4865ebffa83f30cd8,27,48),(0x5fd7a1cc3141f2f04d9,29,40),(0xbf2b78cd44dc45ec215a,29,48),(0x85d862bd819f5040190c,29,53),(0xf94cf09aaf34346e1ae2,31,52),(0x1212f345e9b45ce4326b2,31,55),(0x84ff06dbd42f59a7ff2,32,40),(0x592be87b03628ee1a712,33,49),(0xbbc292e09de31d2f98ca,33,52),(0x14aba10e8b0514eb42388,33,53),(0x10c54089b30fdbbd3afec,33,55),(0x4022c10e42eb41b84934,33,57),(0xb3686505710c770cbb26,35,47),(0x42dc76c789683aea1f53a,35,51),(0x3295a68091124404e9b58,35,54),(0x7d3bb58f3792faedf13,36,40),(0x3c38f8052049809969bc2,36,43),(0x47fd7aae21b22d9b017e2,36,56),(0x134e7ffa80026132adb,38,51),(0x27da8a2eac2bdb6256a1,38,55),(0x257484284cdbaa665d0,39,47),(0x178d4a66d36f2527feda,40,50),(0x4179f8742fce6a6f86b,40,51),(0x7ce1f5517aecb34d8a3,40,54),(0x2284f4ea63e4f23f1d,41,53),(0xc8a7120e276e7ff11d5,42,48),(0x2df7c4f6af2d2f1b0abce,43,43),(0x16856f66dd9ae43a9cc99,43,47),(0x19b486552ecf7741cc8fc,43,49),(0x104b75215debbe65bc610,43,50),(0x23da39e1f316aed67d8d6,43,53),(0x2eea83a1bed04e84a632e,43,54),(0x2e0d42fa05148df04804d,43,57),(0x4f021c7bbf8791c2a0c6,46,46),(0x145881a4176bc446b820c,46,47),(0x25067946da47686e70f47,46,51),(0xf1989445b95b384a62f6,47,50),(0x125d93289a81148eb321,47,53),(0x3f00b364b9038590f247,47,54),(0x1af660702f5e318aa489b,48,48),(0x1a443675f8c77a7c47fb0,48,55),(0x153183ced832f345404a7,48,56),(0x23b319acbb41ef1d2b740,48,57),(0x4de25473589830cba72d,49,49),(0x524d4cce2d5d33e548d1,49,51),(0x1e8dacafdee6c3d6c794e,49,52),(0x255097da3565398249e0b,50,52),(0x6b607fbcbb83943ad9c4,50,56),(0xc5456419f44dff883167,50,57),(0x31d7a0d7b2a7f3e57999a,51,51),(0x54ffd385680cea6414c0,51,54),(0x8be30ca88870ce4de1b2,52,52),(0x29fcd2fa402c0f995a75e,53,56),(0x243cb0054d200e015d5ec,53,57),(0x21fc98604334df0c6c2d,54,54),(0x1e5daa5114f063b049c1f,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4486

namespace W113Vega13.C00.N4488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,20586,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,88929,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,11142,0x1010110121100,[.raw 2 0x1dd775f 8 0x12f020704013302]⟩,⟨2,0x27ed3,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x30057,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0214361e350533142e0f2c0128041d041708160612140e0a0d6919]⟩,⟨2,0x329e7,0x1001010101120,[.raw 2 0x1f7775f 23 0xa36053505330a2e052b061804160f0f01330224020a06]⟩,⟨2,86279,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,8026,0x110101010021,[.raw 2 0x35dddfd 23 0x1330224020a060a36053505330a2e052b061804160f0f]⟩,⟨2,0x3517e,0x110001001121,[.raw 2 0x35fdf5d 17 0x136020535052b021d0419021802140a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4488.length) := [(6882,0,0),(13702,0,1),(13271,0,2),(12857,0,3),(13082,0,4),(13200,0,5),(12270,0,6),(13082,0,7),(12591,0,8),(13472,0,9),(12685,0,10),(13097,0,11),(13218,0,12),(0xc787a,0,45),(0x59b26,0,48),(0x17a05e,0,53),(0x264f9,0,54),(7083,1,1),(13789,1,2),(12185,1,3),(13030,1,4),(13663,1,5),(12416,1,6),(12340,1,7),(13242,1,8),(13200,1,9),(12115,1,10),(12761,1,11),(13224,1,12),(0x59cdf,1,24),(6891,2,2),(12255,2,3),(12988,2,4),(13565,2,5),(12910,2,6),(12439,2,7),(13590,2,8),(12999,2,9),(12422,2,10),(12720,2,11),(13119,2,12),(6770,3,3),(13438,3,4),(12401,3,5),(13579,3,6),(13874,3,7),(13122,3,8),(13357,3,9),(14256,3,10),(13075,3,11),(12852,3,12),(0x3c72e,3,14),(30829,3,40),(25694,3,42),(0x3a326,3,50),(6525,4,4),(13054,4,5),(13028,4,6),(13147,4,7),(12767,4,8),(13042,4,9),(13047,4,10),(13350,4,11),(13147,4,12),(6667,5,5),(13039,5,6),(12550,5,7),(13417,5,8),(12955,5,9),(12531,5,10),(12925,5,11),(13032,5,12),(7006,6,6),(13059,6,7),(13526,6,8),(12559,6,9),(13403,6,10),(13297,6,11),(13011,6,12),(7042,7,7),(12511,7,8),(13456,7,9),(14035,7,10),(13287,7,11),(13096,7,12),(6669,8,8),(12466,8,9),(12568,8,10),(13326,8,11),(13091,8,12),(6718,9,9),(13129,9,10),(13197,9,11),(13202,9,12),(7056,10,10),(13462,10,11),(13077,10,12),(6493,11,11),(12993,11,12),(6529,12,12),(13989,14,22),(0x4451f,14,36),(91416,16,24),(0x256d0,18,24),(2950,18,35),(89164,18,43),(0x64656,18,47),(0x325b9,18,50),(0x1e543,21,46),(0x7e67f,22,35),(2148,22,40),(0x2a6e2,22,43),(29836,22,47),(0x1c42f,22,54),(11020,23,40),(1776,23,42),(0x39d51,23,50),(9643,24,28),(37860,24,30),(0x10bcab,24,34),(0xc0689,24,35),(0xbe421,24,36),(29228,24,40),(0x2b389,24,43),(0x573de,24,46),(0x11c391,24,53),(0x45211,24,54),(50427,28,35),(0x4d1a0,28,50),(2826,29,40),(661,29,42),(71852,29,46),(0x66289,29,53),(0x96208,34,35),(23442,34,38),(38819,34,40),(0x4632c,34,46),(0x28c44,34,48),(0x52ee07,35,36),(0x1880f,36,40),(44559,36,42),(0x20c8a,36,43),(0x1829a0,36,51),(0x50879,36,53),(69404,40,47),(0x211e0,40,51),(10645,42,46),(3327,42,51),(0xd49b4,43,43),(94964,43,47),(0xb7cf7,43,48),(85801,43,53),(0x10474c,43,54),(72672,44,51),(0xb840a,46,47),(0x763c2,46,48),(0xa7bea,46,51),(0xc1244,47,53),(0x870e6,47,54),(0x981e0,48,53),(0xe44ba,49,53),(0x23587c,50,53),(0x16e56d,51,51),(0x16ac6d,51,53),(0x42c60,53,53),(0xd1197,53,54),(0x77e7b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19248,![0,0,1,3,-1,-1,-1,-2,-2,-1,-2,3,4]),(233,![15,-7,32,1,-40,-2,0,35,6,15,-12,19,-25]),(800,![18,39,27,-40,-1,19,-17,-32,13,0,-38,-11,1]),(2437,![14,5,-7,-40,23,-5,1,-6,31,15,7,-26,-10]),(37041,![0,2,-3,-1,4,3,-2,-3,-2,-4,-3,0,2]),(160,![35,8,-13,3,7,-9,-40,24,-32,31,8,-1,5])]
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
theorem conclusion : AffineWireTree.Solves t4488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4488

namespace W113Vega13.C00.N4490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1d88a,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020136020304]⟩,⟨2,0x19e38,0x110201000111,[.raw 2 0x35fdfd5 10 0x1300200040136020304]⟩,⟨2,0x3fbef,0x110201000110,[.raw 2 0x35fdfd7 10 0x1300201360203020006]⟩,⟨2,0x40115,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b0205350531052e0a2c02160212040e020d1911]⟩,⟨2,42533,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,28325,0x1001120111000,[.raw 2 0x1f5f57f 8 0x136020304013202]⟩,⟨2,0x2b9b0,0x1011010101120,[.raw 2 0x1d7775f 21 0x53705350533052e0220021806160a0f0133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4490.length) := [(778,0,0),(1202,0,1),(1630,0,2),(1265,0,3),(925,0,4),(1123,0,5),(1249,0,6),(1187,0,7),(1338,0,8),(1267,0,9),(871,0,10),(1727,0,11),(1648,0,12),(0x66ffc,0,22),(20039,0,40),(0x39241,0,49),(0x6640c,0,52),(893,1,1),(1473,1,2),(1222,1,3),(1474,1,4),(1301,1,5),(917,1,6),(1042,1,7),(1280,1,8),(966,1,9),(1835,1,10),(1043,1,11),(639,1,12),(1165,2,2),(1206,2,3),(654,2,4),(985,2,5),(911,2,6),(1005,2,7),(1354,2,8),(1106,2,9),(691,2,10),(1925,2,11),(1662,2,12),(0x170e11,2,43),(0x223247,2,53),(638,3,3),(1281,3,4),(1270,3,5),(1313,3,6),(1305,3,7),(1264,3,8),(1298,3,9),(1266,3,10),(1243,3,11),(1294,3,12),(0xdc9d6,3,14),(0x3fa2a,3,22),(24083,3,40),(0x135d26,3,44),(0x19678b,3,46),(0x3c40cd,3,47),(0xa8082,3,49),(0x1e52a1,3,50),(0x355df7,3,55),(933,4,4),(1491,4,5),(1290,4,6),(1327,4,7),(1197,4,8),(1195,4,9),(2052,4,10),(584,4,11),(575,4,12),(680,5,5),(1327,5,6),(1328,5,7),(1222,5,8),(1286,5,9),(1528,5,10),(1020,5,11),(1048,5,12),(776,6,6),(1456,6,7),(1255,6,8),(1475,6,9),(1116,6,10),(1324,6,11),(1540,6,12),(709,7,7),(1247,7,8),(1421,7,9),(1180,7,10),(1222,7,11),(1433,7,12),(637,8,8),(1268,8,9),(1193,8,10),(1330,8,11),(1336,8,12),(723,9,9),(1014,9,10),(1379,9,11),(1578,9,12),(1213,10,10),(400,10,11),(131,10,12),(1013,11,11),(2082,11,12),(1212,12,12),(0x80f4f,12,43),(0x1d5bd,14,22),(94434,14,43),(0x3c508,14,51),(0x55663,14,53),(0x1ca6c,17,43),(50252,21,35),(20180,21,53),(19640,22,22),(73599,22,31),(0xf8cf4,22,43),(0x22cfd,22,45),(0x68c0b,22,46),(0x5fba9,22,50),(0x300f9,23,35),(2324,23,40),(90405,24,28),(0x249e2,24,35),(14725,24,40),(50310,24,43),(0x403c5,24,53),(0x5a704,25,35),(0x1d46d,25,53),(0x39f39,26,35),(0x5688e,26,48),(0x2dace,26,53),(89245,28,50),(0x28499,28,55),(0x3efc3,31,35),(0x26ac8,31,49),(0x78f0c,32,35),(0x4fd73,33,35),(0x118e06,34,55),(0x8b67c,35,36),(0x10d0cf,35,45),(0x4319e,35,47),(0x25c78,35,55),(0x1c694,36,40),(0x2df5da,36,48),(0x2b784,36,52),(0x200823,36,55),(2451,40,50),(30211,40,51),(0x119f6c,43,43),(0x89a9a,43,46),(0x5af2a,44,49),(81681,44,50),(0xadfd5,44,55),(0x7f2ce,45,46),(0x2b160,45,47),(15269,45,48),(0xb1a90,45,50),(0x73a23,46,51),(89611,46,53),(17335,47,53),(0xdfbc0,48,48),(0x16ea71,48,51),(0x7902d,48,53),(0xc7fd6,49,51),(0xf2fd2,50,51),(0xb2e8b,50,53),(0xd11a2,51,51),(0x84bc5,51,53),(0x8c6f8,51,55),(0x165ff7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(462,![16,-16,24,0,-28,-10,4,1,3,7,-40,32,38]),(51079,![4,-3,0,-1,0,1,0,2,1,0,1,1,-3]),(51863,![4,1,-3,1,1,-3,0,0,1,-3,2,0,4]),(855,![15,32,40,-4,-10,-8,-26,-22,4,-20,8,10,-19])]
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
theorem conclusion : AffineWireTree.Solves t4490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4490

namespace W113Vega13.C00.N4493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x216131d7c84ff4f360cac,0x110201000111,[.raw 2 0x35fdfd5 10 0x1300200040136020304]⟩,⟨2,0x182c09a9f4df037093e4c,0x110201000110,[.raw 2 0x35fdfd7 10 0x1300201360203020006]⟩,⟨2,0x26a238be38c74134fb3f8,0x110101011021,[.raw 2 0x35ddd7d 18 0x133012f012c022402030a01390137013006]⟩,⟨2,0x50d78a92333834e045f4,0x1001010100120,[.raw 2 0x1f777df 18 0x13901370130060133012f012c022402030a]⟩,⟨2,0x665c53d43380c80ea92c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053705310a2f0a2e0f2c0a24021c0219021604151915]⟩,⟨2,0x26e00acf13ee11b397de0,0x1001010101120,[.raw 2 0x1f7775f 16 0x1390137012d060133012f012c022408]⟩,⟨2,0x4f06f315cbb5f43acc024,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b026437193519337d31192e7d2c012804270a163c0e280d039017]⟩,⟨2,0x65650322b549711e327c,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013002]⟩,⟨2,0x46d4792349a51834ee78,0x111001020011,[.raw 2 0x357dff5 12 0x133012f012c060139022404]⟩,⟨2,0xe1b6188178d33a5d902c,0x1001210110001,[.raw 2 0x1f775fd 8 0x136020004012d02]⟩,⟨2,0x1d95c3fb3fd14733b5c04,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020136020304]⟩,⟨2,0xafa9730f7dbb9c4ed764,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0x10c464defaad5e70b07f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x54a8696cff9103866b4c,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0xd903ffb4911b11321d34,0x1211011000011,[.raw 2 0x1d75ff5 28 0x6437193519337d31192e7d2c012804270a163c0e280d039017012b02]⟩,⟨2,0xed6aa19e691150ccb6dc,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0xefe80d861d0836958b8,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b060137020604]⟩,⟨2,0x21f1a06ee86de6c334198,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x263a794f82355ea63e18,0x1011010200011,[.raw 2 0x1d77ff5 12 0x137012f012c06012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4493.length) := [(0x47f58318f85def1d59a9c,13,49),(0x5b0a0c39d43075f8ef718,13,51),(0x1b7b025be1b5c8f4e3438,14,14),(0x21b9a52cc4d3288b4d668,14,22),(0x3c5bcbc0f8596cf7a0534,14,51),(0xa33b1029b01c023849754,14,53),(0x3e484d191b48ad9798194,14,55),(0x2e61d4a99b8b440523b8,16,22),(0x23ec0150899ce6ccfe50c,16,57),(0x46d346bc546fe7ad9440,18,22),(0xdd03a36fb33f0f3f86bc,18,43),(0x41c9db4f14ec3d9935b0c,18,50),(0xbb2c4c11a0c413bed184,18,51),(0x2451988aeeea3ac294920,18,57),(0x219d8d94679b1c18b21e8,19,51),(0x7fe35e248afbed013bbf4,21,55),(0x24a2f26d3813ac581f168,22,26),(0xfadd88f6202f48d97c50,22,31),(0x12412172245a0607c5f4,22,40),(0x420b36eb01b6f607f98d8,22,43),(0x14f829abca1cf3049a6bc,22,50),(0x4461aae992d46c57ce08,22,57),(0x2129dfece4d7d3bb9fed0,23,29),(0x4cdd833bf9d2b0599d00,23,40),(0x10c8b75aed66e8a99a8f4,23,51),(0x63c678d370e5de3be308,23,52),(0x23691a23d3da57e34adf4,23,53),(0xb2e6ad5a803c12518240,24,40),(0x58a44b2b7ea7fc4ccc848,24,47),(0x2d7cf67ab35890fce6c1c,24,53),(0xef361420c0cdfa66da8,24,54),(0xc1066ef78164429cc358,24,55),(0x2a89839e605a1d1a9c794,26,43),(0x471bdd2a25a69a67ed66,26,55),(0x18898cbf33234df00e588,27,48),(0x12343718f0d9ec0c0388c,28,50),(0x222ec0f143efea6983e98,28,56),(0xf78b33a9b3f84ed0a678,29,29),(0x292a569c71eea751fc630,29,46),(0x119084aed3cd88b42644,29,49),(0x11860318da7921636fe60,30,47),(0x983f183589369c406290,31,32),(0x55200eaa63c4ba382cef4,31,44),(0x10e1a6223eb28346d8804,31,45),(0x1d03042745f5b3b87588,31,49),(0x3536304b7f43d54f737d4,31,52),(0x24c58e3446798385ea270,32,32),(0x3c588405765c0f13c95c,32,39),(0xc0f5a60a89d173dd823c,32,46),(0xac7f35ef1e8ac5655d2e4,33,49),(0x8fd01a362cf61b558f950,33,53),(0xcde0c7bdedf44413e56,38,45),(0x79a24a0c6fa31fef5750,38,48),(0xa4d68d018bacd199273f,38,55),(0x6d6204919a3e784cee4a,39,45),(0x5d7719206019b32d95b6,39,47),(0x6c93e11bc3fa70cb3e24,39,57),(0x3ae85084b4cb432246,40,40),(0xb7f6dd77134a1540bc50,40,44),(0x8eddcfcea3e9842476fc,40,47),(0x990ec6d98abf14a26a2e,40,49),(0x1679d18119d022f4e0c2,40,50),(0x8c5c24606da92fbdac1e,40,57),(0x1bd23f64331f08b9aa82,41,47),(0x4632bf13b50a961c8c2e,42,43),(0x3878b3f671a2da98d3d0,42,48),(0xac4e439fb55b2669ac2,42,50),(0xc3ccba616fed496758218,43,43),(0x2901b88facd6214bc0bfe,43,47),(0x87ee917cf5d176591448,49,51),(0x397d2ea39d519998f2ebe,49,52),(0x9594e4643f063cde12c0e,55,56),(0x4156aecb3a9a635c7f359,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4493

namespace W113Vega13.C00.N4494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x119c9c588230eec0,0x110021000111,[.raw 2 0x35fdfd5 8 0x132020136020304]⟩,⟨2,0x5f62a1609d1b768,0x110201000110,[.raw 2 0x35fdfd7 10 0x1300201360203020006]⟩,⟨2,0xf71fc601e0841ec,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b026437193519337d31192e7d2c012804270a163c0e280d039017]⟩,⟨2,0x3a35958a1b2dd70,0x110101010120,[.raw 2 0x35ddddf 10 0x1300204040137020304]⟩,⟨2,0x3aea1a6353be71c,0x110101210100,[.raw 2 0x35ddddf 23 0x538053705360532052b0620021d02150f110137020304]⟩,⟨2,0x5e590319007c85c,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013702]⟩,⟨2,0x8bc0baf1cd0de,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x24c177e33af6b6e,0x1001010111021,[.raw 2 0x1f7757d 10 0x1370204020306013002]⟩,⟨2,0xc1c3e20b042ab8,0x110201001110,[.raw 2 0x35fdf57 8 0x12d020136020004]⟩,⟨2,0x292ab25734a5bb8,0x110101001021,[.raw 2 0x35ddf7d 29 0x139020304053605350f330a3205300a2f052e0a23021a061802160f17]⟩,⟨2,0x3b955cda5191556,0x1211011000011,[.raw 2 0x1d75ff5 28 0x6437193519337d31192e7d2c012804270a163c0e280d039017012b02]⟩,⟨2,0x27a9a669a558544,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b060137020604]⟩,⟨2,0x4f0c774347d716,0x1001210110100,[.raw 2 0x1f775df 23 0x538053705360532052b021d061802150f110139020304]⟩,⟨2,0x5cac4ba56a99c,0x1001210110001,[.raw 2 0x1f775fd 8 0x136020004012d02]⟩,⟨2,0x119f94f82a7ae14,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x3052a7d216fd0d0,0x1001010101021,[.raw 2 0x1f7777d 10 0x1370203040130020404]⟩,⟨2,0x4d4b09d7b1b831e,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0x6bf00712fe8876,0x1011010200011,[.raw 2 0x1d77ff5 12 0x137012f012c06012b020604]⟩,⟨2,0x1f42b4ccea03354,0x1011011200011,[.raw 2 0x1d75ff5 27 0x1939052f0f2e052c012804200a190a160a150414040d4117012b02]⟩,⟨2,0x2eb500a67ff4524,0x101001010021,[.raw 2 0x377ddfd 23 0x1330205350a2f052e0a24021f021e021a021602141413]⟩,⟨2,0x3f6aa274eb9d1b4,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4494.length) := [(0x7e7fac5e84b7b802,2,52),(0x15c15780ae96041c,3,13),(0x1fdfe58019e674e4,3,14),(0x53b854bfe8d1624,3,31),(0x51bfc4000b68e210,3,33),(0x5c1208de57b0516,3,40),(0xb31846faf7bf4b4,13,51),(0x7bfca0fa5b27f0,14,43),(0x29af866359e386ba,14,52),(0x1b30fc997af474a8,14,57),(0x1978528aff24a9a,15,51),(0xdcdb0b1bb181980,16,47),(0x1f25badb935c7b0,21,53),(0x1018e4adaace7088,21,55),(0x11d195ce41b3a1cc,22,24),(0x15c6f59f08a417c,22,31),(0x456b516cfd6970,22,32),(0xd1ca08eefe069e,22,39),(0x196b9412f5f58144,22,43),(0x497b6b2f8019eb2,22,48),(0x1867b7fce2e60f2,22,50),(0x13697f713993bb0,23,40),(0x14cce3d2a854fe08,23,44),(0xd2fe487980cc98e,23,53),(0x16273089c9123494,23,57),(0x1001f0423759731c,24,24),(0xafef543a2869784,24,29),(0x14a3275ae90308e,24,38),(0x2824b40a4f9ddc0,24,40),(0x248c765041c58e2,24,46),(0xc3e6f73dd3e5f52,24,47),(0xf7a6d22ef8b3f4a,25,51),(0xb081d5524c64068,25,57),(0x70c61be4e66d736,26,57),(0x6ea1272c85ad758,27,47),(0x226ad3dad594a62c,27,57),(0x14e306c183af8dc,28,50),(0x34482671b71cde,29,38),(0x1e324362e1d7d98,30,51),(0x226ea619ff82118a,31,52),(0xa52654decd435fe,31,57),(0x6117399aa34b574,32,32),(0xb6be608c12b51c0,32,44),(0x1a228b32e203606,32,45),(0x121cca6a36a9d870,32,46),(0x57e79ba64669e2a,32,48),(0x1013fdb1a72b942,32,51),(0x81acadac52904e0,33,52),(0x2f8a1c57ced4f886,33,57),(0x2fa9fdeb4f62360,38,51),(0x79ac0fd22505d43,38,57),(0x10c3448c37e5511,39,47),(0x18c542ecb351011,39,50),(0x24a317738c70d99,40,44),(0xa1b95be59e876e1,40,47),(0x92b182a686d2827,40,50),(0xba3998d6e7545b,40,51),(0x1965932cbe27653,41,47),(0x47305aaebdc2842,41,51),(0xaf0c240022e98c,42,47),(0x5d3e47c7eb25ee87,43,43),(0x34ca157d727f319b,43,50),(0x2abaa608fad9cbd0,43,56),(0x1d24b693dda34d37,48,48),(0x11492e1ef4e31a5c,49,49),(0x3d6a354e6731afd7,49,51),(0x506bdfa01a2af7a,49,53),(0x94b0c91e5be7125,50,52),(0xbf6207b67bae2a3,50,53),(0x1cbeefdb00f083bc,50,55),(0x19dc0a7dc9b07b1e,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4494

namespace W113Vega13.C00.N4495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb47ffa1fa7087af76e8852,0x110021000111,[.raw 2 0x35fdfd5 23 0x132020a380536053505330a31052e022008180a0a1413]⟩,⟨2,0x66c970d2e85e048bcdd166,0x110201000110,[.raw 2 0x35fdfd7 21 0x13002053819370536053101280a210c180a002311]⟩,⟨2,0xfe5ec1ae645b09fddaa0e0,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b026437193519337d31192e7d2c012804270a163c0e280d039017]⟩,⟨2,0x21e17e4856940c7e08e730,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013702]⟩,⟨2,0x14d24ea0e82641af53abbc,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa380536053505330a31052e022008180a0a1413013202]⟩,⟨2,0x2be7c1146587c36e3fd99d,0x1001010111021,[.raw 2 0x1f7757d 39 0x6eb3803db3503db3303903103db2f0e280b271e21502003ea1a01be195018500d0cd91b013002]⟩,⟨2,0x4fba7aa516016e4f374a3e,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13702020402380136013501330231012e0220020a0411]⟩,⟨2,0x1b570eb7effde2ef010d62,0x110101001021,[.raw 2 0x35ddf7d 27 0x138013101300605380a340533053205300a2f052b061904180f13]⟩,⟨2,0x50c8214cb0eb89c8b4562,0x110201001011,[.raw 2 0x35fdf75 29 0x13801310130060f36053305320530052f052b06180215020e0a001415]⟩,⟨2,0x7ae52ab6cf0d06f8c9f19,0x1001010100021,[.raw 2 0x1f777fd 8 0x13702012d020404]⟩,⟨2,0x1589932a9fbcf0897e07c4,0x101001010021,[.raw 2 0x377ddfd 21 0x13302053705350f2f052e041f021e021a02141411]⟩,⟨2,0xc93184ffaa6eb0a80f8e2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x27705ee15bbfbf657f07d4,0x1001210110001,[.raw 2 0x1f775fd 8 0x136020004012d02]⟩,⟨2,0x164213a5f4606e845d1160,0x1211011000011,[.raw 2 0x1d75ff5 28 0x6437193519337d31192e7d2c012804270a163c0e280d039017012b02]⟩,⟨2,0x190a9a3efe9e2059d9e64f,0x1001010101021,[.raw 2 0x1f7777d 10 0x1370203040130020404]⟩,⟨2,0x416d389b700858ed9e6b,0x1001010110021,[.raw 2 0x1f775fd 27 0x5380f370a36053305320a2f052b0221021a0219040d1917012d02]⟩,⟨2,0x1713313a527bcc6a099c6,0x1011011200011,[.raw 2 0x1d75ff5 32 0x4638323537310f2f372e02280a231020141d0e190a164615040d01d71b012b02]⟩,⟨2,0x1a9e57dca934d7f9947d9c,0x110101211000,[.raw 2 0x35ddd7f 23 0x2380136013501330231012e0220020a04110137020204]⟩,⟨2,0x23f287ac4539f0ea06ce4,0x1101001010021,[.raw 2 0x177ddfd 27 0x133020c040f38053505320a300a2f0220021f021904180a0a0f15]⟩,⟨2,0x215d09108e593e67961bd8,0x100101010021,[.raw 2 0x37dddfd 25 0x13302240405380534052f052e052d022002180416020d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4495.length) := [(0x180f92c2baa10f427dc31c,3,39),(0x144dd1276fbdc31266053b6,13,49),(0x1866b6699f647170cf5ff4c,13,51),(0x274a328a27eab4922d6fc2,13,56),(0x745a14a0b6c53789406774,14,14),(0x7f2cabf5121a9bdda5b70,14,31),(0x6793bc2544f67ef2563040,14,52),(0x1099a9865844df6d86d058a,14,53),(0x23099289fa6e3ae269f7c0,15,22),(0x351cb8ccf76e09ed0ae734,15,56),(0x303ccaad491d6a102cc048,17,43),(0x8df3a7b074e5b015ba6928,17,47),(0xba1677cc819b9a2eecdd08,18,50),(0x3c6ee880a2b4752374675c,20,24),(0x35b9c42c13d57f3aeabae6,21,51),(0xe1fba85d4e82846d8b8692,21,53),(0xb52a96d4c947270288d26,21,54),(0x12d64f1ceb8683ffd91b9da,21,56),(0x5d95cc389cf5da7c27ab78,22,26),(0x2bb78781180bf4978e8456,22,43),(0x3846ad7555e352b0ff65d0,22,49),(0x138839aa8bf9524a2cdf52,22,53),(0x408f16042bdf623a42a338,23,29),(0xa6eafae7da77e0a5cce48,23,40),(0x416e43602040a15a107f2,23,54),(0x31946a9f89af2457c43086,23,55),(0x57267db34c9132df98f1b8,24,29),(0x20bbdfcd5f5f0ad1d353ba,24,40),(0xc0725412a8ed159b30d690,24,47),(0x7de3681879f5361e170ed0,24,52),(0xccfab5e98a123cf78b012c,24,53),(0x1f2645c1e3e89e1693a432e,24,55),(0x22d37facf6d8ca95849e76,25,46),(0xb03acca47fe0222e3b6066,26,43),(0x4d96ddd6a171648fdca2ae,26,47),(0x50a0cff824d7a77bbd2c6,26,49),(0x16c82b117e39ccfc31401a,26,55),(0x1df5d5ceb4a5f1d010df9a,27,48),(0x22eb1931bd61cbde1cdffa,28,50),(0x153eb051fc926a5ed12948,29,29),(0x80a02b7dc2884400b4bd20,31,52),(0xa7e4d831478f5c1ffed5ce,31,53),(0x2c22d01c0cb5ea193273e0,31,56),(0x8ab6c7c8790ce8d294fd28,32,32),(0x70e6c3e151aefe77345314,32,46),(0x6ba558eb6a8a52729f02fe,32,53),(0x349b2f59c16e25a7199d80,33,45),(0xf708280185e2865ece3152,33,49),(0x815586eec19eb0ab896d5a,33,51),(0x11466dd43de39eafeb58198,33,53),(0xd3aad384c87346b3b85a80,33,56),(0x19a00006101a88b87c666,38,45),(0x1969c68d29b2d824b34011,38,47),(0x1bd32db0e7a2a4b3dc74d6,38,48),(0x11cea9efeb619a06e8037,38,52),(0xfe14a0be1b77d054e270,38,53),(0x23f1adb40fa8a5f16e878e,38,56),(0xe0e019091213f159d4487,39,45),(0x2dcfbfb5a9daa5dc3bdee4,39,47),(0x2620542ac7fd66a77137aa,39,50),(0x294bd02836e5e69b495299,39,51),(0x5dcfdbe82e56a81a63e9,40,40),(0x1b989e2458393e32441cfe,40,44),(0x177074cf4d03ffa8050c4d,40,47),(0x15d0e29baa44715e8d62a1,40,49),(0x14856e9549f85e697cbcdd,40,50),(0x1d43256b241cf55b254fae,41,47),(0x1943f95cf1a23741de598f,41,51),(0x1b6d158f8f612dddd32ab,42,43),(0x15679d0bb532a32082ebde,42,48),(0x55920fb16c419c030f2d5,42,51),(0x1efeb642e6b99084ee8c671,43,43)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4495

namespace W113Vega13.C00.N4500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22b01a69a0425d546e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12d42828e0cdb41d4e,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020538053705310f2e0a2c0a240a22021902160615140a1e17]⟩,⟨2,0x1cf876f8942ea6d04a,0x101001010021,[.raw 2 0x377ddfd 12 0x133020135012f012e022408]⟩,⟨2,0xbad4279fe3db262a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3fa244f42c7e0399e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x157dab6a6d204bf004,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0xd798eba3208bddaf6,0x110102011001,[.raw 2 0x35dfd7d 25 0x1370205360533053205300f2e052d0a2306180215020e1415]⟩,⟨2,0xa8214a0832616b2aa,0x100101010021,[.raw 2 0x37dddfd 12 0x1330224040135012f012e06]⟩,⟨2,0x12a61aa917a7484bb2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4500.length) := [(0x9f09a0c4e4f0c6898,3,16),(0x531ac6f81122b9fec,3,39),(0x5572e81a575f4f4ce,3,40),(0x1e30905585afe9febc,3,49),(0x2e11944d5e7f7e114e,13,44),(0x3508987b55021289b6,13,51),(0x5019f1a28d92e0209a,13,55),(0x5f5ac1c63f92b7a70,14,14),(0xc8abef75276329810,14,22),(0xb217f26c6bbe4f0a8,14,36),(0x1c60737a6c7aee00f6,14,50),(0x34520e3deb20b906f8,15,36),(0x2b1ab872b0e3d985f0,16,43),(0x29248279f414c1eca4,16,45),(0x28b4c6b5430623f2f6,16,49),(0x38adaa2292b17eca6,16,50),(0x1e428cbd10ed699bd4,16,51),(0x8ce2ceb020a98fd3c,16,55),(0x3a13c66aa2a78c578,17,36),(0xed9b0de5e4d219ee,17,46),(0x244f95b259534849ec,17,51),(0x1bcbd7bfb6882d5628,18,36),(0x33e2f12fb5ea139958,18,47),(0x129fba8020f0a988ca,19,51),(0x239e51b715bf66b26a,20,46),(0x1bf7a1d62421b6e8ee,20,48),(0xdc554d7109a23f5b0,20,52),(0x1a00a0548397dda264,22,22),(0x97f2d6c075e2bc16,22,40),(0x3d4babb30478314df4,22,48),(0x177c0dd4e6ca849ac8,23,46),(0x1c309d928a6a5bfbb4,24,34),(0x31cddfdff2b6126c4,24,40),(0xbefc688cb3046ed4,24,42),(0xa9878a2185b81c83a4,24,44),(0x402d49d67b54d7d9a,24,46),(0x2d1eebc4d4c15ecb5c,24,48),(0x72f42a162c5a36b2fc,24,56),(0x197bc1af55f6534d30,25,43),(0x144ab0b2bcd2ebbcba,25,46),(0xe68e58b4635a1c9c2,25,56),(0x1e7ee92c40b37b80c,26,40),(0x16301710a1eadfdca8,26,43),(0xfc25372721c5f5dcc,26,46),(0x2a6ceda3c79266c178,26,56),(0x16c954e0e7d957144,27,48),(0xe82ceb55c04d3512e,28,48),(0x40e90c33f77efc33e0,28,52),(0x3b6d7074d868a8bab4,29,44),(0x1b012c87724208515e,29,46),(0xec49473e8ac6d28e0,29,48),(0x37219396268402c5c4,29,52),(0x23adadd7642a6121c,31,34),(0x2169f096e1a601bc20,32,34),(0x1beccb88537370dfa0,32,36),(0x1105adab6e27ef255e,32,46),(0x2ccdd82bfa0e1394d8,32,56),(0x15917827a248ac98c,33,34),(0x183fee4c42547aa034,33,43),(0x1b975ccff4ed8490d8,33,46),(0x167512d8db79b23f10,33,51),(0x3daef076570c00581e,34,50),(0x390b8a47acef8e7a26,34,52),(0x4097e666418d06af6,36,38),(0x42200e1e141981ad8,39,47),(0x20677286ef1be4463,39,52),(0x1c56eb7bc86584fdd,40,47),(0x9290c8db30251c5,42,47),(0x34388d33b9b4bcf84,42,48),(0x6e6375e75427aa42bd,43,43),(0x3f8f5f576a5eb28a79,43,47),(0x33b2022839eacea615,44,47),(0x1cdf7d43703a74f43e,45,45),(0x48a57a05075ecfeabd,46,47),(0x7d8309dd2c7a8b1134,47,56),(0x3565902d32fbd4b57b,49,49),(0x4497e4b3034cd5f2e6,49,51),(0x730e4bb04a3a26eeb1,50,56),(0x126507d7eeec7eefaf,51,51),(0xbd9683336080f339a,52,56),(0x2ba1b4975c0cc28cd4,53,55),(0x41617cbc7e89a9f8b,54,54),(0x32290b25a815bf1ff5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4500

namespace W113Vega13.C00.N4501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2aaa7,0x101001010021,[.raw 2 0x377ddfd 23 0x1330205380537052f052e1424021a0216041402101413]⟩,⟨2,74536,0x101001020011,[.raw 2 0x377dff5 35 0x1330202933801fa3702932f0429012802ac243222321901a0186416280f0a0d048d19]⟩,⟨2,0x2fa60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23276,0x110102011001,[.raw 2 0x35dfd7d 31 0x137020a380536053405330a30192e052b021a0618021604150211040e231b]⟩,⟨2,79277,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,28922,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,9100,0x1010110121100,[.raw 2 0x1dd775f 35 0x2933801fa3702932f0429012802ac243222321901a0186416280f0a0d048d19013302]⟩,⟨2,42918,0x1010110101120,[.raw 2 0x1dd775f 23 0x5380537052f052e1424021a0216041402101413013302]⟩,⟨2,99840,0x1001102111001,[.raw 2 0x1f5f57d 15 0x13601340131012e0409020b013802]⟩,⟨2,0x1b89d,0x110012000110,[.raw 2 0x35f7fd7 15 0x13802013601340131012e0409020b]⟩,⟨2,509,0x1110012000110,[.raw 2 0x15f7fd7 10 0x138020c040134020904]⟩,⟨2,27130,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13402090401380222020c06]⟩,⟨2,11055,0x111010001121,[.raw 2 0x3577f5d 12 0x135020133012f012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4501.length) := [(6057,0,0),(13184,0,1),(12071,0,2),(13108,0,3),(12804,0,4),(13358,0,5),(12892,0,6),(13015,0,7),(13298,0,8),(12904,0,9),(12486,0,10),(12786,0,11),(12316,0,12),(5929,1,1),(13695,1,2),(12288,1,3),(13179,1,4),(12694,1,5),(13049,1,6),(12579,1,7),(12687,1,8),(12744,1,9),(12772,1,10),(12855,1,11),(13086,1,12),(5462,2,2),(14251,2,3),(12460,2,4),(13078,2,5),(12933,2,6),(13598,2,7),(13498,2,8),(12839,2,9),(13137,2,10),(13050,2,11),(11613,2,12),(5771,3,3),(12844,3,4),(13083,3,5),(13219,3,6),(11927,3,7),(12206,3,8),(12986,3,9),(12480,3,10),(12618,3,11),(14176,3,12),(0x14be5c,3,43),(6257,4,4),(12882,4,5),(13062,4,6),(13096,4,7),(12738,4,8),(13054,4,9),(13011,4,10),(12688,4,11),(12766,4,12),(6264,5,5),(12756,5,6),(12798,5,7),(12635,5,8),(12738,5,9),(13206,5,10),(13062,5,11),(13138,5,12),(6251,6,6),(12545,6,7),(12769,6,8),(12654,6,9),(12825,6,10),(13094,6,11),(13168,6,12),(6493,7,7),(13072,7,8),(12959,7,9),(12459,7,10),(12550,7,11),(12725,7,12),(0x5adbb,7,51),(6296,8,8),(13058,8,9),(12993,8,10),(12520,8,11),(13038,8,12),(6391,9,9),(12830,9,10),(12914,9,11),(12596,9,12),(0x1f6c2e,9,52),(6153,10,10),(12751,10,11),(12986,10,12),(6335,11,11),(13320,11,12),(0xbdbe2,11,51),(6242,12,12),(0x321082,12,43),(0x1bcbee,12,46),(0x102979,12,52),(0x55456,12,54),(0x68e2d,14,51),(28397,14,52),(0x18d2d,18,22),(0x2bfe4,18,46),(0x133f76,18,47),(0x249e2,18,52),(47842,18,56),(39261,20,46),(0x2a829,20,53),(12106,22,42),(0xb3a91,24,34),(0x1e353,24,43),(0x6abaa,24,44),(0x84bdb,24,46),(0x92628,24,48),(0x517f5,24,52),(73087,24,55),(0x352f0,24,56),(10896,29,44),(0xa1dee,29,46),(0x4002f,29,53),(56095,31,34),(98059,31,51),(0x181462,34,43),(0x1307b4,34,46),(0x1d42d7,34,48),(0x15d88a,34,52),(0x3c6ba,34,53),(0x1c4598,34,54),(0x48ae0,34,56),(0x2e31b2,35,36),(11706,36,40),(0x1fe851,36,43),(0x4a62a,36,44),(0xddf67,36,45),(0x768a3,36,46),(0xefea8,36,51),(0x6290d,36,53),(0x268394,36,55),(78158,40,51),(14649,40,52),(23368,40,54),(4042,42,46),(5060,42,48),(8200,42,51),(54461,42,56),(0x94490,43,51),(0x6c403,44,48),(86729,44,56),(0x1b981,45,53),(0x4daf4,46,46),(0x2ab6c,46,48),(0x14eae7,46,54),(0x6af4c,47,53),(0x16064a,48,48),(0x1a867b,48,52),(76084,48,53),(0x210d6e,51,51),(0xfb4ee,51,52),(94775,51,54),(49602,52,53),(0x68406,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(781,![7,-1,4,10,-8,7,10,-15,-23,-28,-10,33,40]),(159,![19,-32,39,-40,4,-6,8,0,-10,5,-2,-12,10]),(10815,![2,-2,2,-4,0,-1,-1,3,1,1,0,-2,-3]),(670,![15,-19,20,-40,4,-11,-7,35,13,10,-3,-20,-30]),(1559,![8,9,40,-27,6,0,-18,-23,-11,0,-14,-3,37]),(26707,![4,0,1,2,0,-4,-1,1,-1,-1,4,1,1]),(229,![40,2,8,19,-4,-35,-12,13,-15,-5,36,13,8]),(426,![1,-32,12,17,40,-9,-17,-16,22,-23,-15,26,-15])]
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
theorem conclusion : AffineWireTree.Solves t4501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4501

namespace W113Vega13.C00.N4503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30b99,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,94273,0x1001010101120,[.raw 2 0x1f7775f 12 0x13702030401330224020a06]⟩,⟨2,0x18c83,0x101001010021,[.raw 2 0x377ddfd 12 0x133020135012f012e022408]⟩,⟨2,81501,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a020308013702]⟩,⟨2,0x3ea43,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370131012b06]⟩,⟨2,0x1a734,0x110101211001,[.raw 2 0x35ddd7d 29 0x2de3802f73419300c29032832233222018c20141d781c05d515013702]⟩,⟨2,7388,0x1011010200110,[.raw 2 0x1d77fd7 34 0x137020a04323803903401c8330196321930192e01e12b012a09283c123c1004bf17]⟩,⟨2,90150,0x1010110101120,[.raw 2 0x1dd775f 12 0x135012f012e022408013302]⟩,⟨2,4584,0x110110001121,[.raw 2 0x35d7f5d 12 0x1350224040133012f012e06]⟩,⟨2,56102,0x1111010200110,[.raw 2 0x1577fd7 31 0x5381e370a35053314300a2f052b012701260a236e220a0e0e0d4b1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4503.length) := [(1285,0,0),(2607,0,1),(1796,0,2),(723,0,3),(1619,0,4),(2400,0,5),(3380,0,6),(2656,0,7),(2021,0,8),(2021,0,9),(2084,0,10),(1076,0,11),(2895,0,12),(1157,1,1),(2237,1,2),(2798,1,3),(2644,1,4),(1537,1,5),(1275,1,6),(2653,1,7),(2766,1,8),(2104,1,9),(2815,1,10),(2297,1,11),(1502,1,12),(1286,2,2),(2071,2,3),(1402,2,4),(3244,2,5),(2721,2,6),(1974,2,7),(1577,2,8),(1678,2,9),(1794,2,10),(2123,2,11),(3049,2,12),(1543,3,3),(1137,3,4),(2913,3,5),(2672,3,6),(2789,3,7),(2433,3,8),(3262,3,9),(2133,3,10),(1112,3,11),(1548,3,12),(0x2f7fa7,3,36),(0x1f5655,3,46),(1055,4,4),(2374,4,5),(3444,4,6),(2052,4,7),(2091,4,8),(3216,4,9),(1727,4,10),(1464,4,11),(2257,4,12),(1406,5,5),(1337,5,6),(1328,5,7),(1603,5,8),(1038,5,9),(1996,5,10),(3709,5,11),(2933,5,12),(503,6,6),(1729,6,7),(2373,6,8),(1463,6,9),(2576,6,10),(3932,6,11),(2232,6,12),(1808,7,7),(3202,7,8),(2531,7,9),(3136,7,10),(1097,7,11),(1187,7,12),(1479,8,8),(3130,8,9),(2616,8,10),(1085,8,11),(1271,8,12),(1547,9,9),(2516,9,10),(2907,9,11),(1032,9,12),(0x1e0d62,9,48),(0x1608b0,9,52),(1199,10,10),(1078,10,11),(1875,10,12),(0x69927,10,56),(901,11,11),(3166,11,12),(0x92ceb,11,48),(1759,12,12),(48984,12,43),(0x98e1b,12,51),(72196,14,46),(56237,14,48),(0x3e9cb,14,51),(0x103f21,14,52),(0x9eb22,14,56),(65703,17,46),(0xcceb5,18,47),(0x201a7,18,50),(60339,18,51),(0x64edf,22,24),(0x2340b,22,46),(0x1c35c,22,48),(36084,23,51),(0x2ad64,24,29),(0x68c20,24,34),(21527,24,40),(0xa98d5,24,44),(0x1b5a5,24,51),(0x1faff,29,44),(0x716d1,29,50),(0xae0e7,29,52),(0x9fe73,32,36),(0x1c9d8,32,55),(71122,34,52),(0x1476ed,34,56),(0x28417,35,46),(0xb0006,36,45),(10715,36,47),(0x4c0a4,36,50),(0x28085,37,48),(831,38,55),(11399,39,48),(45086,40,45),(67738,40,47),(87840,40,52),(65976,40,56),(0x2d474,43,48),(83081,43,49),(0x1d607c,43,52),(0xce51e,43,54),(0xc52eb,43,56),(0x3af145,44,44),(13030,44,45),(0x3dd5a,45,51),(0x280d8,46,47),(0x4f04b,46,51),(0x2301e8,46,54),(0x5dbac,46,55),(0x24f0ae,47,48),(0x1fb7cd,47,52),(0x3802bd,47,56),(0xa8fb8,48,48),(0xddb81,48,53),(0xbf210,48,55),(0x4762d,48,56),(0x96008,49,50),(0xff754,49,51),(0xb4077,50,54),(79268,51,51),(0x9c7da,51,54),(0x140cf0,51,56),(0xf5c6d,52,53),(0x5b27e,52,54),(0x12d1f0,53,56),(0x3d230,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(541,![1,-27,25,-13,-10,29,24,-38,-33,-12,-19,28,40]),(376,![40,-17,20,-30,-7,-3,9,-1,-3,10,29,-31,-4]),(58,![13,-13,-20,-40,34,-5,-28,4,10,-28,6,30,5]),(0x1e88f,![0,1,1,0,-1,-1,-1,1,-1,0,1,1,1]),(322,![28,-2,-8,0,-4,-40,12,40,30,29,32,-39,-27]),(759,![35,-5,2,-40,4,-2,4,0,-8,-25,6,-7,21]),(67,![25,-15,14,25,26,-24,-40,-3,10,-19,15,35,-10]),(2686,![4,5,30,28,-40,22,-13,22,-3,-31,14,-22,7])]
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
theorem conclusion : AffineWireTree.Solves t4503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4503

namespace W113Vega13.C00.N4504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3d5391c1fb46adbe,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0xd2592724ed8a8f00,0x101001010021,[.raw 2 0x377ddfd 12 0x133020135012f012e022408]⟩,⟨2,0x1043652199151a84,0x110101211001,[.raw 2 0x35ddd7d 30 0x64343232323101290428642364221e2114200a1d1e1c1410029319013702]⟩,⟨2,0x4dfb566e99b04122,0x112101011001,[.raw 2 0x35ddd7d 10 0x1380135013106013702]⟩,⟨2,0x5fcf5ee2586658d8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,0xc2bdca79f3fe645e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131012c06]⟩,⟨2,0x1accad986e8a38ac,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x5b40af74fbc72be,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370131012b06]⟩,⟨2,0x1d2753af0b4953b8,0x1001010100120,[.raw 2 0x1f777df 12 0x1370201330224020a020308]⟩,⟨2,0x113217c4a528361c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13702030401330224020a06]⟩,⟨2,0xb88417864014d88,0x1101210000,[.raw 2 0x3f5ddff 14 0x13802013701350131022402230a]⟩,⟨2,0x6f113de2fdfbde8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13801370131060132020304]⟩,⟨2,0x4c46e47e7e40325a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801370131020308013202]⟩,⟨2,0x4d08807b71b8410,0x1110210001111,[.raw 2 0x15f7f55 12 0x13701350131022408013802]⟩,⟨2,0xf5b518e816f3a3c,0x1110010201111,[.raw 2 0x15f7f55 14 0x13701350131022402230a013802]⟩,⟨2,0x1800d7f82ff67a96,0x110012000111,[.raw 2 0x35f7fd5 12 0x13202013801370131020308]⟩,⟨2,0x522d27c417539776,0x110012001111,[.raw 2 0x35f7f55 12 0x13202030401380137013106]⟩,⟨2,0x40d4d5326e674ce,0x110210001111,[.raw 2 0x35f7f55 12 0x13502240401380137013106]⟩,⟨2,0x34d1b5b1e8afb9e,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5380a310a2e0a2c0a240a220219041604150a0a1915012b02]⟩,⟨2,0x16d5b14ad39ee48,0x1000110101120,[.raw 2 0x1fd775f 12 0x13702240203060133020a04]⟩,⟨2,0x129a419e48312718,0x110110001121,[.raw 2 0x35d7f5d 12 0x1350224040133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4504.length) := [(0x5e9b75f0901f1072,3,39),(0x67976c80ffdf1ff0,3,40),(0x9b408f8ee820916,13,40),(0x1cd2d44ca5e186064,13,51),(0xadfa3e580dfd59f2,13,53),(0xb8bc88a96fdcd2d4,14,36),(0x2a9e58e1fa4c24,14,50),(0x185fc44451a7692c,15,52),(0x11eb2afe14156dcc8,16,43),(0x50fec790d53b4e8a,16,45),(0x11336456dfc3d5b5e,16,54),(0xfecfa04fc1b863cc,18,36),(0x6e9bfe0229efbd28,18,46),(0x409233aea60080d4e,18,47),(0x5aacd51982e5353a,18,50),(0x19385a779d6d1281c,18,51),(0x592db7a952b2a824,21,48),(0x106ee6cf643543e8,22,22),(0xd8d05bd86ec0abc,22,24),(0x29e629d2dbb354e2,22,48),(0x6093df94c3112552,22,53),(0x9a0f751298f1d0b4,22,55),(0x1a3e7e12922a068b0,22,56),(0x1caef42816b16cac,24,34),(0x2b254fcea6287152e,24,44),(0xdfbda59a57ab7d4c,24,52),(0x4abeda94642853b6,25,51),(0x4d29c00bc1b4aad8,27,50),(0x10267b4d8fc16ada6,27,52),(0x19152d4a24249bfbc,29,36),(0x1b272e61db1269360,29,44),(0x1338544adf37eb752,31,44),(0x3f0f0c631cdb87d6,31,49),(0x18ac8412a515d1036,31,53),(0x400a3bd9ac43d9f4,32,48),(0x1a24f491827ecb08c,33,36),(0x53fb1abc929e47b6,35,43),(0xf0655db848f08b92,35,48),(0x43716d04c10ca454e,35,54),(0x1ab7e9e825ab7826,36,38),(0x27d8d880db838022,36,40),(0x506c2a3e36e846e,36,41),(0x945ce62ca275a54,36,42),(0x35d3331b8804651b,40,47),(0x17c9109fd9d4ac28,40,50),(0x17016e8cf6d5d0ae,40,51),(0x258c09ca90dd7258,41,52),(0x9b37def3b3d340b,42,50),(0x1a576e07ec2387ad6,43,43),(0x187224851fabdc411,43,51),(0x4c9e2a2ffb59c013b,43,52),(0x7b7e3aed4bd6de2d,46,48),(0x2d129c7e2a8bc0e71,46,54),(0x25d832c1e03c5cc6,46,55),(0x67f9d2a7193e57fc,46,56),(0x14d3fe113e78f5506,47,48),(0x3db5358977d034c48,47,53),(0x281b8ee917a457de2,48,48),(0x8377b3b815dcda58,48,50),(0x1a40b539338664ab6,48,55),(0x1cfa85c479c442b4,49,49),(0x12b3b5accbc4be821,49,51),(0x17fd9653d9e0a0a82,50,53),(0x3aad39efdc1244ac,50,54),(0x2bbff7b2b658f5ee3,51,51),(0x1ac94df30beb3ddee,52,53),(0x4a769517d38e5edb,53,53),(0x62951309143e4009,54,54),(0xb7d9f42b948242a9,54,55),(0x207b4993f14610f3a,55,55),(0x3082170b39fdbf6bf,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4504

namespace W113Vega13.C00.N4507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x35306bacf91e3d1f120ec46,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x673df5bc051756494a602e,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0x2228598e030006c67b2176e,0x101001010021,[.raw 2 0x377ddfd 23 0x1330205360a2f052e1424021f021a0216021402101413]⟩,⟨2,0x27bfc877a72d620df0c7c70,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0x220d07a8733fc2f5870db66,0x110102011001,[.raw 2 0x35dfd7d 19 0x1370205340a300a2e0a23021a0418040e0f0f]⟩,⟨2,0x13d42aea3aea6020f525966,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020538053705310f2e0a2c0a240a22021902160615140a1e17]⟩,⟨2,0x6259c93e97421f0cd4f7ba,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7cf9ce86a30c7ea3659bf2,0x110011000112,[.raw 2 0x35f5fd7 6 0x13202013802]⟩,⟨2,0xabd0475adadb31163b0b5c,0x100101010021,[.raw 2 0x37dddfd 27 0x1330224042836232f052e052d052b01270c1a021812160a0c4b15]⟩,⟨2,0x6b859f6d512aecc9434ba0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x148ada8edd2e2a269b3c65e,0x1201100111000,[.raw 2 0x1f5f57f 12 0x1380136012b020c08013202]⟩,⟨2,0xc164c257e80eb24862a12e,0x110110001121,[.raw 2 0x35d7f5d 12 0x1350224040133012f012e06]⟩,⟨2,0x4359f05b8caa74df433158,0x1011011200011,[.raw 2 0x1d75ff5 27 0x538053705310f2e0a2c0a240a22021902160615140a1e17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4507.length) := [(0x46fe58b4fe0f3e227ea8f4,13,14),(0x3bd2be330f7b6fb84f36f90,13,49),(0x79877a47e07ec2c9046b28,13,54),(0x73ee2d9205c89ad4573d98,14,14),(0xf90dc22b4cf2328babce70,14,54),(0x2208913854ba45cb3ca9eb6,15,43),(0xd56017c1c56559ec8284e6,15,51),(0x4e1d1282816eac377176a4e,16,43),(0x4c0502aa08317e40eb23ff0,16,45),(0x338bd38110125b1b756f802,16,49),(0x1af60cd6bd00f9ed6cfa57c,16,50),(0xe9e7c916a614dc4794cb28,17,36),(0x8ad1dbf43f4764fb97f05e,17,43),(0x5d2c3b10faa5f5ecce8238,17,46),(0x2a35faa329f3cb99b595cc8,17,51),(0xf571ef73a6c0947c5b5a20,18,26),(0x82c7926a19ed05955ad280a,18,47),(0x3b58fecc87edf3a10828d44,19,51),(0xc918b2dc5039d8e2b557c8,20,22),(0x1c1bfb120904366cf33c54e,20,48),(0x191eb9959e73373ac4ef136,20,52),(0xc9e572803f9e4b6fd4fa0e,20,54),(0x5e89b97d8be07f473e87b8c,21,34),(0x925a35f6d269f88f7779d6,21,54),(0xfacf43c1bb8543a4bf801c,22,22),(0x4db5fe45599774c5d63ab8,22,24),(0x7bf97332279828c4fc4604,22,27),(0x65fd53e53f3ee5fb1692e,22,40),(0xc3afd19bfea1bc3f8e938,22,42),(0x1ac2a822dd8fb6354f7d3a2,22,47),(0x354fc0e3b41642e69f45fa8,22,48),(0x80afd3dd966e85b41be2fe,23,54),(0x8d72094e4e1808494199c,24,24),(0x307705a1a10e5549457a3b4,24,34),(0x5088bf124761c71688092c,24,40),(0x4e44fb402a815b1d8b2abc,24,42),(0x8dafc7ed3cb99e48863ace,24,53),(0x240115d84033ad0e6ee5a46,24,54),(0x155ba2ddacc1b95ab7c862,26,40),(0xa89b420969068c95ce8a44,26,43),(0x45f1521635cce8fad8a6c8,26,49),(0xa53036e96e9d3cc3b78a70,28,36),(0x17cdaf07f6f53328f080f28,28,52),(0x282ca04021e7d28ecf917b6,29,46),(0x780258627e63e425131b2e,29,52),(0x9bbac901bc4aa8ccdf9916,29,54),(0x517210d5e7bc4e4ca8fff50,31,55),(0x505cda728d41e894f4b3a2,32,46),(0x37c15ef1793d44e0539f600,32,52),(0x4a18d0b3d41e96604b2346c,32,56),(0x3c12a9a181c3856a7c71c46,33,43),(0x9391fd8e6511318fc8a18e,33,46),(0x1b265db779ca3d31b9acf22,33,51),(0x89d03de22aa4dec54dae1ba,33,54),(0x320d4990744cdb0bb4595e,34,38),(0xfc338b0548eadfca2503a2,36,38),(0x2864e17fc9654c838899a0,36,39),(0x1aaa8624a8bbeef039ae8c,36,42),(0xdb78964a61e401e840f00,38,46),(0xe1a219ac1d4a84556e6974,38,54),(0xd31017f3bfe302720d8499,38,56),(0x4786a864660294fe1fa6cc,39,46),(0x751e615f838b11f8a485fe,39,47),(0x28d720d5002f3ed03a9597,40,55),(0x22902ba4b406e10cc91c9e,41,46),(0x7137edb80c801805c9c37e,41,51),(0x90b41b60b22cda750ca491,41,52),(0x5264cf6ec8bcd3c47cf3db,42,47),(0x78cfa97ad626df206f62ab,42,48),(0x38bcfee41b56a95968d781,42,50),(0x8a486ac13dc91efcbfaca2c,43,43),(0x1dde9b22e3b728a1524183b,43,47),(0x1470cb951559a4f0192b3fb,45,45),(0x262980f965dc2966e00f70e,46,47),(0x32a156cfd0b7a3ade7262a3,47,52),(0x38234f902aa53441ad419af,48,48),(0x691bf44def7dc8e34623a88,49,49),(0x24c8b61af60df0459b2fcef,49,51),(0x627111247d619fb40e5d675,49,53)]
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
theorem conclusion : AffineWireTree.Solves t4507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4507

namespace W113Vega13.C00.N4508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x47ed2ecc25860,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x605d6e5c5cf60,0x101001010021,[.raw 2 0x377ddfd 23 0x1330205380537052f052e1424021a0216041402101413]⟩,⟨2,0x2c68829f44500,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2dd33f32d5cf0,0x110012000110,[.raw 2 0x35f7fd7 10 0x138020134020c020906]⟩,⟨2,0x2de6ed33c3c10,0x110102011001,[.raw 2 0x35dfd7d 29 0x1370205380a3405330a30052f192e0a2b021a061802160215080e1e19]⟩,⟨2,0x2004927d966e0,0x1001102111001,[.raw 2 0x1f5f57d 10 0x134020c020906013802]⟩,⟨2,0x1619a3ea2d000,0x110110001121,[.raw 2 0x35d7f5d 12 0x1350224040133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4508.length) := [(0xd73bc784ea6a0,0,56),(0x58c866327a82d0,3,3),(0x6252cb379d410,3,18),(0x3913e94e22eb40,3,36),(0x2e87842511e2e8,3,55),(0x3d47bb442c1300,12,12),(0x5111f1d73b200,12,18),(0x48222cf4cceeb8,12,43),(0x3dad2fc16a4790,12,46),(0x436da4e1a41e0,18,22),(0x9475ad33b65e0,18,36),(0x375607e0143a0,18,43),(0xde2a59dee920,18,45),(0x2bab700512740,18,46),(0x1fd808355e8af0,18,47),(0x236d238d245a4,18,51),(0xf03fc55aebf0,19,43),(0x2e81cf3262604,19,51),(0x151099451f5e0,20,22),(0x371e5e2275b4,20,48),(0x3883f9214fe20,22,24),(0x10c5c78e600be0,22,34),(0x56afa95df6920,22,36),(0xe700aae0fb0,22,42),(0x94bab6acd976c,22,48),(0x29b5fd1188770,24,24),(0x10587a4a0ff30,24,27),(0x150d655ed5aee0,24,34),(0x2fd56cfca390,24,42),(0x2905948086bd0,24,46),(0xc6399dc6fabe0,24,48),(0x23c9eed5ffa80,24,51),(0x12161440627ce0,24,52),(0x1bf593d6b19330,24,54),(0x1897ef7ae07d0,24,56),(0x5e0d5e396908e,25,51),(0x1fa23cfa16960,26,34),(0x8daa3d1f00e30,29,52),(0x57f6811da9a14,29,54),(0x4c9e1e808e420,34,43),(0x1294d5fa46e7f0,34,45),(0x19dbb9ca685be0,34,46),(0x170a4a624bf410,34,47),(0x1ae909fa9e50cc,34,48),(0x26bb0713c4bd90,34,52),(0xb7a2d958f2ad0,35,43),(0x4b65467277bd70,36,43),(0x6034a36089650,36,52),(0x46701eca620d0,36,53),(0x3721298c01dd7c,36,54),(0x28ab63d834c820,36,55),(0xf9e5a14e5b2,38,51),(0x33572b6cd2bd,39,51),(0x534dd2849080,39,52),(0x25b3e027f199c,40,51),(0x33bfea5ea428,40,52),(0x8544fc3c22da,42,48),(0x2a3b42f2b822,42,51),(0xa6da6b08bc00,42,52),(0xcc637156fc38,42,56),(0x12dd904c509c28,43,43),(0x4cb03d3fdaf7e,43,46),(0x237245698a766,43,49),(0xde90503d22e00,43,51),(0x655c25547e172,43,52),(0xb4d110602f08e,45,54),(0x50d5e30c5cc18,46,47),(0x12f7d9d739db20,46,48),(0x26012fa480a25,46,51),(0xd2d6d5dc0b020,46,52),(0x2926d69352be8,47,53),(0xef9fc4fbb8c72,47,54),(0x204a42a02878e4,48,48),(0xf7281423f1f02,48,52),(0x158580fb1e6de4,48,53),(0x62d52dbb6fccc,48,54),(0x2926712819e824,51,51),(0x68d8c2e45ac38,51,56),(0x4f514221a94a8,52,52),(0x17d22c23a4e7b2,52,54),(0x40723d82bcaa8,53,53),(0x1326fae5d513fc,53,54),(0xa1cc920f9bb76,54,54),(0xd19217a8e7012,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4508

namespace W113Vega13.C00.N4509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x34450,0x110101011021,[.raw 2 0x35ddd7d 31 0xf3605350a340f330a310a2f1e240221021d021a021602100a03191b013702]⟩,⟨2,35016,0x110101010021,[.raw 2 0x35dddfd 29 0xa36053414330a3205310f2f32240a22061d0216020d23170137020304]⟩,⟨2,0x1b6ad,0x100101211000,[.raw 2 0x37ddd7f 21 0x13601340131012e022b020b0137012f012c020008]⟩,⟨2,4230,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3f070,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,15191,0x101001010021,[.raw 2 0x377ddfd 23 0x1330205360a2f052e1424021f021a0216021402101413]⟩,⟨2,48517,0x101001020011,[.raw 2 0x377dff5 23 0x133020536053405320a2f0a2404180216020f020d0f13]⟩,⟨2,86537,0x1001010101120,[.raw 2 0x1f7775f 29 0x1370203040a36053414330a3205310f2f32240a22061d0216020d2317]⟩,⟨2,0x22ec0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,4074,0x1010110101120,[.raw 2 0x1dd775f 23 0x5360a2f052e1424021f021a0216021402101413013302]⟩,⟨2,2191,0x1010110121100,[.raw 2 0x1dd775f 23 0x536053405320a2f0a2404180216020f020d0f13013302]⟩,⟨2,14885,0x1111012000110,[.raw 2 0x1577fd7 27 0x19370a3605330532052f192d012602180c0e080d140c3c17013402]⟩,⟨2,61760,0x110110001121,[.raw 2 0x35d7f5d 12 0x1350224040133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4509.length) := [(4716,0,0),(8550,0,1),(9097,0,2),(7855,0,3),(8460,0,4),(9056,0,5),(9536,0,6),(8829,0,7),(8562,0,8),(8530,0,9),(8750,0,10),(8805,0,11),(9170,0,12),(0x5d710,0,47),(0x5f402,0,50),(4323,1,1),(8500,1,2),(8962,1,3),(8851,1,4),(8693,1,5),(9020,1,6),(9194,1,7),(9091,1,8),(9001,1,9),(8898,1,10),(8801,1,11),(8579,1,12),(4252,2,2),(8611,2,3),(8869,2,4),(8274,2,5),(8936,2,6),(9744,2,7),(9317,2,8),(9188,2,9),(9246,2,10),(8551,2,11),(8158,2,12),(4350,3,3),(8632,3,4),(9077,3,5),(9604,3,6),(8343,3,7),(8648,3,8),(8873,3,9),(8414,3,10),(9033,3,11),(9259,3,12),(0x34056d,3,43),(0x332e81,3,49),(4296,4,4),(9177,4,5),(9287,4,6),(8495,4,7),(8511,4,8),(8644,4,9),(8565,4,10),(9028,4,11),(9231,4,12),(0xf7840,4,36),(3827,5,5),(8349,5,6),(10090,5,7),(9875,5,8),(9688,5,9),(9575,5,10),(8302,5,11),(7498,5,12),(3733,6,6),(9300,6,7),(9225,6,8),(9081,6,9),(9348,6,10),(8545,6,11),(8095,6,12),(3536,7,7),(7673,7,8),(7900,7,9),(7968,7,10),(9301,7,11),(10560,7,12),(32124,7,52),(3900,8,8),(8065,8,9),(8145,8,10),(9384,8,11),(9973,8,12),(4093,9,9),(8273,9,10),(9336,9,11),(9748,9,12),(4164,10,10),(9139,10,11),(9771,10,12),(4248,11,11),(8314,11,12),(0x1cb7db,11,52),(3574,12,12),(0x285ad5,12,43),(0x15fd65,12,51),(0x66fbe,13,49),(43656,15,49),(0x20f42,16,52),(0x376db,18,24),(0x20de6,18,43),(0xf0ece,18,47),(62755,18,48),(0x53bb9,18,50),(11272,18,52),(0x3a53a,18,54),(7824,20,54),(979,22,24),(31108,22,43),(0xa8252,24,34),(0x96431,24,36),(0x69dd7,24,44),(0x45c48,24,48),(0x7771d,24,49),(0x31828,24,51),(0x835b0,24,52),(0xc0775,24,54),(0x1c63c,27,52),(0x271b4,29,31),(58255,29,36),(0x97c77,29,52),(30593,29,53),(0x4e32d,29,54),(76598,31,52),(16067,31,54),(0x8db50,32,36),(0xdb380,34,49),(3552,36,40),(0x19c069,36,43),(0x33f813,36,47),(0x2cdd7f,36,49),(0x19232d,36,50),(0x3b702b,36,51),(0x83aea,36,52),(0x173685,36,53),(0x24869b,36,54),(10291,40,45),(48774,40,48),(0x1f418,40,51),(32827,40,52),(0x5b0ef,43,43),(0x535ca,43,45),(0x25f4b,43,49),(0x329e0,43,52),(0x218e1,44,52),(77335,45,54),(0x19715,47,49),(0x1516cc,48,48),(0x1239a6,48,51),(0x45c1e,48,53),(0x7055a,48,54),(0x2ff44,48,55),(0x67f0b,49,49),(0x4708c,49,53),(0xf9c60,49,54),(0x2b1fff,51,51),(0x2d1c3,52,54),(0x82d3d,53,53),(0x16091a,53,54),(87066,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(227,![24,4,-3,9,18,-40,-33,23,39,33,24,-32,-32]),(394,![37,-10,13,-40,-9,-2,17,5,-2,-4,4,-12,7]),(1686,![2,9,20,-11,-6,24,9,-40,-21,-16,-18,5,37]),(34969,![0,1,1,4,1,1,-4,-1,-1,-1,0,1,0]),(448,![3,12,7,35,12,6,-40,-7,-7,-8,2,9,-5])]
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
theorem conclusion : AffineWireTree.Solves t4509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4509

namespace W113Vega13.C00.N4511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5a7961293c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x566d1e7bb90,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x228607e6200,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xe15ed2b6d60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18eb0097ae88,0x101001020011,[.raw 2 0x377dff5 8 0x13302012f020704]⟩,⟨2,0xa6aa3dc2c78,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350209040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4511.length) := [(0x18e8a1da04b0,3,14),(0x99ffc3689e0,3,18),(0x1d6b55f09230,3,49),(0x260c9685b58,14,24),(0x18989b75608,14,26),(0x4b7df66cfb0,14,36),(0x1117b9066c4c,14,47),(0x7b7a0372508,14,50),(0xcf9607d6214,14,53),(0x1c63b9385c50,16,36),(0x21fef225a7c0,16,51),(0x8058e57c560,18,36),(0x51c7e8ad000,18,53),(0x1939af6c0c8,20,48),(0x117a239b0efc,20,52),(0x18d2c876a680,22,22),(0x1e5305f9c0f8,22,24),(0x257b60818c28,22,26),(0x65c77d4f960,22,32),(0x343e96040688,22,43),(0x102e76d1fe70,22,45),(0x18f8c810488c,22,47),(0x580497056268,22,48),(0x1761b3b8c438,22,50),(0x2df0e6317310,22,51),(0x3f19c6ca76e,22,52),(0x5754b07f6cbc,22,53),(0xdb2af0eed80,24,24),(0x455faa8f78,24,40),(0xe89cc6afe00,24,43),(0x6ce80b471ac0,24,44),(0x2e50f9b36528,24,48),(0x37cd894e8d22,24,52),(0xee9395e0c3c,24,53),(0x2e5ae942dd4,24,54),(0x3604330d53a0,26,34),(0xcf1dd0dff0,26,40),(0x6c4a89aeb10,26,43),(0x9afae30cf20,26,48),(0x4eaf740db05c,26,53),(0x56845320082c,26,54),(0x5ef4c0bf978,27,52),(0x294b50d4f458,29,44),(0xb13589f0d6e,29,52),(0xc29dd4678c4,31,50),(0x3651e196cdf0,34,36),(0x2947cbbe1a18,34,51),(0x7ebf3310d44a,34,52),(0x65b0c8b17310,35,36),(0xb89e78201118,36,43),(0x2c035a74c708,36,44),(0x38cb61828d8,36,48),(0x1ba41183ff88,36,49),(0x4a144e124628,36,50),(0x9885a4e7b4a0,36,51),(0x638051f2fc8,40,47),(0x1a8cbdda52a,40,50),(0x19f3ceb16a8,40,52),(0x1efc8cd3df4,42,48),(0x61a78a13ffe0,43,43),(0x109e9cbd85a8,43,45),(0x12db8a0aae60,43,46),(0x7483141eae40,43,47),(0x270e7d1bf370,43,50),(0xb2cd1951ec3c,43,53),(0x2b54cea668ac,44,47),(0xbad263240c02,44,52),(0xbd7b9c6a948,45,45),(0x65b9317aa2d8,45,51),(0x349260a124b8,45,54),(0x199de153855c,46,48),(0x3f9668df3660,46,51),(0xe0edf495b00,46,54),(0x9477919e6b4e,47,53),(0x603c7e79b876,47,54),(0x442b052a1268,48,48),(0x88977e4ea310,48,52),(0x1c9efc75995c,48,53),(0x146a02cfbfe,49,50),(0x4aa3bbfbe0ce,50,54),(0x8efb65fbd0d4,51,51),(0x1522180f572c,51,53),(0xf0af1026d2b,52,52),(0x51c08f9801ab,52,54),(0x9455c1ce97b6,53,53),(0x5331a7a527f2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4511

namespace W113Vega13.C00.N4512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36f9626b31824c95962e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16b5529526bb946109290,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b9bcb75b9d120e810d88,0x101001010021,[.raw 2 0x377ddfd 31 0x13302143605350a3405310a240221041f021a02180c140610020d0a03321b]⟩,⟨2,0x2a07396002a8e5766da4,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320201350209020306]⟩,⟨2,0x14a3860ea85dce67a400,0x101101010021,[.raw 2 0x375ddfd 21 0xa330a24011d011b0118011401120a0f0136020304]⟩,⟨2,0x675dba887a525210df52,0x101101210001,[.raw 2 0x375ddfd 16 0x135012c012b020902000a0136020304]⟩,⟨2,0xc60a247f4287762dbd4,0x101101211001,[.raw 2 0x375dd7d 28 0x1e3419331e2c322b0127141c0a1b0a1a021808171612018217013602]⟩,⟨2,0xc2cd58f407ffe05d4b24,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350209020306013202]⟩,⟨2,0x774e266c240a20784c,0x1010110101120,[.raw 2 0x1dd775f 31 0x143605350a3405310a240221041f021a02180c140610020d0a03321b013302]⟩,⟨2,0x4352664f6d1594e64584,0x100101010021,[.raw 2 0x37dddfd 12 0x13302240401360209020306]⟩,⟨2,0x9c3e83967476d0a004e4,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203040135020904]⟩,⟨2,0x660784e93c32eefae0f8,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110135012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4512.length) := [(0x53f09cbb48997477b0530,0,13),(0x22ff6253678f188e04cc,0,26),(0x2955ad0ca37e256eb0ea8,0,31),(0xd496ec0744d19bf705588,0,44),(0x359a05b1e754369b75b18,0,50),(0x1316ba02d7eb35ec5c6b8,0,51),(0x474a6cc0f045a272e6fa,3,40),(0x50bfef6e2205d920d9456,3,49),(0x1a5634726f57935d268c6,7,49),(0x10b3115d2502e11aa6e00,12,22),(0xb8728c14f55108b702a58,12,43),(0x89980ccb1d56057b2574,13,51),(0x33834e14338399b96d4,14,24),(0x9bbdf9c3d3829e8eb2d0,14,36),(0x4159c22d92ca260e15c4,14,43),(0x33b19a868e873e207d986,14,51),(0x49e673dd0bc022d57888,16,43),(0x33d352e91f5d3db49054,16,49),(0x5c6b9ab4dab23ae961d0,16,51),(0x966886d603b65f30e5a8,18,24),(0x23d1ac1b73a0f5b849276,18,43),(0x523b3dd9aabf819604d72,18,47),(0xd6ba7bbd373efe2493b8,18,51),(0x307cc417ede303eba7848,18,52),(0x1b68d01fe5fe25eaadff8,18,53),(0x2e370e10dc495186ed1e4,18,54),(0xf8af6f22067fd7bcf544,20,22),(0x99fffbb45abc81cea602,20,48),(0x3a92cbe74b5d5fa8b794,20,53),(0x8ef9aea5b40c57eec004,22,22),(0x943be6cf390685b70ec,22,24),(0x1203805d3dd9e311777dc,22,34),(0xd2ecfe9e8d7abfbf62a,22,40),(0x75e316f8a90a7acf74,22,42),(0xbd005ace6f171c5291a6,22,53),(0x3a33bb1081e2f6c7ab570,24,35),(0x80e4a68a8d8c82963d6,24,42),(0x5433f59f71a6f01b1275a,24,44),(0x25e52c1753fb6cb635f46,24,46),(0x160db6809e9ea73666556,24,49),(0x683c930ed955475c6ba8,24,50),(0xf168d21ca14eb5eb40a8,24,51),(0x427275bd8b482e76e5294,24,52),(0x167efb7cffda00e5ce22a,26,43),(0xa01a802cbac16f040684,26,49),(0x17dd458de472a449e7100,26,51),(0xc2f929d7f3d11ccf0d9c,29,50),(0x3efa1aef495e058a4bcba,29,51),(0x2647a6a970758f656a7d2,29,52),(0x177f1a7ca4d6d13dc01b8,29,53),(0x1b59367ae4daa3ca401e8,29,54),(0x9202b22b64b53e88bb7c,31,31),(0x1e98617c0d20137693418,31,43),(0x2227295d3130ea65ee1a2,31,44),(0xc1c76409f3692212f5e0,32,48),(0x63f6030a20f3f95ad7a8,33,44),(0x597e2d34f71d5cbbda3ac,34,52),(0x49d5408fda22d2c6999f0,34,53),(0x4165837245f506291afc,36,40),(0xdc9f54018956e698022de,36,43),(0x13fab10efa1832831f658,36,50),(0x22d1bd20c1796747670,38,48),(0x607e9ea4c5a3235dcc9,40,45),(0x4c805ff637e96a9946a8,40,49),(0xd82c05c29682f8b296a0,40,51),(0x295c41118a850d898a05b,43,43),(0x7e121470d7184c17a84e,43,51),(0x10ff5005a4cfac41cc36d,43,53),(0x78aec57fd834ff8bb982a,44,48),(0x9f080400eee326d1ef139,44,52),(0xe3cce61992043de794e5,45,48),(0x33d177b3e7e43ff0fb08b,46,49),(0x22e4533634ff52d6b151a,48,52),(0x22cdddbe3885c503b92c2,49,50),(0x94af48772b75c1946b03,49,51),(0x7645503a8cba616da40a9,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2cf5a5c5baa845bc9e0,![0,15,5,7,-15,19,16,-29,-15,-16,-31,-2,40]),(0x55080da546086cab5d7c,![1,-3,-1,4,3,-1,-1,0,-4,0,2,3,3]),(0x4f84523dafc4b656fc,![5,6,-17,-20,-7,-22,16,23,-4,24,14,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t4512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4512

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4512 : AffineWireTree.Solves t4512 goal := N4512.conclusion
theorem solve4511 : AffineWireTree.Solves t4511 goal := N4511.conclusion
theorem solve4510 : AffineWireTree.Solves t4510 goal := AffineWireTree.combine t4510 l4510 goal solve4511 solve4512
theorem solve4509 : AffineWireTree.Solves t4509 goal := N4509.conclusion
theorem solve4508 : AffineWireTree.Solves t4508 goal := N4508.conclusion
theorem solve4507 : AffineWireTree.Solves t4507 goal := N4507.conclusion
theorem solve4506 : AffineWireTree.Solves t4506 goal := AffineWireTree.combine t4506 l4506 goal solve4507 solve4508
theorem solve4505 : AffineWireTree.Solves t4505 goal := AffineWireTree.combine t4505 l4505 goal solve4506 solve4509
theorem solve4504 : AffineWireTree.Solves t4504 goal := N4504.conclusion
theorem solve4503 : AffineWireTree.Solves t4503 goal := N4503.conclusion
theorem solve4502 : AffineWireTree.Solves t4502 goal := AffineWireTree.combine t4502 l4502 goal solve4503 solve4504
theorem solve4501 : AffineWireTree.Solves t4501 goal := N4501.conclusion
theorem solve4500 : AffineWireTree.Solves t4500 goal := N4500.conclusion
theorem solve4499 : AffineWireTree.Solves t4499 goal := AffineWireTree.combine t4499 l4499 goal solve4500 solve4501
theorem solve4498 : AffineWireTree.Solves t4498 goal := AffineWireTree.combine t4498 l4498 goal solve4499 solve4502
theorem solve4497 : AffineWireTree.Solves t4497 goal := AffineWireTree.combine t4497 l4497 goal solve4498 solve4505
theorem solve4496 : AffineWireTree.Solves t4496 goal := AffineWireTree.combine t4496 l4496 goal solve4497 solve4510
theorem solve4495 : AffineWireTree.Solves t4495 goal := N4495.conclusion
theorem solve4494 : AffineWireTree.Solves t4494 goal := N4494.conclusion
theorem solve4493 : AffineWireTree.Solves t4493 goal := N4493.conclusion
theorem solve4492 : AffineWireTree.Solves t4492 goal := AffineWireTree.combine t4492 l4492 goal solve4493 solve4494
theorem solve4491 : AffineWireTree.Solves t4491 goal := AffineWireTree.combine t4491 l4491 goal solve4492 solve4495
theorem solve4490 : AffineWireTree.Solves t4490 goal := N4490.conclusion
theorem solve4489 : AffineWireTree.Solves t4489 goal := AffineWireTree.combine t4489 l4489 goal solve4490 solve4491
theorem solve4488 : AffineWireTree.Solves t4488 goal := N4488.conclusion
theorem solve4487 : AffineWireTree.Solves t4487 goal := AffineWireTree.combine t4487 l4487 goal solve4488 solve4489
theorem solve4486 : AffineWireTree.Solves t4486 goal := N4486.conclusion
theorem solve4485 : AffineWireTree.Solves t4485 goal := N4485.conclusion
theorem solve4484 : AffineWireTree.Solves t4484 goal := N4484.conclusion
theorem solve4483 : AffineWireTree.Solves t4483 goal := AffineWireTree.combine t4483 l4483 goal solve4484 solve4485
theorem solve4482 : AffineWireTree.Solves t4482 goal := AffineWireTree.combine t4482 l4482 goal solve4483 solve4486
theorem solve4481 : AffineWireTree.Solves t4481 goal := N4481.conclusion
theorem solve4480 : AffineWireTree.Solves t4480 goal := AffineWireTree.combine t4480 l4480 goal solve4481 solve4482
theorem solve4479 : AffineWireTree.Solves t4479 goal := N4479.conclusion
theorem solve4478 : AffineWireTree.Solves t4478 goal := N4478.conclusion
theorem solve4477 : AffineWireTree.Solves t4477 goal := AffineWireTree.combine t4477 l4477 goal solve4478 solve4479
theorem solve4476 : AffineWireTree.Solves t4476 goal := N4476.conclusion
theorem solve4475 : AffineWireTree.Solves t4475 goal := AffineWireTree.combine t4475 l4475 goal solve4476 solve4477
theorem solve4474 : AffineWireTree.Solves t4474 goal := AffineWireTree.combine t4474 l4474 goal solve4475 solve4480
theorem solve4473 : AffineWireTree.Solves t4473 goal := N4473.conclusion
theorem solve4472 : AffineWireTree.Solves t4472 goal := N4472.conclusion
theorem solve4471 : AffineWireTree.Solves t4471 goal := AffineWireTree.combine t4471 l4471 goal solve4472 solve4473
theorem solve4470 : AffineWireTree.Solves t4470 goal := AffineWireTree.combine t4470 l4470 goal solve4471 solve4474
theorem solve4469 : AffineWireTree.Solves t4469 goal := AffineWireTree.combine t4469 l4469 goal solve4470 solve4487
theorem solve4468 : AffineWireTree.Solves t4468 goal := AffineWireTree.combine t4468 l4468 goal solve4469 solve4496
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    have v4468 : Valid t4468 x := by
      refine push_valid 38 t4467 ⟨l4467, false⟩ x v4467 ?_
      change 0 ≤ evalLinear l4467 x
      rw [e4467]
      exact hpos 2643 (by decide)
    exact solve4468 x (fun j => hw.nonneg _) (weights_mass w hw) v4468
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
