import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def t4651 := AffineClosure.positive t4650 l4650
def l4651 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4719 := AffineClosure.negative t4651 l4651
def l4719 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4720 := AffineClosure.positive t4719 l4719
def l4720 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4756 := AffineClosure.negative t4720 l4720
def l4756 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4757 := AffineClosure.positive t4756 l4756
def l4757 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t4758 := AffineClosure.positive t4757 l4757
def l4758 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4759 := AffineClosure.positive t4758 l4758
def t4760 := AffineClosure.negative t4758 l4758
def l4760 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,-1,1,1,-1]
def t4761 := AffineClosure.positive t4760 l4760
def l4761 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4762 := AffineClosure.positive t4761 l4761
def l4762 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4763 := AffineClosure.positive t4762 l4762
def t4764 := AffineClosure.negative t4762 l4762
def l4764 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t4765 := AffineClosure.positive t4764 l4764
def l4765 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4766 := AffineClosure.positive t4765 l4765
def l4766 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4767 := AffineClosure.positive t4766 l4766
def t4768 := AffineClosure.negative t4766 l4766
def t4769 := AffineClosure.negative t4765 l4765
def l4769 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t4770 := AffineClosure.positive t4769 l4769
def l4770 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4771 := AffineClosure.positive t4770 l4770
def t4772 := AffineClosure.negative t4770 l4770
def l4772 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4773 := AffineClosure.positive t4772 l4772
def t4774 := AffineClosure.negative t4772 l4772
def t4775 := AffineClosure.negative t4769 l4769
def t4776 := AffineClosure.negative t4764 l4764
def l4776 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4777 := AffineClosure.positive t4776 l4776
def l4777 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4778 := AffineClosure.positive t4777 l4777
def l4778 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t4779 := AffineClosure.positive t4778 l4778
def t4780 := AffineClosure.negative t4778 l4778
def l4780 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4781 := AffineClosure.positive t4780 l4780
def t4782 := AffineClosure.negative t4780 l4780
def t4783 := AffineClosure.negative t4777 l4777
def l4783 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t4784 := AffineClosure.positive t4783 l4783
def t4785 := AffineClosure.negative t4783 l4783
def t4786 := AffineClosure.negative t4776 l4776
def t4787 := AffineClosure.negative t4761 l4761
def l4787 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4788 := AffineClosure.positive t4787 l4787
def t4789 := AffineClosure.negative t4787 l4787
def l4789 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4790 := AffineClosure.positive t4789 l4789
def t4791 := AffineClosure.negative t4789 l4789
def l4791 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4792 := AffineClosure.positive t4791 l4791
def t4793 := AffineClosure.negative t4791 l4791
def t4794 := AffineClosure.negative t4760 l4760
def l4794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4795 := AffineClosure.positive t4794 l4794
def l4795 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,-1,1,1,1]
def t4796 := AffineClosure.positive t4795 l4795
def l4796 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4797 := AffineClosure.positive t4796 l4796
def l4797 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t4798 := AffineClosure.positive t4797 l4797
def l4798 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4799 := AffineClosure.positive t4798 l4798
def t4800 := AffineClosure.negative t4798 l4798
def l4800 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4801 := AffineClosure.positive t4800 l4800
def t4802 := AffineClosure.negative t4800 l4800
def t4803 := AffineClosure.negative t4797 l4797
def l4803 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4804 := AffineClosure.positive t4803 l4803
def l4804 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t4805 := AffineClosure.positive t4804 l4804
def t4806 := AffineClosure.negative t4804 l4804
def t4807 := AffineClosure.negative t4803 l4803
def l4807 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4808 := AffineClosure.positive t4807 l4807
def t4809 := AffineClosure.negative t4807 l4807
def l4809 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4810 := AffineClosure.positive t4809 l4809
def t4811 := AffineClosure.negative t4809 l4809
def l4811 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t4812 := AffineClosure.positive t4811 l4811
def t4813 := AffineClosure.negative t4811 l4811
def t4814 := AffineClosure.negative t4796 l4796
def l4814 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t4815 := AffineClosure.positive t4814 l4814
def l4815 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t4816 := AffineClosure.positive t4815 l4815
def l4816 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4817 := AffineClosure.positive t4816 l4816
def t4818 := AffineClosure.negative t4816 l4816
def t4819 := AffineClosure.negative t4815 l4815
def l4819 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4820 := AffineClosure.positive t4819 l4819
def t4821 := AffineClosure.negative t4819 l4819
def l4821 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4822 := AffineClosure.positive t4821 l4821
def t4823 := AffineClosure.negative t4821 l4821
def t4824 := AffineClosure.negative t4814 l4814
def t4825 := AffineClosure.negative t4795 l4795
def l4825 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4826 := AffineClosure.positive t4825 l4825
def l4826 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4827 := AffineClosure.positive t4826 l4826
def l4827 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t4828 := AffineClosure.positive t4827 l4827
def t4829 := AffineClosure.negative t4827 l4827
def t4830 := AffineClosure.negative t4826 l4826
def l4830 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4831 := AffineClosure.positive t4830 l4830
def t4832 := AffineClosure.negative t4830 l4830
def l4832 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t4833 := AffineClosure.positive t4832 l4832
def t4834 := AffineClosure.negative t4832 l4832
def l4834 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4835 := AffineClosure.positive t4834 l4834
def t4836 := AffineClosure.negative t4834 l4834
def t4837 := AffineClosure.negative t4825 l4825
def l4837 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t4838 := AffineClosure.positive t4837 l4837
def t4839 := AffineClosure.negative t4837 l4837
def l4839 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4840 := AffineClosure.positive t4839 l4839
def t4841 := AffineClosure.negative t4839 l4839
def t4842 := AffineClosure.negative t4794 l4794
def l4842 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4843 := AffineClosure.positive t4842 l4842
def t4844 := AffineClosure.negative t4842 l4842
def t4845 := AffineClosure.negative t4757 l4757
def l4845 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4846 := AffineClosure.positive t4845 l4845
def l4846 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,-1]
def t4847 := AffineClosure.positive t4846 l4846
def t4848 := AffineClosure.negative t4846 l4846
def l4848 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4849 := AffineClosure.positive t4848 l4848
def t4850 := AffineClosure.negative t4848 l4848
def l4850 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4851 := AffineClosure.positive t4850 l4850
def t4852 := AffineClosure.negative t4850 l4850
def t4853 := AffineClosure.negative t4845 l4845
end W113Vega13.C08

namespace W113Vega13.C08.N4759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb08a403961c813fbf58,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x18771ee74d5253a483d6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x339f626cbac3541bd2c,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x2645bc40cc661221ca98,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x8c5129298d133f89084,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1380207040133020104]⟩,⟨2,0x23378e4d7c3411bcd8e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0xc364201880bd9363f6a,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x13be04bd51c34c1551ae,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401350132012f06]⟩,⟨2,0x7fb589958090b84836e,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x60f875be1e9f513612c,0x1001011110002,[.raw 2 0x1f755ff 21 0x13802070401370136023301320131022f0424020f]⟩,⟨2,0xf7566d5c362af3ba1a,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x84e24301a95e175d4a6,0x110110001112,[.raw 2 0x35d7f57 32 0x19374b361935193319317d2f642d062b0128461f0a180a14641002931b013802]⟩,⟨2,0x8d30a8575179727b502,0x110110201110,[.raw 2 0x35d7f57 26 0x32367d307d2f0229032832273c1e0a1d0a1a501002c515013802]⟩,⟨2,0xe3b6ff75f5965b22bbc,0x1001011111002,[.raw 2 0x1f7557f 18 0x1380136013502070801330132012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4759.length) := [(0x541943893538f8c3f208,6,29),(0xb2cbe5acd37295dff484,6,32),(0x26bfd09dafb696e97e,6,38),(0x4520713bb6809bd7ed1e,6,44),(0x25018bb3a82262ad9c5a,6,51),(0x126b0a4f983416925608,7,43),(0x1b0d3918554e54fd2f16,13,54),(0x517d5663e00bd63444,14,31),(0xa58d17ac94ead6baa674,14,36),(0x54ef7d1043942b609260,14,47),(0x33b452bbeb4743d08fce,14,50),(0x27f123b00ed0c737b980,16,36),(0x45a81c15228501e8428a,16,55),(0x3e127ace6f92c85afc8,17,36),(0x6a99212ec8219ce079d0,18,36),(0x48f18c248daad955b548,18,47),(0xcf5ef54fc8d9a05c9ac,20,20),(0x3d247c4eb38dc1414950,20,47),(0x111a70ebd3f0703487a,20,54),(0xcaace62ac30522903ee,21,54),(0xadd8d0927bd7ef58840,24,31),(0x7e523574b808c9c1abf6,24,45),(0x6c189108246b8ee657f8,24,49),(0xc0353f8e37eba0c6c26c,24,51),(0xfb9ba76fbd9ca0324e8,24,53),(0x786ddc5cba827dbc6b58,24,56),(0x696fe096b3b497f99ac,25,35),(0x8d37dbc2470c05f34ccc,25,49),(0x15b2387aa3bc1b6739dc,25,51),(0x1edb17e681f505dc99d8,25,52),(0x2792c5cf5a6a9c9d9cec,25,53),(0x75f1c24e3355467d4942,25,54),(0x66e9259918b1ea1deef8,25,56),(0x2711a35ca0e7ca8faf8,29,29),(0x1e71a54b0ecb575209ac,29,45),(0xfabadf8114588e8b09e,29,47),(0x58d64e4ef13b13c78c40,29,56),(0x2cd1d11a7a7afdaca94,30,54),(0x395aa7d0cb506e04768,31,31),(0x24211b3fcc88ce515a36,31,47),(0xcaa50e041df09e4555e,32,51),(0x27cf234539454dd22b72,32,52),(0x4cd1233310d7ed29bbc6,33,45),(0x36faa8dddded6959998e,33,50),(0x16a52fcace72e088da38,33,52),(0x436e03c6f60d85886f80,33,54),(0x77dec242be0fc386f50,35,43),(0x2c7d12091ca169ff596,36,38),(0x2f42370c895a85a936c,36,42),(0x3562eb062110f723066a,36,49),(0x14e8a85460ad5d0cdb896,36,51),(0x87bb44faf74d3f1f020,37,47),(0x374371e971bb164cbe,38,43),(0x30f056eb54a3909a00b,38,48),(0x48699b2ae420aae606f,38,50),(0xb255be7c768adb9c610,38,54),(0x8f7e1d5e6d3ca531e5b,39,49),(0x56820e48510d927c126,40,55),(0x948f9b42b8c1f5e8e,42,47),(0x3557b5f86e64b2e942,43,43),(0x1efdb2e5cf2f6a8c5f,43,48),(0x39854f2cbc568171a8d,43,53),(0xd75fe17af01509adb90,43,55),(0x1b0d892228246db6e6f2,46,54),(0x993438cdd6a1f0654081,47,49),(0x9aaf7de1c11fa42feeb2,47,51),(0x61870fc900ec5cd4bfb,47,54),(0x2c4066a71df7a62d312a,47,56),(0x3ee847e6e691457cf7e1,48,48),(0x1d86fd277e63fb18f48ad,49,55),(0x8e23ceb00b411868816c,50,50),(0x8454e25dba2af1cf851,50,52),(0x6cba8c9fc2bdae3b9f0c,50,55),(0x12962735dd6e9c4c9ceb6,51,55),(0x6c770412ca561f9c2955,52,56),(0x290794bbd23a9c4b39d3,53,53),(0x30ac7d5410f0f9a2a94b,54,54),(0xefbe3277c6dfb70de1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4759

namespace W113Vega13.C08.N4763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6921f8366e538fcc,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0x91215680357797a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x10b8366e4146ae2,0x1010111201100,[.raw 2 0x1dd5f5f 23 0x1350206040539053814330a32052f052d081902180a11]⟩,⟨2,0x147dbea5242f03b6,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x174864779377c968,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1d00f810abc818ec,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x17f9a2eb47197758,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x226e64a44abe4800,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13b021936192f012b012632230a1e141b140e6411]⟩,⟨2,0xc2d8607a923f498,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13b020604012f020b04]⟩,⟨2,0xc00436a98be3d24,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13b021936322f192c022b01290126141e1e0d6411]⟩,⟨2,0x68e2a43d00c2244,0x110100011002,[.raw 2 0x35dfd7f 27 0x1390135012d06053b0a3305320531052f021f0619020e0a060a13]⟩,⟨2,0x49e72a52307eff4,0x1000101121100,[.raw 2 0x1fdd75f 25 0x13b02060405390f380a34052f052d142204190218040d1413]⟩,⟨2,0xaa4088208162a76,0x1102101111000,[.raw 2 0x17dd57f 17 0x13b013701320131022c0125030d012f02]⟩,⟨2,0x115c58df08e14198,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1a910e117f2709e8,0x100100111002,[.raw 2 0x37df57f 18 0x1390131012d022402230a012f020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4763.length) := [(0x3b29cd665c3a4086,3,38),(0x230e1d4687b42618,3,40),(0xfee24ab0696abf8,3,43),(0x170bc951b0203e54,6,31),(0x97c04df689e66380,6,33),(0x1343d083b151309c,6,38),(0x1551ad785d24b808,6,41),(0x2bb9bf0d47f2d920,6,42),(0x49691de675d79556,6,43),(0x39559eff6953cc49a,12,47),(0x682ac4be5e502c14,14,47),(0xa088f902d9986e68,14,53),(0x4712743a81ec2b7c,14,54),(0x4c96e84e666ba122,14,57),(0x1653ac26eea7cd14,15,57),(0x79aa5ab6002bf04a,15,59),(0x34c48534a8dfd828,16,59),(0x47b04ad0a78c252,17,59),(0x2d224f06227a51a4,18,47),(0x47132096d5a3de8c,18,51),(0x11f725b760d64cbe,18,52),(0x2169d07c5ac45e3c,18,54),(0x367a28149b6191fc,18,57),(0xe77046e7b2c75978,18,59),(0x8db34d670f780f50,19,59),(0x3aa83b0db3ff7504,20,25),(0x548cb80ae15ec40,20,43),(0x34f566a420d426a0,20,52),(0x34d8b2c9fdb9ea6a,21,49),(0x4e314bd6d3ef7eee,21,50),(0x421799c243367f60,22,51),(0x441893c5381fd4dc,23,45),(0x578c135626b86aaa,23,51),(0x18642dce497edc64,25,25),(0x482de670dcdf1c4c,25,29),(0xaf3bf126933a2244,25,36),(0x26b3a2e6312da156,25,47),(0x3aa7ca569692f038,25,54),(0x39773144abb8143e,25,57),(0x575e17c404f11054,28,49),(0x14fb5e2bdec8f03c,29,45),(0x4e4ec2f622ec4118,29,49),(0x17b385973619fa780,29,51),(0xb115f47bda826c04,29,52),(0x5296837b94e05a70,30,54),(0x1c9b3eb7297bb37c,31,51),(0xf2d7323f8cdab6a,31,54),(0x45a3394e26381e4,32,49),(0x59e0d41811dd90f4,35,47),(0xf63ebca1b450168,36,40),(0x70bb1dca6418968,36,43),(0x3ac9f4034e6ae58b2,36,52),(0x679e0858fe962a5,38,53),(0x121fb7e23dfe25a,38,56),(0x456a14cb4ee390e,40,54),(0x11202a5ab1f3acf3,40,57),(0x125ce266281feab,41,49),(0x16162dd731ca1946,42,51),(0x35d530c1c4f7a45,42,53),(0x85b28cf8203dff1,42,57),(0xc02361fa53c9c82,43,47),(0x1605414cff18ffe,43,53),(0x15acf54903a2c598,43,57),(0x24d50b8cab5b148,43,59),(0x9c7290d6056a85f3,45,45),(0xa0594e789028aedc,47,51),(0x534a8560cfd71bb4,47,53),(0x2a54a6402d4edc1a,47,58),(0xdbd4f920bf5dd222,48,57),(0x106f86a2226737717,48,59),(0x11290da6d56cd1e9a,49,52),(0x1cd821b1250b5695d,50,50),(0x18c8e01d076e6b707,50,52),(0x83afa5771958b2d1,50,58),(0x1051c90aeb4a6205a,51,55),(0x21174b8d4028db3c,54,58),(0x186c1c37447590808,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4763

namespace W113Vega13.C08.N4767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x20d51b62a91e8d5d9dc120,0x1201000010011,[.raw 2 0x1f7fdf5 17 0x13d02053e053b0a310620021f02190a0d]⟩,⟨2,0x8862f0f2c9606af85d168,0x1101000010021,[.raw 2 0x177fdfd 8 0x13d020127020604]⟩,⟨2,0x23361b36f75a48428875c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x11a09d51ede06a138c33eb8,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x3be29466b34864039cf820,0x121000010011,[.raw 2 0x377fdf5 12 0x13d01340127060135020604]⟩,⟨2,0x11f0b921f31bad3ada8580,0x112000010011,[.raw 2 0x35ffdf5 12 0x13d01340127060131020604]⟩,⟨2,0x9318ca98334f9b599d5d60,0x110100001112,[.raw 2 0x35dff57 49 0x1370136023301320131022f0424020f01963e7d3501963402c5317d2d0e2b012a0128072602ac2301be19058a06058a19]⟩,⟨2,0x556baadae23925c2269b08,0x110100000112,[.raw 2 0x35dffd7 41 0x1330132012f0224087d3e03a93603a9357d3401fa310b2b062602ac236e1946170a0e03f40604bf19]⟩,⟨2,0x270542632127c7ce178c38,0x1110000020011,[.raw 2 0x15ffff5 23 0x13c0205360a2f052d0420041e02190818021714061413]⟩,⟨2,0x4ad08cada7a3db2b946c70,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1350132012f060130020604]⟩,⟨2,0x4d7b1d5effb3e80d21ea88,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0xc7f8e8bbe2717a7ce10c70,0x210010000111,[.raw 2 0x3df7fd5 16 0x13e0130012f02060801350132012c06]⟩,⟨2,0x850fefebe256133eeb23f0,0x200100111100,[.raw 2 0x3fdf55f 23 0x13002233e1e3b05341e32053101280c140a0e46065a13]⟩,⟨2,0x89db495e507fefcb4e73f0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132013006013b02]⟩,⟨2,0xe5524a7013a2b80ee5fa0,0x210011000111,[.raw 2 0x3df5fd5 16 0x13e0130012f040608013c0131012c06]⟩,⟨2,0x32c8ab622303afc08e6a8,0x1101000010012,[.raw 2 0x177fdf7 25 0x13d0219353233192f012b02200c1f0a190c1702155a063715]⟩,⟨2,0x7e9adedff8e3e1dd250b88,0x1101000210001,[.raw 2 0x177fdfd 39 0x2ac3e03903d02ac34058a3302c5310f2b022a02280126642301fa1901821105d5190127020604]⟩,⟨2,0x2fcfd12c459066d15dd508,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x56044d7d1df29a19297fa0,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x74f65ce59ece42bae9788,0x1211010000011,[.raw 2 0x1d77ff5 30 0x1963e01963d643b19331931322f042801262814140e02c5150130020604]⟩,⟨2,0x2fefc3fa6d8adc45576410,0x100101011012,[.raw 2 0x37ddd77 32 0x13602240401963e019634019633019631072b012a01263c180a16781502c515]⟩,⟨2,0x11decabeca1a375691ec90,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201350132012706]⟩,⟨2,0x4d23294bb908a59cf46940,0x1001010210001,[.raw 2 0x1f77dfd 42 0x3c23e193d03a93403a93303a931192f142b022a0328642302e81901d21807e819013301320127020608]⟩,⟨2,0xabee1e4bfb5a7d3bd42e8,0x1100100010012,[.raw 2 0x17dfdf7 36 0x13d02240437365035373432333731692f012b01a02302200c1f1617021501fa0601871b]⟩,⟨2,0x27fdbba2f1444262364468,0x1010210101110,[.raw 2 0x1df7757 10 0x1350132012706012d02]⟩,⟨2,0x619d959d1875d145348f88,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩,⟨2,0x8adbe0c893d776268722e8,0x1110010000012,[.raw 2 0x15f7ff7 32 0x13e0219362d332831142f032b05271424061d0819021508140a11018c06321b]⟩,⟨2,0x38482f2c47719f968e3940,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4767.length) := [(0x90a722f6a561a6f4ab3d0,3,40),(0xca60414cf12a3da7720920,6,38),(0x2000a96b2aff7a6364bc38,6,40),(0x1d29579033dac918077cb8,6,42),(0xcf7ea89c160d19a79bdbe8,13,54),(0x7e58b5656d4424e26aa400,13,62),(0x6243f11c227b1d3affb740,14,47),(0x54bcf1d3b6616115a2700,16,61),(0xac802a4f2a55f3907fd3c0,17,17),(0x1b350041f7cc5be78e94660,17,60),(0x6275a0ae8ad9b397782f18,17,61),(0x222dcd044e9e2e2558a870,18,55),(0x3db820c2f52d659aff9b90,20,20),(0x9b1635ece83192a90f30,20,22),(0x706e469502992769009bc8,20,49),(0x92d14c3dfd2a7fb43eb260,20,51),(0x36a567cb3622af64d6c790,21,25),(0x56796d4c23dd1f4d2bf650,21,47),(0x294187bd78557a4077f668,22,57),(0x30dccd6b13a72966fcaea0,23,23),(0xace95f55e9f8207c5dfaa,23,43),(0xc4a7a7e26674c70299e350,25,25),(0x2e1a2f86ce3e315391e148,25,38),(0xddfeaf0acf808499903d0,25,42),(0xc6901479191bbd3820daa,25,43),(0x175c69c4585a7def42d1570,26,60),(0x7ff029b1a618059711da90,26,61),(0x1801b569639469e39514e48,27,47),(0x264fa8620451dfacc429e88,29,45),(0x71f946ca15cd7d4030a350,30,32),(0x1990a108923746a3744fb20,31,56),(0xf5d6a72aea4841b65dbf50,31,57),(0x944f200f87ba446ed3f768,31,58),(0x115fc7fc547587204367c48,31,62),(0xce4fe325c9ee7612d7c608,32,48),(0x11ea26a54a47b93d2c66e0,33,33),(0x5a8cd294db58958609bf70,33,50),(0x6b7395e2851a0cd652a6a0,33,54),(0x1250e02b131c32df8aa11a0,36,38),(0xae8b745b1266bec8d78318,36,42),(0x74a4c2a97703d26c1a25a4,38,47),(0x6b645c0f5b980ea47b8928,38,49),(0x856b5878007a453382a280,38,51),(0x46169d9076bcd20dd5bec8,38,54),(0x3ae8f136a14e2d0631e0fc,38,62),(0x3e2563b11c805c181d3f4,40,43),(0x30f284c975b5879e5c7188,40,52),(0x1ed6d2a10257e1f79760e8,40,54),(0x1772deef8ca9d937162624,40,57),(0x13b42e755f3f1dba1591b8,41,49),(0x2f2daacbb130f7be2700a4,41,51),(0x34ba82fe3c4d3c5cf554,41,54),(0x3697ed2e67624b75a92634,42,47),(0x1fb16daf6abb4e397fed10,42,57),(0x3514cf232011f8485ca360,42,58),(0x1c17b40727d65b456216c,43,43),(0x249fdd184c92dde57b1aea,43,44),(0xa7ae51653baedea018139,43,45),(0x3f7f52b5678b794efc9ac8,43,51),(0x10bba07582acf4576fc766,43,52),(0x9b405b189d4f992a37cad,43,54),(0x85d5dde2d7f78d59fa542e,43,62),(0x2be533c1c19698a92535adc,47,59),(0x26d140e1e210029905f8fa4,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4767

namespace W113Vega13.C08.N4768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc30721,0x1101000010021,[.raw 2 0x177fdfd 8 0x13d020127020604]⟩,⟨2,0x3ba5846,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x7ca56dc,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x516ccf8,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401350132012f06]⟩,⟨2,0x45c0861,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b0135013206]⟩,⟨2,0x4ad497a,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x8aebf5a,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x2a39cab,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e013c013106013b02]⟩,⟨2,0x79cbd2a,0x210110001110,[.raw 2 0x3dd7f57 12 0x1380201350132012d022308]⟩,⟨2,0x2e3e9e2,0x210110101100,[.raw 2 0x3dd775f 10 0x13b0135013006013202]⟩,⟨2,0xcafb6f,0x2010111101100,[.raw 2 0x3dd575f 8 0x135020604013d02]⟩,⟨2,0x4fd733c,0x112011000011,[.raw 2 0x35f5ff5 10 0x13b02013e013c013106]⟩,⟨2,0x597832f,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4768.length) := [(0xcd1d3,0,0),(0x19a7d0,0,1),(0x19a80a,0,2),(0x19aca9,0,3),(0x19b3b7,0,4),(0x19ae7d,0,5),(0x19ac7f,0,6),(0x19af4f,0,7),(0x19aba8,0,8),(0x19ab8a,0,9),(0x19abcb,0,10),(0x19af53,0,11),(0x19a902,0,12),(0xcd8e7,1,1),(0x19aa86,1,2),(0x19ac99,1,3),(0x19abdf,1,4),(0x19b067,1,5),(0x19ac9d,1,6),(0x19acff,1,7),(0x19ab1b,1,8),(0x19ab23,1,9),(0x19ab0f,1,10),(0x19ac81,1,11),(0x19ad86,1,12),(0xcd4ca,2,2),(0x19ac7f,2,3),(0x19ae53,2,4),(0x19aeba,2,5),(0x19ac83,2,6),(0x19ac55,2,7),(0x19ad17,2,8),(0x19ad12,2,9),(0x19ad0b,2,10),(0x19accf,2,11),(0x19aa68,2,12),(0xcd61e,3,3),(0x19ac8c,3,4),(0x19ac4d,3,5),(0x19ac64,3,6),(0x19ac4e,3,7),(0x19ac35,3,8),(0x19ac52,3,9),(0x19ac28,3,10),(0x19ac30,3,11),(0x19ac49,3,12),(0xcd5b6,4,4),(0x19aa3f,4,5),(0x19ac71,4,6),(0x19ac4a,4,7),(0x19abf5,4,8),(0x19ac14,4,9),(0x19ac26,4,10),(0x19a9ae,4,11),(0x19af8f,4,12),(0xcd41a,5,5),(0x19ac62,5,6),(0x19af93,5,7),(0x19ab8a,5,8),(0x19ab97,5,9),(0x19ab82,5,10),(0x19acb6,5,11),(0x19b030,5,12),(0xcd61c,6,6),(0x19ac50,6,7),(0x19ac3f,6,8),(0x19ac5b,6,9),(0x19ac4a,6,10),(0x19ac46,6,11),(0x19ac4c,6,12),(0x510070e,6,28),(0xb7e1bdb,6,31),(0x356ddcbb,6,35),(0x1383826,6,40),(0xb03f36b,6,42),(0x3a1bb820,6,45),(0x2c044ffe,6,51),(0x125b84fc,6,52),(0x375509e5,6,59),(0xcd5dd,7,7),(0x19ab87,7,8),(0x19ab88,7,9),(0x19ab84,7,10),(0x19a8f0,7,11),(0x19aaaf,7,12),(0x7a8d863c,7,53),(0xcd68d,8,8),(0x19ad24,8,9),(0x19ad04,8,10),(0x19add6,8,11),(0x19ab12,8,12),(0xcd691,9,9),(0x19ad0c,9,10),(0x19adb0,9,11),(0x19ab17,9,12),(0xcd686,10,10),(0x19add2,10,11),(0x19ab05,10,12),(0xcd5d6,11,11),(0x19abcb,11,12),(0xcd6e9,12,12),(0x3a76859c,12,47),(0x1a0e87f7,24,35),(0x189dcd31,24,49),(0x83d1bf1,24,51),(0xaefb7a9,24,54),(0xb9724c,25,43),(0x549eb54,25,51),(0x166292ac,25,54),(0xc212cf5,25,57),(0x81035f,28,36),(0xa9816a,29,36),(0xb9cc46e,29,49),(0x4cd7c64,29,54),(0x113aaf62,31,53),(0x3e85ca81,31,57),(0x27ed6bfb,32,36),(0x13dfe1ec,32,49),(0xe4ca4ea,33,36),(0x30d41c1e,34,36),(0x4c100658,35,47),(0x4e29254c,35,53),(0xe55ecf12,35,57),(0x92d32d49,35,62),(0x722a14d,36,38),(0xfc182,36,41),(0x5abcd0,36,42),(0x64aec54,36,43),(0x62d4d607,36,44),(0x7f84e9b3,36,46),(0x270b5e04,36,61),(0x950cf5fc,36,62),(0x6ded3de,38,54),(0xd292544,39,49),(0x9861b,40,43),(0x127ee2a,40,57),(0xecad4b,43,44),(0x1a7b82,43,51),(0xcc2de,43,52),(0x180e07,43,53),(0x4d33512,44,54),(0x485fca60,45,57),(0x19046fb,47,50),(0x389438e3,47,51),(0x49e96529,47,59),(0x199c84,49,56),(0x260cbe6a,49,57),(0x14e8832d,49,60),(0x363a391f,49,62),(0xe1a432,50,54),(0x458ba4d6,51,58),(0x15d65f43,52,54),(0x3e94f879,53,53),(0x389a9750,53,59),(0xae12883,54,57),(0x2ecc9f91,54,58),(0x3ebfb827,54,62),(0x4111b726,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4aece,![40,3,-2,0,-28,11,0,-37,14,14,14,-19,9]),(0x1cfea,![7,25,-6,0,-30,-40,0,34,13,13,13,8,9]),(0x5ad129,![2,1,3,0,-2,-4,0,2,0,0,0,1,2]),(0xc53b7,![20,10,28,0,-19,-40,0,19,-1,-1,-1,13,18]),(47793,![13,6,7,0,-5,11,0,-40,0,0,0,-3,33]),(0x14fe1f,![9,-40,6,0,-5,-14,0,-20,18,18,18,10,-17]),(0x72cb4,![40,19,28,0,-31,-14,0,-14,0,0,0,-7,20]),(0xb83c3,![17,-12,-15,0,31,12,0,-12,-8,-8,-8,-19,40]),(0x294a279,![0,4,3,0,0,-2,0,3,-2,-2,-2,0,2]),(10746,![3,27,0,0,-40,-9,0,-7,14,14,14,11,3]),(0x7ce97,![19,-3,7,0,4,2,0,-27,-3,-3,-3,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t4768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4768

namespace W113Vega13.C08.N4771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1156b57731805385699028,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x16eb12c65091f834bfb6e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x51621cc88c40d6d50ec7e,0x1101001010012,[.raw 2 0x177ddf7 33 0x13202193d643501e1331931642f072b012a01281927321f281928170a1602931b]⟩,⟨2,0x8f90211853fb2161b64ec,0x1101000012011,[.raw 2 0x177fdf5 10 0x1390132013106013d02]⟩,⟨2,0x2779a754dc120496edbea,0x101201010011,[.raw 2 0x377ddf5 10 0x132012d012706013502]⟩,⟨2,0xc14cfe03af3d364d5fed0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,0x1429f8d12919002b3b2ad4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013b02]⟩,⟨2,0x6cce7d3d7418a17ce86c0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xd3c791f7ee1cf10720b2e,0x1001010210011,[.raw 2 0x1f77df5 25 0xa3e0a3c14391e310a2f0129061a10193711013d0133013206]⟩,⟨2,0x580b9a6676aed78d05b06,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x13f50b1ebe121580b6ce6e,0x1001011111002,[.raw 2 0x1f7557f 14 0x13f02070401330132012f022408]⟩,⟨2,0xe63f8b2e7f6bf85c15246,0x110101011002,[.raw 2 0x35ddd7f 23 0x13d013901370135022d020b01320131012f022402230a]⟩,⟨2,0x1d0cfb1458456144fa5f42,0x110201010001,[.raw 2 0x35fddfd 14 0x13d013c012d0601320131012706]⟩,⟨2,0x73161abfd0b7d43c9fc2a,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c04013d0132013006]⟩,⟨2,0x5cd3d09495472bad03b06,0x211011000011,[.raw 2 0x3d75ff5 8 0x13b020130020c04]⟩,⟨2,0xd2843d8e5946e668f5f7a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xbd228c6774d46dff1b7da,0x1211010000011,[.raw 2 0x1d77ff5 14 0x13c013b013106013d0132013006]⟩,⟨2,0xa1dee04083b4b4bc8c00,0x100100111200,[.raw 2 0x37df57f 12 0x13002013d0132012f020c08]⟩,⟨2,0xf99804978348d7b51d31c,0x100101111200,[.raw 2 0x37dd57f 12 0x13d0132013006012f020c04]⟩,⟨2,0xc1958d70c660b5352bf18,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013d0132012f06]⟩,⟨2,0x2e98a920c6d59d0b39f8c,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x9eb6aed1a6df5228bb2c,0x1102100111000,[.raw 2 0x17df57f 14 0x13c0131012c06013d0132012f06]⟩,⟨2,0x15d41d58dd2cd285005656,0x110100000112,[.raw 2 0x35dffd7 14 0x1330132012f022408013f020704]⟩,⟨2,0x4e7e371615dc88fdeb9a0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xf017523d1f6e877410a6,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0x2a6da9b36582c59f509fdc,0x110110002110,[.raw 2 0x35d7fd7 6 0x13802013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4771.length) := [(0x2c59da0dd9f6fbc919830a,13,54),(0x1bea77a10fd7d9e33e8258,14,24),(0x147ec5a5f012d8798d30,14,43),(0x6327336e8a5bf63d5fef42,14,47),(0x1fb36e98f16926c46e85d2,14,54),(0x19cfe50ea5cf9ec137d644,16,57),(0x482295698ae2d34f34ed20,16,60),(0x173281938626428509d10c,17,36),(0x3f9fa119845920203970d0,17,50),(0x2dae514468b2ff024bdc62,17,62),(0xbd2c275ac5136797f4dd08,20,49),(0x37b7420f23158483c7c876,21,47),(0x2cb5863ad85a4f8fb1dd5c,22,60),(0x86de8cc296b219a4915ef4,24,35),(0x47127e33f5754af3d8d830,24,51),(0x2946acebb1b01616fb2b6a,24,59),(0x7c64df44d24e90cf45c,24,60),(0x2c4b07f66d063b61bb33e0,24,63),(0x7316a28b79291c405f0404,25,35),(0x47bd2d12e9139995a8c3d2,25,51),(0x7abc7f634941cc0e145864,25,54),(0x4c1115bfecd926438055b8,26,60),(0x29dac38b908e5cbc81e3b4,26,63),(0x68c81dc5b3c493bf0c38b8,29,45),(0x17104a96b96cf9fdc0762a,29,47),(0x8d9ef583297c4e1fbfaf0,29,50),(0x1f17e35071f91d9c342080,30,54),(0x16027ffe4d03956060cd90,30,61),(0xee05b0b8845ddbf79e648,31,32),(0x10f45addb97640b3ed3ba,31,43),(0x1e714af2adc494cd39ce10,31,47),(0xb54a9e9eb181590a7b470,31,52),(0x2bfb0691fe6710e6550e08,31,54),(0x127115d4ee9f1cd5a94410,31,56),(0x465108f051bea65293b040,31,57),(0x5d1876fe5887c67b6c545a,32,51),(0x7edc8aaaa406d2295deec2,33,50),(0x7dd010566727693aa291bc,33,51),(0x2eea74acd5f437bc66b766,36,38),(0x159ed3bbd5c8e1eae022a8,36,42),(0x1bf402321e7a7fc0d125a0,36,43),(0x4d1fc8a3c9260ff35bab0,38,45),(0xc936122212821780a81a,38,49),(0x2b034a72f801a3ce9deb1,38,54),(0x1c659d399a901cad10372,38,59),(0x13f2842d8e06a5a8a9198e,38,63),(0x387e371d6b7dd9e7a5cd,40,43),(0x678d7178612b1c4520293,40,47),(0x950807f4c9539472d8fa5,40,57),(0x35e54f8e014af328767b8,40,61),(0xa02b16277f8f4fd012e0c,40,63),(0x1b7d8e3b2169f91e9ce7d,41,47),(0x295f82744244d0043a513,41,49),(0x517d10169de688f527199,41,63),(0xad29406eff9d1e4e6b3c5,42,47),(0x59c860c00fc242a8d9d41,42,50),(0xd5ffc76c35924fbd7989a,42,58),(0x8e13811d9b9b3521f07a8,42,61),(0xb2dcac7315d2a70481f,43,43),(0x4d0c2cf55eca894821496,43,45),(0xc6fc3c983974860e78bc4,43,49),(0x4a5980b654c32d3360cfe,43,50),(0x721662ce0a5f87be87aff,43,60),(0x10afb5b7f12a40b8015f6c,43,63),(0x1c99e5739dac66369d4bd,45,45),(0xb03baac165162b63f9684,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4771

namespace W113Vega13.C08.N4773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x7abb695ed3c68dcc116a9c4,0x110101001120,[.raw 2 0x35ddf5f 21 0x140020a3e0a3c14391e310a2f0129061a10193711]⟩,⟨2,0x557e934229bc353e27839ee,0x110201001110,[.raw 2 0x35fdf57 11 0x140021931012b01291907]⟩,⟨2,0xf1d6710f22efaeea731b14e,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8c430d97097322f4aa2c7a6,0x110210001110,[.raw 2 0x35f7f57 37 0x1380201e640733c0182356e34733301d73101872d052b018e19041506140412041101871b]⟩,⟨2,0x1c7ef5e3095da2c98cd060a,0x1110100001120,[.raw 2 0x15dff5f 34 0x140013c01310604f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0x7e76a76f77f0783f47c4018,0x1001010110021,[.raw 2 0x1f775fd 21 0xa3e0a3c14391e310a2f0129061a10193711014002]⟩,⟨2,0x596c14a702b2cfdd2a29cd0,0x1001010110201,[.raw 2 0x1f775fd 26 0x1963e0196310d2b012a07260a1a3c193c163c0e02c513014002]⟩,⟨2,0xc1cb398b40da7bf0246736a,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b013a013106]⟩,⟨2,0x9b7ca86934fcc8c2863e95a,0x110110000120,[.raw 2 0x35d7fdf 31 0x13f025f40143c193919372d342d336e31022b3a190216021402120211371b]⟩,⟨2,0xd5d70b93cb68a1e83db77e4,0x1110100001210,[.raw 2 0x15dff77 36 0x140013c013106643e6e3d0f3b64364b31232f0a2d062b0326142322191a15180e01a01b]⟩,⟨2,0x9ce0a161ebd59c0ced5f36,0x100100210100,[.raw 2 0x37dfddf 23 0x13e020a40053b05390a35053405310619021602120a13]⟩,⟨2,0xe625043286669467dbf7e20,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x7a2df2b34c8bbff6f1ad146,0x1002100111100,[.raw 2 0x1fdf55f 25 0x2840143c143414332831012b10190818021402111915013b02]⟩,⟨2,0x70a41b29b850bf902de0cc4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,0x1aff243ee389f753a575e92,0x101001210001,[.raw 2 0x377ddfd 21 0x12d02230419401e35012b02210c190c140c103c0f]⟩,⟨2,0xbea1e2afe114c6945a18d0,0x120101011001,[.raw 2 0x37ddd7d 32 0x1940012b012819070f40053f0a3c05350a3405330f31052f0a23081902180a17]⟩,⟨2,0x4615ad8ba69345466538d00,0x120101010001,[.raw 2 0x37dddfd 31 0x1340224044640233c23390a350a345031232f022646231c1906160a145519]⟩,⟨2,0x1e4f009fb800df48367c67c,0x110101010002,[.raw 2 0x35dddff 33 0x1340224041940053e0a3c0f390a331e3250310a2f012b32230c1f10190a163c1b]⟩,⟨2,0x2732f5fa910295f6b38c816,0x110101020001,[.raw 2 0x35ddffd 31 0x1340224045f401e3f41391e320126018223161a261942180c140e0e019b17]⟩,⟨2,0x8aeaaee4da528c59f21ac16,0x110201010001,[.raw 2 0x35fddfd 23 0x1340224040a40053f05391431021a0419021402131411]⟩,⟨2,0x1dae4b7adfe490ab5de2492,0x10211000111,[.raw 2 0x3df5fd5 37 0x5f40373d2335642f282d022b01dc24021d2419021802170215160e019b1b013c0131012c06]⟩,⟨2,0xd6be9ecde7d4b6f250c8808,0x100200110100,[.raw 2 0x37ff5df 27 0x13e0214400a3c053b05390a3505340f31052f052d061904170a17]⟩,⟨2,0xa146db6bc6e1e493940dfe,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013a0131012d022308]⟩,⟨2,0x1c8f3a56b91479c6dd4de18,0x2101111100,[.raw 2 0x3fdd55f 33 0x5540283423333231052f052c022b042022190e18021402113219013c013b013106]⟩,⟨2,0x33acb3bafa1adcf2ab48f6,0x10111001112,[.raw 2 0x3dd5f57 31 0x5040053d2335232f022b121f101910170414020e5515013c0131012d022308]⟩,⟨2,0x42bb66ed5a8470ffbbad2c,0x1101000111002,[.raw 2 0x177f57f 46 0x1939193332323231012b01283223320f5f40373d2335642f282d022b01dc24021d2419021802170215160e019b1b]⟩,⟨2,0x41d0b1ee24e777ba0fed5f8,0x110200101100,[.raw 2 0x35ff75f 25 0x133020a40053c0531052f052d0a24041902180217020d0a15]⟩,⟨2,0x7809e987239a107e7c9054,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x43daf3fdeea84316b7eacdc,0x100101210001,[.raw 2 0x37dddfd 33 0x12d02240223064640233c23390a350a345031232f022646231c1906160a145519]⟩,⟨2,0x2ec1621b2b5e8bdb737b3a,0x10111000112,[.raw 2 0x3dd5fd7 46 0x5f40373d2335642f282d022b01dc24021d2419021802170215160e019b1b1939193332323231012b01283223320f]⟩,⟨2,0x3ef8bf3375981363f590d2c,0x21010000111,[.raw 2 0x3f77fd5 10 0x12f02013a0135012c06]⟩,⟨2,0x261fd1326a9542158493e52,0x11010000112,[.raw 2 0x3d77fd7 26 0x12f02323d1937193632337d324b31022b022801c82464236415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4773.length) := [(0xeebcacce10ccb1d3692ad08,13,14),(0x760cfb7f33c48b21c944d9c,14,14),(0x181175bf05db5d6f118d744,14,43),(0x1b77d87e4e1dcdb2b1ba806,14,57),(0xac9a83f5832bf0b305970e,15,43),(0x164ec5930763e8119eaef18,16,16),(0x3a01fc3af8ed07131146a8,17,17),(0x91923f991d3b062d3413080,17,18),(0x2d115489f60083a031aaa9c,17,19),(0x42b529328968652b34af726,18,43),(0x61da8b214522b69ba293054,19,62),(0x643eb45684b823d6aa6a4c,20,43),(0x13f0b192811df82d83650,21,22),(0xc1c1341aeb0b089e61edd34,21,24),(0xbfaaa4d0898397bf7e30eb8,22,22),(0x486921d9f759ed03a16fc1c,22,24),(0x107fc6e03001966e571496e,22,43),(0x4a0315598a3fdb9397d69ac,22,53),(0x3077bdac28e85b7cf194cb8,23,38),(0x130c4be16edc516bfa86a70,23,40),(0x1fc30317c21190bd701caa4,24,42),(0x1effb6de860696b54b4c5298,25,25),(0x2073887a94ed50906c10e76,25,38),(0x4b6049995d4df05edfc2ac,25,40),(0x43a0c05796c035c7f42b4b8,29,31),(0x749c00a28aaa6ed7ff0cdee,29,45),(0x8e7acd6f2ed42defc011e32,29,59),(0x1ecccac93d23baeb165ec30,30,32),(0x919efe3d0fe50d01794b6ac,31,31),(0x34f0db72443ac902955fde,31,52),(0x247b63f627c1176584c44e04,31,57),(0x1bf119d1f23f4d3cf17490,33,43),(0xa53a706b92b3cc11fd59078,33,51),(0x2386b599ba3855ef3aa506c,33,62),(0x17a55f2bcb82f0ea632c734,35,41),(0x4773fc33964f944ed7d378a,36,38),(0xc4cf6cfd8b57ac13f493da,38,39),(0x1669f5028561209f99a702,38,43),(0x2897daed7895a151f284eaa,38,45),(0xfc5d8b3c24f15343b1ea30f,38,49),(0x373f5c0b515f5dd5d66e9bd,38,51),(0xbcd72184f107aebf301f88e,38,57),(0x8520a9a1c555268e6316ae8,38,64),(0x390cd7535d6b5aa9d698e3,40,43),(0x225eaf238a287120f634a29,40,47),(0x1f622c9142b62f50ab61c2a,40,52),(0x1a8c7f6cd1cb81f0b957524,40,61),(0x52fd0dc326ed958e128e1aa,40,64),(0x13285f364db766b09d58ec3,41,49),(0x719b1a356d063f8db7a5aab,41,52),(0xb724de8511cec34aa3ad80,41,61),(0x2e0458f0874625d49718107,41,62),(0x2e06973589e82804c039f39,42,47),(0x144272eca9aef26e714e5ad,42,53),(0x71cd8ef3798f7ee9d60e6a,42,57),(0x625a8b4558f6ad794b4c2da,42,61),(0x87457d5b0fd9e1d25a16718,42,64),(0x181ca14975af7c509e22b1,43,43),(0x363b0b07537918edcf2e56,43,55)]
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
theorem conclusion : AffineWireTree.Solves t4773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4773

namespace W113Vega13.C08.N4774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xa408cdeb92c7816be493c,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f0224080240023d0137013601320131020d]⟩,⟨2,0x264e674780b2713031ca20,0x110100001112,[.raw 2 0x35dff57 23 0x1370136023301320131022f0424020f0140013d013206]⟩,⟨2,0x181560b184ae7482c2f38,0x110101000112,[.raw 2 0x35ddfd7 16 0x13d01330232012f02240a0140020304]⟩,⟨2,0x5521ff707f63559e3ba48,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x63edec6ef528f21ca9f4,0x1101020010011,[.raw 2 0x177fdf5 10 0x1400138013206013d02]⟩,⟨2,0x447dfbf1b383e7484497e4,0x1101001010012,[.raw 2 0x177ddf7 31 0x132021940193d643501e133642f062b012a1927321f1e1932170a16029319]⟩,⟨2,0xbf944cb82a2da22de9fcc,0x121000010011,[.raw 2 0x377fdf5 14 0x13c012f012c06013d013a013106]⟩,⟨2,0x1436ba7991e3dc0eee1e32,0x110101011002,[.raw 2 0x35ddd7f 23 0x13d013901370135022d020b01320131012f022402230a]⟩,⟨2,0x32799ca85476bbb3960322,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x22c043d2c2494c19689182,0x100100111200,[.raw 2 0x37df57f 14 0x13002013d013a01320131012f0a]⟩,⟨2,0x65f9b4142c26b5d30312,0x100101111200,[.raw 2 0x37dd57f 14 0x13d0132013006013a0131012f06]⟩,⟨2,0xb89435a3484d9f6e9da8e,0x1100101111200,[.raw 2 0x17dd57f 14 0x13d013a0132013101300a012f02]⟩,⟨2,0x291bd961d370a909a6dcec,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131013006013b02]⟩,⟨2,0xed0005eec5507d421b79e,0x1001010110002,[.raw 2 0x1f775ff 21 0x14002023d01370136023303320131022f04240211]⟩,⟨2,0x15902b4b9f184c265e8648,0x1001010111002,[.raw 2 0x1f7757f 16 0x140020304013d01330232012f02240a]⟩,⟨2,0x21022d8d3bf6dfd176a86,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013a0131012f06]⟩,⟨2,0x3c980d4acd6ff22a98b3a,0x12110101100,[.raw 2 0x3dd775f 32 0x14400a3f4b3d143919342d332d31552f322c0128041d0e18181401aa1b013202]⟩,⟨2,0x958f55a6e27f26985d790,0x201001011011,[.raw 2 0x3f7dd75 14 0x13602013e013b013a013501310a]⟩,⟨2,0x177986e70dc8d8d2add786,0x1211010000011,[.raw 2 0x1d77ff5 14 0x13c013b013106013d0132013006]⟩,⟨2,0x1b233b3fffbf59bb925fda,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f02013a0131012c06]⟩,⟨2,0x115aac3d3700e1645721a,0x12011000111,[.raw 2 0x3df5fd5 14 0x13d0132012f06013c0131012c06]⟩,⟨2,0x2d7228e49726408602ee38,0x110120001110,[.raw 2 0x35dff57 10 0x138020140013d013206]⟩,⟨2,0x312594982a4b518df85a2,0x11010000112,[.raw 2 0x3d77fd7 26 0x12f02323d1937193632337d324b31022b022801c82464236415]⟩,⟨2,0x7c5e34596b11ce89bb57a,0x210111000110,[.raw 2 0x3dd5fd7 21 0x13f013d013206024001370136023301320131020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4774.length) := [(0x4c3b1c6415eb71662584de,13,49),(0xcd31a73ea6ddc4de490d6,13,54),(0x72c50924469967dfab16c,14,20),(0x8d1b281c5d6ab8b6b1fd4,14,29),(0x5fd272ca0d1664c708b704,14,47),(0x23213ab7c87aaffd7690ae,14,56),(0x33d38e7f44d5b2441e53e0,15,57),(0x536b09711c3a6bc2cd9d54,16,60),(0x38587e0c124120da34e20c,17,36),(0x1325db28e065c911142cbc,18,24),(0x44943f53ff0aaf2e515358,18,60),(0x10b5ca2c581d58fc498f90,20,21),(0x8403b894af6e8fbd8ac36c,20,49),(0x2c88d3ea2505a818f7a4a0,20,51),(0x304be914edb760c8cd2d6c,21,47),(0x1d962689e2a490bbf31f88,22,53),(0xaeb13aa472d8e977da6d8,24,35),(0xd6f43127bee2aca6abedd4,24,51),(0x16f5518bff6f472d97828c,25,25),(0x23798ab7020c9e389a9660,25,32),(0xc8c68ae31e455ba7738750,25,35),(0x5b297b165e901ed54ecff2,25,52),(0x17be3d0251b865c6717a82,26,58),(0x14a9df2b1af5e46cf08f0,26,60),(0x8f66d32de25ca846bd8d62,29,45),(0x2856403d4f2aaf0125a744,29,47),(0x8eaea1ddc03c04af6b748,30,32),(0x2f46c21149e2822eab7a18,30,54),(0xa91f77e8da3a24517eaa0,30,57),(0x3a89caf1e0001c02452a20,30,62),(0x2a41aecb8aab9ecf94bf30,31,33),(0x1045eaa2fa31cc245a1842,31,45),(0x11c0742450602cb5874856,31,50),(0x409270c8a273d45c212b60,31,52),(0x3ce4640049f76fb93e2548,31,54),(0x7210ce0c3fc52ebb7537ac,31,56),(0xb531ea5f22ea71f8b7a4,31,58),(0x503947f3835c16f90650f4,31,63),(0xc2aca12be59f3122dadc6,33,50),(0x16a71161ea763e924c2f2ca,33,51),(0xe19a14bca86eda94671a,35,38),(0x2c5dc47a0a098f24a092d8,36,38),(0x318dfd8d9e102f9aee058,36,43),(0x125aac860aee0d686789c9,38,49),(0xf9325088543d1857dee3a,38,54),(0xa3c81d80cec69e0ed4ef3,38,57),(0x495e231df38fd37193f16,38,61),(0x64e2437a76bf38b54df4,40,43),(0x1e6bac455526d913ea572,40,49),(0xcc12e1029aaf19ec0ca9,40,52),(0x136519f0fd67da7cd22f2d,40,57),(0x1854be2cf72afd9de2db72,40,61),(0xc0bbe9154976c37cd73c7,41,49),(0x65053ef2bf4d50e99db88,41,54),(0x546dc398c851917eb0098,42,47),(0x4832877331607de473b86,42,57),(0x91da94b4753e5ec042977,42,58),(0x1145e8063f7c1e48643ac7,42,60),(0x20f8a654877efb7373bb92,42,61),(0x53863804634903c65444d,42,63),(0x3dfdad1b71a668ffb441,43,43),(0x7e7352c74bcc2f0a18657,43,49),(0x881a6d9b6ecc710f03a4,43,53),(0x1295a1fc8e21b73682db2c,43,55),(0x44346b28fbd5d12b6b37a,43,64),(0x6acbac70d8d2da1e040059,45,45),(0x5afff8979affc1acf903a,52,59),(0x5b5a63b0dd36de6f4a2339,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4774

namespace W113Vega13.C08.N4775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x392c73bff911c6c47b75b16,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x3b227c88778e908eddcf480,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x8995b48b5eeab11e8b454a8,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b0135013206]⟩,⟨2,0x169c9b13368cddd0418a2b4,0x211011000011,[.raw 2 0x3d75ff5 10 0x13b0201350132013006]⟩,⟨2,0x10506f24c958694f41ae744,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b0135013206013002]⟩,⟨2,0x59b3aff8a14935475626b4c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0xc8da009aa42f09700d22f4,0x1011010000211,[.raw 2 0x1d77ff5 14 0x1350132012f06013d0132013006]⟩,⟨2,0x4062339b35aff1840544f6c,0x100101111200,[.raw 2 0x37dd57f 14 0x13d013201300601350132012f06]⟩,⟨2,0x14471990b8e601c28778a60,0x1101000210001,[.raw 2 0x177fdfd 16 0x13c0131012d022308013d0132012706]⟩,⟨2,0x2eec769289275718e9a7462,0x1001010210011,[.raw 2 0x1f77df5 43 0x1963c01963b01963901963101962f062b012902ac220a1a01f01978183c133c1006871b013d0133013206]⟩,⟨2,0x1d688384118faa44f48662,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x4ec2a6e8dd9096209bc948,0x1021011010011,[.raw 2 0x1f75df5 21 0x53e053d0a3a052f021d02190418020d0f11013302]⟩,⟨2,0x3cc8684ae420eddaae4f9f0,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x2d2d2da7f57cc6cd62c5fba,0x210110001110,[.raw 2 0x3dd7f57 12 0x1380201350132012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4775.length) := [(0xfcb726e2448afda7a743d8,14,14),(0xc4170f1f1bd4262f1b74b66,14,56),(0x30d56411b3eda932d1ef40a,14,60),(0x94b9ba302fd3da016e1de26,14,62),(0x99271890919163c159ee6,16,43),(0x280c53e60fc3f32a0bed516,16,60),(0x28785ea5f142ee795f5b66c,17,25),(0xc0258abf9aa95440a050e84,17,50),(0x13b4d0be47573bffc699caa8,19,36),(0x8ce9a13ef3fb9186df48ce,19,43),(0x2190290abb0642d9463a7b0,19,50),(0xbadb0786273d91bf2f59264,20,25),(0x4b6076cc9fe7612ed826ab4,20,36),(0x1c601cb244fc1e64eb30e0e4,20,49),(0x1fe973fef29a9df60bda3bf0,20,51),(0x17ff77629423ec02fb6c37f0,20,62),(0x790d0bf7d6687928bb24952,21,47),(0xc8df6d3bd03a94e2d5caf4,22,43),(0x6eeeeb9cd0686a06672e7ec,22,60),(0xb63fdba1b7db3e5ad6a71e,22,62),(0x132d9f5adb17821b1d50748,23,54),(0x14de36a8b7c46c42922f0,24,31),(0x106d95f438aa70249ea7f530,24,35),(0x1ec8075fded4340bead28e,24,40),(0xe4ca696de8907f3d3e6b4c2,24,49),(0x8ad2d93293ee759e63e9616,24,51),(0x7fac9a71f10ba4b569904b8,24,59),(0xa56515c3f5e0d3925375e8,25,29),(0x6e12921be90a7405e5aa22c,25,32),(0x119cefaa70fe049e28d480,25,43),(0xc0051c112caea0634c1d876,25,44),(0x45c3c000af8b7bb397d3b0,25,51),(0xa8ca41748cb2bf81e8af00e,25,54),(0x125083137303ba4cb3d89ae4,26,36),(0xf54188d0787269d03a6622,26,50),(0x1fa06d6c97cf4cddf9f080,26,62),(0xbd6d319b7fd4d1bdf1a8a20,27,62),(0xcf4cfc59351905a25d57204,28,36),(0x36a9d8a7ba06e01d741ce88,29,45),(0x1c595a35cb1193eb3ec8db2,29,54),(0xed980ca4255dee636ec6b4,30,54),(0x68b7bead4851f898415b24a,31,56),(0x55d7301eec66c63dccaa68c,31,57),(0x39d720005244b8ea91fde7e,32,45),(0x1a579cd3cf8cc91ae39f0488,32,51),(0x8795fd075748e68a85519b0,32,61),(0x5592d54464bb7f3f46cf324,33,49),(0xaf32ce99aef5cba0875135a,33,50),(0x2b3ba70ac48f530f6750600,33,51),(0x47dd272cd0ddd37c6be7c9c,36,38),(0x16cfd608019fcabdf6657ae,36,41),(0x175965ff1cdf9e6a8440fc4,36,42),(0x13d99dfe9de83a10e50aede,38,45),(0x225a4c864b4560bda195a2,38,49),(0x17ed8f731f4e402e05d9e4d,38,62),(0x1f14a9c09a68e01eec5c25,40,43),(0x1f674b81b9e40687c0578a6,40,54),(0x93b5b53cd211b9438ff44b,40,56),(0x341db96474beb3921a967,40,57),(0x1817e07748a0ea797b3f02,40,61),(0x324c0e930654005079fbd,41,43),(0xb1055454b15aae2887d5a6,41,62),(0x2834694c81df50e9a526d,42,43),(0x162c2fb05577afdcdc8e0dc,42,47),(0x29dc2cc78ac2ad6053ad04,42,50),(0x200e83962dea7b3e1b1934,42,62),(0xe4c8e3cffccf9d328243,43,43),(0x40a37e34e564951b3d8dc6,43,51),(0x13795d3af7c025971840086,43,53),(0xea26ade591d69c3ad3b7ae,43,60),(0x196b4c62ec74121976b010e,43,62),(0x89ecc6cba13fa561ea43e55,44,54),(0xb2910b86703a067cdb0756,45,45),(0x1994b526d992b22aaf0a5f73,49,58),(0x21ec4249f3b06c323b5a0c9,52,61),(0x55092572afd5d3ed92e7f5c,54,54),(0x1548aef89b74a2752229924,56,56),(0xa5f17b988d829bfb4c2b4d6,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4775

namespace W113Vega13.C08.N4779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x376d3ebef186ead3b4f261a,0x1101000010012,[.raw 2 0x177fdf7 37 0x13e0202c53f05a33c193502f7331d2b0e2802de27058a24142001aa1f1e1702ac1508e519]⟩,⟨2,0xee807d46533b6a890abeb8,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020135012f012c06]⟩,⟨2,0x17abfee58d584b4b219af7a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x2103fd24e53fcad25eb812,0x110101011002,[.raw 2 0x35ddd7f 45 0x7b63f05a33c01e13901fa3801fa33132b09280784240a200a1f02a21d14170baa1901320131012f022402230a]⟩,⟨2,0x3c6ee6dcf3351a4e1a04852,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,0xa3e5efc6aee8ebf80d69ea,0x1001010111002,[.raw 2 0x1f7757f 41 0x1963f01963b02ac3904d8310c2b072802ac230a1a78193c1804f115013c013a01330132012f02240c]⟩,⟨2,0x14f7cc423be50bd6d6b76c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013b02]⟩,⟨2,0xc01203cd88f1e50274c29a,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c013a012f020c08]⟩,⟨2,0x770aefef7ac564bec597826,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x143ce1df0abd02d0937c3cc,0x100101111200,[.raw 2 0x37dd57f 12 0x13c013a013006012f020c04]⟩,⟨2,0x209f97e30fd47ba4e415b84,0x110100000112,[.raw 2 0x35dffd7 38 0x1330132012f022408058a3f04f13c193b32396431022b1628322301d21a028e190a1809e217]⟩,⟨2,0x20c0757036e43a562086348,0x110101000112,[.raw 2 0x35ddfd7 41 0x13c013a01330132012f02240c01963f01963b02ac3904d8310c2b072802ac230a1a78193c1804f115]⟩,⟨2,0x7cc811ef4081bf440229f0,0x1101000210001,[.raw 2 0x177fdfd 16 0x13e0135012d022308013c013a012706]⟩,⟨2,0x18dc357724bd1ba6d90287c,0x1100101011002,[.raw 2 0x17ddd7f 33 0x13f013e013c02240846334b3001dc2f022a022914200a1e0a1c3a19281601f515]⟩,⟨2,0xb92c35c742809c1a992580,0x1211010000011,[.raw 2 0x1d77ff5 14 0x13e013b013506013c013a013006]⟩,⟨2,0x364bc621a64765521ebebb8,0x1001010210011,[.raw 2 0x1f77df5 38 0x1963e01963901963101962f062b0b2902ac22321a01f0193c183c1006eb17013c013a013306]⟩,⟨2,0x26881496ac37b48ab772a04,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c04013c013a013006]⟩,⟨2,0x9c82d3c0da71295f01ba7a,0x1101001011002,[.raw 2 0x177dd7f 15 0x13f013e013c06012b012a19271907]⟩,⟨2,0x1075b18e0d6653c477da44e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1b366a2f69249f08a6a726c,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1ced39bc4b7cfb2dc313682,0x1110100201100,[.raw 2 0x15dff5f 32 0x133020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0x905ea9beaf841f9932f3ea,0x1010210101100,[.raw 2 0x1df775f 21 0x135020a3e0a3c053205300a24021f061d02191411]⟩,⟨2,0xa51db5c0218682e9f92ebc,0x111021000011,[.raw 2 0x357dff5 6 0x13b02013d02]⟩,⟨2,0xeecde5011c1c7175a85670,0x11010000112,[.raw 2 0x3d77fd7 27 0x12f02143f0a33053205310f302824041f0a1902150c1202102d17]⟩,⟨2,0x13a6929cb165d2b359c9b00,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13d02013b02]⟩,⟨2,0x1df0fb444319221e4d9382c,0x210110001110,[.raw 2 0x3dd7f57 27 0x138024b3f323e01c83319314b2d012b0126641914111e0e01af15]⟩,⟨2,0xd10fe609d38aa878013ce,0x210111001110,[.raw 2 0x3dd5f57 16 0x13c013a013806013e0135012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4779.length) := [(0x35cddc817fa80556a0af03e,13,62),(0x175201bfcb86b782e5f5b6c,14,14),(0xbd5bd724e4d138ab7793158,14,47),(0x4f86e0598bdbbf219570614,14,56),(0x40de7bc2559bd57576e1432,15,57),(0x2621783a18b7b5662ac9ada,15,63),(0x2dc4008998c967515bd24d2,16,56),(0x27a1795403e79ebd44a21bc,16,57),(0x52b5dfbebcc7b4e562c7358,17,50),(0x2f2a56aae5ab2a81603f2ee,18,50),(0x380909685de3d56d099098,20,20),(0x8e848842f47dda0309c3dac,20,49),(0x393184a5100c47269ec710c,21,47),(0x124c1c70861f361cb9aa52,24,42),(0x43c51b088a017aed4a64e3c,25,25),(0x24822a853e768156fb0d35c,25,26),(0xce27e270c57d70f646689e,25,40),(0x47798c8e84c1a245e308a,25,43),(0x5dcbba4c369ac642b7e710,25,54),(0x2e5a0fabbc537477d85b9d8,26,62),(0x36cd934cb2481189202123e,26,63),(0x3239c1700ead0321cc67eb8,28,36),(0x730fc963cdea37112910340,29,45),(0x29f29e762cfeeb243d66752,29,60),(0xe07aed96f9737a5cd98a7c,30,30),(0x87e9868fba2746eb073a3fc,30,48),(0x63a615be520b38459bbc45e,31,54),(0x743f885a937353281be4802,31,56),(0x78db4c3b99894a1861e7780,31,63),(0x1a4c61723f9846477f73ff4,32,36),(0x95815bc2f73a9a1bb546a2,32,42),(0x4cf0b68eb7379227692521c,32,51),(0x14b4e85ce1105064a350f16,33,45),(0x27cf80ec3a0b76eb576a01e,33,63),(0x13851a29e265430600252b6,35,38),(0x7faf99619019dc5bf9ac9a8,36,38),(0x51d9c6a8cb4ebd0ac60cce,36,40),(0x21c66605a23f5179f8fd770,36,41),(0x54d4aeae0e421411c2b7dc2,36,42),(0x2f2e4188ec575413e4a217c,36,43),(0x22788765d5b49d9c21ae51b,38,51),(0x4334d3bee2fce33671869b9,38,60),(0x2551d6596c606696b6e8e3c,38,62),(0x150bb67faa99f90c0003caf,38,63),(0x22cb32de6f0f05602748bd4,40,47),(0x533be674396f8961e62bf2,40,56),(0xe278bc8b1ec25782996c28,40,57),(0x89f9af8ef1894e9bce906,40,58),(0x1fea2d311ced14cb6a5345a,40,63),(0x125fc5a6f63df3edcdd2f2a,41,51),(0x3bab818a1d041f859d04fcd,41,60),(0x1d2f2307e4e39ee82eb1ad1,41,62),(0x16bca0a76f26db9e5d0d26d,41,63),(0x28f2329eba463ba8e204c32,42,47),(0x212269c8ee37e1a9e07762,42,56),(0xada263163114c5b808b587,42,57),(0x19f70cd04630f6591687c6f,42,58),(0xa1abd9721f9e7d3d4c2e0,43,43),(0x677231d31f708965d363f7,43,45),(0x56d641fd666b0c962236c6,43,48),(0x20345fcaa28f653bc09893d,43,51),(0xd144fd987795f7d04b1c16,43,54),(0x122dcd7b525ecbc0b2a906,43,57),(0x57a7580b5db125e3cd99be,43,62),(0x57eb4e0ad91a0252c8abf2,43,63)]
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
theorem conclusion : AffineWireTree.Solves t4779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4779

namespace W113Vega13.C08.N4781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x3dc1dd6e6d069b86cfe938,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x55d3861028b638214e6900,0x1201000010011,[.raw 2 0x1f7fdf5 38 0x13e0203904002c53c02c53502c533172b0a2a0a28212603f42301c81f02ca1e0182110dbd19]⟩,⟨2,0xbfaaec78cda17e373641c,0x1110001020011,[.raw 2 0x15fdff5 28 0x13a0201e13f643c64397d367d2f0e2b0926641e321c01f01805bc15]⟩,⟨2,0x9e03bc7c0f93f0da20a8e8,0x1101000010012,[.raw 2 0x177fdf7 30 0x13e025040553c5a355a33042b05271e2106200c1f021c28172a1501c819]⟩,⟨2,0xa993e446424f08eb0fb548,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x3043155e7e070bf3332762,0x1101001010012,[.raw 2 0x177ddf7 34 0x1320201c84002c53c02c53503a933272b092a05287d275a1f28175a16501406eb19]⟩,⟨2,0x10a40d97288a15356a9bd0,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x21606a26ee9a6283c8506,0x1210010000111,[.raw 2 0x1df7fd5 12 0x140013e0135020208012c02]⟩,⟨2,0x3ef24c9e533c68830c7488,0x210010000111,[.raw 2 0x3df7fd5 21 0x240013e01350130012f0202020d013a0131012c06]⟩,⟨2,0x272dcf134c926caeb80764,0x110100001112,[.raw 2 0x35dff57 41 0x1370136023301320131022f0424020f0196407d357d34019631072b0128012678190a153c1102c515]⟩,⟨2,0x28a59b3735036069addf66,0x1011010000211,[.raw 2 0x1d77ff5 14 0x13a0131012f06013c013a013006]⟩,⟨2,0xf2ece99231ebf702dc7d0,0x110101000112,[.raw 2 0x35ddfd7 49 0x13c013a01330132012f02240c03c240193e0aad3903a937323602f734189c31392b15281526078423049c191e1612951b]⟩,⟨2,0x130c34414d172ea7583aa8,0x110100000112,[.raw 2 0x35dffd7 45 0x1330132012f02240801964002c53c03db3719367d3404d831132b0728072602ac2301b4190a1601c80306871b]⟩,⟨2,0x4112bbdab988ebdf1965d4,0x200100111100,[.raw 2 0x3fdf55f 21 0x130022340053a05341e320a3101280c140a0e3c11]⟩,⟨2,0x727c0fa12f144dc324f18c,0x1101000210001,[.raw 2 0x177fdfd 44 0x2ac4005bc3e02ac3502ac34058a3302c5310f2b022a02280126642301fa1901821105d51b013c013a012706]⟩,⟨2,0x486cc9c8dd44a0f7521cda,0x11010000112,[.raw 2 0x3d77fd7 32 0x12f024b400a3d4b374131032b02ac24019623021f021544121e11021001f019]⟩,⟨2,0x2b361c81b4a4e84d5132f2,0x1011010000112,[.raw 2 0x1d77fd7 36 0x13a0131012f063c403c3c1439143714363c332830032b78240820061e18192e1201af1b]⟩,⟨2,0xd9a0639c36120c0b185e0,0x1011010001112,[.raw 2 0x1d77f57 36 0x1370131012f06019640029333193001962d062b012a02ac240a2078190a12321102c517]⟩,⟨2,0x85e79938403d5c2ae82e,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x16a8653e152b2756a8122,0x210010001011,[.raw 2 0x3df7f75 40 0x14001390131064b4001fa3f193e01c83a0196354b34192d062b032a03260a1901b4110a0e02de1b]⟩,⟨2,0x139e3a613d3b8ffe7e2b20,0x110021000011,[.raw 2 0x35fdff5 26 0x14002012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xbd8e8278a1b93a0bc00c,0x1021110001,[.raw 2 0x3f7d5fd 33 0x7d40193f01963c7d346433072b0128012632236419281802ac17013a0138013106]⟩,⟨2,0x33c6b842675a5dc8208f0,0x1001020110001,[.raw 2 0x1f7f5fd 40 0x1964001af3e0196357d3401af3301af31192f082b01280226018c19321802de19013c013a013806]⟩,⟨2,0x5d7f6c8184d74588563610,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c023a0131012f08]⟩,⟨2,0x2fa41de50639da85adbfe4,0x100101111200,[.raw 2 0x37dd57f 14 0x13c013a013006013a0131012f06]⟩,⟨2,0x1d1de4e55ab782515fa362,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x12d0a51a350b25a5ba9598,0x1010110102100,[.raw 2 0x1dd77df 6 0x13502013602]⟩,⟨2,0x460f03430ce1313ad5fb34,0x100100011012,[.raw 2 0x37dfd77 41 0x13e013c013902240801fa40193c02933501fa34193301fa310d2b0228012601fa156e11140e04f119]⟩,⟨2,0xc615ea7d3e68622fdcacfe,0x110011000012,[.raw 2 0x35f5ff7 31 0x140020a3c0a372d332d324b31062b0a240a21021d0e151c140a120e11691b]⟩,⟨2,0x40ccd413f5e61bb83d1b2,0x1120111100,[.raw 2 0x3f5f55f 32 0x1e13f643c64397d367d2f0e2b0926641e321c01f01805bc150140013a013106]⟩,⟨2,0x33e064eefe8c51bca599c4,0x1110010000012,[.raw 2 0x15f7ff7 35 0x140013e0135065f3c14371e362d330f32062b322402210a1d1615141402121611691b]⟩,⟨2,0xd9d4c3322a81f88a64356,0x1100101020011,[.raw 2 0x17ddff5 29 0x1320224040a3c193905350534192f0126142306200619081802142317]⟩,⟨2,0x1667fd32f20b37a4815b3c,0x210000011011,[.raw 2 0x3dffd75 36 0x1390202934001963f4b3e01fa35193432314b2d022b012a01261e19018c111e0e01fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4781.length) := [(0x111a5edce1897612c33034,3,38),(0x1242f06e95993a90ed9678,14,43),(0xe090603c109c54d449889a,14,47),(0xa2f84152dcd9c85a58c56,15,43),(0x5c36cb55e6b4dd79c6f696,15,57),(0x1e4ec1c761f44d080a33a8,16,16),(0x1180cdcabdb3a3ae35a8b6,16,48),(0x21292bdc6b814884de70d6,16,61),(0x6d6d7502b922e655a0a450,17,17),(0x26601ef85942b1df3fbe,17,43),(0x2971776f5ac43b9c553764,18,25),(0xb4287e34dad2cd42b0d324,18,29),(0xba96aaf6494267387e28ae,18,55),(0x834f8724c8ac2c1da5d6aa,18,58),(0x13759984ab6df99ebe84c8,20,22),(0xb1bf24be7126fbef371630,20,23),(0xf66598763f85c79bb8f05e,20,49),(0x641510baf997bb91eaba00,21,21),(0x132fe1a48d9d09119eb020,21,25),(0x2d49a075b49ed06e2b51a,22,38),(0x24fc7e1357b2c8a53585b0,25,25),(0x7ed524f72188f4b2e1c5a,25,40),(0x2158c2240c2ff458077d6,25,42),(0x7d752cab49d5849a8db5e,25,43),(0x2091d14a9afc7e2bc4d9ac,26,57),(0x8b0a40f1eb5afcb3ba20b6,27,47),(0x3bb1684b1a5f940477068e,28,54),(0x9d2333432b283a30f33ee2,29,45),(0xaf77b562b4e190b8a651c0,30,32),(0x14642254bd19808fd95d6e2,30,51),(0x5dfa9a6afbd8f8bbd4c9c0,31,33),(0x146fa5780639cfa0eb1e7c,31,56),(0x153c539121327469d4d4cb0,31,57),(0x129cc29555f8978b06f6da,35,43),(0x7412b36b7ec8b60db274c8,36,38),(0x6fcb79cdec94c1b0d9c85a,36,42),(0x1f74ceef7767435d706cf,38,43),(0x82db9ac1b1fb103d2639e,38,49),(0x15ebbd22f9447d69d1b2bb,38,51),(0x22e39bfc749af7476ef4,38,53),(0x2dbcd945dfad9fae333df,38,57),(0x3768b73639d692fb5b8291,38,60),(0xeff8dccba75d8eec0fbd3,38,64),(0x6642bb0374f464df85518,40,43),(0x14a57a3e58ed3dcb8994c,40,52),(0x11a77e78db9b47d25a2a35,40,55),(0x166a3c2cbe86081bae86d8,40,57),(0x138df27fbeae334b0e291,40,60),(0x18630a88a139539f08548b,41,51),(0x3f5d692e0ed53196498402,41,60),(0x560ec1d4ed4084233c8a9,41,64),(0x102936577b9cf4ee3b65,42,43),(0x1a41238dcbba505ee291fe,42,47),(0x2a5ebe393fea28f998c6dd,42,57),(0x2a71eea4eef6567e93aed8,42,58),(0xb67564ceba4e4db78ba8,43,43),(0x6d31991991921d42304a6f,43,48),(0xd2365e039c3f2569a77c2,43,62),(0x13554d86c8f4e2d1542316,43,64)]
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
theorem conclusion : AffineWireTree.Solves t4781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4781

namespace W113Vega13.C08.N4782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,42348,0x2101000010011,[.raw 2 0x377fdf5 10 0x13e02013c013a013506]⟩,⟨2,13616,0x110101011002,[.raw 2 0x35ddd7f 27 0x13c0139013701350134012d0224020f01320131012f022402230a]⟩,⟨2,44578,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x26e8c,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,41768,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b013a013106]⟩,⟨2,14541,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131013006013b02]⟩,⟨2,57235,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c023a0131012f08]⟩,⟨2,0x2f8ee,0x100101111200,[.raw 2 0x37dd57f 14 0x13c013a013006013a0131012f06]⟩,⟨2,15782,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013b02]⟩,⟨2,10127,0x10111121100,[.raw 2 0x3dd575f 15 0x193c193a012b19270126190b013e02]⟩,⟨2,46149,0x12111101100,[.raw 2 0x3dd575f 30 0x5f3c0f371e354134282701260420041f061d04170a150e14018219013e02]⟩,⟨2,18721,0x2010111101100,[.raw 2 0x3dd575f 10 0x13c013a013506013e02]⟩,⟨2,54626,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,56521,0x210110001110,[.raw 2 0x3dd7f57 12 0x13802013a0131012d022308]⟩,⟨2,6716,0x1102101111000,[.raw 2 0x17dd57f 10 0x13a0131012c06012f02]⟩,⟨2,0x2a43e,0x112011000011,[.raw 2 0x35f5ff5 6 0x13b02014002]⟩,⟨2,36269,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,13713,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013a0131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4782.length) := [(1229,0,0),(1169,0,1),(1130,0,2),(1151,0,3),(2479,0,4),(1161,0,5),(1194,0,6),(1195,0,7),(1167,0,8),(1175,0,9),(1134,0,10),(1134,0,11),(1174,0,12),(740,1,1),(1523,1,2),(1564,1,3),(1198,1,4),(1536,1,5),(1499,1,6),(1502,1,7),(1555,1,8),(1495,1,9),(1535,1,10),(1499,1,11),(1529,1,12),(771,2,2),(1525,2,3),(1141,2,4),(1536,2,5),(1534,2,6),(1539,2,7),(1551,2,8),(1512,2,9),(1564,2,10),(1524,2,11),(1538,2,12),(754,3,3),(1110,3,4),(1525,3,5),(1545,3,6),(1516,3,7),(1518,3,8),(1569,3,9),(1513,3,10),(1553,3,11),(1505,3,12),(1216,4,4),(1137,4,5),(1183,4,6),(1198,4,7),(1114,4,8),(1217,4,9),(1165,4,10),(1147,4,11),(1189,4,12),(0x7a4201,4,36),(753,5,5),(1499,5,6),(1507,5,7),(1530,5,8),(1509,5,9),(1537,5,10),(1583,5,11),(1534,5,12),(741,6,6),(1521,6,7),(1508,6,8),(1502,6,9),(1552,6,10),(1504,6,11),(1488,6,12),(750,7,7),(1539,7,8),(1516,7,9),(1503,7,10),(1531,7,11),(1505,7,12),(743,8,8),(1530,8,9),(1541,8,10),(1529,8,11),(1529,8,12),(749,9,9),(1527,9,10),(1517,9,11),(1496,9,12),(767,10,10),(1514,10,11),(1526,10,12),(767,11,11),(1514,11,12),(0x15e9f5,11,58),(761,12,12),(0x233a0,13,57),(55944,14,14),(82285,14,53),(12927,14,57),(0x821f3,15,57),(0xa83f2,15,60),(0xa94f7,17,36),(0x2a769,17,50),(0x30d24,17,54),(70970,17,62),(69315,19,60),(0x2bc45,20,60),(0x473ad,21,36),(51341,21,60),(40748,22,53),(38198,24,25),(0xd1a17,24,35),(0xd7379,24,49),(0x4b08b,24,54),(0x1b032,24,60),(0x231c3,24,62),(71292,25,25),(2569,25,43),(0x2a3dc,25,64),(0x66576,26,57),(74054,27,36),(47404,27,57),(0x4718e,27,58),(0x42eab,28,36),(67791,28,57),(0x20114,28,60),(0x5a0ed,29,36),(0xb1098,29,60),(0x1df3b,30,57),(76365,31,47),(0x3b647,31,53),(0x39457,31,57),(0xb0076,32,36),(0x4c325,32,49),(0x2b5c4,32,54),(0x6dae0,32,60),(0x2dafd,33,60),(0x23388,33,62),(87330,34,36),(42495,35,43),(0x12fcb2,35,47),(0x156ff6,35,64),(30832,36,38),(20393,36,43),(0x148dbe,36,64),(824,40,53),(20425,40,57),(10647,40,58),(38049,41,57),(34359,42,53),(11007,42,58),(859,43,43),(13404,43,51),(0x2e222,44,58),(0xd982b,45,52),(0x1267bf,47,49),(0x123f55,47,51),(0x1385e7,47,59),(0x536a0,51,55),(0xcc8ae,51,58),(0xc0035,52,55),(0xcf946,53,53),(0x2f556,56,59),(0x84f3c,56,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18bba,![4,0,0,0,-3,0,0,-1,1,1,1,-1,0]),(39732,![2,-2,0,0,-1,-3,0,4,0,0,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t4782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4782

namespace W113Vega13.C08.N4784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2fde04f46bc44f54050c0,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020135012f012c06]⟩,⟨2,0x5e4ea0d1150bb5d1cc2d8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x14ade6423aebdbef1b1c32,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0xac6cfbae63a7843eb9be,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x5c1fcdf2e290c20521684,0x10110101102,[.raw 2 0x3dd775f 31 0x193c7d3501e133642f072b012a01281927321f281928170a16029319013202]⟩,⟨2,0x76c8467db01f52a96b05c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x139994a5e7efe3bef4dec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13b020c04013002]⟩,⟨2,0x1a63ffaedce2121997fb00,0x211011000011,[.raw 2 0x3d75ff5 8 0x13b020130020c04]⟩,⟨2,0x214d018220073c6980c50,0x110101011002,[.raw 2 0x35ddd7f 23 0x13e013901370135022d020b01320131012f022402230a]⟩,⟨2,0x4f650a143ce4fa33fad58,0x110101010002,[.raw 2 0x35dddff 39 0x13402240403a93f03c23602de3306eb314b3003902f112b022a0a1f02d419321601aa1007b619]⟩,⟨2,0x337f76e8b1ca8dcb85c928,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x181b9042846f3a8c2b2f1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,0x1896246942c6351ca81c86,0x100101111200,[.raw 2 0x37dd57f 12 0x13e0132013006012f020c04]⟩,⟨2,0xe9a6d4eadb07c5c4fb172,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3ca7214fad3dcce0b6fb6,0x110101201100,[.raw 2 0x35ddf5f 29 0x13e0133013206193919321931192f012b012932221e190a180a106415]⟩,⟨2,0xa2a38a229e4e9a5148fa0,0x1001010210011,[.raw 2 0x1f77df5 29 0x193919321931192f012b012932221e190a180a106415013e0133013206]⟩,⟨2,0x1077381fb739f68ae87c76,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13d02013b02]⟩,⟨2,0x21dfb2becd6111597a921e,0x1110001001112,[.raw 2 0x15fdf57 23 0x13f02053b053905350a33052f0a2d0a24061904180a13]⟩,⟨2,0x16b46bd7e5081e566b617c,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0xe0f5c1443da31846f2924,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4784.length) := [(0x5ce7c46f481fd9370d322,13,54),(0x36f8d7de27807c31d5f0f8,14,56),(0x4ff8e61ac45db88425e81c,14,57),(0x33273bf643da1add085c26,14,63),(0x84fb13c6c9e5a4051cc06,15,57),(0x345d3cfb1a2905a8dfaa24,17,36),(0x75cf1d7d45842a844b890a,17,50),(0x23f592ea3ea16a35a79322,17,63),(0x4d2a1d95a74c79b372cb8,20,20),(0x52a35bd701370ab539512c,20,36),(0x8283996e820fb10e396fe8,20,49),(0x665594733a801985a5dd3c,20,51),(0x264117bd903be4035bd66a,20,63),(0x430f2b4bb2cadd60e8d8a,21,47),(0xbef7abea9d4773953fe9a,22,63),(0x11f9cdc542bba94883c53c,24,25),(0x17ddfe1f4881ee293d25f8,25,25),(0x40298e161893b2d8eeab0c,25,29),(0xae49ff797f1d8794f6e1c,25,32),(0x25b019bfa52a813ecd8cbc,25,39),(0xbabf551bf68a70a24fe8,25,43),(0x57ce2dad5864e2bacaf642,25,48),(0x979819d9774ddd20e3c48,25,54),(0xf5c32ad83adb0ca601c40,25,60),(0x2ce4f8a3a81d4960b31c72,26,57),(0x274f39ec417feb7d10a646,27,63),(0x323c66982f6682fb2b2718,28,36),(0x5a714be85c07cd41f5263a,29,45),(0x78931a2e422c3bb3eba8a,29,60),(0x876f3b20a02f3f96cd968,29,63),(0x55d8dcf123d182952bd2c,30,54),(0x8e8424a39b2edfd71bb8c,30,60),(0x434a306acb4c461b23032e,31,57),(0x8f4ec09580d5a325589e6,31,60),(0x11f475a458e8342798ccf88,32,36),(0xa6d18fc8106a98cb1af77a,32,51),(0x416228d69fda900969dab4,32,54),(0x599a70c9d2b57a34460f36,33,51),(0x110bfcc862926eab53b5d8,33,63),(0x8b188b16298cd8143aaf6,35,43),(0x122a7da183aa8779107e3c,36,38),(0x12fd5e4dbf158af58e0132,36,41),(0x1ce20e63530f88c72bcf82,36,43),(0x7bf6948301e9407a5a2af,38,49),(0xdb357a660141f92f71284,38,57),(0x183e0d119666886ad79f0b,38,60),(0x48eaef2d9478b26a6ff6b,38,63),(0x709d0479fef7ea961095,40,43),(0x35b02dd4fb1185f2cdcdb,40,45),(0x2cc9f88c25f3094ba6a43,40,47),(0x3a82c383691191bdb0680,40,52),(0xaf021d44dd1c46be0b78b,40,57),(0x1cece3b0df8f085e3f9e4,40,60),(0x5e595bdf919506bdb6b6a,41,60),(0x7896829bc64ffe6563121,42,47),(0x6d5a1ad988cd35cf43a,42,57),(0x2cec53d0f331cd970ed7c,42,58),(0x520f9a507e7270f3d35e9,42,62),(0xa427ca7ec71de51ad09a4,43,49),(0x5704a7163a71f3996cf00,43,51),(0x2226b5389f001c5e98b02,43,53),(0x435c8b6309991c4e13a01,43,57),(0x2475c74c9979d0f087b72,43,62),(0xc1208c359ab693a8e1e7a,43,63),(0x318dcab71e23dd59929a6e,45,52),(0x809e75bc69b0d152c3939b,47,59),(0x2c7abb86574e6b255a83bc,48,48),(0xaea7a1c14e5fb081e62659,49,58),(0x71c81f0f26f416d03930e0,56,56),(0x58fe740418d21b7cc3919e,59,59),(0xae899994a0102032c34eed,59,62),(0x2371bfe6fbed9b42d0eb1d,60,62)]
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
theorem conclusion : AffineWireTree.Solves t4784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4784

namespace W113Vega13.C08.N4785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,57084,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,85920,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x204f7,0x110200000111,[.raw 2 0x35fffd5 18 0x1330132012f022408013f013c0137020c08]⟩,⟨2,34914,0x110201000111,[.raw 2 0x35fdfd5 18 0x13e01330232012f02240a013f0137013106]⟩,⟨2,21899,0x110201001111,[.raw 2 0x35fdf55 18 0x13c013701330132012f02240c013f020c04]⟩,⟨2,97333,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,50376,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,17401,0x1012011000111,[.raw 2 0x1df5fd5 23 0x13e0132012f020c08013f0139013301320131012c020d]⟩,⟨2,77407,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,30977,0x100100111200,[.raw 2 0x37df57f 12 0x13002013e0132012f020c08]⟩,⟨2,31921,0x100101111200,[.raw 2 0x37dd57f 12 0x13e0132013006012f020c04]⟩,⟨2,28446,0x1102100111000,[.raw 2 0x17df57f 23 0x13f0139013301320131012c040c020f013e0132012f06]⟩,⟨2,32100,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,21811,0x10110101102,[.raw 2 0x3dd775f 29 0x193f193e643501c8334b2f062b012a321f1e192817141601fa17013202]⟩,⟨2,80272,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,65160,0x211011000011,[.raw 2 0x3d75ff5 8 0x13b020130020c04]⟩,⟨2,15853,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13b020c04013002]⟩,⟨2,0x1c067,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013802]⟩,⟨2,3991,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4785.length) := [(10463,0,0),(21803,0,1),(22206,0,2),(21665,0,3),(22377,0,4),(22277,0,5),(21697,0,6),(21393,0,7),(21231,0,8),(21236,0,9),(21165,0,10),(22036,0,11),(21654,0,12),(10171,1,1),(20639,1,2),(21912,1,3),(22256,1,4),(21803,1,5),(21692,1,6),(21410,1,7),(22105,1,8),(22105,1,9),(22092,1,10),(21485,1,11),(21881,1,12),(0x147dfd,1,51),(10310,2,2),(21883,2,3),(21745,2,4),(21357,2,5),(21731,2,6),(21767,2,7),(22263,2,8),(22256,2,9),(22281,2,10),(21392,2,11),(21866,2,12),(10822,3,3),(21624,3,4),(21678,3,5),(21700,3,6),(21754,3,7),(21607,3,8),(21614,3,9),(21610,3,10),(21735,3,11),(21661,3,12),(10477,4,4),(21014,4,5),(21684,4,6),(22228,4,7),(21877,4,8),(21888,4,9),(21902,4,10),(21497,4,11),(21647,4,12),(10391,5,5),(21692,5,6),(22613,5,7),(22042,5,8),(22051,5,9),(22064,5,10),(21668,5,11),(21694,5,12),(10855,6,6),(21674,6,7),(21682,6,8),(21711,6,9),(21718,6,10),(21717,6,11),(21675,6,12),(0xaf6d9,6,47),(46810,6,63),(10308,7,7),(21559,7,8),(21577,7,9),(21568,7,10),(21513,7,11),(21779,7,12),(10660,8,8),(21327,8,9),(21334,8,10),(21948,8,11),(21630,8,12),(10662,9,9),(21339,9,10),(21942,9,11),(21630,9,12),(10657,10,10),(21937,10,11),(21631,10,12),(10716,11,11),(21752,11,12),(0xd53ef,11,54),(0x388d2,11,57),(10835,12,12),(28373,14,36),(0x28230,14,57),(98091,15,57),(52198,18,58),(55091,19,50),(0x51071,20,35),(80152,23,58),(0x3b654,24,53),(3476,24,55),(82914,24,58),(63145,25,35),(1745,25,49),(7162,25,51),(14097,26,50),(0x6bc6d,27,58),(8405,27,62),(83956,29,50),(0x65151,29,60),(74367,30,60),(0x3c924,31,47),(69388,31,54),(0x47a76,31,57),(0x51d5f,31,58),(0x285a8,32,36),(78230,32,54),(0x23fb2,33,36),(60969,35,43),(0x5bdf7,35,51),(50992,36,43),(0xe3c34,36,47),(0x391c73,36,51),(8268,36,52),(0xe08af,36,56),(24823,37,43),(5053,38,49),(34452,38,60),(0x2c59f,39,51),(763,40,43),(11691,40,57),(18436,40,62),(13680,43,44),(8195,43,50),(2716,43,55),(23824,43,57),(7142,43,58),(20888,43,63),(0x29ee7,45,54),(0x3aed6,45,58),(0xe9517,47,47),(0x8456f,47,51),(0x5405e,47,53),(0x32e44,47,55),(0x38226,47,59),(0x5e34b,48,54),(0x308b8,49,52),(0x3f1f1,51,61),(0x29ef4,52,55),(0x3d1ad,53,53),(96771,54,54),(0x1a8ff,54,59),(0x9a595,56,62),(0x33f5d,59,60),(0x6dc74,60,60),(0x75bde,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(858,![25,20,9,1,-23,18,0,-40,7,7,7,-27,1]),(573,![33,-28,-40,5,-15,-29,0,17,26,26,26,-15,5]),(1029,![12,40,20,-6,-33,-28,0,34,-2,-2,-2,5,-6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4785

namespace W113Vega13.C08.N4786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x4348d4410c18e00260c90,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xa6e2108779e0fd62ec898,0x1101001010012,[.raw 2 0x177ddf7 39 0x1320201c83d02f73c643b05a33504bf3301c831392b0b2a0b2802f72701be1f50196e160aad1b]⟩,⟨2,0x213e01a96a056c9c7041da,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x353c448f0a567132d1602,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b013a013106013002]⟩,⟨2,0x11799b0e6d16df178a8fb4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x24f475debd2de404e24d8e,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b013a013106]⟩,⟨2,0x7b453052e842ace041252,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131013006013b02]⟩,⟨2,0xf7994766c6b512808d0ce,0x100100211100,[.raw 2 0x37dfd5f 24 0x13002413d19372835012a02281927241914150a14018c13]⟩,⟨2,0x12eeb44c942ade132adac,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c023a0131012f08]⟩,⟨2,0x147852e618e0d8f6efd52e,0x100101111200,[.raw 2 0x37dd57f 14 0x13c013a013006013a0131012f06]⟩,⟨2,0x8600fa8fe80058a3533e,0x1100101111200,[.raw 2 0x17dd57f 12 0x13c023a0131013008012f02]⟩,⟨2,0xa7c89c1b296d278aca240,0x100101121100,[.raw 2 0x37dd75f 27 0x13c013a0130060a3d053a05390535052f0a2402190618020d0a13]⟩,⟨2,0xc94ad4e7ea27f0cb1dd40,0x1001010210011,[.raw 2 0x1f77df5 25 0x1963d062b01290a1a3c193c183c1001af0f013c013a013306]⟩,⟨2,0x140f0d266377103e997a94,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f02013a0131012c06]⟩,⟨2,0xeb6dff91cf4f61aca31a2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,0x603e103b502d1c8a4bb0,0x1101001210001,[.raw 2 0x177ddfd 12 0x13a0131012d022308012702]⟩,⟨2,0x11920328ecb7afdd182670,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x4e8205f2fdfdb08bb3b5e,0x110101011002,[.raw 2 0x35ddd7f 27 0x13c0139013701350134012d0224020f01320131012f022402230a]⟩,⟨2,0x9df45b7f3dc2243256446,0x110101000012,[.raw 2 0x35ddff7 37 0x13d022404643764360baa31602b3d260ac62301be1f04ba1a01be1601961201e60e15d717]⟩,⟨2,0x14ee30783725f3425351ae,0x110201000011,[.raw 2 0x35fdff5 26 0x13d022404012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2d0ecc315da2cec38ea0a,0x1001201110001,[.raw 2 0x1f7d5fd 23 0x283d1935052d012b28240a19061802140a111913013802]⟩,⟨2,0x8e2dc6414ec4860a20dc,0x1001200110001,[.raw 2 0x1f7f5fd 29 0x2d3d143a053514331431012b28240819121802131915013c013a013806]⟩,⟨2,0x1d7f5ea7eab61f0be74a0,0x1010210101100,[.raw 2 0x1df775f 8 0x13502012d020104]⟩,⟨2,0x129fa1f44ca4db8e7a83e,0x110101001012,[.raw 2 0x35ddf77 25 0x13d02240203060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x12ca310ef0ff4816813f60,0x210101000011,[.raw 2 0x3dddff5 19 0x13d022404193819321931012b01263223190d]⟩,⟨2,0x644eb4b37bc7b47bbbd62,0x1002110111100,[.raw 2 0x1fd755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013d02]⟩,⟨2,0x1f04bd9b6d48ca6a6bb2f2,0x110210001110,[.raw 2 0x35f7f57 23 0x13802283d1935052d012b28240a19061802140a111913]⟩,⟨2,0xc170cb4353b0fb8d1cba,0x110211001110,[.raw 2 0x35f5f57 29 0x13c013a0138062d3d143a053514331431012b28240819121802131915]⟩,⟨2,0xa6fdcbe5adba5cb88b276,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4786.length) := [(0x6937dc92eb17b434f8e48,13,14),(0x52545704e24f70a193cf60,13,54),(0x6eacee4ced1ecf08964e4,14,14),(0x4dc6d1d2644ff72d5bb1a2,14,47),(0x227cd0abd65e87a33b27e,14,54),(0x2eb3734b1dfd232f302a88,14,55),(0x5a6236a3eb687a95631352,14,56),(0x957fbdcd4fd60c2c5cd1dc,16,57),(0x14ff99a48e251c3055b00c,17,17),(0xb5725108fa4bf4402f3a8,17,50),(0x3907ad582cc4f230ea154,18,43),(0x47e109781638089d04595e,19,50),(0x4a13af9e7f0a53810906c8,20,35),(0x21fe74c8b44aedd4d6710,20,43),(0xcc388de386d98cae0f3b8,20,49),(0x1fbcb619646e4afa17d7ca,20,53),(0x267fa8058ff9b19e1d4c96,20,61),(0x619acb79315286d6806ac,21,25),(0x21a9ba31fc9885a7efebc,21,43),(0x3dd9c6b9d78d31bc04f6a6,21,61),(0x214fb5d72763b050267f9e,22,47),(0x345b23aa33ba0d71b60ef8,22,53),(0x64a847674598bf3d8eda82,23,61),(0x11c8254d692dedc9fea0c8,24,40),(0x116e1a9b80314726727bcc,25,26),(0x10ce4d70538a5e0c18f274,25,33),(0xec6eb01e493016cfe118,25,43),(0x2287f972009007f0f44d42,25,47),(0x3e63a815afb08b66d5a80c,28,60),(0x978fcce7c45853612843f0,29,61),(0x15c038504dd965d66b22c4,31,31),(0x15f252e2917e6e1e523350,31,54),(0x74abcc470054d78ff2428,31,55),(0x1f730d21b39c36c655688e,31,56),(0x5b2f1351c7bd2e5cf84ea,31,57),(0x2ada221cb39e480bc2ba6,32,43),(0x30a9a6095c5a93df4c580c,32,48),(0x9eca1a9414fb0815c6742,32,51),(0x16ec69914af26a19dbc018,33,35),(0x20bf5b1f3864668d55f6f0,36,38),(0x65fd5af7ba7c08af53350,36,40),(0x144f22764eb7c80eae16bc,36,41),(0x1bda051d58e86efd63bee,38,49),(0x27d72d10d0f979244b777,38,53),(0x6bf83bfed227d33c5e12f,38,60),(0xd05ef3f42de1ca05b206f,38,61),(0x95d9b331b0d7747433c2,40,43),(0xd2637ee596a7999e3c53,40,47),(0x1e6b857c36505cb89fb1,40,56),(0x15d7469a98f698dd2abbc8,40,57),(0x2673ff6579c0e918bbeb9a,40,58),(0x12bf8d83e7cf53bb54809a,40,60),(0x1c17ab6d01d3b9a7702d8,40,61),(0xd634053cbae5ff77eb0fa,41,60),(0x8c06e0440c4fad6889a52,41,61),(0x18ad4dd9a583b7b5b4e3f7,42,53),(0xb8a23b04be8ed9c4a5204,42,58),(0x643c93c37eb9762a7e1f,42,60),(0x5656ee3b7b12f7ff2f9e,43,43),(0x8a0f701c5cd31801c4599,43,51),(0x50c2cb9e19082eff6f32,43,53),(0xac0a183fab28f04a57e0f,43,58),(0xfc0fcab1eb092d59b6491,43,61)]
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
theorem conclusion : AffineWireTree.Solves t4786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4786

namespace W113Vega13.C08.N4788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb284fc38c96699577fd4,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x1c39c7bbe3327436e81a6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x120c5e4e803ee841dfffc,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0x27bb57eaf1458480c2aa0,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xa49acc2d5259e13f8b74,0x110101201100,[.raw 2 0x35ddf5f 27 0x133020604193919321931192f012b012932221e190a180a106415]⟩,⟨2,0xa3afe6b9a51f7169946c,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2270a1255fcb367712c4c,0x110201010001,[.raw 2 0x35fddfd 21 0x134022404053b0a3a0a32021f0219041402100f0f]⟩,⟨2,0x761cba54e74015e84bfa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x56fa07b579e189e09800,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1a7622432800186719762,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x6ca512df69115ad3436a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x861b7ec2d581697e9ee8,0x1000100111200,[.raw 2 0x1fdf57f 28 0x13b02193a193669341930322f012b341e201b161a0a19480e029d17]⟩,⟨2,0xb1a3f2ea5f2792f37df2,0x110100011002,[.raw 2 0x35dfd7f 25 0x1390135012d06053b053a05330532021f04190215020e0a11]⟩,⟨2,0x1356fb5209dc4126e2734,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12d0223040138020c04]⟩,⟨2,0xa4a0da2e87bf703c6410,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013802]⟩,⟨2,0x4edb454575fa5779388c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb976f8e8bc3a06a158da,0x1100100111002,[.raw 2 0x17df57f 23 0x1939193332323231012b0128642432233211012f020604]⟩,⟨2,0x16922209ae9721b15059a,0x100100111002,[.raw 2 0x37df57f 25 0x323a193919333232012b0128642432233211012f020c020606]⟩,⟨2,0x2c2c64dd11fed336b5a,0x111010000211,[.raw 2 0x3577ff5 10 0x12f020b04013b020604]⟩,⟨2,0xe88136f1c3d65cd131ae,0x110110001210,[.raw 2 0x35d7f77 30 0x13802018c3b143a143628343c2d012b5023081922150211180e28067d19]⟩,⟨2,0x362ed89756648defb7f4,0x110111001210,[.raw 2 0x35d5f77 23 0x138020604323b193419321931192f012b012a32233211]⟩,⟨2,0x222c22383e77f5eefd04,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02053b053705350a270a24021904140210020e1913]⟩,⟨2,0x5d02341bb3e07f1bad82,0x111010200011,[.raw 2 0x3577ff5 25 0x53a0a390a33052f052d052506190210020e0a13013b020604]⟩,⟨2,0x9a1b0d397211a651dc0c,0x111011200011,[.raw 2 0x3575ff5 32 0x4b3a01963964364b34642f0a2a012904284b2501c823461e3c1902de19013b02]⟩,⟨2,0x2258f496bc6fbbcafd6c6,0x1000200111100,[.raw 2 0x1fff55f 12 0x13b020136012f0125022408]⟩,⟨2,0xa58cf771659b60fc6146,0x1010010100112,[.raw 2 0x1df77d7 23 0x53b053905350a33052f0a240619040e0a11012d020304]⟩,⟨2,0x432e776571cc69eacd64,0x1010010101112,[.raw 2 0x1df7757 23 0x53b053905350a240a23021f02190416020e0f13012d02]⟩,⟨2,0x5f88b9bc51ff166692e,0x1010011100112,[.raw 2 0x1df57d7 29 0x53b053705350a2f28241e2302190415040e1406191501390131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4788.length) := [(0x267b482f19b45352186e0,3,38),(0x1a4ab6e95b3e7824fd634,6,38),(0x19c217d9816469dae5698,6,41),(0x135e32b6567d702bcf4b2,6,42),(0x138fc484b61755d6fc23e,13,57),(0x472fcc901c530926ed414,14,14),(0x62be4485c528a8aaa0682,15,57),(0x87a8408547d36680eab58,15,59),(0x8fa50c4a6517f4a2be0c4,17,54),(0x184a3543ceb584bd1f3a0,18,54),(0x8d6754040a4f4c9c38dbc,18,59),(0xe6d3f392be06666ad076,19,57),(0x30c09ca4eefb19918cd62,20,51),(0x9c99202b93fb1e75252c,20,58),(0x5fc785f24546c8dabda,21,47),(0x3463a2f9c9be9cb0c9efa,21,58),(0x3eabd86f5002d40604cf4,22,58),(0x2637578f0bc7cd3b53668,23,58),(0x3397a7bd70906f0721410,25,25),(0xc0666e28f055bc10fd6,25,43),(0x5f6dddc8b4dd524c28ce,25,59),(0x2d13cf2ffdbb9fc6de15c,26,59),(0x1b9d529a9b5213dced96c,28,45),(0x1d9440e3ee433ed5913cc,28,58),(0x25d8a450aa2cbbdfd720,29,29),(0x187ee5e34fa1ffe8f6114,29,45),(0x4fcadd8020953a6ff3462,29,51),(0x1ac626336dfdd12526b6e,29,52),(0x1df19e6e9abbe017a00d6,29,54),(0x8596df0fdc96373453a04,30,58),(0x2f8b819e82b252b4bfce4,31,31),(0x10ff93252b17eba39a8c,31,40),(0x480af8ecc488a046cc9fe,31,52),(0xca9aaee64177670dde792,31,57),(0x5ae84fda47019787f150c,32,36),(0x161e3cebcc768dd73de78,32,59),(0x1babd5a9d291ca375ed62,36,38),(0x18be2ab6e65eafe84f08e,36,41),(0x120033d9fc9b1fdaf745a,36,42),(0xa320460554b4b51883a6,38,56),(0xb9b3d9f7ec7f3e08cddf,38,58),(0x5ea7c73b467ade71fffe,40,47),(0x50a46057b94cbcc83974,40,49),(0x16d2722624388fa31a93a,40,52),(0x5135db312e618e777803,40,53),(0x1ac5393be73f8e688a64,40,54),(0x71ad77c4e8409137b721,40,55),(0x21d04c2ea688adcfc20a,40,56),(0x65755d5fdfb12a72da34,40,57),(0xe837370e2a82e3a07d95,40,59),(0x9097bcec3a09885180df,41,54),(0x75d8d270807392e90e93,41,57),(0x1721de301f89337b342a0,41,58),(0x3f1a9fcb7fd245ab468e,42,51),(0x16d5c6c47fb8a0b834752,42,52),(0x8421f7f6456a28a36de8,42,53),(0x179492eb10991f2673ac,42,57),(0x11f5595558a8f2c85074,42,58),(0x10df5e1f0455a9f57b581,42,59),(0x9c50edbef6644442719f,43,49),(0xd18a180dd1ab67b8bf17,43,54),(0x14421bbf1745a00e4bd,43,57),(0x3fc4f903bd625aaf0172,43,58),(0x499403ddddab694af8e,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4788

namespace W113Vega13.C08.N4790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x237e12f5abe1cbd14230e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x6a487d873b3bba3224278,0x1101001010012,[.raw 2 0x177ddf7 34 0x1320201af3c01c83a01c8357d33112b0b2a012801c827321f281728160a15048d19]⟩,⟨2,0xb76e88cbe65bd75a7b4a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x400d725afa0e7aa56b4a2,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x778ac3774395a22c62fcc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,0xd73ad4645ed1d9826d1a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013b02]⟩,⟨2,0x215135011d96e0c6a9476,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x209634186c4bd1c2c509a,0x1001011210001,[.raw 2 0x1f75dfd 25 0x193c193519331931192d012b012628190a0e4b130133020104]⟩,⟨2,0xa50d1f6995d3b2315806,0x1101001210001,[.raw 2 0x177ddfd 25 0x193c643332321931192d012b012628190a0e320c4b15012702]⟩,⟨2,0x119352dd6de4a9c894608,0x1001010111002,[.raw 2 0x1f7757f 31 0x193c4b397d31022b022832231e190a180a0e7d1301330132012f022402060a]⟩,⟨2,0x323d20d501274188c740,0x1110001012001,[.raw 2 0x15fddfd 10 0x13c020c04013a020104]⟩,⟨2,0x3b74773ff7fbd37928594,0x110001011002,[.raw 2 0x35fdd7f 23 0x13c02053305321e311e2f012a3c240a1a02190a133713]⟩,⟨2,0x1c9b3930f6ac572237274,0x110100001112,[.raw 2 0x35dff57 36 0x1370136023301320131022f0424020f193c193519331931192d012b012628190a0e4b13]⟩,⟨2,0x288ec4c71f7b85d43cf4a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xbe152c9fd93fa309935c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13b020c04013002]⟩,⟨2,0xbcc484f97dd5fe6f846e,0x10110101102,[.raw 2 0x3dd775f 34 0x1af3c01c83a01c8357d33112b0b2a012801c827321f281728160a15048d19013202]⟩,⟨2,0x3c7a8aa8e9d769b44c30,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13502053c053a0f38053405320530052d0819020e0f13]⟩,⟨2,0x168dfd8cf56cab734ffba,0x1011010000112,[.raw 2 0x1d77fd7 32 0x12f020c043c3c143a143650332830142d012b7824101f0a1e3019221201a519]⟩,⟨2,0x42c5b243f75ca96a56bd8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0xbec6c697b019a92b118a,0x11010000112,[.raw 2 0x3d77fd7 31 0x12f022d3c14321431012b01b4245a230a1f0a1926120a110a10320c018c19]⟩,⟨2,0x1cbd1ed291027622b9ebe,0x1100101011002,[.raw 2 0x17ddd7f 34 0x13c0132013102240801913301dc2f022a022914200a1e0a1c1e1a3a190a1601f515]⟩,⟨2,0x1b930ab5e2588f77f4c08,0x100101011002,[.raw 2 0x37ddd7f 29 0x13c013a01320224081932192f012b012a32220a1614150a140a0f6413]⟩,⟨2,0x36268e9c7f8da30a6ec2,0x1100100111002,[.raw 2 0x17df57f 34 0x643c643902ac3302ac3202ac31092b042803902450190a12321002c517012f020604]⟩,⟨2,0x9563b00af3602a0c7d8a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x2252d4ee730fb8a4402e6,0x110101000112,[.raw 2 0x35ddfd7 31 0x1330132012f022402060a193c4b397d31022b022832231e190a180a0e7d13]⟩,⟨2,0x44a0ffc04a05108ff5638,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2d56e90995ba34d382bd0,0x1110100201100,[.raw 2 0x15dff5f 32 0x133020c0404f13a04f12e1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0x53d64daa19cebc84b34c,0x110120001110,[.raw 2 0x35dff57 23 0x13802193c193519331931192d012b012628190a0e4b13]⟩,⟨2,0x3162ea2d01d8179b44e52,0x1110100000112,[.raw 2 0x15dffd7 36 0x1330132012f0224020c0a643c7d3a3236032b01280226141e32190a170a160a1501af17]⟩,⟨2,0x11312d28bf3ff0cdcf558,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x1b354f369587b37a724d6,0x210110001110,[.raw 2 0x3dd7f57 25 0x13802193c643332321931192d012b012628190a0e320c4b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4790.length) := [(0xd013ce79c16058d5aa10,6,40),(0x263e5946d8f559d5653b8,6,42),(0x68ebe52792719e4fed50,12,43),(0xf609c9eba7c213a33c92,13,49),(0x39f02aedca4830952031c,14,14),(0x8c47c1022053151c3b196,14,47),(0x375e3df25a0d1fe7a8f14,14,56),(0x233cbdf860bc178b4b50c,15,16),(0x3ea874f1696c6b80d1e0c,16,16),(0x407462c1a25fc209c538,16,43),(0xa3d19fdf304a6fc6d1fba,16,48),(0x242c9f6f8f7728fa34b0,17,25),(0x2b4a5ec17a4595fbc86b8,18,24),(0x28ebdabb5e7363b456088,18,25),(0x162dea62484710997bac,20,42),(0x339419d0fed227af6b81e,21,47),(0x346d1746295cdece04f38,22,24),(0x20a0e77aba07c6584dac,24,40),(0x50d33f0429b350b11f7e,24,42),(0xacaa0615a93d4b428ed00,25,25),(0x49464e52fc8e5922d234,25,42),(0x513e25ad2c80e4e2d6250,25,48),(0x5be37655b1e089e84292c,25,58),(0x9223dc2672f30330947e4,26,60),(0x3845059f49872ee6322b4,27,60),(0xf974c0ca491cf1b9dc130,29,45),(0x71bcce95fa559de9faf40,30,32),(0x9e52ed7ab71ef31724e,30,38),(0x44046cfa07fa2d63147ca,30,48),(0x8684c4bebb4327f184304,31,54),(0x1049f79300144c8a944222,31,56),(0x9902d0f8e24c05390de44,31,57),(0x504ab3167ee05ef304b30,31,60),(0x11ee3e8f3763d42948770,32,42),(0x53c8a44488e556ebef050,32,48),(0xc06ee28bf8b5981345860,32,51),(0x6571d85bf2f88a3dfbdc4,33,45),(0x160e4ff43088d62606680,35,43),(0x870f016b976a6ccac92e8,36,38),(0x2cdf974f5993162d49d7c,36,41),(0x9bbd15f35dd29c5b9b1d8,36,42),(0x431de60cce7d420e28376,36,43),(0x7beda1ecaa755517c94d,38,50),(0x20d54aa927724d224a383,38,54),(0x237b009cc5086b75faaa2,38,58),(0x38ac9be63809fa1e098f,38,60),(0x195e6ac3c1145d601a3bd,40,47),(0x443152a9070c7fd5523d,40,56),(0x2e39b3abb9fc43cf8675f,40,60),(0x1547027e2bbe45f5d82be,41,50),(0x3da6ddd129492b7d7b94a,41,58),(0x2d45bdc58089345089c04,41,60),(0x4e8ed9db5c0845b0d91e7,42,47),(0x21e91c5fd69046d92a487,42,50),(0xe60e1ce3cfaa123b1295,43,48),(0x1864535d8987cdce009f3,43,49),(0x216e5089a459cd84e0a60,43,50),(0xb2934442056f2da7e7b6,43,51),(0xd8d032dd96f65f7e82d,43,55),(0x367d62aca4f1fdaf2c59,43,57),(0x207018d04cb621ab8c912,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4790

namespace W113Vega13.C08.N4792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x49f448ca8f5c18a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x1f606794df687ae,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1ef735599993366,0x1101001010012,[.raw 2 0x177ddf7 34 0x13202323b323a01af350293334b2f0b2b012a32273c1f1e193c170a16141502f71b]⟩,⟨2,0x303302c94b120aa,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x9d300712b7c4ef2,0x110201010001,[.raw 2 0x35fddfd 17 0x134022404023c0137013602310127030b]⟩,⟨2,0x44ba02a5fac5110,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013b02]⟩,⟨2,0x9a24beabaf43b1a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x4d7c7d9715fa602,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x28494c213bd7c60,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1c506c75f2416f8,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x21c4422003eddde,0x210110101100,[.raw 2 0x3dd775f 31 0x643d193b7d3a7d3801c833042b04280526642464231e1e1e1902de19013202]⟩,⟨2,0x13732f75d7f4cb4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x679594196267108,0x211011000011,[.raw 2 0x3d75ff5 8 0x13b020130020c04]⟩,⟨2,0x19d3757add5c4b2,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4792.length) := [(0x1d8819de6a788b30,6,16),(0x13fb49d6b3f8e034,6,19),(0x159a2fa9393ef8c,6,20),(0xf676cfdc924598c,6,26),(0x3d0d702851b3e168,6,28),(0x2a83eb3e7d502c10,6,30),(0x71422cbd441a018,6,32),(0x3d474c277105252,6,38),(0x13bd101e9161d46,6,41),(0xc86f057f1b46036,6,42),(0x2961110c0e4193fc,14,53),(0x3d28958fcda58ea,17,50),(0x147d940afdee9688,18,57),(0x14fdf3dab07dd7a0,19,36),(0xa394f16c0763978,19,50),(0x588de5cff49d478,20,20),(0x3189df57884d8800,20,36),(0xdb19e239b8217cc,20,51),(0x2086d389670576a,20,54),(0xd8fed28cd33731a,20,58),(0xb5b9399a8fd8324,21,57),(0x4d7692e114ae154,22,25),(0xfb378717a83780,23,57),(0x1053863baf22798,23,58),(0x442c5ccd68381348,24,35),(0xd364f3627fe09f8,24,36),(0x1ed133c7c8a6212,24,54),(0x4065ef8d3c12aac,24,58),(0x188a838e7970110,25,25),(0x113c261ed5c06cc,25,31),(0x1220d377c56a0ff2,25,49),(0x2044e773a787cde8,25,51),(0xad0fd9d372b2476,25,54),(0xa743f02ca919468,25,58),(0x10eac31d1848c698,25,59),(0x1441ea433aaec50,25,61),(0xfa26ea395773914,28,36),(0x3a256a4954dfcac,29,36),(0xc8bc7149af2b6ac,29,51),(0xd31b79b8873234a,29,54),(0x25601d27b70e15ba,29,58),(0x16fdd73e90de8842,30,57),(0xc13e6ab09fa3196,31,57),(0x7265382def7e63a,31,58),(0x189d868eaa852724,32,36),(0x35a95f36f412638,32,51),(0x8fdba0c5e522a30,32,54),(0x48decb107dfbc4,32,57),(0xf9764480648e014,33,54),(0x90967c6550b68f6,33,58),(0x692b79df0428284,35,43),(0x7870bb87e15ee58,36,38),(0x48418b67c89be70,36,41),(0xa82e4eb0b1bd1aa,36,43),(0xa209df2307d88,37,43),(0x2bbbfcf19a92ede,38,54),(0x4cce17dd612450,38,57),(0x3dd3841db143847,38,58),(0x1958eb0d8c4a363d,39,58),(0x1f2cd2596d3be9,40,43),(0x31106630c820de6,40,47),(0x1b57981bd6575d3,40,53),(0x26ac3f66a981e0a,40,57),(0x111df0fc2aad994,42,57),(0x26d25b9cf98ea94,43,50),(0x1f69d21ded7f6aa,43,53),(0x143aaf3ce4c08ea,43,56),(0x171ee6a97fd837,43,59),(0x2bb55c0435c205e4,45,52),(0x445977cbf03afe54,47,59),(0x1c219b6d5a140b7c,49,53),(0x1450552b6abfb3a6,50,50),(0x55377400c246181a,51,51),(0x6d5081d944003c7,52,59),(0xa275bb3ee7c9a23,54,54),(0x456e724249623782,56,61),(0x101e30473b2558e2,59,59),(0x78add84d48bd693,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4792

namespace W113Vega13.C08.N4793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x3d8f790e688b702da842c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x4d2aadc69bf9b74c04684,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013b020c04]⟩,⟨2,0xebb9b52b8c481cde9708,0x100100211100,[.raw 2 0x37dfd5f 25 0x130020a3d0f3b053905350a33052f0a2406190415280c1415]⟩,⟨2,0x5e360e23da8cb97f3974,0x1100100211100,[.raw 2 0x17dfd5f 25 0x130020c040a3d0f3b053905350a33052f0a24061904151413]⟩,⟨2,0x1599e5246b3c141450ef0,0x2100111100,[.raw 2 0x3fdf55f 14 0x13d0130012f020c08013b020c04]⟩,⟨2,0x6d6f60483558e08ffd60,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13d0130012f040c08013b02]⟩,⟨2,0x2b53aa169c54f9b341d88,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x842fe6a3af7233518ef0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x2711aa1f74994e71b4fd0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x19e21e2ef83588b58b998,0x2101111000,[.raw 2 0x3fdd57f 19 0x13d02323c32391933012b01280a18280e4b0f]⟩,⟨2,0x1f67b05b3f465f7e159a0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x741623aa5850435311fc,0x120101010001,[.raw 2 0x37dddfd 16 0x134022404013d0138012f0223040c0a]⟩,⟨2,0x6bfe326812ec758dd58c,0x110201010001,[.raw 2 0x35fddfd 17 0x134022404023c0137013602310127030b]⟩,⟨2,0x9aa7fef2f92c9043cb74,0x1201110001,[.raw 2 0x3f7d5fd 13 0x193d012b012a19070138020c04]⟩,⟨2,0x3cee75d9f7481af810518,0x110210000111,[.raw 2 0x35f7fd5 13 0x1938012b012a1907013d020c04]⟩,⟨2,0xbf6bc114d11bfb67f1bc,0x1110210000111,[.raw 2 0x15f7fd5 13 0x1938012b012a320c1909013d02]⟩,⟨2,0xf629a7488eaa954f68dc,0x1112010000111,[.raw 2 0x15f7fd5 19 0x323c32391933012b01280a18280e4b0f013d02]⟩,⟨2,0x2ffa595d2a7e3cc6879ec,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xd205683bf6f034e2ffe4,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa3d0f3b053905350a33052f0a2406190415280c1415013002]⟩,⟨2,0x147a72831c761c064642c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x8866fe9e980cdadb25ac,0x10110101102,[.raw 2 0x3dd775f 34 0x4b3d323b7d3a01fa3501c833112b042a032832275a1f1e192816141503c21b013202]⟩,⟨2,0x61d94f9dc0a279eecadc,0x100100111002,[.raw 2 0x37df57f 25 0x323a193919333232012b0128642432233211012f020c020606]⟩,⟨2,0x57742cf650f579b0f7e4,0x1100100111002,[.raw 2 0x17df57f 23 0x1939193332323231012b0128642432233211012f020604]⟩,⟨2,0x35c8f6cf6a80683154bc,0x110210001110,[.raw 2 0x35f7f57 13 0x13802193d012b012a320c1909]⟩,⟨2,0x20748f9066922b2f15178,0x110110001120,[.raw 2 0x35d7f5f 16 0x13802013d0132012f02240223020c0c]⟩,⟨2,0x409e88f175731892d2234,0x101201010001,[.raw 2 0x377ddfd 13 0x12d02013c0137013501270209]⟩,⟨2,0x8eb10b8710616fd5eacc,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0x30fc7349ca4568f62138c,0x1101121000,[.raw 2 0x3f5d77f 21 0x13d0219381932192f012b012632243223320c1911]⟩,⟨2,0x16402ac56bf48c51a18e0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x73b5e87b3ebcea1d3f30,0x1110100201100,[.raw 2 0x15dff5f 32 0x133020c0404f13a04f12e1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0xc0c98651960526ca68d0,0x1001010210011,[.raw 2 0x1f77df5 36 0x1963c193a7d3919324b31062b012801fa226e190a180a160a10320d03a91b0133020604]⟩,⟨2,0x21785f75b71eb8ef69b44,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x133021386a30f76e06098,0x110200000111,[.raw 2 0x35fffd5 16 0x1330132012f022408013d020c020706]⟩,⟨2,0x4297d9ef02e3c0c72050,0x1001210100110,[.raw 2 0x1f777d7 12 0x13c02013a01370134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4793.length) := [(0x2f6dbe9754ace34dd0c1c,6,41),(0x7de93d502fe5825a2788,6,42),(0xb601a60b3f5f811a7cb48,13,14),(0x49aaaf29cc676214b12e8,13,31),(0x285b2c54609c78db114e,13,43),(0xa5e79e3b76259817f868,14,14),(0xb3ab565553a3033482760,16,16),(0x1a223eff8f37159e9ecb0,16,22),(0x1d5097343bed1d05af6c0,16,43),(0x244f3a8460dd35e1bc7c8,18,50),(0x730701c0fc02bb03da3a0,19,50),(0x320498c1073cdb782ce20,20,25),(0x7d44c67b9b036aa390af0,20,53),(0x1210bcb74a64145522bd44,21,47),(0xc459374e7f2ca194ac00,22,25),(0x29f661457b938628c7b1c,22,56),(0x1eebf4351233be8403f68,24,25),(0x138e83e7a954d2fd1eb0,24,40),(0x3a0291f9098b068780dd8,24,55),(0x3b05f998cae46f493f6c,25,42),(0x23351cc6e64271ecd5bc,25,43),(0x49c1b25be53c1133a6e8,26,43),(0x622a93c693afb5fe1ca0,26,57),(0x176178f790324e89fc534,29,54),(0x2c95cc16130d26aea700,30,30),(0xdad6af3875be2a1e5be8,30,31),(0x380552f2ce26ca8207200,31,31),(0x2181ef14352e6a8fe4774,31,56),(0x78975c9b6984b8de2b5ec,31,57),(0x13c1e75c09d73dea6104,32,42),(0x263f4dbc68f4280f79e4c,32,45),(0x8e3447cca8d82a9293d90,32,48),(0x2bcfa571f9c6db04b6974,33,57),(0x2d3c45438d05f21e877e0,36,38),(0x3907eb481965ad2b65aec,36,42),(0xe76c4dbd86ce084bb4de,38,51),(0x129825b9411572d1b216e,38,53),(0x431d9de5499fe1e73c8c,38,57),(0x155f71ded342d22269418,38,61),(0x2ccdcd5ad5d20544e7da,40,43),(0xff407ab31c2a93015bec,40,47),(0x58f2116d5c13b6e626b2,40,53),(0x1649a975788fab4a6d84,40,56),(0x42d8d51caad75233e014,40,57),(0xfca977d257091250c234,40,61),(0x961e2c7c1c4ee5008bc,41,43),(0x1a136fa6170f1ebacc3ca,41,57),(0x131432419dcef1c18eb74,41,61),(0xb804cd4bceaceb659b9,42,43),(0xf9dafc17812df5b67dca,42,47),(0x1c670489d40c4cd38ce8,42,50),(0xb70ad1a4f162bd1726a,42,57),(0xc2fca089eda6d83e942,43,43),(0x8670479cfadebbad6f1d,43,50),(0x1208d7a218e3c3bbb20d3,43,54),(0xd403f5cd6489d847f222,43,57),(0xfda15f00c8a80b6a97f,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4793

namespace W113Vega13.C08.N4799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x61a7166724465ca,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x40fb49cce85cd8,0x210111001110,[.raw 2 0x3dd5f57 16 0x13c0139013806013d0131012d022308]⟩,⟨2,0x84e6a774d17b52,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x8f4ddf216ffe4b,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x11958c8ed496295,0x110101201100,[.raw 2 0x35ddf5f 29 0x13c0139013306193d19361931192f012b012932221e190a180a106415]⟩,⟨2,0x19bcf1e64344582,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2b64a12800f5cbd,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13e021936192f012b012632230a1e141b140e6411]⟩,⟨2,0x3e1b4710d331b1,0x1000101111200,[.raw 2 0x1fdd57f 12 0x13e013c013906012f020b04]⟩,⟨2,0x233697cb4474f2a,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0xea8c099d0552b6,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0xd79fe1ade69ee2,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13e021936322f192c022b01290126141e1e0d6411]⟩,⟨2,0xcd1a669749b528,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0x17619cf153177b4,0x100101111002,[.raw 2 0x37dd57f 23 0x193932361933012b012864243223320f01350132012f06]⟩,⟨2,0x1037bff28739578,0x1102100111000,[.raw 2 0x17df57f 14 0x13d0131012c06013c0139012f06]⟩,⟨2,0x1437200962e5d8,0x1102101110000,[.raw 2 0x17dd5ff 14 0x13d0139012c0601360135012f06]⟩,⟨2,0xcfc8e6654caae,0x1102101111000,[.raw 2 0x17dd57f 17 0x13e013701320131022c0125030d012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4799.length) := [(0xef71a0a6f77e22,3,38),(0x34866c0b05a84b2,14,47),(0x3931ea9e0c08c00,14,53),(0x3e77425a56e62a,14,57),(0x9a83ce7108a849c,15,60),(0x53805e9cf63591a,15,62),(0x400d1bb1874eeca,16,62),(0x96effc4638a7d3a,17,60),(0x40f2ba90ae9e34,17,62),(0x22791cc0e0e7f14,18,47),(0x14b152d763928bc,18,51),(0x8e9df38323ea968,18,52),(0xe8a7c75f995aec8,18,62),(0x74c272729e8786a,19,54),(0x8ee277629b55e06,19,62),(0x45b9ba4b4dc8464,20,25),(0x4870c86db7572e,20,43),(0x314404f5c1da6fc,20,51),(0x4fc793b2f6d972a,20,52),(0xb3718854cc513a,21,57),(0x3b66d0a8e7a7992,21,58),(0xacc18764d66c8a,21,61),(0x58c2cb4ef824e2c,22,49),(0x2c8ce6c013b0f54,22,51),(0x1d2fc0d055dd864,22,53),(0x74e1538406f77e0,23,51),(0x178fc9d6acbe5e8,23,52),(0x11f6b3ee6049d88,25,25),(0x341b17cf7aa9984,25,29),(0xeb0019945204268,25,36),(0x14a9cdda0ff4e21c,29,51),(0x8261390a5d32c88,29,52),(0xafb38f80dbcbecc,29,57),(0x352e6922196f7fe,30,54),(0x507dbd178d2f03c,31,51),(0x1ec804b6dd10566,31,52),(0x58974f7fb196602,31,60),(0xe3d9025cb0a68c,32,62),(0x4ec760d1b8f46c2,33,57),(0xaf8eb119ff2d7d6,35,47),(0x21eb6cfad777d44,36,40),(0x139a7c5f364be7e,36,43),(0x231dfb8c711e8414,36,52),(0x1a78185d61972bf,38,49),(0x7ea8417469f7e4,38,53),(0x1df3478088ff99,38,56),(0xa493472f363b80,40,49),(0x12fd84829706530,40,54),(0x119164e48844bc3,40,60),(0x36dcf9ccb07325,40,62),(0x37ac5d6557e78d,41,54),(0x88c9362d1dee99,42,49),(0x1b254a550339764,42,51),(0x8e0f48cebe2750,42,53),(0xeb1477c3fa4898,42,57),(0x15721e7427cb2c1,42,60),(0x10e1c2e76ab0eda,43,47),(0xc6377971a3cc91,43,49),(0x1c05550d46c5b5,43,54),(0x21b38c620898fd,43,57),(0x1543132fd81d1b1,43,60),(0x7c429887c1383dd,45,45),(0x64e6ecc0c91d20,45,62),(0x58b0b47664adfc8,47,49),(0x126c8ac029040b76,47,50),(0x107bf4afc86ae4d0,47,55),(0x6510d0c1b78452a,47,57),(0x1845bc552d09a7e4,48,62),(0x118bd3afab1b3ea3,50,50),(0x4c4bffe4bcf5ce2,50,51),(0xf706e843a7bfc0d,50,58),(0x9f33f9910dd8584,51,59),(0xdcc4937e25b7010,52,59),(0x17ee0f7b08a2360c,56,56),(0x219ca4cf65d5925,58,62),(0x16e25ec83bbb97b,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4799

namespace W113Vega13.C08.N4801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x83c8eb84c7bc37a3d6184,0x110201001110,[.raw 2 0x35fdf57 11 0x13f021931012b01291907]⟩,⟨2,0x2e47c6b1c17265e3df29e,0x110101001120,[.raw 2 0x35ddf5f 25 0x13f02193d19361931192f012b012932221e190a180a106415]⟩,⟨2,0x9dd4832dbf553c180399e,0x110210001110,[.raw 2 0x35f7f57 29 0x13802283f143d05391435143414332331142d012b1819021402121919]⟩,⟨2,0x2b5c9ab6147e2d3722b26,0x110101001210,[.raw 2 0x35ddf77 21 0x13f020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x8b6a0e86d854ac946ea98,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x538e0bbd5d43b1e6e5644,0x110110001120,[.raw 2 0x35d7f5f 32 0x1380201873f413d05394134463305327831032b54190216041402120211501b]⟩,⟨2,0x7a41b878de1d8bdec66a8,0x100100121100,[.raw 2 0x37df75f 23 0x130020a3f053d05350534052f041902180217020d0a13]⟩,⟨2,0x8b3bc1b98a8d2cdcf9ffc,0x1001010110021,[.raw 2 0x1f775fd 25 0x193d19361931192f012b012932221e190a180a106415013f02]⟩,⟨2,0x2285d4268354cad747a46,0x1001210110001,[.raw 2 0x1f775fd 11 0x1931012b01291907013f02]⟩,⟨2,0x6d450840cdfeae60024b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013e020c04]⟩,⟨2,0x997541e8d9fcd01370bae,0x1002100111100,[.raw 2 0x1fdf55f 25 0x283f143d143414332831012b10190818021402111915013e02]⟩,⟨2,0x54db9d5aa12f4881e1bdc,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013f02]⟩,⟨2,0x5acfac291e0b33b588b00,0x1101001010012,[.raw 2 0x177ddf7 29 0x1320201e13503a93301e12f0b2b012a501f141e461964170a1603db15]⟩,⟨2,0x6e5d78e6109072150b54c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x14757e0b5017e52843a52,0x101201010011,[.raw 2 0x377ddf5 32 0x3c3f0f3d2d38143605321430142f782d012b021d20191014121301961b013502]⟩,⟨2,0x840d9db27c12afe50162,0x1121010000011,[.raw 2 0x1777ff5 29 0x13e013d013106283f143514340f330531012b04201019061802141915]⟩,⟨2,0x7d206b1692c6c4bc73510,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x10117d3217f5aa50b63c2,0x1101000210001,[.raw 2 0x177fdfd 27 0x13d0131012d0223080a3f0535052f05270220021e041902170f11]⟩,⟨2,0x1ea51c333c2427c96eec4,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x299a3ab3441b76b73d24,0x110101020001,[.raw 2 0x35ddffd 33 0x134022404413f233d1e3814360a320f2f01266423101a1a192a180614020e6e1b]⟩,⟨2,0xd64248293a7225fe9d84,0x110101010002,[.raw 2 0x35dddff 33 0x134022404143f0f3d0a360a330f323c310a2f012b2823081f0c19061602102d1b]⟩,⟨2,0x272a690b26892a10c5666,0x120101010001,[.raw 2 0x37dddfd 31 0x1340224040f3f053e053d053b053505340a31052f14230419041802140f19]⟩,⟨2,0xbb113653ddb3854556042,0x110201010001,[.raw 2 0x35fddfd 31 0x134022404143f0a3d0a3805362d310530052f0527021a0a19041404132d19]⟩,⟨2,0x26a526ba32fa9742576ee,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x1873f413d05394134463305327831032b54190216041402120211501b0133020704]⟩,⟨2,0xa8259b21ff7a53941385c,0x1110100001210,[.raw 2 0x15dff77 37 0x13f013d0131060c8e3906b93606872f322c652b042a25260baa2302de1e281a28150cf217]⟩,⟨2,0x12704e2fcb00a888ca1fa,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02193f1e35012b02210c190c140c103c0f]⟩,⟨2,0x366ff75e955876a3e7eba,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x6066e17729c83be32424e,0x110200101100,[.raw 2 0x35ff75f 25 0x133020a3f053d0531052f052d0a24041902180217020d0a15]⟩,⟨2,0x1a1343942955135324b28,0x10211000111,[.raw 2 0x3df5fd5 31 0x1963f323e4b394b354b2f062b012964240a1f1e19019615013d0131012c06]⟩,⟨2,0x185c01c8520b0df7a1478,0x11010000112,[.raw 2 0x3d77fd7 25 0x12f02193919371936193319321931012b0128642432233215]⟩,⟨2,0x3aedfbff0c3ffd1a90808,0x21010000111,[.raw 2 0x3f77fd5 10 0x12f02013a0135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4801.length) := [(0x70a1b6ae1012b0622dc10,13,14),(0x77606958817abfa1dbc80,13,54),(0x9feba496e5da25c1d2924,13,62),(0xcd97035007fa1a1859848,14,22),(0x29f07e63fcc69d43829b0,14,31),(0x2303d9ca401163fe02246,14,43),(0x1174c0def6754e563ae5a4,14,59),(0x2450289733630e8f34586,15,43),(0xc3a790744eb115973c8a8,16,16),(0xadb5b40e111955988ba7c,17,17),(0x19f43e53c0c0f5a9b16b4,17,18),(0x6ab032aea4e4e092d7c8c,18,24),(0x540ca6d46073a9624db46,18,43),(0x25d7c544fe18b2b496944,20,43),(0xa0aee3f4ef98a7271e594,20,57),(0x5f4c130557d0c67bb150c,22,22),(0x152637917925b97a0ec1f4,22,24),(0x5211e1ce6aeb993a5062,22,43),(0x79cc08e99a3745d626658,22,53),(0x170b8b6ba3e1304890382,23,40),(0x1f429c7ae505fec4c8998,24,42),(0x5b1cc89a725cbdf24aa6,24,43),(0x12d79c32f2289b3ff8bf5c,25,25),(0x14e4685937562ebbabed2,25,38),(0x12ed087bc3ab2f18b220c,25,42),(0x1abd13e93d3ba07e7b2a2,30,51),(0x1a2a3805efda7335bbe64,31,31),(0x126a5ebfb3d3ff184d2828,31,52),(0x162f477c6270fb0ebdb0ec,31,56),(0x80ff37c4f93fa834f4ba4,33,51),(0x71fa57a426c6ad50aafa2,35,41),(0x11e4727e6df118e130d0a,35,42),(0x5421678ff278ba9809a8a,36,38),(0x2aadef33e9a4ad547622e,38,39),(0x336558e984e870caa83a,38,43),(0xcc34a2fe7accdae0bf0d1,38,49),(0x4d7cb4de274cbbe4a7c35,38,51),(0x305a550721aa18d48d087,38,54),(0x2a660734a82874157a2e9,38,59),(0x1617c59c86af2fd5c63b6,38,63),(0x2492c9989ed4c5759725,40,40),(0x15d2684937031b9d1398,40,43),(0x338d889e1a32542fd2b60,40,47),(0xd2783ce733f9f8da5382,40,49),(0xf5cff7b6ab36471b015a,40,52),(0x2ff00ed6bb33752f696c,40,53),(0x5d6d09498f809a8ed00b,40,59),(0x67b9baa09b139922e8b6b,40,63),(0x1feaecb169a6e271216c6,41,49),(0x39a3cb28919314dc9a33,41,51),(0x71767e8bddf0f0ce03333,41,52),(0xbb66ca47165876bc41b1,41,54),(0x43004df36ec3a0ef784b9,41,57),(0x1fb9a0a037f6d6345842,42,43),(0x281c270fde6f1ad44da14,42,47),(0x10a9a49eea0f88362372f,42,53),(0x67b6ebdbf22d6d9bdb33,42,60),(0x90ed7a57e5a27b11aa4c8,42,63),(0x43a34c9ae350a4eed763,43,43),(0x441fc7a8b8311417f9e0,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4801

namespace W113Vega13.C08.N4802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x739ace18bf30d3a6d9c38,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x6ccdc862769819685b658,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xbe1b3752f2d1f92044b50,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0xbd7902325e4268fd991c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x3ec2f9ad56e00f2173928,0x101201010011,[.raw 2 0x377ddf5 10 0x132012d012706013502]⟩,⟨2,0x190c9f32911a9aca59ba48,0x110100001112,[.raw 2 0x35dff57 23 0x1370136023301320131022f0424020f013f013c013906]⟩,⟨2,0x2e6028efac0e98dfecaca,0x110101001112,[.raw 2 0x35ddf57 16 0x139013701360133012f02240c013f02]⟩,⟨2,0x83001fba060399cf75376,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩,⟨2,0x32b5b3e59afe7f02d74f0,0x201001011011,[.raw 2 0x3f7dd75 27 0x13602283f053e2d3d32391e382d3301263c241423041e080e4617]⟩,⟨2,0x60c6b9039a8a17bf4aa6c,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x1a67adf2acb10417e332f8,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0xab4319364a3a97db837a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013e020c04]⟩,⟨2,0xacf63bc1327d9144cff78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013e02]⟩,⟨2,0xd820694d8215ee2f64c98,0x1001010111002,[.raw 2 0x1f7757f 20 0x13f0136013506013c013901330132012f02240c]⟩,⟨2,0x14ee918817ccbb691a9732,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0xad36f224a470f5057b60,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0139013006012f020c04]⟩,⟨2,0x2dc2c6db16ec38e575018,0x211011000011,[.raw 2 0x3d75ff5 8 0x13e020130020c04]⟩,⟨2,0xca27879a94b833a8723de,0x1211010000011,[.raw 2 0x1d77ff5 14 0x13e013d013106013c0139013006]⟩,⟨2,0x890cbe3b850c6c91289aa,0x11010000112,[.raw 2 0x3d77fd7 25 0x12f02193919371936193319321931012b0128642432233215]⟩,⟨2,0x499c7467173a17063f4a0,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13f02013c01390133013201270a]⟩,⟨2,0xc32be2075b18ebb11e5b6,0x110120001110,[.raw 2 0x35dff57 10 0x13802013f013c013906]⟩,⟨2,0x1ec9225d5b6b442f84ae8,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x8432eba2af302dd1190fe,0x210111001110,[.raw 2 0x3dd5f57 14 0x13c0139013806013f0133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4802.length) := [(0x1fcbd9b139b0906b0c2e00,13,54),(0x1202290aa820fc6d1ed78,14,24),(0x31d3d5261e04c7d415f90e,14,47),(0x1c303687321bbfdf4c97c0,14,55),(0x14fd3790c9f05e0ae20db8,14,56),(0x5f12d60ea61cc5e1b0d2c,15,61),(0x2e12b732f57e4c30d2191c,16,61),(0x1846bf34ae27f887a1f4f2,17,50),(0x13db871cde4d974836021a,17,61),(0x5eb7657c1c41f58e409f0,18,24),(0x76cdbe84c9732f0009c6,18,43),(0x19e1517e6043d3b7025e50,18,61),(0x878d9034e469599c597cc,20,49),(0x21d97311fd8dda44a60d04,20,57),(0xb1f33bf3150a775a6b632,21,47),(0x400f16aed51d254494aaa,21,57),(0x2b00e713b1992ade4dcf4,22,24),(0x136e703331efceaa76330a,22,53),(0xef45bdbfe75749a0cdb0,23,43),(0xa7167f64814d5fc281942,23,52),(0xfe0322ff7fb3de17bb4c0,24,35),(0x5ddc12297c0fe0042a5194,24,51),(0x1a4821aeb7e0b52312c714,24,59),(0x1fd26a7cc82591b4137d8,25,25),(0x17fd467f57ca983f78547c,25,32),(0x815ce89c7e21dd7b8cbbb0,25,35),(0x3d067641199d92aff0d4,25,38),(0xda039ca1f05809674aec2,25,44),(0x115bf95c08a425ac37f37a,25,52),(0x19db5b8ef5800ce500086,26,59),(0x4c82c48092889ad0ca54,26,61),(0x288a1966825ba39340777e,29,45),(0xa60c7fc81a8fc50fcb9ac,29,47),(0x435a93a48c58dd6d54ecea,29,57),(0x88e2b370a74bedccbd000,30,32),(0x16b93bc45b97fd0e86906,30,54),(0x15273005470f9928352c6,30,60),(0xb7639faaed4f7291833b4,31,33),(0x99648c1829416174d97e6,31,45),(0x11903ff8457a089312da56,31,52),(0x55655dc8a947816ab0910a,31,56),(0x4fc37cf28eb0db1cfb0b1c,32,51),(0x661a7ca78aebe64ce00ee0,33,50),(0xc07333f4ce70ba63a199a6,33,51),(0xa41200a28400e4de03a56,33,54),(0x15e0fcb627523ebe490b4,35,38),(0x20449df4d19d62828c2c42,36,38),(0x94c9a765d2ce727e4911c,36,42),(0xb95af405c68ae60f45060,36,43),(0xa683aefef9f482f412d39,38,49),(0xb0501b1afded3eb982621,38,54),(0x3ab26fde2032a7fec52da1,39,51),(0x106839bed6e89a946bb3,40,43),(0x1cdd3b45bd0e7b8493daa,40,47),(0x44207947c667c5dc5ecf9,40,52),(0x81ee6a8cd4da7ae54185d,40,53),(0x7486a834571af28cd1fec,40,60),(0x20a86e20cf2e4b9f078a1,41,54),(0x5a9a2cd0fb08d44de10c4,42,47),(0xbb01f575ba7ef5110209,42,53),(0x4a395f0efe7d70e2eb2dd,42,57),(0x743be6bb5d79955bc6f0b,42,58),(0x4c8c8b73483a76a5ef715,42,60),(0x177dcc7ba8ab921ee020,43,43),(0x2ceb4837613e80edebba4,43,45),(0x1ee8d0bd561724bc13c61,43,55),(0x66d6b59adcd1f06edb169,43,60),(0xb724b57222ef5fdd881f5,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4802

namespace W113Vega13.C08.N4805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1310cec,0x210110101100,[.raw 2 0x3dd775f 10 0x13f0135013006013202]⟩,⟨2,0x20de91a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x471fa99,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x6e142fc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1999ac8,0x110101020001,[.raw 2 0x35ddffd 31 0x1340224041e3e0a3b14380a361e321930142f0a2e1e230a19181806144119]⟩,⟨2,0x9c2b82a,0x110101010002,[.raw 2 0x35dddff 33 0x134022404143e0f3b0f362d33233241311e2f012b0a240a23081f12190210321b]⟩,⟨2,0x69f1918,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013f02]⟩,⟨2,0xb4c312d,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x1983234,0x211011000011,[.raw 2 0x3d75ff5 8 0x13f020130020c04]⟩,⟨2,0x9cb21b0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x45da54b,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4805.length) := [(0x715f6,0,0),(0xe3115,0,1),(0xe2e94,0,2),(0xe2ceb,0,3),(0xe2bc0,0,4),(0xe2dec,0,5),(0xe2dc5,0,6),(0xe2df3,0,7),(0xe2bbf,0,8),(0xe2bcd,0,9),(0xe2be2,0,10),(0xe2a92,0,11),(0xe2d8f,0,12),(0x718fe,1,1),(0xe2f53,1,2),(0xe2cea,1,3),(0xe2d5b,1,4),(0xe2d25,1,5),(0xe305a,1,6),(0xe2eac,1,7),(0xe29e2,1,8),(0xe29f6,1,9),(0xe29b1,1,10),(0xe289d,1,11),(0xe303a,1,12),(0x713c3,2,2),(0xe2ca9,2,3),(0xe2e82,2,4),(0xe3129,2,5),(0xe2e5b,2,6),(0xe2bff,2,7),(0xe2c6d,2,8),(0xe2c54,2,9),(0xe2c5c,2,10),(0xe2880,2,11),(0xe2e5d,2,12),(0x7167d,3,3),(0xe2cc3,3,4),(0xe2d2a,3,5),(0xe2d06,3,6),(0xe2cec,3,7),(0xe2d12,3,8),(0xe2d01,3,9),(0xe2cf3,3,10),(0xe2d13,3,11),(0xe2d2c,3,12),(0x715da,4,4),(0xe2c43,4,5),(0xe2c79,4,6),(0xe2ccb,4,7),(0xe2d43,4,8),(0xe2d10,4,9),(0xe2d80,4,10),(0xe2d42,4,11),(0xe2c69,4,12),(0x15cf4a90,4,49),(0x71565,5,5),(0xe2dc1,5,6),(0xe2e5a,5,7),(0xe2c08,5,8),(0xe2bcd,5,9),(0xe2bca,5,10),(0xe2dc8,5,11),(0xe2e04,5,12),(0x71767,6,6),(0xe2e7e,6,7),(0xe2b36,6,8),(0xe2b56,6,9),(0xe2b43,6,10),(0xe2aa5,6,11),(0xe2eda,6,12),(0x84c8056c,6,51),(0x716a5,7,7),(0xe2c50,7,8),(0xe2c67,7,9),(0xe2c3f,7,10),(0xe2af9,7,11),(0xe2e7c,7,12),(0x71716,8,8),(0xe2e2a,8,9),(0xe2e18,8,10),(0xe2faa,8,11),(0xe2b50,8,12),(0x71728,9,9),(0xe2e18,9,10),(0xe2fb0,9,11),(0xe2b3b,9,12),(0x7170f,10,10),(0xe2fa8,10,11),(0xe2b35,10,12),(0x717ba,11,11),(0xe2ab3,11,12),(0x71789,12,12),(0x285660,12,43),(0x126b9b38,14,47),(0x525b9b2,14,59),(0x171d9c6b,14,62),(0x2f99979d,15,36),(0x7965b9d,15,49),(0x175919a0,15,54),(0x61cac,15,59),(0x54d3ef0,17,49),(0x10e400f8,17,54),(0x4fb125b,17,59),(0x5684e8,18,43),(0x6220909,18,62),(0x2b11ab,20,43),(0x107750f2,20,61),(0x168bd083,22,53),(0xae1e4fd,23,61),(0x4f7ff295,24,35),(0x10a1be3,24,51),(0x258662d,24,54),(0x1c67a89,24,59),(0xf241d66,24,63),(0x106a727,25,43),(0x11daca03,25,54),(0x71a6d59,25,61),(0xd0c44d0,26,59),(0x2ae9d3d,26,62),(0x18babe66,28,36),(0xdf69897,29,61),(0xcdb3fa8,31,47),(0x2276223,31,53),(0x704864b,31,59),(0x39832d6,31,62),(0x30a35362,32,36),(0x2edd6d6,32,49),(0x3b5aebc,32,54),(0x408058f,33,49),(0x66d512a5,35,62),(0x4ba6ea8,36,38),(0x3c29a0ef,36,39),(0x30c726d0,36,44),(0x6cf34f0b,36,46),(0xa509a9a,37,61),(0x1be97bb,38,49),(0xccd68a,38,54),(0x6ab46,40,43),(0x9cc320,40,60),(0x1ebc4e9,43,44),(0x1609fa3,43,49),(0x12a957,43,50),(0x19f8bd6,43,51),(0x21b8ba3,43,59),(0x101035b,43,62),(0x2935f24c,44,54),(0x2cf3da52,47,51),(0x12bd5d00,47,52),(0x28220e3,47,57),(0x3ee87cb5,47,63),(0x88cd1f0,48,59),(0x6b8bdda,48,62),(0x3311c4c,49,55),(0x312606ce,49,62),(0x49032de,50,62),(0x2c85a4b,51,52),(0x3e61926,51,55),(0x4262051,51,58),(0x28a7efc2,51,62),(0x50fee03,52,56),(0x1e1c75f,53,53),(0x8cbd50d,53,63),(0xdf43775,54,54),(0x86e63f7,59,62),(0x94382cea,60,63),(0x36cf6b30,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5cad4c7,![2,1,-1,0,-2,2,0,-4,1,1,1,-2,0]),(0x1fa96,![35,-19,40,1,-21,-36,22,-1,3,3,4,11,22]),(0x4591a,![1,-4,40,0,0,-27,-6,11,-8,-8,-8,19,-6]),(0x144ad8,![16,40,16,0,-5,9,24,14,-19,-19,-19,-31,24])]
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
theorem conclusion : AffineWireTree.Solves t4805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4805

namespace W113Vega13.C08.N4806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb27303b02f99d92b91fa,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x2ac8b05329815a04ca7ce,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x3b8b3d62c07469a0ee170,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1b0dbef5c2137aeb0933a,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x1bf54aed12b53cbfbf2a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x15fd54c3b527e0cc56da6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x840c3bb2a9b8ada0fd18,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x6928d94ff2e956fcbbf4,0x110101020001,[.raw 2 0x35ddffd 31 0x1340224041e3e0a3b14380a361e321930142f0a2e1e230a19181806144119]⟩,⟨2,0x517ce11124a26de6c8c2,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x3a189cf72d9c3ae58d148,0x100101111200,[.raw 2 0x37dd57f 12 0x13d013a013006012f020c04]⟩,⟨2,0x2a4a3fe100f25678d457a,0x1201001110001,[.raw 2 0x1f7d5fd 17 0x193919333232012b01283223320d013802]⟩,⟨2,0x573a4f59f2c9633bdeb68,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x6c46d08687d29543d834,0x101201010001,[.raw 2 0x377ddfd 24 0x12d02193f01963e062b012901fa240a1f78143c1003c211]⟩,⟨2,0x308207758d2c948b410da,0x1000200111100,[.raw 2 0x1fff55f 12 0x13f020136012f0125022408]⟩,⟨2,0xa5647cc37ccf66d78a26,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x13f02193c3238323619344b33322f032a0228192532230a1e32197d19]⟩,⟨2,0x116a13466608f2e30f6,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x5c3227d268863cd164a2,0x100101111002,[.raw 2 0x37dd57f 23 0x193d193619331932012b0128642432233211012f020c04]⟩,⟨2,0x7c205f2844c9e8e2d26e,0x201001110001,[.raw 2 0x3f7d5fd 10 0x12d0223040138020c04]⟩,⟨2,0x4f94dab5ab8bba342028a,0x110110001210,[.raw 2 0x35d7f77 27 0x13802503f283d1439283414333c32032b28231e150611080e7317]⟩,⟨2,0x1abff60accc90f6d967b8,0x1100100111002,[.raw 2 0x17df57f 18 0x13b0131012d022402230a013d013a012f06]⟩,⟨2,0x763614b1d5214655d24e,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d022402230601370131012f06]⟩,⟨2,0x13fce4690b1967694420c,0x1010010100112,[.raw 2 0x1df77d7 27 0x53f053b05350a330a2f14240a230619040e0f1301360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4806.length) := [(0x5aad481b426f7e838c66,3,40),(0xe0d46915456fd2edc500,3,43),(0x4f61e145c65187564ffa8,14,14),(0x508d3b08129a0e57a3e66,14,59),(0x5f0fd9eb6b605b615390,15,59),(0x74be3ef013af8e6816406,15,60),(0x7b5055dfbf0c7c0c929e6,15,63),(0xf0496a0fe1c0e7d0d1420,17,54),(0x1832862b94d29f94f7b9c,17,60),(0xb04bf03586478a5be382,18,60),(0x118bfdbf6131ca39199556,18,63),(0x79e95807feaf183fecb8,19,50),(0x144a054db66ba978febc2c,20,51),(0x208c82aa94941079b00fe,20,61),(0x6cbb19dbf16cab38237da,21,49),(0xfa9c7e9c3f1e1c4cdfb6,21,57),(0x48b8748466267f4efa51a,22,49),(0x2db39f006e8566a6899be,23,61),(0xad8adf554e11ac46b9ac2,24,62),(0x5c101d4e54746a191e744,25,25),(0xdb9f42c75da546be4622,25,50),(0xc8dd6b93c118f141c230,26,59),(0x2cd33fed37e3ddc99faac,26,63),(0x2b6aa767a55652f957ade,27,52),(0x61e55c3549ed90571bcf4,28,45),(0xa2e885dd2dfa13e780a4,28,61),(0x8ecf084447083f8f819c,29,45),(0x21f8b67df55c2e114d5b4,29,52),(0x34b1c0783ece35e1cf092,30,61),(0x4053b6468ab8249420760,31,31),(0xd1f54cb931fe72b7bac,31,43),(0x10b03e066d02eb1bf45e04,31,52),(0x9fcc53a6b392dac1d40a,31,60),(0x31b8ae49a0a61a78b9472,31,62),(0x1558d80e0ca995fb8b2248,32,36),(0xc0935fe8f9185c523ea,32,63),(0x2b3b320a9025d4eb24c2a,33,51),(0x2c9138e109144840ef3e,36,38),(0xc5efb682969f0038c429,38,49),(0x1df744cd73334c6d62356,38,54),(0x8daa25443a4f17bcce8e,38,56),(0x1376900754d83e283fac4,38,61),(0x240bf349df1c5dc63814a,38,63),(0x59f64605a17a4b2565eb,40,45),(0xaab4094438701a896389,40,47),(0x26166b25a69040116f11,40,49),(0x329237f88f1e2f26f0dd,40,51),(0x2379b30a00964553c1a9b,40,52),(0x13de27b55375ce00183eb,40,53),(0x34ccccf1ae74584c7cc2,40,56),(0x11f7b70e009e07ce77082,40,59),(0xa2223c5e2c5cedf88fda,40,63),(0x47f26c4677ca849f59e1,41,45),(0x34ffcc73953673b0dbf0,41,54),(0x1abc20dd6a1114609f481,41,61),(0xe1eba3268b54d3b7511c,41,63),(0x154c689c50a589de347b,42,47),(0xa3fd5441ee19ac31440c,42,51),(0x26a97e80612352c2a8038,42,52),(0x56189eeca7018ed353b,42,57),(0x361e0185c2dce5ba6b24a,42,63),(0x80ce5ab8bdec62455f1,43,43),(0x12e55d563d651170fd536,43,49),(0xea47cc8dfe0e850f23b5,43,51),(0x208468c6a389ae27a14b4,43,54),(0x807d68937eec732b67e,43,61),(0x90ad43aa85fd66db67a5,43,62),(0xe5412847990ffbceb1df,43,63),(0x130bd9bb1736fd69b6f22,50,50),(0xa3ccd28ee64deb11c05,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4806

namespace W113Vega13.C08.N4808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x349e9,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x1dae2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x305ad,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,75634,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,11561,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,16595,0x1010110102100,[.raw 2 0x1dd77df 6 0x13502013602]⟩,⟨2,0x42349,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,89874,0x100101111200,[.raw 2 0x37dd57f 12 0x13d013a013006012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4808.length) := [(41963,0,0),(83214,0,1),(83415,0,2),(83111,0,3),(82293,0,4),(83147,0,5),(83438,0,6),(82170,0,7),(83620,0,8),(83460,0,9),(83373,0,10),(82598,0,11),(83438,0,12),(41595,1,1),(83135,1,2),(83165,1,3),(82827,1,4),(83297,1,5),(83130,1,6),(82922,1,7),(83264,1,8),(83254,1,9),(83277,1,10),(82944,1,11),(83186,1,12),(42055,2,2),(83152,2,3),(82700,2,4),(82088,2,5),(83481,2,6),(83391,2,7),(83273,2,8),(82961,2,9),(83024,2,10),(83585,2,11),(83503,2,12),(41569,3,3),(83112,3,4),(83112,3,5),(83125,3,6),(83149,3,7),(83145,3,8),(83133,3,9),(83160,3,10),(83155,3,11),(83125,3,12),(94086,3,40),(0x3bd402,3,52),(0xf5b75,3,56),(42043,4,4),(83358,4,5),(82927,4,6),(83933,4,7),(82667,4,8),(82873,4,9),(82758,4,10),(83579,4,11),(82885,4,12),(42095,5,5),(82729,5,6),(82651,5,7),(83075,5,8),(83369,5,9),(83388,5,10),(82491,5,11),(82721,5,12),(41649,6,6),(83036,6,7),(83244,6,8),(83094,6,9),(83127,6,10),(83196,6,11),(83282,6,12),(42201,7,7),(82636,7,8),(82642,7,9),(82685,7,10),(83984,7,11),(83030,7,12),(41699,8,8),(83276,8,9),(83329,8,10),(82866,8,11),(83238,8,12),(41644,9,9),(83319,9,10),(82790,9,11),(83100,9,12),(41683,10,10),(82817,10,11),(83133,10,12),(0x12fd5d,10,61),(41909,11,11),(83192,11,12),(0x23ef07,11,60),(41641,12,12),(0x6507a,13,51),(87883,13,61),(0x1ea7c,14,53),(0xb95de,14,60),(96126,14,61),(0x20b56,14,62),(93624,15,49),(30041,15,54),(0x2b46a,15,59),(78317,15,62),(0x395bc,17,62),(0xd41a4,18,63),(28308,20,35),(0x2d382,21,62),(5495,22,49),(0x7cdca,22,53),(21893,22,62),(17115,23,51),(19109,23,59),(45403,24,59),(69308,24,62),(0x66018,25,35),(0xa356b,25,52),(0x813a8,25,54),(234,25,62),(0x19038,25,63),(0x4e23e,26,54),(42690,26,59),(0x68b90,26,62),(0x37b06,28,53),(88289,28,61),(0x41d08,29,51),(6440,30,60),(0x2d6bc,30,61),(12812,31,54),(2085,31,60),(0x69472,32,60),(0x43061,32,61),(0x26c7b,32,62),(0x3798a7,35,47),(0x2fcab,35,60),(0x2bb15d,35,63),(91778,36,43),(0x61f89,36,51),(0x212a2e,36,52),(0x24bd0,36,56),(0x1647d4,37,63),(25635,38,60),(9646,38,63),(60934,39,43),(0x55c65,39,49),(8195,40,53),(16489,40,63),(4481,43,47),(32656,43,54),(18918,43,56),(11005,43,59),(0x4e710,44,63),(0x55ff6,45,47),(0x907b1,45,51),(0x133aba,47,49),(0x175052,47,51),(0x2c904,47,52),(0x2f666d,47,55),(0x34831a,47,57),(0x54ea7,47,61),(0x7e61b,48,59),(0x1a08fd,48,63),(0x4fe80,50,63),(0x1f8c1,51,52),(0xa5838,51,56),(0x79124,52,60),(0x2b93c3,52,62),(0xed4fe,56,61),(0xc4c02,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1398,![30,9,-6,0,-28,14,3,-40,16,15,15,-27,3]),(713,![17,-1,40,0,-20,-40,17,1,9,-4,-4,13,17]),(18394,![2,4,3,0,0,1,-1,1,-2,-3,-3,-3,-1])]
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
theorem conclusion : AffineWireTree.Solves t4808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4808

namespace W113Vega13.C08.N4810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x7f8786fde21eb911a7c83b70,0x1101001010012,[.raw 2 0x177ddf7 37 0x1320201c84001c83f03903d048d3503a9332a2b112a02c5270196245a1f5a17781608fe19]⟩,⟨2,0x15f872aa2426c069956ecfbe,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x545c302b4b985b6a51437fea,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x1028cbc54bfccd9d850f2898,0x112001010001,[.raw 2 0x35fddfd 10 0x1340201320131012706]⟩,⟨2,0x2690fb7243b97f914aaa6324,0x1001010210011,[.raw 2 0x1f77df5 31 0x4b3f4b32062b01290196220a1a5a191e181e141e1002c515013d013a013306]⟩,⟨2,0x4f378944372d9cee28d4681a,0x1001011210001,[.raw 2 0x1f75dfd 28 0x194032391931032b02280126322328190a0e01961301330132012706]⟩,⟨2,0x52f31d7fdb9462967162d4e2,0x210001011001,[.raw 2 0x3dfdd7d 29 0x14002143f053e1e390f3828322830052f012a0819041808140c103c19]⟩,⟨2,0x4997cf897ea4d39bc2b8b480,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f0139013706]⟩,⟨2,0xf36072908fe3abe31eaec04,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13a0131013006013f013d013a06]⟩,⟨2,0x3358acf0e7226c3a34ac5950,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x49db1c368ff64bbe3a8f31d4,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013a0131012706]⟩,⟨2,0x419e3c7e2c2ccf9132d3e16e,0x100100121100,[.raw 2 0x37df75f 29 0x1300214400a3a0a39053805320a2f0a24021d061904180614020d1419]⟩,⟨2,0x16598caad430027ea584b58,0x110100001112,[.raw 2 0x35dff57 37 0x1370136023301320131022f0424020f194032391931032b02280126322328190a0e019613]⟩,⟨2,0x6f303bf54bf9d0a406d0d22,0x100101111200,[.raw 2 0x37dd57f 14 0x13d013a013006013a0131012f06]⟩,⟨2,0x9c9d1f1dd3fb9f0d1917dac,0x1101000210001,[.raw 2 0x177fdfd 16 0x13e013a0131022308013d013a012706]⟩,⟨2,0x98ddecb98cca85d7d5b9c6a,0x1001010111002,[.raw 2 0x1f7757f 35 0x3240193f193b19334b31012b01280a1a1e190a186415013d013a01330132012f02240c]⟩,⟨2,0x7ff3014364664a5c98308146,0x110101000112,[.raw 2 0x35ddfd7 35 0x13d013a01330132012f02240c3240193f193b19334b31012b01280a1a1e190a186415]⟩,⟨2,0x7b1d68d74070307e41720c8,0x1011010000211,[.raw 2 0x1d77ff5 14 0x13a0131012f06013d013a013006]⟩,⟨2,0x229690deb6b2757b01ed3cca,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,0x27622d917c6967bcef2ee630,0x1010210101110,[.raw 2 0x1df7757 10 0x13a0131012706012d02]⟩,⟨2,0x12f3c55d07ff66e1154336bc,0x10110101102,[.raw 2 0x3dd775f 37 0x1c84001c83f03903d048d3503a9332a2b112a02c5270196245a1f5a17781608fe19013202]⟩,⟨2,0xfbc2335d840490a7c0d365a,0x10112101100,[.raw 2 0x3dd775f 10 0x1400139012706013202]⟩,⟨2,0x6f5b12c95b90b548745141e,0x1201000110001,[.raw 2 0x1f7f5fd 16 0x13e013a0131022308013d013a013806]⟩,⟨2,0xd40beb030310fd29c0deca,0x1010210000111,[.raw 2 0x1df7fd5 12 0x13a0131012f022408012c02]⟩,⟨2,0x1a164fae6e4cfcbae5e14c1e,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x9bde79bc75bbf31ef1aa326,0x1010211100110,[.raw 2 0x1df57d7 38 0x13a013901270601964002ed3e373b373801cd36373301cd31022b5a2402211817281403d619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4810.length) := [(0x36b58e16b89fa8dda85c3484,14,14),(0x3423281f4579da896fa2ff4,14,43),(0x3c0684ae5d8d9dc56fce9ae,14,47),(0xea62f7188436cd1d31edced2,14,56),(0x9c03cc51d4a6c4b397411164,16,16),(0x9df2e2765d5e41b95f36ba8,16,43),(0x449505a22686ce6c8f5ab718,16,59),(0x23fcab35a203dcab0520c8c4,20,20),(0x32697781ee47c8088c7c32,20,40),(0x83ea420cceb1456f94a7ae64,21,47),(0x695a5cdd01986878956634c,22,24),(0x23d9fd9ec6d25a896452834,23,63),(0x11cd570b37a2d742ed6cfd0c,24,42),(0x49afd2ffcc0c7dd52fbe81c0,25,25),(0x43f114b2455a7b2b9f6f3cb8,25,26),(0x50801b8c7b3a9f4b2d10790,25,38),(0x1d36c8a44d2701c17da1b894,25,40),(0x44c72156d1f2133aa71a0756,25,48),(0x7eca8aaf13c509845f7cfa8a,25,63),(0x839b87d3d53c8963dbf0870,27,54),(0x189862aeeafa3537116849074,27,64),(0xe51a2f93738c19fc4feb5fdc,28,57),(0x4b4d897af613b46b261378a0,28,61),(0x470961c92376554a273182c0,29,29),(0x553758cc4d3a6db1e275020c,29,45),(0x1e45ed2c563c33670fa1caca,29,57),(0x209776f45d09e7be317af7a4,30,30),(0xc33f811e0d86bee0dff7cc8,30,32),(0xdd7ad1e18b2d3ad28b45e2e8,30,48),(0x4e1ce97dc420c2e5347ac2c,31,33),(0x244ee3d62bf02b28d458be6,31,43),(0x6c0ca0566a3d08368e7ea552,31,56),(0xe25a7926f0395e4179f9358,32,42),(0x7430169ec85d3dd94901b4ce,32,57),(0x7a9a2b3506260e9f7820f57c,33,62),(0x9062eb90216a2964b5001ec6,36,38),(0x1f03e53739502a13067ac07c,36,41),(0xb5f7d61f9fd113f13340b06c,36,42),(0x1e7d5c6c930e11dc987c9052,36,43),(0x515e5328009668cb07fc641f,38,49),(0x7a533f7cabce6f17772fc95,38,50),(0x4e03750086d893db0dfb2258,38,51),(0x375e77433f38047998041eb4,38,54),(0xa3121c6f6ddb46998df45a4,38,64),(0x2ff624eace7e219effed1b32,40,47),(0x54d94f6c69893900861733,40,49),(0x2c9a5887135e0c2a9322a79,40,56),(0x198cc9f5b728d8a8c340f7ab,40,59),(0x3460b80b83e2b8c515cce9e7,40,64),(0x2349b3daf91567b139818c9a,41,49),(0xd8dc3977145a09916ab7c4e,41,50),(0x2b3173fa7502702c57ee5332,41,57),(0x9444cb3cd2304d9e8176894,41,62),(0x4686967cf69cbaac71c12356,41,64),(0x57af3b037ab393cf952c9879,42,47),(0x3f6320ff00f673da9e04b41e,42,50),(0x32c2b720dbdb538aef933df,42,56),(0xca46253d928c6027e5b64cc,42,57),(0x8a745c24355d58371a497a8,42,61),(0x867e7d2369fb0ab6bc219de,42,64),(0x5d24b209757c7071d7e00c,43,43),(0x35ede500cb1cd9fbb64f1c21,43,48),(0x3721891ec75cf948f910030f,43,49),(0x421c5320c56b1e00bcb2e5ed,43,50),(0x2ed734b93a5e74aece537400,43,51),(0x3a82b5eae937deef8059ff01,43,64)]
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
theorem conclusion : AffineWireTree.Solves t4810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4810

namespace W113Vega13.C08.N4812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x62db98d5fb7ea1936861d590,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x499ba058e580ac69e3cf685c,0x1201001010011,[.raw 2 0x1f7ddf5 36 0x1320201c83f193d193901af35323301af30012b012805266424019623281f141e02f71b]⟩,⟨2,0x362778e1edca955903c4147e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3c710854d9fcb6a4345378fa,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x38cc99fa7f7bb32ed8c6149e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x922f1c91f5d8d9ea8ca6e50c,0x110101010002,[.raw 2 0x35dddff 36 0x13402240401964123404b3f3736693301cd310530142f032b2827061f221a4a1901ff1b]⟩,⟨2,0x19e67d0218e136afa57c3846a,0x110201010001,[.raw 2 0x35fddfd 27 0x13402240405410f400f360f3105270a2402190218041402102315]⟩,⟨2,0x5e78b480cf5fc5fe55b08c2c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13f0139013706013002]⟩,⟨2,0x8af2584c599ac7401e863ddc,0x211011000011,[.raw 2 0x3d75ff5 12 0x13f013c0139060130020c04]⟩,⟨2,0xe4deec0d7fbf64d62fe9482,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x30b3aab8eaebd259f12d869c,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0139013006012f020c04]⟩,⟨2,0xc1873c7658082165cf56266c,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f0139013706]⟩,⟨2,0xe4e41e27a29a0053e37ae292,0x1001010210011,[.raw 2 0x1f77df5 27 0x1940193f193b012b012932220a1a1e190a187d13013c0139013306]⟩,⟨2,0xb13089f5100850fb046cd92c,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0xcf16cbe3c66af92f67b17f9a,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2337f7cb970463387b2710de,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xa49b5be230e62dd0c1cfee96,0x1110001001112,[.raw 2 0x15fdf57 35 0x1410201963f02ac3e01af3d7d39019633132b012a0729062802ac277819461804f119]⟩,⟨2,0x1cb3637f83949588294b6ca4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4812.length) := [(0x16a3746cbd5d47ad02908330,13,61),(0x10225a42a829ba568f9719978,14,65),(0x69ea49ee1ebdb012ddbd9aee,19,50),(0xa7add41363abb6ed9d3988,20,20),(0x91f4c99369fdadce3e16994,20,49),(0x1a48a81a1404af82801d1507e,20,57),(0x62860e2d1e5e149d62860600,21,61),(0x98d4da194616f83b9ae56,22,65),(0x12c7438d280d2f9c19f5a7eee,23,52),(0x9a811556019602485e16b788,24,25),(0x2a8b217285b3156ef3810a99e,24,49),(0x115fb85c3d4adf3275e267f9e,24,63),(0x1559dcf9f0cd3eea33baa4f4,25,25),(0xc62cb59eb5276a930aa2c160,25,29),(0x69b2c21aa68595c612abc4b0,25,32),(0x89a1271ee71e91b716877d4,25,43),(0x5decebb7b46d60d55e2fc0c0,25,47),(0x2efd246e17a66172d2af1a982,25,54),(0x1de284c09909df69e3900df70,25,61),(0x1a0416ba68d7b85f6ad7daf82,25,64),(0x342957660d38d6129a14b9558,26,65),(0x622c0e37085c0f5a25e579d4,27,65),(0x11efa2169a13ca04d6987fa58,28,36),(0x1ec181787ccd71139dd66550,29,29),(0x591eb7860c675eee2245b670,29,51),(0x1e02f068fef2527dbeb575b84,29,57),(0x25a4988e6ab36145cf75337ca,29,61),(0x3eb179cf84ee8f54c45341192,29,62),(0x24c1ddfbfadb23cb7e49e77e6,29,65),(0x8d500e46f66355112d96d000,30,54),(0x9301c186e1422a8478433e06,30,61),(0x14c5f6c15fc58e4e4d936fe1c,31,47),(0x12fa996ee48cac613d0a9710e,31,60),(0x2a9302b95a0fb02b4ee0b2e1a,31,63),(0x2d93bdec0071984a0b38629b4,32,36),(0x46c74f241c3e7e56fea9b3ffc,32,51),(0x1f5057e9e9ad1f9da4c7bbd0c,32,61),(0x10129cf6cd4b45d30b3018538,32,62),(0x34ccb4999c44c25ddc73be294,33,65),(0xc2b545f79c86ed565c82025c,35,43),(0x9ecf2d25030d7204d3dae3bc,36,38),(0x62a091b54871d8d8cf981086,36,41),(0x1af7a3b389555e9888297594,36,42),(0xd769ef992248e4ddbd831566,36,43),(0x5c58b7c2f59a40c6dade303b,38,54),(0x7dd8d2c8054c0091fbd10eae,38,61),(0x4f17f6e3839e4a35940f0e4d,38,62),(0x297e44df6be5047d42902ea1,38,63),(0x83fd8c97175acca50b562a54,38,65),(0x1fbd63c6220b21124f82154,40,43),(0x3df091f835ffc765e203127e,40,47),(0x4a90a7771af5a5d7dc50fe1,40,51),(0x15920d164d79be88d6b5bd,40,52),(0x3c0b6543beeb5abc1c2d4be1,40,53),(0x55b0fcd4f12013978cfc00a5,40,60),(0x1b034c5e0311453c92fed5e9,41,61),(0x98f4af23d2ea8769640ebd7,41,62),(0x438cb8025c090570c6b14d2,42,47),(0xd9f849d1f1691c4a2be4ca7,42,60),(0x2580fc19d1f22618361700e,43,43),(0xec5e9b179cb39b84b6e4ae6,43,49),(0x89b06088252d603dac1886b,43,50),(0x43c41aa007e30932a4b3474f,43,54),(0x581a6e161973051e89416a33,43,57),(0x3b6a9ab079a6f591bfaf39e1,43,62),(0x1a8598cf50305f2c9443badb,43,65),(0x64d6c22e627ea8d6d02662632,47,63),(0x2a3dd24a198d6f7fb605bc09f,48,48),(0x2452a6e7a06d934e8a53e5669,49,59),(0x289bc764a55900f76c5295006,53,53),(0x73eb4d0934f187fb512031959,55,62),(0xe87e3d887affccd9d5d2bb98,56,56),(0x691c0bd245e980ae91dc7a41,56,63),(0x5cdbbf59416b371775ecb145,58,62)]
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
theorem conclusion : AffineWireTree.Solves t4812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4812

namespace W113Vega13.C08.N4813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,72247,0x1201001010011,[.raw 2 0x1f7ddf5 34 0x13202194101963f19390196353233019630012804263224019623321f0a1e02c519]⟩,⟨2,2206,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,93908,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,55310,0x110200000111,[.raw 2 0x35fffd5 21 0x1330132012f0224080241013d013903370131020b]⟩,⟨2,36165,0x110201000111,[.raw 2 0x35fdfd5 20 0x13a013901360133012f02240c01410137013106]⟩,⟨2,52131,0x110201001111,[.raw 2 0x35fdf55 18 0x139013701360133012f02240c0141020c04]⟩,⟨2,80107,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,1559,0x1012010001111,[.raw 2 0x1df7f55 18 0x1370131012f060141013a0139013601330a]⟩,⟨2,18932,0x1101000210001,[.raw 2 0x177fdfd 14 0x13e0223020c06013c0139012706]⟩,⟨2,20802,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,92245,0x110201010001,[.raw 2 0x35fddfd 17 0x13402240402400137013602310127030b]⟩,⟨2,74329,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f0139013706]⟩,⟨2,77418,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,55066,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0139013006012f020c04]⟩,⟨2,1015,0x10110101102,[.raw 2 0x3dd775f 34 0x323f323d01af350293334b2f0b2b012a32273c1f1e193c170a16141502f71b013202]⟩,⟨2,2511,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,39360,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,6958,0x210110101100,[.raw 2 0x3dd775f 34 0x194101963f19390196353233019630012804263224019623321f0a1e02c519013202]⟩,⟨2,74544,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,9934,0x1010210101100,[.raw 2 0x1df775f 30 0x1350237400538373619323c2d012b322402210a1e161d02190213019119]⟩,⟨2,19258,0x1102100111000,[.raw 2 0x17df57f 23 0x141013b013301320131012c020c020f013c0139012f06]⟩,⟨2,14723,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩,⟨2,49496,0x211011000011,[.raw 2 0x3d75ff5 12 0x13f013c0139060130020c04]⟩,⟨2,26025,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13f0139013706013002]⟩,⟨2,23753,0x1201001110001,[.raw 2 0x1f7d5fd 17 0x193919333232012b01283223320d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4813.length) := [(6535,0,0),(13412,0,1),(13397,0,2),(13138,0,3),(13037,0,4),(13356,0,5),(13168,0,6),(12725,0,7),(13043,0,8),(12992,0,9),(13155,0,10),(13132,0,11),(13047,0,12),(6895,1,1),(13263,1,2),(13158,1,3),(12651,1,4),(13397,1,5),(13188,1,6),(12449,1,7),(13216,1,8),(13280,1,9),(13303,1,10),(12666,1,11),(13189,1,12),(6497,2,2),(13182,2,3),(12925,2,4),(13027,2,5),(13091,2,6),(13116,2,7),(13338,2,8),(13321,2,9),(13320,2,10),(12865,2,11),(13230,2,12),(0xfe394,2,36),(6566,3,3),(13284,3,4),(13258,3,5),(13098,3,6),(13023,3,7),(13094,3,8),(13040,3,9),(13048,3,10),(13141,3,11),(13063,3,12),(6644,4,4),(12719,4,5),(13109,4,6),(13690,4,7),(13201,4,8),(13145,4,9),(13233,4,10),(13482,4,11),(13184,4,12),(6611,5,5),(13130,5,6),(12874,5,7),(13434,5,8),(13433,5,9),(13349,5,10),(12713,5,11),(13302,5,12),(6566,6,6),(13181,6,7),(13117,6,8),(13192,6,9),(13107,6,10),(13130,6,11),(13113,6,12),(7018,7,7),(12875,7,8),(12901,7,9),(12880,7,10),(13817,7,11),(13050,7,12),(6554,8,8),(13023,8,9),(13024,8,10),(13090,8,11),(13042,8,12),(6552,9,9),(13019,9,10),(13098,9,11),(13160,9,12),(6509,10,10),(13053,10,11),(13032,10,12),(6708,11,11),(13107,11,12),(94083,11,54),(6594,12,12),(70959,14,25),(0x7d1ab,14,36),(0x76500,14,47),(0x1a4ac,14,59),(0x1fdf9,15,59),(0x205de,15,60),(35038,16,60),(0x38ed6,17,36),(48373,17,49),(0x6dd4f,17,54),(89777,17,61),(0x2bd45,20,35),(0x31251,20,53),(0x23273,20,57),(62676,21,53),(0x302d6,22,47),(0x1b518,24,49),(96769,24,65),(18594,25,43),(69293,25,51),(0x404dc,25,54),(0x27882,26,59),(0x6ee3f,27,36),(16943,27,60),(70279,28,60),(9088,29,61),(66874,30,36),(0x2cc36,31,47),(43100,31,58),(0x7f46c,31,60),(0x59d86,32,36),(42567,32,53),(0x823e5,32,61),(0x38548c,34,36),(1453,36,48),(0xe0f03,36,51),(4865,37,53),(2355,38,49),(18557,38,53),(2635,38,65),(2151,40,43),(28186,41,60),(31911,41,61),(3899,42,60),(10083,43,44),(81858,43,51),(19784,43,58),(15102,43,65),(28530,47,47),(0x57837,47,51),(0x2fc98,47,63),(0x22698,48,55),(0x3123b,48,59),(48385,49,64),(0x3a572,50,62),(0xd022a,51,56),(0x22494,54,62),(0xe3a58,58,62),(0x5aafb,60,63),(0xed04a,61,63),(0x874ca,61,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1104,![11,31,8,2,-22,19,0,-40,7,7,7,-26,2]),(485,![32,-7,-39,17,-28,-40,0,24,31,31,31,-21,17]),(4683,![1,4,3,-2,-3,-2,0,3,-1,-1,-1,1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4813

namespace W113Vega13.C08.N4817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1d8f377e5b6940c13715580,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x1057b0b578db339a06b56c6,0x100101111200,[.raw 2 0x37dd57f 12 0x130020604013f013d012f06]⟩,⟨2,0x8b094f7da9a4a76f01e02a,0x100100121100,[.raw 2 0x37df75f 28 0x130024b3f323a193819354b2f012b01260a1f1419140d0196066417]⟩,⟨2,0xe2c57642e7c15e74aecd14,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13f021936192f012b012632230a1e141b140e6411]⟩,⟨2,0x10a9b64ec2e613bc5164c6,0x110210000111,[.raw 2 0x35f7fd5 13 0x1938012b012a1907013f020604]⟩,⟨2,0x1a8da1cba575e75cdd7efca,0x110211000111,[.raw 2 0x35f5fd5 30 0x1963d19391938072b012a012901fa240a210a1f3c1e6e1b03db17013f02]⟩,⟨2,0xabd3d74c2933af60066e26,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x193f012b012a19070138020604]⟩,⟨2,0x310a52392ccb6a4b505cca,0x1001201110001,[.raw 2 0x1f7d5fd 30 0x6e3f193a19390f33552d022b782404200a1930150e121e0601aa19013802]⟩,⟨2,0x65883ea20a3b6d28582e98,0x1110011000211,[.raw 2 0x15f5ff5 12 0x13d02013f0130012f020608]⟩,⟨2,0x1ccd81a8f09ab26844b8cf0,0x1001100211000,[.raw 2 0x1f5fd7f 32 0x13f02193701822b432a0229012818ce231e200aa81e0a1c321a059e0e19cb17]⟩,⟨2,0x79aca982e8b014f39eadce,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0xaf7053077449961663f972,0x120101010001,[.raw 2 0x37dddfd 18 0x134022404013f013901380137012f02230c]⟩,⟨2,0xaab73276a9aa3fb0ed1b16,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x2621a6a68c0bfbde2603ca,0x1100111200,[.raw 2 0x3f5f57f 12 0x13f0130012f020608013d02]⟩,⟨2,0x65688af56b0e68affbe5a2,0x1101000010021,[.raw 2 0x177fdfd 12 0x13e013c0136060127020604]⟩,⟨2,0x339a3f1e9047c71ae4a7a2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2921483e269c4c14813708,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩,⟨2,0x23e9996991e4c4f283465de,0x1101000010012,[.raw 2 0x177fdf7 29 0x13e013c01360619353233192f012b02200c1f0a190c1702155a063715]⟩,⟨2,0x12aa61a7e0d82348dbbac2c,0x1101000210001,[.raw 2 0x177fdfd 23 0x193e323c193619331932012b0128322332110127020604]⟩,⟨2,0x19fd12df9d87fcf8094a966,0x110110001120,[.raw 2 0x35d7f5f 16 0x13802013f0132012f0224022302060c]⟩,⟨2,0x19e434bdfee3965fd9b9d0,0x1001111021,[.raw 2 0x3f7d57d 20 0x13f0136012f0224022302060c013c013a013806]⟩,⟨2,0x50987a2560da72b8e27ce8,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x4360dcc6a1bedb2ce355b2,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x1aab308975175d83a1b6312,0x1021010010011,[.raw 2 0x1f77df5 25 0x283f143a14381435282f012b08190214120d41130133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4817.length) := [(0x219fdcff7a830bb48b08566,6,40),(0xfec0b1f9b47c6b2aaa65c2,6,41),(0xafd0a98754be470537dc80,13,14),(0x520c2e9882e90b0ac87746,13,43),(0x933187903006bb37fb1c,13,54),(0x131e17e54bbbc2cf68cba68,14,14),(0x78381a321987af6dcf6ac4,14,26),(0x5b5e3411a0f4520f889064,14,43),(0x1d8d3e8d7ffc0fdd193311e,14,54),(0x24e662b21d5a9c9937294b4,14,59),(0x3df0f1aa08669d82357e20,16,31),(0x5871aa3e3da7e9962a578e,16,43),(0xbea84140bc3beb56be12f2,16,53),(0x378d33fd47b6f082a6e2c8,17,17),(0x196afbb2d3ef684d2d6a94,17,32),(0x187f1836340d302a206364,18,43),(0x346e719c4f7b32799e49fbe,18,58),(0x279b3d20128c8a18df1176,18,62),(0xe4599f74fb987f131c2b58,20,53),(0x2dc0dee895e821f753e03bc,21,25),(0x15cdd88d301515b036a3dec,22,22),(0x1719c1e4ef4ef6c1a10dbf0,22,24),(0xfdda0cf8915dcae2635fc2,22,53),(0x34489e101991c65aec637c,24,24),(0x4d0add497afe6c7f2a92b4,24,43),(0x8af9a227de4ddf4236bd88,25,29),(0x5d249dc4631955711f514,25,40),(0x136df1568aaa05d8abeef2,25,42),(0xc2d903b0fa539ca2340f2,26,43),(0x55654f117507a351900ede,26,59),(0x23695c747f8ef166e5a6866,26,62),(0xe9585282a818a871f98c,27,43),(0x19847d5b8a0ce1ef097d2c,29,43),(0x3fe73903491c85df47b4030,30,31),(0x1ce0da8227c93621c258ac4,31,56),(0x2d3a7fabbf53f27ed3df5e4,31,62),(0xce21cba09bad691533f738,32,32),(0x1e62ed54a0799121633d16,32,42),(0xcb1e383470f5162f574b88,32,45),(0x163f6898bf1f5f4605608ee,32,48),(0x21b069037a161c115c71f7c,33,48),(0x161612383549b714d226e56,33,51),(0x69100b33301b708bb06b8,36,40),(0x62eb237b1ddb9a9d3a8329,38,39),(0x44a30b80baebfc49e0ba22,38,48),(0x79a8b1e373548ecdbddf90,38,54),(0x8d39a6b9b33d0b6ed8868c,38,60),(0xd0540f9fb2b909a88acca7,38,63),(0xf526565e08fb26011dda8,40,43),(0xaa108a2e4c0867cea74826,40,47),(0x765e66054cc497788f714d,40,53),(0x371e45cb954274372f99c0,40,55),(0x657b55dff7b41c59a4ff2d,40,56),(0x5fe33c93fdcf1179359768,40,58),(0x1a9dadf49de736cd242c35,40,63),(0x8da5c90fec7d492ef461a2,41,51),(0x15b9430f7dd94aa70143c9,41,52),(0x42614d3b34c24ff2b8a5be,41,54),(0x40f8dcc43c9ecaf74c7db3,41,57),(0x78a5a36c8733c1575abd40,41,63),(0x11ec350a970dc1e2eeb8365,42,47),(0x2fe93c37fa405a51706584,42,56),(0x79a468e02ab0505c633bd1,42,58),(0x15af0498048deb7068f043,42,63),(0x4c979630db40e248d4ff8,43,43),(0x67bebc91d1aee5e932360f,43,45),(0xe720260533cae045c0495d,43,48),(0x9511d51a8c526a987f8118,43,54)]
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
theorem conclusion : AffineWireTree.Solves t4817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4817

namespace W113Vega13.C08.N4818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,22474,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x2386c,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,70375,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,826,0x1102000010011,[.raw 2 0x17ffdf5 16 0x13e013c0136060135012f012c020608]⟩,⟨2,79061,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x350ab,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,43826,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13f013e013106012c02]⟩,⟨2,0x33e01,0x210011000111,[.raw 2 0x3df5fd5 10 0x13f02013e0131012c06]⟩,⟨2,85834,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,36084,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,9283,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,47740,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,29240,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4818.length) := [(21687,0,0),(45820,0,1),(46188,0,2),(45100,0,3),(44866,0,4),(44182,0,5),(45105,0,6),(44215,0,7),(46006,0,8),(45481,0,9),(45318,0,10),(45997,0,11),(46062,0,12),(22121,1,1),(44424,1,2),(45078,1,3),(46130,1,4),(45206,1,5),(45127,1,6),(44495,1,7),(45190,1,8),(44477,1,9),(45348,1,10),(45271,1,11),(45404,1,12),(22253,2,2),(45018,2,3),(45946,2,4),(45462,2,5),(45083,2,6),(45131,2,7),(44708,2,8),(44881,2,9),(44890,2,10),(44753,2,11),(44784,2,12),(22609,3,3),(45058,3,4),(45162,3,5),(45185,3,6),(45187,3,7),(45168,3,8),(45219,3,9),(45186,3,10),(45201,3,11),(45164,3,12),(0x10cb0f,3,44),(22240,4,4),(44824,4,5),(45029,4,6),(45441,4,7),(44982,4,8),(44773,4,9),(45262,4,10),(45033,4,11),(44908,4,12),(22527,5,5),(45183,5,6),(45185,5,7),(45420,5,8),(46459,5,9),(44562,5,10),(45217,5,11),(45312,5,12),(22582,6,6),(45196,6,7),(45187,6,8),(45164,6,9),(45177,6,10),(45144,6,11),(45175,6,12),(0xc532e,6,29),(0x4782e,6,30),(0x3a6ea3,6,37),(9515,6,40),(22324,7,7),(45639,7,8),(46180,7,9),(44625,7,10),(45412,7,11),(45661,7,12),(22376,8,8),(44485,8,9),(45486,8,10),(44867,8,11),(44748,8,12),(23062,9,9),(44219,9,10),(44060,9,11),(44299,9,12),(23004,10,10),(45781,10,11),(45614,10,12),(22567,11,11),(44879,11,12),(22316,12,12),(0x65fba,13,54),(0x59062,18,54),(35349,19,54),(0x35237,20,53),(0x50c23,24,51),(50536,25,35),(34979,25,43),(0x252ab,25,47),(78708,25,49),(0x89133,25,51),(0x36319,25,53),(0x86abe,25,54),(0x9ef24,25,57),(0x24e84,25,63),(0x210bd,28,54),(0x1dda1,32,49),(0x5a73a,32,51),(0x11bfbb,32,54),(0xc9462,32,60),(0x2fb14,35,36),(0x2bd4c,35,55),(0xdf56a,35,56),(0x26afb4,35,58),(0x15a42b,35,62),(0x3388e4,36,36),(6824,36,38),(91765,36,40),(0x27b674,36,48),(0xe36bf,36,51),(0x264cc7,36,52),(0x7d1b1,36,58),(0x8ef3b,36,59),(0x1cecb3,36,62),(4243,38,43),(10295,38,51),(0xa6610,39,51),(0x96c3b,39,57),(1274,40,43),(75270,40,47),(19093,40,55),(34821,40,58),(4561,41,54),(52984,43,52),(25108,43,54),(24372,43,56),(0x73bca,44,49),(0xaec04,44,51),(0x91e18,44,57),(0x7096d,45,58),(0x9a223,45,62),(64091,47,52),(0xe3949,47,56),(0x2fb42,49,52),(0x83f70,49,62),(0x1f00ab,51,52),(0xa382d,51,55),(0x971c3,51,62),(0x9b71c,52,57),(0x10b4ad,53,53),(0x1c2f9,54,55),(0x100aec,54,58),(0x2a8b8,54,61),(0x129bca,56,63),(0xc7897,57,62),(27366,58,63),(0x557f8,60,62),(0x81cc1,61,62),(88514,62,63),(13707,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44637,![2,1,-4,0,-4,2,0,-4,4,4,4,-3,0]),(1255,![40,-1,-13,0,-5,21,0,25,-24,-25,5,-22,-26]),(95,![6,-40,-18,0,28,16,0,-19,2,-5,-2,0,10]),(1209,![12,12,-5,0,6,-21,0,-14,7,-40,30,18,11])]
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
theorem conclusion : AffineWireTree.Solves t4818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4818

namespace W113Vega13.C08.N4820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3c2fe7dcb4a662830b542e,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x1679b4dee096d06c571a98,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x4186a081aee7d0c666912c,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1303b65441fbc9e203c166,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x64178a14d77e8d584b6c7c,0x1110011000211,[.raw 2 0x15f5ff5 10 0x13d02013f012f012c06]⟩,⟨2,0x12e85d0c3a0fbcbb28192a,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c013b012d0223080127020604]⟩,⟨2,0x26ae32f755ac82e9b2e168,0x110101011002,[.raw 2 0x35ddd7f 33 0x136013501340224080a3f1e3c0a3b05360f330f320f2f1423081f0a1902161e17]⟩,⟨2,0x48c54f65a976a8057b9a52,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x25835c58e15a283a3d603e,0x110101020001,[.raw 2 0x35ddffd 37 0x13402240401be3f0a3b01b43869364b325f2f062601d223121a4c1910182214080e02891b]⟩,⟨2,0x457977a14de77270405634,0x110201010001,[.raw 2 0x35fddfd 21 0x134022404053f0a3c0a36021f0219041402100f0f]⟩,⟨2,0x117fc3bcb0e998d270b0be,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020135012f012c06]⟩,⟨2,0x53a2fa4ee6703591a0db88,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x26ba278466e421f203040a,0x1000100111200,[.raw 2 0x1fdf57f 36 0x13f02193e03a9364b344b3003f42f102b0f2a01280f2601c81e141b141901f00e08b31b]⟩,⟨2,0x2803fcca8a9666885b3a0,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13f020604012f020b04]⟩,⟨2,0xb2edf5a4e52f343f384a4,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1dcb118abbea4edb7dd622,0x1201001110001,[.raw 2 0x1f7d5fd 17 0x193919333232012b01283223320d013802]⟩,⟨2,0x8eb9d237d29dadd1a75e8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2a7eb5ba4ea5c3c7475ef8,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053f053a05350527021f0219041402101411]⟩,⟨2,0x12ec64e5ba1480c4fb84b2,0x1000200111100,[.raw 2 0x1fff55f 12 0x13f020136012f0125022408]⟩,⟨2,0x32df291ed66a5860761918,0x110100101200,[.raw 2 0x35df77f 27 0x13302373f1e3e19381932192f012b02210c190c0e0c0d28063717]⟩,⟨2,0xeb28e7c40671a28cf863e,0x201001111001,[.raw 2 0x3f7d57d 23 0x193e193619331932012b01283223320f013c013a013806]⟩,⟨2,0x1a277ec6e45c8ae422252,0x111010000211,[.raw 2 0x3577ff5 10 0x12f020b04013f020604]⟩,⟨2,0xeca50eedabd693e038434,0x110110001210,[.raw 2 0x35d7f77 27 0x13802503f3c392836283414331432032b28231e150611080e7317]⟩,⟨2,0xbaff8b2899df120e290b2,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x13f02193b32384b3632347d334b2f032a0228322532230a1f141e501901af1b]⟩,⟨2,0xa1f1700045c6f990ca728,0x1001010101112,[.raw 2 0x1f77757 23 0x53f0f3c053b0a360a23041f021904160f110134022404]⟩,⟨2,0xf80fd72e0427b94549f3e,0x1001010210011,[.raw 2 0x1f77df5 27 0x193c193b1936192f012b012932221e190a180a1064150133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4820.length) := [(0x7eb344b28b7348339d3cb4,13,54),(0x1b8a3696a53c2f1c246ee0,14,14),(0x2972cefd4631ad1fa0a5e4,14,47),(0x84ac46bf24ff50c7810470,15,59),(0x61c9a19beb4af2b422d742,15,63),(0xe9da47043178cb38a1b874,17,54),(0xe9da47043178cb38a1b874,17,63),(0x503d2049f38acb5188af4,18,25),(0x151de30f5c3ba677154b74,19,50),(0x3ffd1fbfaa9864c343ac,20,20),(0x50ee6d97591562382e3d74,20,60),(0xac85fcc415fe7e57443ac,22,22),(0x10e971f83bec0ab36fa37fa,22,49),(0x208b660f332285d09dcb18,23,25),(0x58415ebfe152db4d575574,25,25),(0xad252d844c3cf9aaa476,25,43),(0x12d42e0380777c9726a1aa,25,45),(0x3a2f537a805b145a7ac5de,28,62),(0x14ac175e82e90c52198afc,29,29),(0xa0cdb7442009e06afbc514,29,52),(0x54ae58baccd323a7209630,30,31),(0x29867c1f6e7cea154a8b26,30,51),(0x4a681079d4157fc5aa8008,31,31),(0x6c72038321fb3e80c40d6,31,51),(0x814eeeb18936bceece0e60,31,52),(0x6c2b59954ac00f8e1b506a,31,58),(0xa0b2af52d25d0547cc2852,32,45),(0x3ae56609372eff5a8e0b08,33,51),(0xaa7fc5337586b31646347e,33,54),(0x5688bec6664141e5916c4,35,43),(0x35b30016b128f6bb8997d6,36,38),(0x3a86c4ff8af1212cf07b56,36,40),(0x1b98533397d3d8dc2fd30a,36,41),(0x23acfd8d11d94ce29e787,38,47),(0x1ad6a9faa550223164c45,38,51),(0x231a87535d563580f15f3b,38,54),(0xa55e14820411df026b663,38,56),(0x2954ea51fc4b524014c385,38,62),(0x1fb26ce1a008629414b529,38,63),(0x578b700485308f87c6ef7,39,40),(0x816c9023d1b253b1c7bc,40,43),(0x22612d96bbedab59468140,40,47),(0x3a3562d8c43c722c4703db,40,52),(0xa50489cf245e7366b9420,40,53),(0x138b290a296401ff8f801,40,55),(0x1a61ef0953d8ee3118a2b5,40,59),(0x956392e194f2648f6021c,40,63),(0x6e0c494758167b4ed4872,41,45),(0x26164b8e302d820f06849,41,51),(0x177a8078f04f596462520d,41,54),(0x2bb750b6441678c712362e,41,62),(0x2fc1f167b9a8ee1f820ae4,41,63),(0x1923415ebf58bba9c8f502,42,47),(0x33c67dff3cc9fe6c38fd0,42,51),(0x1c53408e416cdb8e451472,42,52),(0x39e123775a8ece5990bbbc,42,58),(0x10aaa1cf370a06e63301a0,42,62),(0xc3bbe1f4771036f78f10d,42,63),(0x26a6fe9b5fa53f5ae8f86,43,48),(0xd0fe3bbd93d31a925e538,43,49),(0x8ff60023a8503e4bc737e,43,50),(0x3c06687516e781fd0ef804,43,54),(0xddc7e62b1d6504a98276d,43,59),(0x14554545de663cc06f306a,43,60),(0x3442c37bcc43e8e8e9a5a3,43,61),(0x1f41d7e9c0e15d7543d255,43,63)]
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
theorem conclusion : AffineWireTree.Solves t4820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4820

namespace W113Vega13.C08.N4822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,21278,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x298ed,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,60201,0x1201001010011,[.raw 2 0x1f7ddf5 34 0x132026440193f7d3e01c83c03c23802c5330c2b0c280526642403f4233c1e05ee19]⟩,⟨2,54054,0x1102001010011,[.raw 2 0x17fddf5 10 0x1320201340131012706]⟩,⟨2,0x37387,0x1210010000111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x2f656,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,73190,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f013a013106]⟩,⟨2,89308,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,3417,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,27720,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,28718,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,34964,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,16613,0x110101201100,[.raw 2 0x35ddf5f 29 0x13e013a013306193c193b1936192f012b012932221e190a180a106415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4822.length) := [(25777,0,0),(51575,0,1),(52227,0,2),(52320,0,3),(52315,0,4),(52428,0,5),(52310,0,6),(52177,0,7),(52521,0,8),(52532,0,9),(52525,0,10),(52154,0,11),(52350,0,12),(26474,1,1),(51800,1,2),(52439,1,3),(50904,1,4),(52687,1,5),(52385,1,6),(51604,1,7),(52950,1,8),(52867,1,9),(52888,1,10),(51897,1,11),(52291,1,12),(26501,2,2),(52163,2,3),(52691,2,4),(51607,2,5),(52147,2,6),(53288,2,7),(51212,2,8),(51165,2,9),(51152,2,10),(53001,2,11),(52160,2,12),(26061,3,3),(52078,3,4),(52120,3,5),(52119,3,6),(52107,3,7),(52091,3,8),(52154,3,9),(52137,3,10),(52128,3,11),(52135,3,12),(26838,4,4),(51761,4,5),(52034,4,6),(52862,4,7),(51532,4,8),(51520,4,9),(51505,4,10),(52542,4,11),(52135,4,12),(26239,5,5),(52091,5,6),(51431,5,7),(52684,5,8),(52679,5,9),(52663,5,10),(51562,5,11),(52116,5,12),(0x1508d6,5,36),(26075,6,6),(52105,6,7),(52115,6,8),(52108,6,9),(52129,6,10),(52146,6,11),(52103,6,12),(0x19637,6,27),(79326,6,41),(77611,6,45),(26824,7,7),(50903,7,8),(50928,7,9),(50846,7,10),(53187,7,11),(52181,7,12),(41490,7,43),(0x11913b,7,55),(0x1fdf01,7,58),(26533,8,8),(53073,8,9),(53128,8,10),(51277,8,11),(52069,8,12),(26524,9,9),(53103,9,10),(51254,9,11),(52079,9,12),(26590,10,10),(51279,10,11),(52056,10,12),(26479,11,11),(52155,11,12),(26057,12,12),(503,13,43),(0xa2305,13,62),(0x8094a,14,58),(0x667c7,15,36),(94104,17,54),(0x283b0,18,54),(0x57b8b,18,58),(63436,19,58),(0x7db01,20,62),(0x45943,22,53),(8818,24,35),(0x32968,24,51),(0x5bca1,24,60),(35275,25,31),(0x39f0b,25,35),(31085,25,43),(53907,25,47),(0x9cb4a,25,51),(0x1e5b3,25,55),(0x50652,25,62),(5376,25,63),(0x26a2b,27,54),(0x347f6,27,62),(0x40a6c,28,36),(0x4a1ea,28,54),(0x201ad,28,62),(1802,29,62),(95018,30,36),(31782,30,54),(37822,31,58),(0x9a518,32,51),(0xb780e,32,54),(81518,32,60),(0x6ffd6,32,62),(51173,35,56),(43295,36,40),(3906,36,41),(0x18712,36,43),(0x3570b0,36,51),(0x710d6,36,52),(0x49324,36,61),(0xf43bd,36,63),(2494,38,43),(3608,39,40),(20446,39,49),(0x11c259,39,51),(0x54076,39,60),(2334,40,43),(51736,40,47),(6957,40,54),(8079,41,58),(13841,42,54),(11669,42,58),(80,43,43),(33481,43,52),(3098,43,53),(22052,43,55),(2265,43,56),(1356,43,58),(0x47e23,47,53),(0xfd703,47,63),(0x2776e0,51,52),(0x32c88,52,52),(0xab98c,53,53),(0x89eb7,55,63),(0x7b1d3,56,61),(0x85903,56,64),(0xf9945,58,60),(0x89446,59,59),(2619,59,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(543,![6,18,-31,0,-18,18,0,-40,31,31,32,-28,-2])]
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
theorem conclusion : AffineWireTree.Solves t4822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4822

namespace W113Vega13.C08.N4823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0xb8b53c9702071d3843ecc,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x603cd91baf9a1354a782ba,0x2101111000,[.raw 2 0x3fdd57f 21 0x140020f3f053c1e3b0f300f2f012a0a180c0e2d11]⟩,⟨2,0x3dae9d957ce0b7f0469aa4,0x2001100111000,[.raw 2 0x3f5f57f 10 0x140013c013b06013d02]⟩,⟨2,0x7ba2171bb0bf74fdc16d66,0x1110011000211,[.raw 2 0x15f5ff5 17 0x13d020240013c013b0130012f0202020d]⟩,⟨2,0x74bb91ad723989c05ab7ce,0x110210001111,[.raw 2 0x35f7f55 27 0x29338082b032a281f0a1b281628120a1002ac110140013c013a06]⟩,⟨2,0x34520f20040a6b24368c76,0x100100121100,[.raw 2 0x37df75f 27 0x130020a400f3a05390538053705350f2f021902180217040d1417]⟩,⟨2,0x4d9f162cbe33fc0e02467c,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013f013a013106]⟩,⟨2,0x1db195e5e89175389ad4dc,0x1002100111100,[.raw 2 0x1fdf55f 12 0x140013c013b020208013f02]⟩,⟨2,0xc3c5a2892d832a6f61a26,0x1100100121100,[.raw 2 0x17df75f 31 0x13a01310130066440193f4b3a32381935642f022b02260a1f1e190a0d7d17]⟩,⟨2,0x2057c4bdf4fbfa1e643332,0x1001200110001,[.raw 2 0x1f7f5fd 19 0x1940193c193b012b012a190b013e013a013806]⟩,⟨2,0xf767f24cb5d81a02c2c4c,0x1001201110001,[.raw 2 0x1f7d5fd 15 0x1940193a1931012b012a190b013802]⟩,⟨2,0xac7919cbbb2c114db82f44,0x1001100211000,[.raw 2 0x1f5fd7f 36 0x140013c013b06193701822b432a0229012818ce231e200aa81e0a1c321a059e0e19cb17]⟩,⟨2,0x6a44e0c4be0374df8b24ea,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x724bbeb1df6638af39caf4,0x1101001010012,[.raw 2 0x177ddf7 31 0x13202193f193e6435019633322f062b012a19271e1f14191e170a1601c819]⟩,⟨2,0x2babafbf8760f6c545df5e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x45c5fb2cd8bda492b7e0de,0x1001000110021,[.raw 2 0x1f7f5fd 22 0x140013c013b0132012f022402230e013e013a013806]⟩,⟨2,0x22d93603231a84af113ac2,0x120101111000,[.raw 2 0x37dd57f 37 0x1fa40193f01e13a7d3801c833042b04280526642464231e1e1e1902de19013a0131012f06]⟩,⟨2,0x3ba2030399567d484dda7a,0x120101010001,[.raw 2 0x37dddfd 18 0x1340224040140023a01380231012f02230c]⟩,⟨2,0x1c1aa13aa97460fab1ced0,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x39f52c8f494ec3115bca00,0x110201011001,[.raw 2 0x35fdd7d 14 0x1340224020306013c0132012706]⟩,⟨2,0x81badf067b65277ef0a34,0x110011200111,[.raw 2 0x35f5fd5 36 0x193701822b432a0229012818ce231e200aa81e0a1c321a059e0e19cb170140013c013b06]⟩,⟨2,0x8f7e2aa76f47fa633e716,0x101201010011,[.raw 2 0x377ddf5 21 0xa3c0a36053205300a24021f061d02191411013502]⟩,⟨2,0x298b686e3943972a8f287e,0x1101000210001,[.raw 2 0x177fdfd 16 0x13c013b012d022308013e013a012706]⟩,⟨2,0xfc301da4d2b35d19a424a,0x1101000211001,[.raw 2 0x177fd7d 35 0x193c193b1936193319321931012b0128322332130140013a01390138012f022402230e]⟩,⟨2,0x5baf59cc69c8189b98c3a,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x26bb0110201b85dd12f9e4,0x1001000210011,[.raw 2 0x1f7fdf5 40 0x140013c013b0132012f022402230e193f4b3e323d4b33022b0228052664246423141f281e01fa17]⟩,⟨2,0xbbdc7f03d11442a992c74,0x1001001210011,[.raw 2 0x1f7ddf5 46 0x140013a01320131012f022402230e193f7d3e643d02ac3c058a3803a933102b10280526642405bc233c1e07b619]⟩,⟨2,0x1d5671b9849bd2fc687b7e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,0x80d7127cc9a59a5df980e6,0x100200111100,[.raw 2 0x37ff55f 16 0x130020140013f023a0231012f02240c]⟩,⟨2,0x25aa22666fb2909995f340,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x7475e5c8e8077a6f1840e4,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3611defbe8a12ac519eb04,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0131012d06012702]⟩,⟨2,0x473cbe6fb32480cff5ac6,0x210110101100,[.raw 2 0x3dd775f 34 0x193f7d3e643d02ac3c058a3803a933102b10280526642405bc233c1e07b619013202]⟩,⟨2,0x3bc35d3749e24e50d234e0,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f0201390137013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4823.length) := [(0x287fec86e6e06ec8f316e0,6,40),(0x14c0e3f068ddbe317c3d408,13,14),(0x4b630446ee9c1359a287bc,13,31),(0x36dd736c0f61a37b3cab44,13,43),(0x52cb68a3227fb6cfa1019c,13,54),(0x32072db2e2f81dd7ba074,14,43),(0x8601bd8b32ccd6d4d1bb38,14,63),(0xe056dc4a0fd3ee6f1ffec4,16,16),(0x2b36a559421b566e42a680,16,43),(0x19ffc8b2be6eb520da9dd6,18,43),(0x9eb0aeacee0b44c7874fa0,18,58),(0x1f9b138ac7f715b135efec,19,32),(0x58a056f9551e7769109aa8,19,48),(0x966d7bc9725ba659fd9960,20,25),(0x8e07e743b8d2f39acae290,20,53),(0x5c7c5725375418363f1950,22,22),(0x2b58d75b52202a9fd4a0b0,22,25),(0x92ad53b9473b28bc95b17c,23,25),(0x6e4029312de896660f0cb4,24,25),(0x68d1d91d80402e6e1f8fb8,24,53),(0x6f260d48bb4a1c29f6c80,26,43),(0x27749cfb090a1439ef76a,26,58),(0x398cf18dec235867839f9a,26,59),(0x67f9d8248f81bde702c8c,27,43),(0x4cad02c6d1ec4ad7df0414,27,58),(0x756410620fb0569820b390,29,30),(0x4dd68a3413714e6f8aefce,29,54),(0x16164b1d540372aca38f698,30,31),(0x2cd48f4e42383b12edf34,30,33),(0x9b34d938431de39c85dbe,31,43),(0x95ce19c4335774abdf1d66,31,56),(0xd524e1cda580dd10641154,32,48),(0x1af2641e2935e9fac89132,35,42),(0x166ee2029ee7761ade425e,38,49),(0x34a6343b96f585078505bc,38,51),(0x56616afde5f93f3ea672,38,60),(0x74b71da5f44a40025f823,38,62),(0x39260bb378898e383ef477,38,64),(0x49fc0c74e6f25aa4a60ce,40,43),(0x1e8b5471c3bcff23a61397,40,47),(0x2b33d960f91ca273449d68,40,53),(0x5efbf5e31b2ead418ccdc,40,55),(0x453ab5168fc137b1b0f7a9,40,56),(0x35a69d706a96f4fef6708c,40,58),(0xab741ad64eb0b4b8da8fe,40,64),(0xadbd252090809fbb216c5,41,51),(0x7eac26a697eec30275848,41,54),(0x675f0e1334aa3c00e7092,41,62),(0x686341cdbe426d688cd81b,41,64),(0x10d3070e921b707253685,42,43),(0x4eafebd51c99c09689fa54,42,47),(0x423890549d1c4afb630709,42,58),(0xe598b5e2286d76aef16c7,42,60),(0x105b7e6277e69bd4f17442,42,64),(0x1ab87a0f779de99a12647,43,43),(0xa436b1f20e4c0c2e16256,43,45),(0xe827452413796e6f8f690,43,48),(0x1df67be355648fe51388ee,43,54)]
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
theorem conclusion : AffineWireTree.Solves t4823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4823

namespace W113Vega13.C08.N4824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x1a77bfa324e27f3a42dff3c,0x1100100111200,[.raw 2 0x17df57f 12 0x13c0137013006012f020604]⟩,⟨2,0x6d97af4707c1c24345c00fc,0x2100111000,[.raw 2 0x3fdf57f 22 0x13d02022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x5633ff454cf9d123aedaa58,0x2101111000,[.raw 2 0x3fdd57f 35 0x13d02060402ac3d193b1930192f0c2b012a01280a1d0a1a0a18018210028e0e02f719]⟩,⟨2,0x1ccb99828553942a7451d0,0x1200111000,[.raw 2 0x3f7f57f 15 0x13d02053c1e3a012a0c1f0a181e0b]⟩,⟨2,0x48e2c2569cd55649287f070,0x1100211000,[.raw 2 0x3f5fd7f 38 0x13d0203a93a03a939272b0e2a0c8e2301dc2002981f01dc196e156e1203f41002e80e0d8b19]⟩,⟨2,0x39532bac6b3c097a9f0817c,0x1001100210000,[.raw 2 0x1f5fdff 36 0x13d013c013a06193719360c2b022804a62314205a1f01be1e1e1a3c1632125a0e04a619]⟩,⟨2,0x230ceea8106cce50ea943c,0x1100100121100,[.raw 2 0x17df75f 34 0x13c01370130064b3d323a3238193519344b2f012b01260a1f1e190a0d0196066419]⟩,⟨2,0x4ea18b53c43ea18beeffb5c,0x110210001111,[.raw 2 0x35f7f55 27 0x29338082b032a281f0a1b281628120a1002ac11013d013a013906]⟩,⟨2,0x3974f9bfa872fbb0f08cb70,0x1100100110200,[.raw 2 0x17df5ff 14 0x13c013a013006012f0206020306]⟩,⟨2,0xdee0ecdc7bf48e813e1a0c,0x110011201111,[.raw 2 0x35f5f55 36 0x193719360c2b022804a62314205a1f01be1e1e1a3c1632125a0e04a619013d013c013a06]⟩,⟨2,0x334a1322351434c81eecac4,0x1110011200111,[.raw 2 0x15f5fd5 38 0x3a93a03a939272b0e2a0c8e2301dc2002981f01dc196e156e1203f41002e80e0d8b19013d02]⟩,⟨2,0x2e9d271891a6beaa714ff9c,0x1001000110021,[.raw 2 0x1f7f5fd 20 0x13d013c01370132012f022402230e0138020604]⟩,⟨2,0x83a6a14eb85ec5c7a38dd8,0x1001110021,[.raw 2 0x3f7d5fd 22 0x13d013a01390136012f022402230e013c0138013706]⟩,⟨2,0x45f7a6bc21b385071b2c854,0x120100111000,[.raw 2 0x37df57f 39 0x2933d193c01fa3a01fa381934029333042b0528042664240196233c1902f71901390137012f06]⟩,⟨2,0x35dbe1d0e03c778cc1cf598,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c013b012d0223080127020604]⟩,⟨2,0x5e9b8642b96ddc8817b34,0x1101000211001,[.raw 2 0x177fd7d 37 0x193c193b1936193319321931012b012832233213013d013a01390138012f02240223020610]⟩,⟨2,0xe9bde8dfd476099dba4840,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1c4793808f62926d58f154c,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x2f5ee306a637d8628a77af4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x837b880fc2f929210f319f0,0x1101001010012,[.raw 2 0x177ddf7 33 0x13202193d193c643501af334b2f062b0128321f0a1e1e191e170a160a1501e11b]⟩,⟨2,0x131065d42e21b2897c57034,0x101201010011,[.raw 2 0x377ddf5 19 0x53d053c0a320530041f041d02190f0f013502]⟩,⟨2,0x23524aca2309acfda0e324,0x1100100111002,[.raw 2 0x17df57f 27 0x193c193b1936193319321931012b0128642432233215012f020604]⟩,⟨2,0x3c4e5d7e831180935fb9b4,0x120101010001,[.raw 2 0x37dddfd 20 0x134022404013d013c013901380237012f02230e]⟩,⟨2,0x1ea4d0823d0f805b744d0b4,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x3a8204bd7752c2d57dfa614,0x1001001210011,[.raw 2 0x1f7ddf5 20 0x13d013901370132012f022402230e0133020704]⟩,⟨2,0x9d2627ce33bc0b33ad4c50,0x1011010000211,[.raw 2 0x1d77ff5 12 0x13c0137012f060130020604]⟩,⟨2,0x3642d901f1728dc32a84458,0x10100121100,[.raw 2 0x3ddf75f 18 0x13d013a01350130012f02060c0132020704]⟩,⟨2,0x31ab03efc959d7d134265b8,0x121000010011,[.raw 2 0x377fdf5 38 0x1c83d193b643a6438193401af3301c832193001e12f032b03296423320d02c51b0135020604]⟩,⟨2,0x5f1af99fa5cd8b11ed647ec,0x110110001120,[.raw 2 0x35d7f5f 18 0x13802013d013901370132012f022402230e]⟩,⟨2,0x571f233e803c68e33cd300,0x1101200010001,[.raw 2 0x177fdfd 12 0x13c013b012d060127020604]⟩,⟨2,0x7d3575c8278160a39fd22c,0x100101211001,[.raw 2 0x37ddd7d 33 0x193932361933012b012864243223320f013d013c013a013901380137012f022310]⟩,⟨2,0x92bede14a978f60b5d0cd08,0x100200111100,[.raw 2 0x37ff55f 19 0x130020f3d053c0a3a0535041f0219040e050f]⟩,⟨2,0x1e651e4bc2b2f82a439ad94,0x1021010000111,[.raw 2 0x1f77fd5 36 0x13c0137012f0601963d4b3a32374b3419330228032601c82464230a20321e320601fa19]⟩,⟨2,0x28f6a1db79fd90404ee5f3c,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4824.length) := [(0x802f71ffc624d9b03e9e8ac,6,40),(0x6942eeb8da01d68d4a07b4c,6,41),(0xbc4f7303b8798cb6f20cb58,13,14),(0x21ff8cdc3779b58813bff36,13,43),(0xb63af321d0be8c5be0a4f20,13,54),(0xddacb828a69ab6b836fa94,13,59),(0x80f5dddd32df72e807ea708,14,14),(0x942caf88e64afdd274158a,15,43),(0x8fc8c2edcbdb55e00a02698,16,16),(0x217af31c322d883f9d1e3aa,16,43),(0x2a2aed779713b70cce4c2b0,17,32),(0x9b859daafa70f1e2e9e658,18,25),(0x10aed3e03dba572ecf24e80,18,43),(0xd9a6d0bbd21093ac4733a0,18,58),(0x13a101a5e6be93949a8fcc8,19,32),(0x361f443dfb67c3977acde0,19,43),(0x1d052415c411ba2dfb5cdd88,20,53),(0x31dd4c16d087b58f764f5f8,21,25),(0x3a365fdf4164f0048acdd3c,21,47),(0x502d0ebae51f961ff4dbb50,22,22),(0x997c0ffa50ce8f320ecc178,22,25),(0x1fd2f524982e450e0f71130,23,25),(0x108081c712ae352f0687aa00,23,61),(0x33b7322ee84ea7c2ef03b88,24,25),(0x31bbbedb05f205984ef9f4,24,40),(0x583e44a5f4b14d7b050a10,25,28),(0xf1ed2383c76aa6ecbdd584,25,42),(0x2051e57c35dfe244a13f3c,26,43),(0x69d933ee4d7f2a5440949f8,26,59),(0x42115eaf9206233d98fbfc0,27,32),(0x6cd3685de90849d62399d0,27,58),(0xa1e05661e54100832a5c508,30,31),(0x624bee853379b1d0d5af678,31,31),(0xb617c96131bf5334d1cf90c,33,51),(0x5e3104b95e91c59b5ebcb18,35,38),(0x5bce1d868e5e4328c49598,35,41),(0x48ab2802e10d4904557134,35,42),(0x10c97ab8a03c1d7405d0fc2,35,43),(0x1901dc6c978081e286867fc,36,38),(0x2a3e328df9dc285e64889c,38,51),(0x2f1af73d5ab39f89eddbeae,38,53),(0x34258e9122f097b57fcc674,38,61),(0x48b4a23e54b4019f9bc343,40,43),(0xba7b00133bc0da9477d738,40,47),(0x167500dfa2a4899c50fe7bc,40,53),(0x482fb612f7a6e72bea342a6,40,56),(0x268c18a6638bbf568e08c28,40,58),(0xcd5cb2e6faab82c27aeffe,40,61),(0x87b38d4245a26d17ca07fc,41,51),(0xd6ef300a146d510cd71af6,41,54),(0x24a9e24e5358911110682c4,41,61),(0x1fc4a0155387fae5ff375,42,43),(0x35b4c8213533570f0beb638,42,47),(0x4da7b79efaa007e2e5f6e1c,42,58),(0x86d12074f1f8fcec06f15a,42,60),(0x1cc6760569242a7e2c53064,42,61),(0x11d1b55cebc8216caa106a,43,43),(0x19a94c7370ab8745ae930ac,43,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t4824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4824

namespace W113Vega13.C08.N4828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x15100b63e629883f56bb7d0,0x1100100121100,[.raw 2 0x17df75f 40 0x135013201300602c53e7d3d193c643b01963a01af3802c52f092b0129032832241e196e0d03c21b]⟩,⟨2,0xfa4f08f3e353d7c925a6c68,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x12349a457f2246ab3ce575b8,0x1100100111200,[.raw 2 0x17df57f 27 0x1350132013006283e193d143b0f3a3c2f012b081f021d120e5513]⟩,⟨2,0x3de02312a0836e3cc74e9f0,0x1010110102100,[.raw 2 0x1dd77df 6 0x13502013602]⟩,⟨2,0x79cdc9ae57b26043fe93690,0x2101111000,[.raw 2 0x3fdd57f 21 0x13e0219333232322f012b01280a181410140e4b11]⟩,⟨2,0x9aeb54e7a9f3f58aaa65028,0x1001001110021,[.raw 2 0x1f7d5fd 27 0x283e143d23353c336432232f012b28241819021502144117013802]⟩,⟨2,0xe4f782750e2021e85550e8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x3469077916d2eb6e100b920,0x1101002010011,[.raw 2 0x177fdf5 10 0x13202013c013b013506]⟩,⟨2,0x13ab43c45ea0b8951e9b4380,0x1101001010012,[.raw 2 0x177ddf7 33 0x13202323b01e13503a93301af2f0d2b012a02283227641f461950171e16048d19]⟩,⟨2,0x47c4bf447f45dc086e75828,0x110210001110,[.raw 2 0x35f7f57 15 0x13802193e19351932012b012a190b]⟩,⟨2,0x24cd57545359e1f2294f608,0x110110001120,[.raw 2 0x35d7f5f 27 0x13802283e143d23353c336432232f012b28241819021502144117]⟩,⟨2,0x49b74e70e948627442d9cc8,0x1110110001120,[.raw 2 0x15d7f5f 18 0x1380135013206013e0132012f022402230a]⟩,⟨2,0x52338d490d90eaf82b1b180,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x4210b72831a05e276484a10,0x110210000111,[.raw 2 0x35f7fd5 15 0x1938012b012a1907013e0135013206]⟩,⟨2,0x3a32cdb00805b578bfcdfc4,0x1110210000111,[.raw 2 0x15f7fd5 15 0x193819351932012b012a190b013e02]⟩,⟨2,0x71aba1fa6c69d516b7ad10,0x1001110021,[.raw 2 0x3f7d5fd 18 0x13e0132012f022402230a01380135013206]⟩,⟨2,0x573d62b2f829b0371b03a74,0x1112010000111,[.raw 2 0x15f7fd5 21 0x19333232322f012b01280a181410140e4b11013e02]⟩,⟨2,0x3cb64487fc8f4547e6f4d30,0x110101020001,[.raw 2 0x35ddffd 27 0x134022404053d053c05380a320530052f0a230219061802140f15]⟩,⟨2,0x4f5ff7da3bbf7aaaa44fc40,0x120101010001,[.raw 2 0x37dddfd 18 0x134022404013e013802350232012f02230c]⟩,⟨2,0x580c626f547fece67e9c458,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x987a129a2b8bd7c09b7cb78,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02193d0535012b32240221021916140c105511]⟩,⟨2,0x435bc377fdf63f5d6362740,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0x8d4641dc572edab580e78f0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x359c3ab125117f7b5130440,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xefeb894c7041e3b28202cc0,0x1101121000,[.raw 2 0x3f5d77f 29 0x13e021e3a0f380f300f2f022b042006190a180e10020f100e040d3719]⟩,⟨2,0xa1d51f20c59efdb74d730,0x21010000111,[.raw 2 0x3f77fd5 34 0x12f0203c23e323d05a33a01af35643332301028042664241e204611018c1006d219]⟩,⟨2,0x42e1057b3424a2e54df190,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x127ce78fb0c67bb28403e50,0x1101000010211,[.raw 2 0x177fdf5 16 0x13502320130012f08013c013b013506]⟩,⟨2,0x696b2f80fc326c9fe22f150,0x11011020011,[.raw 2 0x3d75ff5 40 0x2c53e7d3d193c643b01963a01af3802c52f092b0129032832241e196e0d03c21b01350132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4828.length) := [(0xee80c83ab3275583dc86f30,13,14),(0x101ffde1598297b68789aec0,13,31),(0x47b3b037c07f782508892e2,13,43),(0xccee7f88211491946ce3c98,14,14),(0x58adb923d4aa010de8eb4c0,14,31),(0x18b2da8101c2e3bf3d35716,15,43),(0xd8969cd5aa39cb603ca2250,15,53),(0x1220f5b77a0faf3c18226088,16,16),(0x37494f32ff43e55823c3d2e,16,43),(0x56cac64cc3986322551c780,17,17),(0x14b7efbfc4dd7ffaba9efe0,18,29),(0x45878ccf6d6564e7499fc90,18,43),(0x2d8225560547cc4ae4b838,19,43),(0x2e7ae8a5a9735ea7fa78d8e0,20,61),(0x5b4e148c79dafedb9d96e30,22,22),(0x34b200facd162c41868840,22,43),(0x7a2d9508556501ea58fd18,22,47),(0x4e54fa7ff07343320781620,22,53),(0x8b0e2b91e69e0fce3ff9940,23,24),(0x80dbbd6c81e70e802eebdf0,24,25),(0x175e164c4ba0da5e9daf09c,26,43),(0x13b45a2e8dae50df049109b8,27,60),(0xba59e2527d70bae7f5a0d00,28,59),(0x792f7152eb76e2a64f0b5c0,29,31),(0x1add9b9f1a51962d74aa9638,30,56),(0xe24cbe61acb193078a88680,31,31),(0x5e931e816ce3adcebc19f8,31,38),(0x10659106d31263728d2e54e0,31,52),(0x109bbdd5c15c790f4e042610,31,56),(0x25a25120c93cb31a4646390,31,60),(0x175f5ba3213330035f9dac4,32,43),(0x19e6a86689576e2286856b08,32,45),(0x35e62f920be5b3c08d330358,33,48),(0x582d97f42047c6f3f91ca38,33,51),(0x600dc050b763de36c2d7c5a,35,43),(0x6f64f009648997945cd1d0,36,38),(0x6b240ec615b71ca62e2c70,36,42),(0x78c98163da5f3a6bcb1f0,38,43),(0x4625c64563d434f8af59e84,38,48),(0x1a762f5e747c3463b8cafd0,38,49),(0x17f1c6e0edbf7f44f8632c,38,51),(0xebb7a413866c8a7a6b9858,38,53),(0x1f347b2f17376d431854dc,38,55),(0x1da98e30a520130cf5955be,38,62),(0x2a10a4d0b0c977f1e880cd,40,43),(0x5b474459cc67cc57f1b4a70,40,47),(0x155d07d09228ff5330988f4,40,53),(0xa86003ac275015f92cd8e8,40,55),(0x4b32631845c9f76d8358a20,40,56),(0x522a92f31839b03d690e85c,40,58),(0x18570abc7d971f6a9263e54,40,60),(0x12c21bc21666c4edf583edc,40,61),(0x620cd42bbcae574780d8db2,40,62),(0x174f77abf7fd8ec812b0638,41,50),(0x358389093c62050bda0cb78,41,51),(0x1a7ef925405e3a0bc7d41d0,41,59),(0x462f66c60e2715cce307af6,41,62),(0x17a938f7d151415afcb923,42,43),(0x8f7507b3da7472f1d336e10,42,47),(0x38adb579ea5553e54dd1e08,42,58),(0x16dcf9cf51a35f9edf80a04,42,59),(0x2c01a1dcfe7590e1ec1096c,42,61),(0x46d336ef01bde6ada3eacea,42,62)]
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
theorem conclusion : AffineWireTree.Solves t4828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4828

namespace W113Vega13.C08.N4829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x268ba7b3c6fcb9edc262ac6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x28906df2a6aa1a5a282ff06,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x3e8682a9f05bf478892beec,0x1010210101100,[.raw 2 0x1df775f 29 0x13502053b05380a360a3205310530052f052d1424061d021902131e19]⟩,⟨2,0x35c816c23f82e54899236c6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x137a6caf3a8a5cc9dc99bee,0x1102001010011,[.raw 2 0x17fddf5 10 0x1320201340131012706]⟩,⟨2,0x52c6ed75b78a343d9a6afd4,0x110101020001,[.raw 2 0x35ddffd 27 0x134022404053d053c05380a320530052f0a230219061802140f15]⟩,⟨2,0xd77c6c5bba3ea68fc10d856,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x3a31cc71e42af86fa54f1a2,0x110101010002,[.raw 2 0x35dddff 35 0x1340224043c3e323d0a3b73366933373201a0312d2f022b7824041a2a191e1601b41b]⟩,⟨2,0x5afa645e8a772b7ad354ba8,0x1101001010012,[.raw 2 0x177ddf7 33 0x13202323b01e13503a93301af2f0d2b012a02283227641f461950171e16048d19]⟩,⟨2,0xdc80e5975eb002b3249b398,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13e02012c02]⟩,⟨2,0x383e7d985cd4318e0e9584,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩,⟨2,0x3846f55213f9f84546b5b46,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x2c25cd97ad68960fc520bba,0x1100100111200,[.raw 2 0x17df57f 14 0x1350132013006013b0137012f06]⟩,⟨2,0xfa89ff826a5794032e8faa,0x100101111200,[.raw 2 0x37dd57f 14 0x13b013701300601350132012f06]⟩,⟨2,0xc87e590b4d4627965b8e82,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0x3a9d973a42045359c96a98,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013e02]⟩,⟨2,0x9b240cd48678f9adcdd6ff0,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4829.length) := [(0x7e08ac515880d6108af84c,13,14),(0x9203f96897d8a4ba759bcc0,13,54),(0x10ee8a4baab20b09f458e96e,14,56),(0x23b49dad64fff0ba027ab1d0,15,61),(0x4ae4cda9a69d0221a644c32,16,61),(0x2106cc6bc8850a420250a4a,17,50),(0x1add46e220284a31b18e08,18,18),(0x1e37f55a36d2c093759c07c,18,55),(0x11d6df9ebe2c1d1789781b08,18,58),(0x7c05b23e763ce0e182d0d8,20,51),(0x3b0768b7c0a74c82d7c12de,20,57),(0x864bf93d9700ccaa1c48f56,20,59),(0x1246d54819a6867b2ab50ed4,22,59),(0x1bf08686242210627e978f06,23,51),(0x371e029fc48e8b8abf142b0,24,48),(0x1f1377ad7706c80dda7e15a,24,58),(0x7995217ce7fc30062673148,25,31),(0x144f61b5910173a1e33e818,25,43),(0xb459db0239fb00825c22272,25,50),(0x12d1242416ff24ebaeb632ac,25,54),(0x926269a52194d665ac7fb28,26,54),(0x5d7851061b721de8601d814,26,61),(0x15a902d597e434eb1be84e0c,27,60),(0x1f4d5ee57f264cfa33e8832c,27,61),(0x132773699e1d590873e08c0e,28,54),(0xe833398da31bd6308dbc58,29,29),(0x2607aba0dcb5e3c7aa4202f4,29,45),(0x4114e13f4de4619eeedc9230,29,51),(0xfb4330d147322569ad6c25e,29,59),(0x898aab628d5cb9be45f2598,30,61),(0x149cabcd84231f3090096c1a,31,52),(0x7eb449ff62537865f5419a,31,61),(0x1c3255f36ef83c36ae0ddfca,32,51),(0x1f361017985f3b8f1fc6990a,32,54),(0x1154df977381ac1af3833f1a,32,59),(0x5fca26152af58b204980bb8,33,54),(0x6c2bc685211e7c4eb71e7da,33,59),(0x5e95b2702bd0d56c3ff891e,36,38),(0x897cedd32c286065d86102,36,41),(0x7310d554b7e85db881575fe,36,43),(0x4edc0e6352254305052ce9,38,43),(0x5eca649eaf1dd5228681a34,38,49),(0x472959cbfad70cc49c0fc3c,38,50),(0x2271bc673188398018646de,38,54),(0x289af86c5ea1318676bb3d6,38,56),(0x3d85f3e3b252585878fb85b,38,59),(0xf8defa2ded46d9b02346,38,61),(0x9bfef7cb66a4f857fa251c,38,62),(0x32acd6b8ea397c10e10145,40,43),(0x46a46624345e357765c1420,40,47),(0x21d8aac8aa9aedeb63e0417,40,51),(0x215e3c54d0a945d3cf142d,40,52),(0x53c06cf86e9267bf37cce74,40,53),(0x97fee7a0143bc62959148e,40,58),(0x404c220997095e546cc7b6,40,59),(0x47df3a679b580750e5f13e8,40,60),(0x1611390b8f44a66a7448f7,40,61),(0x7f91f906dd069df413c5b3,41,49),(0x91fd0229fb597a4dba413b,41,50),(0x2c6b02a4bd797eb98fad24f,41,59),(0x581d755fa4ddf7a1e94c95,42,52),(0x6256eb79c2cdecd99bae9f,42,53),(0x9aeb9c638ef80ec4885e88,42,58),(0x1176fbc2f8def4ef1c85a60,42,60),(0xdf0af1c58c6939ebcb4898,43,48),(0x17562583b1555be7d7075ca,43,50),(0x1860d2bdfc6de0cf3881b3f,43,54),(0x1e5a106d2858403cb620e4b,43,56),(0xd40b7772d9f7bd1e3bb06,43,59),(0x304d444bff148ce1e261e5a,43,62),(0x8f726d58887dcf5e71b5163,47,47),(0x343e04484f7aa62d55669c55,48,48),(0x391a1ee1afe9a9ddf8b5afa0,56,56),(0x195db78ccde5a1d4f075fe06,56,62),(0x241abfec8b93993c46161699,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4829

namespace W113Vega13.C08.N4831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1ee0d6202b20abc2babd0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x7c1665219959e7949ade8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0xb0a6d73fc0bfb4eb0bf6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x1495a5dcb1167493fbb20,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xb4e83d7bc0ad31b357108,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xfeebe2cfea8fec58c352,0x110101200100,[.raw 2 0x35ddfdf 25 0x13b013a013306053d053c0536053504190218021602100a11]⟩,⟨2,0x1fe06dd59d5d38653c100,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x11dcc5941f5fcdd46269c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xfe1d92d6bf682dc33d88,0x1101000010211,[.raw 2 0x177fdf5 29 0xf3e053d053323320a30142f021a0210020f040e1e15013c013b013506]⟩,⟨2,0x3453a034f5b6dedafa0ec,0x110100011002,[.raw 2 0x35dfd7f 25 0x13d013c013506053e053b05330532021f04190216020e0a11]⟩,⟨2,0x1ca454974bb64844b753a,0x100100110200,[.raw 2 0x37df5ff 22 0x13e013d013b013a013802230c013b02370131012f08]⟩,⟨2,0x3df9fec6b02831800cd82,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x16dd29ecdd60163d10626,0x100101111200,[.raw 2 0x37dd57f 14 0x13b013701300601350132012f06]⟩,⟨2,0x804b171cc88269f077728,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x44dcfd4cbe77fc3dca856,0x201001110001,[.raw 2 0x3f7d5fd 12 0x12d02230401380135013206]⟩,⟨2,0x84d5db1416d2f87fd498,0x1201001110001,[.raw 2 0x1f7d5fd 17 0x193919333232012b01283223320d013802]⟩,⟨2,0x28fa0213f5d3dec2ede42,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053e053a05350527021f0219041402101411]⟩,⟨2,0x1af1e025a8e44ec494d38,0x1010110100102,[.raw 2 0x1dd77df 11 0x1935012b012a1907013602]⟩,⟨2,0xbe9674538aa22c13ce03e,0x110110001210,[.raw 2 0x35d7f77 27 0x13802323e143b0a3614340a32012b14230e1504120211080e3717]⟩,⟨2,0xdbc62a9fa153f8e4aebc,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d022402230601370131012f06]⟩,⟨2,0x191dfb00873d5140c1920,0x100101111002,[.raw 2 0x37dd57f 23 0x193932361933012b012864243223320f01350132012f06]⟩,⟨2,0x47f99321be0279e99f848,0x1100100111002,[.raw 2 0x17df57f 18 0x13d01370131022402230a013b0137012f06]⟩,⟨2,0x1ccd581dbfa9482027958,0x100100110002,[.raw 2 0x37df5ff 16 0x13d0224022306013b02370131012f08]⟩,⟨2,0x4b9d44fdb1a4d3de40e0,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0x193a6cf6586c6ceeb3e58,0x101100011002,[.raw 2 0x375fd7f 31 0x13d01360135060a3e053b0f3a0a35052f14241e23061f04190815020e2317]⟩,⟨2,0x62e089503ed0e94ac258c,0x1000200111100,[.raw 2 0x1fff55f 12 0x13e020136012f0125022408]⟩,⟨2,0x38ff501147d75e898ba2e,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x13e02193d323c1938323632334b2f032a022832256423141e2819019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4831.length) := [(0xaa3db5c7c6112724e1f9a,3,38),(0x661d24492ca6029db22ce,3,40),(0x2008f347c4ceef12dd3b2,3,43),(0x10a6030d02dee2c3637470,14,14),(0x74a0e8c8dc68f891d524,14,43),(0x15f220c4a8d0ce9469dee8,15,62),(0x1e6b1c9229d1da6b668982,17,54),(0xac27e930dc223e40beb48,19,54),(0x20932a76da57775c6087fe,19,62),(0xf827a078004e82f7cb104,20,51),(0x41808b891039ae8e55d5e,20,59),(0x988513fdcf0358a42fa4,21,47),(0x127ec98b8bd024d118ed58,21,49),(0x6b6ebac6e01a5477bfa50,21,59),(0x1850e45c0feb1264efa86,21,61),(0xe8ac91ec06fe6dcd5a56,23,51),(0x2276168fa54b63d07249e,23,59),(0x12ed0ac0332e51a707c518,25,25),(0x2330a3c798fb403e99f12,26,62),(0xd62448913a90dcaa6be50,27,59),(0x8251046cdd017365bd1ae,28,59),(0xf78d0d05d4b02120de84c,28,61),(0x159d465c10ea79c91918c2,29,51),(0xd25f12400ec95e6e56238,29,52),(0x7d66e874f1f2d9d29f7b8,30,62),(0x105a1941092375a39bde8,31,31),(0xb4a16170e07ceb15f50c,31,43),(0x123f9126a64dab5ffb9458,31,51),(0x14825dc52f8522daca597a,31,52),(0x2dff05c7abade704364e50,31,60),(0x18dc835a7ea142b7d392c,32,36),(0x203db16e62909c05e422aa,32,49),(0x19a3d47d5386b059040b30,32,62),(0xfcc0309db21674b2a49c2,33,51),(0xc12bb45579068cffdd7e,35,43),(0x375e7cb9401971e33a582,36,38),(0x2d620b607bf0e88c7b03e,36,42),(0xdefdc76433b4726b727d,38,54),(0xbfddff7e6472a8946f29,38,56),(0xbaaf1a42bdf53f999274,38,59),(0x26a6eb187591c66dd813d,38,60),(0x23a001692d7ec92454237,40,47),(0x28f932172f669a346c154,40,52),(0x2881fed82a3cd289a4cb0,40,53),(0xb3a1b9c3a53b8217b403,40,55),(0xd77b0a557d5c9bf06c07,40,60),(0x12e80c6700e6206ec9ef3,40,61),(0x5a9bd3df617c9ad9496be,40,62),(0x2c4ae8918323188017b62,41,51),(0x5261e8a55de0b4bfbefa6,41,59),(0x60ffef8dbab8c540398a3,41,60),(0x25cda502f1dc265df7007,41,61),(0x5a5b34b85e8220025e9c,41,62),(0xe3d29e140f2abf354ee7,42,51),(0x38fcccb8ea3f121d4db48,42,52),(0x1c8405e281c6694ac08b7,42,53),(0x100e93448933de6739ccb,42,59),(0x28b2974aaad3978078e94,42,60),(0x4dc1a67a833b19ac2b89,42,61),(0x5b07fe020afc574c0ddeb,42,62),(0xb39b20b90376c05b3e03,43,47),(0x4a8ec2a8d111969b42415,43,54),(0x1e9e4e11f9eef34ae4d2,43,60),(0x388d22c60d2f7ab9b8177,43,62),(0x6f27f3d1a5c22a72a7be1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4831

namespace W113Vega13.C08.N4833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x3d46a836fd16fa43d9b152d6,0x1101001010012,[.raw 2 0x177ddf7 32 0x13202323e323b01af350293334b2f0b2b012a32273c1f1e193c171e1602f719]⟩,⟨2,0x1829461047f1542cf6a5d85c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x5c6e5a307700ed6c643a5f8a,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x20f4ad2e3dbe0b9952ff76a,0x110100001112,[.raw 2 0x35dff57 39 0x1370136023301320131022f0424020f193f193b19391931032b02280126322328190a0e019615]⟩,⟨2,0x2a64be56348093ee3f770c30,0x110101000112,[.raw 2 0x35ddfd7 35 0x13c013901330132012f02240c0a3f0f3d05380f3619350531052f1423081902181415]⟩,⟨2,0xb6c5a1b2592515d7f83471c,0x110001021011,[.raw 2 0x35fdf75 27 0x13c020a3d2d3b503a0a331930232f012a01290419381804106917]⟩,⟨2,0x2b4b2ec4099d658bfa0a908c,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x2dab4e1866faf74717d27eda,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013e020c04]⟩,⟨2,0x2e100d8729606f97dd16d64,0x1210001011001,[.raw 2 0x1dfdd7d 25 0x13f02053d0a3b053805330a3205300a2f052c041906100f15]⟩,⟨2,0x394217baf1b8dc31efd7a64,0x1120001010011,[.raw 2 0x17fddf5 10 0x13a020135012f012c06]⟩,⟨2,0x3b75fdb283f407b0e5252106,0x1001010210011,[.raw 2 0x1f77df5 36 0xf3f643d14361432232f052b7823601910180216281438100a0d02891b013c0139013306]⟩,⟨2,0x60bd8ab525c09112d18972e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x8b3cc63b732f082610ec31a,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0139013006012f020c04]⟩,⟨2,0x10a33743c6c322e0d585d3c4,0x1001010211001,[.raw 2 0x1f77d7d 33 0xa3f0f3d05380f3619350531052f1423081902181415013b013a0133013201270a]⟩,⟨2,0x9361bd66bfd14f2a6ad27c4,0x100101011012,[.raw 2 0x37ddd77 23 0x136022404053f0f3d0f35052f142302180615020e1411]⟩,⟨2,0xefffe4ed7c67082e2039c4,0x211011000011,[.raw 2 0x3d75ff5 8 0x13e020130020c04]⟩,⟨2,0x3f7a38d5378b10f2b253472,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa3f053b053a0538052f021d0419021802140a13013002]⟩,⟨2,0x1656f19bb0c3aa5c9f3775a2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x312135b162b01b14c0faa3c,0x10110101102,[.raw 2 0x3dd775f 32 0x323e323b01af350293334b2f0b2b012a32273c1f1e193c171e1602f719013202]⟩,⟨2,0x5c2dba44c1c98952b3b47b4,0x12110101100,[.raw 2 0x3dd775f 10 0x135012f012c06013202]⟩,⟨2,0x10edc3a47f06df790450872,0x1010210101100,[.raw 2 0x1df775f 27 0x135020f3d0f3b0a380f360f3214240421061d0419021404133217]⟩,⟨2,0x850f272b647b97e4c4e9e50,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x415735b2a12fa67bcde91c4,0x1200101010011,[.raw 2 0x1fdddf5 14 0x132022404013801340131022308]⟩,⟨2,0x95993d25ae2fb1cec52c528,0x11010000112,[.raw 2 0x3d77fd7 27 0x12f02143f0a33053205310f302824041f0a1902150c1202102d17]⟩,⟨2,0x1cb0e49368a3461deab73c8,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩,⟨2,0x22bdc5ebff500655e1878b8c,0x110120001110,[.raw 2 0x35dff57 26 0x13802193f193b19391931032b02280126322328190a0e019615]⟩,⟨2,0x18d8945431bca31fd53626b6,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4833.length) := [(0x19871abc9f5afc3b11458ff2,13,54),(0x292f4a55530b1c2ba56408,14,14),(0xbf5b23f4979d478b2b3c670,14,31),(0x41d5ac8e90785d02f145c3d6,14,47),(0x2b14e11fc492794ac38e1844,14,56),(0x29a9ddb293860030b0117ed0,15,63),(0x1a48cfb9bbcb22b195506f40,16,16),(0x16a2a1a43e93fd7dfaef76de,16,48),(0x2be6dae87cf3c63a633ce510,17,50),(0x74aa40295e49159226e4644,20,20),(0x6235bf139e0d926b92a7242e,21,47),(0x1d2fb0b42d4b5283cc7f5568,21,59),(0x6372865d16708ffa8e367014,22,63),(0xc92604f24d942c4d0999b96,24,42),(0x54410ec6b979bbf515c96b84,25,25),(0x6fc9287f08d36c9d94784dc,25,40),(0x44ccd64eb7c15daae3ad790,25,43),(0x3761064215ec7e9bef012e34,27,50),(0x35bf265e3f1ac63f7b55543e,27,63),(0x888cff31584c8c8b56b24e46,28,59),(0xc2fbb5f63b8f55a883ce74,29,29),(0x29f467e8a3febb677a7c2bf4,29,45),(0x164617079908115d661e0924,29,57),(0x194ba53564683062e14d3de0,30,32),(0x1a9ade1ac72b2254895fd43a,30,48),(0x21ce2385a94406862efd87c,31,43),(0x63724de4e4d91c1c2cf10aba,31,54),(0x7a9e3d9cf6584d7fae1e1df2,31,56),(0x2e4de29a7cadf1a98d6a9e0,31,60),(0x4e932a908d7beadb8cb6b8ce,32,59),(0x52b108c82a7e09567821214a,33,51),(0x40ead6dc40b38a8fcbef37c0,33,61),(0x7b83c5f6519809a59d44031c,33,63),(0x47507b92aa8482c9240c6576,36,38),(0xa51f044e676efee6a9c929e,36,40),(0x19d067cbf02df68a9e8fc54a,36,41),(0x389b6601d31033e17818e780,36,42),(0x3d0a4db2d267320f58d6ab8,36,43),(0x2824b18829fe814183da1782,38,49),(0x24e9dbf3db9f6ba78aba3f2d,38,51),(0x1d19d37d126f9e90dc062db2,38,54),(0xd55e6cf1f75888ca22e43ab,38,59),(0x118a108d884b4fe751a7662a,38,63),(0x1aa46aa3e4fb0cc55c6e3841,40,47),(0x1019b31c3b5120ded53bf867,40,60),(0xef11e9d8e752334045466a7,40,63),(0x196cbe159073462d3402388e,41,49),(0x161ec2ff1289b28559b23e40,41,51),(0x13a582e12d302d2fba91e2f9,41,54),(0xd933273723c22a05f8b1d86,41,59),(0x831ef56272325737c122229,41,61),(0x1f5847554335051951ab7d21,41,63),(0x26e3b258850bcf80ae67a076,42,47),(0xdcd40e7e554a10f538947d4,42,56),(0x2949c50cc5385da2b4e32d20,42,58),(0x13f788791b66f82111a8cb4a,42,59),(0x15f1569a3e8b327368b52a14,42,60),(0x5fc7cb5903a800a8af1f72,43,43),(0x1352b4566d581712b2e25768,43,48),(0x95df3354d170e11ec165fc1,43,49),(0xea28b48d736d9b9c4edf37e,43,51),(0x9bbd76442ecccfb3896b325,43,54),(0x33bce6518038715a5f63563,43,59),(0x9a8fefce2931a9e74ae1379,43,61),(0x1c6c6796672efc169e4e1b5a,43,63)]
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
theorem conclusion : AffineWireTree.Solves t4833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4833

namespace W113Vega13.C08.N4835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x4887f6508ae3689272170a,0x110101001120,[.raw 2 0x35ddf5f 31 0x14002233d0a3c053a05320a2f012b1e231e190818041608141010020d501b]⟩,⟨2,0x4139a437de208082943ff6,0x110201001110,[.raw 2 0x35fdf57 11 0x140021931012b01291907]⟩,⟨2,0x17d25a590067df2af8624a,0x110101001210,[.raw 2 0x35ddf77 21 0x140020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x6c4c28bc2804291aef4c2,0x210101001110,[.raw 2 0x3dddf57 14 0x14002013d013a0131022302070a]⟩,⟨2,0xad04177c449f7ea7850a1c,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3749ffda3bb0f8705f5770,0x100100121100,[.raw 2 0x37df75f 23 0x130020a40053d05370a350534052f06190218020d0a13]⟩,⟨2,0xac3c8c7e4e505bad5918c,0x1010210101100,[.raw 2 0x1df775f 32 0x135022d40193f143d193819361932322d012b0a1f141d12190a18141301aa1b]⟩,⟨2,0x20515a1582e9572b2f4a20,0x1100100121100,[.raw 2 0x17df75f 27 0x13a01310130060a40053d053c05380a350a34052f081902180a13]⟩,⟨2,0x4d624aa53a8ceda28b1f5e,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013e013a013106]⟩,⟨2,0xc3d41b95ad2e042e4659e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131013006013e02]⟩,⟨2,0x491e5371063b5812d1830a,0x110210001110,[.raw 2 0x35f7f57 29 0x138022840143d143a05391435143414332331012b1819021402121919]⟩,⟨2,0x5dd438855dd128d5af45c,0x1110210001110,[.raw 2 0x15f7f57 31 0x13a01380131062840143d053b1435143414330f31012b1819021402121917]⟩,⟨2,0x144ae8c8bf0fcc6132661e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xa21e5f1ec920120cb1d17c,0x1101001010012,[.raw 2 0x177ddf7 32 0x13202323e323b01af350293334b2f0b2b012a32273c1f1e193c171e1602f719]⟩,⟨2,0x25d1db1c7be1759a8a116c,0x110200101100,[.raw 2 0x35ff75f 25 0x133020a40053d053a0531052f0a24041902180217020d0a15]⟩,⟨2,0x134cf511ca4b33de87d8d4,0x1110100101200,[.raw 2 0x15df77f 35 0x13a013301310601fa40643b4b384b361930642f0d2b032632236e193c183c0e029319]⟩,⟨2,0x27999af25204691e6fe4ca,0x1001010110021,[.raw 2 0x1f775fd 31 0x233d0a3c053a05320a2f012b1e231e190818041608141010020d501b014002]⟩,⟨2,0xe176755c23c4c7eb655ac,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x920addec70cc96f9a26090,0x110201010001,[.raw 2 0x35fddfd 27 0x1340224040540053f053605320f310a24021a0219041402101915]⟩,⟨2,0xa3e6f06bb2ccb5f6858,0x1010110100102,[.raw 2 0x1dd77df 11 0x1935012b012a1907013602]⟩,⟨2,0x9395748f2f342da2b3253a,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f014002]⟩,⟨2,0x6f93db3319181ed40ff60,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013a0131012f06]⟩,⟨2,0x9f43bf417ce4eef459e7e,0x100200111100,[.raw 2 0x37ff55f 25 0x130020440013e033d013a0137043501340231012f02190215]⟩,⟨2,0x25dd7b4f0e8fed2d7e8c0a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0131012f06012c02]⟩,⟨2,0x1279296e8fc0a2c839949e,0x111011000012,[.raw 2 0x3575ff7 23 0x13e020a400a3a0a331431012b0a240419021602110f13]⟩,⟨2,0x11e4c886dd5293f6ce757a,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa40053d05370a350534052f06190218020d0a13013002]⟩,⟨2,0x6dc0f4f2ca61ccad9c4ca,0x1011010000112,[.raw 2 0x1d77fd7 23 0x13a0131012f06193932361933012b012864243223320f]⟩,⟨2,0x58ec8ae5ccd77c33c21f0,0x10210000111,[.raw 2 0x3df7fd5 12 0x12f022404013a0131012c06]⟩,⟨2,0x20471ba67c2e2a5fcfe1c8,0x1010110000112,[.raw 2 0x1dd7fd7 23 0x13a0131012f022408193932361933012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4835.length) := [(0x3d1a52f53342f6f4b8816,3,42),(0x3520fa6f198048b50291b0,13,14),(0x1941858f5c419ed1931570,14,14),(0x8912dfab40965f23e4ae14,14,22),(0x13fc4e1061c9e510834516,14,43),(0x1361e1333c8f241918d6876,14,56),(0x309e203f299ddba86e41a4,15,16),(0xaf26160e6fe997cc3bbde,15,43),(0x1a81c65bd019a1cfe44b48,16,16),(0x3b84c20bc6647ae501630,16,55),(0x200634276f9d047f893818,17,17),(0x84bc2908d88a3d0ea76914,18,24),(0x1fc7abf18fe56aa9bfc8e6,18,43),(0x5ea1a9caa81fa07cdc42,18,50),(0x31bc0c741dc82bc81ee9b4,20,21),(0x2b8ee832c2d92f9b41ee48,22,22),(0x11c8fd6271681788099d000,22,24),(0x164d77fdfd09ded53f4aaa,22,43),(0xf047905277cde85a42fd8,23,40),(0x225f7d9097d60ef889af30,23,52),(0x25634611027c333eaadd20,24,25),(0x2c78b65d534ca677f532c,24,26),(0xd6666dccdb17b829fc926,24,43),(0x7bc89305525aac11658ce4,25,25),(0x16fcf455c98f0116d4cf204,25,59),(0x11895d7e0bbbd3a7a59cc8,26,49),(0x364605777a86d7424621b6,28,59),(0xa6018170312666dcc21f1c,30,51),(0x40663fa5554fa3ac55c046,31,52),(0x17625b12f5399c59d664c7a,31,56),(0xc3df4abade9ce14505d2a,31,60),(0x9e80da645bb152208f1bae,33,51),(0x24dec753c012c77d17fe36,35,41),(0x6115f226ad6526d0fbfa6,35,43),(0x3d03e78e267e5bbf90d316,36,38),(0x2afa86bd25a556febea88,38,43),(0x83e1e92971ab69e92b6f5e,38,49),(0x3641fe45881fbff40cfb9e,38,51),(0x1d0fdee2a4ceb29e3016e3,38,54),(0xed91745a354fe066e3d09,38,61),(0xe4c5dc09171814cdffc8,40,40),(0x140eb4b0786a9f035358f,40,43),(0x3c06d8e7a65a81c9b30c8c,40,47),(0x806751d0726acf16e4292,40,52),(0x10f1b4781e23e591794761,40,55),(0xc73f902998a52ce75f0a6,40,58),(0x1da288c33695aebbc0962a,40,60),(0x3bdcd88aafcd74be192a4,40,62),(0x41ad9e92c30f9366cf13ad,40,64),(0x2a993f87c172c293b589f1,41,49),(0x2fb05f1bd23cd2ae2f37e5,41,52),(0x406b918962ccc9c962ff0,41,53),(0x3281d26a0c9c8a431ad5e4,41,57),(0x44ee971a7384d45c1213e,42,43),(0xe70f97bc0338d7db3ca7f,42,47),(0x3bb60e0a16487ef97adb91,42,49),(0xda8716666da1d4abf8f61,42,52),(0x13786e8fcc80e948eea1c5,42,53),(0x11d8f57f911c88dec6be6a,42,55),(0x637728d10a8cd68159c671,42,64),(0x2a24b7def2c6ca2de87c5,43,43),(0x2d3be618ff3377665224c,43,50),(0x1dfb833a93cf42395fb28d,43,61)]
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
theorem conclusion : AffineWireTree.Solves t4835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4835

namespace W113Vega13.C08.N4836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2bd440f956509363ea034e,0x110100001112,[.raw 2 0x35dff57 23 0x1370136023301320131022f0424020f0140013b013706]⟩,⟨2,0x188588dae6b62b127b4c7b4,0x110101001112,[.raw 2 0x35ddf57 16 0x139013701360133012f02240c014002]⟩,⟨2,0xc0a73f9d719757e5d571d2,0x101002011011,[.raw 2 0x377fd75 10 0x13602013b013a013506]⟩,⟨2,0xe3cd5966cceeba88e749ae,0x1101001010012,[.raw 2 0x177ddf7 32 0x13202323e323b01af350293334b2f0b2b012a32273c1f1e193c171e1602f719]⟩,⟨2,0x6f3a1ccd554ea43bf0b592,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0xec4c0e8d68f6d6634df9fe,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xdfff852e4308bb1362ea,0x110100000112,[.raw 2 0x35dffd7 18 0x1330132012f0224080140013b0137020308]⟩,⟨2,0x7275a6fca83a2a1a6d58d2,0x101200010011,[.raw 2 0x377fdf5 29 0x3c3f643d373c05363c32012b2824021d10140a107d15013b0137013506]⟩,⟨2,0x14634f4c35db0f79e7aed50,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0131013006013e02]⟩,⟨2,0x1b014cc55ce0948c6a5b3e6,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0xc46494790f185969e5211e,0x110201011001,[.raw 2 0x35fdd7d 14 0x13c0135012d06013f013a013106]⟩,⟨2,0x1885176359f6a773124d874,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x2153affec7f63851c46e3e,0x100101110200,[.raw 2 0x37dd5ff 14 0x13b013a01300601370131012f06]⟩,⟨2,0xfd5973191385e0583f29e6,0x1001010111002,[.raw 2 0x1f7757f 18 0x140020304013b013701330132012f02240c]⟩,⟨2,0xed47969e69bcbcbdb85a0,0x1010120101100,[.raw 2 0x1ddf75f 14 0x135020140013c013b013801320a]⟩,⟨2,0x6899a3e7b908c2284c27de,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f02013a0131012c06]⟩,⟨2,0x2dee64ecdb0ac3b9ac98e4,0x211011000011,[.raw 2 0x3d75ff5 10 0x13e02013a0131013006]⟩,⟨2,0xe9196ea0aed9112c6f6e18,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13e013a013106013002]⟩,⟨2,0x3ca0144f9bfca83d4aa7e,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013a0131012f06]⟩,⟨2,0x16b39fe9f8eb4b5099180ca,0x110120001110,[.raw 2 0x35dff57 10 0x138020140013b013706]⟩,⟨2,0x65e408b993cf7231f29a82,0x110121001110,[.raw 2 0x35ddf57 10 0x13b0138013706014002]⟩,⟨2,0x660ce417c7c24574e4964a,0x11010000112,[.raw 2 0x3d77fd7 25 0x12f02193919371936193319321931012b0128642432233215]⟩,⟨2,0x1926cff6ae4ac8e31f185e,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩,⟨2,0x1cc3a8b3339fb5666067a8,0x210111001110,[.raw 2 0x3dd5f57 14 0x13b013801370601400133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4836.length) := [(0x466febb2fad9cd97747b266,13,54),(0x591d8935845441e40394e8,14,20),(0x77632ecbb502bce48da7d8,14,29),(0x33e28fcfeb132d7e133301c,14,47),(0x2ab6fdb48e0e0210e8afd90,14,56),(0x5d7738357ce83bb1b6b2d4,15,51),(0x9866c2a404d1cd3322e01a,16,48),(0x25ec01ba6d07e2255c13aa0,16,58),(0xe7fbf989cc1633a2f5008,17,50),(0x4bcc334eaae9f6c8b0b934,17,58),(0x74e5e135afd7b1a73bb904,18,24),(0x17ee5ff45e4cf1c5b167c,18,43),(0x1815b3c19bae0ed849830b4,18,58),(0x3e08a2429868604a2ad4c,20,21),(0x22b2111223aa139d0058784,20,51),(0x1d29ef4d4050f1d58830034,21,47),(0x2e39f3441106e2788b92462,21,59),(0xb3a68e556156867cf264c8,22,53),(0x2338d1ad8250bf2e1ec6142,23,52),(0x1786da8631186b323818b00,23,59),(0xad990541476189afad7fcc,24,35),(0x12390a7ab8951a7bfcb38c,24,42),(0x32960a68d6c03be2a1faeaa,24,51),(0x59d001194da50a149914fc,25,32),(0x8b4d67239006e92604f176c,25,35),(0x1a98f3da685c0731a7003e,25,59),(0x2e3f60d32ec8b7c7e0f250,26,58),(0x76c79fc5d5aeffadb0e98,29,31),(0x23f87af878600c4f90760c6,29,45),(0x58e184b6974e6b47ce8d2c,29,50),(0x1c0926fe02f3fe873e1b616,29,54),(0xe1fdefdeaee7f106c57000,29,57),(0x7bf9f1114ebe0db6ac3eb98,29,59),(0x4697360f1fd55f68af2654,30,32),(0x23166f437dd2b48eb5b0542,30,51),(0x1298999e042e1629dabafc,30,60),(0x7806abf6c11bfd96153910,31,32),(0x1229b5b72ec8260b0f8dbb4,31,33),(0x23d85c7037c362e9c981874,31,45),(0xa6a7717a46e0541bcffe24,31,52),(0x6769decc182b2d8a0cae532,31,56),(0x7d0eeeaacd9e4eab58287ec,33,50),(0xd3150fd9de5e2a5a6697b9a,33,51),(0x48fa8c103cf86e7d630b72,33,55),(0x694a9b73e95fbf03820874,35,38),(0x239d05a1112c6c16cc7c260,36,38),(0xd9af705fb7c43fb097e832,36,42),(0x59904012e852ebce0dab92,36,43),(0x637ac10042f67df1ddac9b,38,49),(0x92af15cac0121203c12a64,38,54),(0x3fb94ce4adafccbcebfdd,40,43),(0x3463d870ee49803b0ba232,40,47),(0x20490a02541fd40a33214d,40,52),(0xb8bc26baed615c608be8dd,40,53),(0x9e1e66b8d7c67537e658df,40,60),(0x39bf09df95b91938652c,40,61),(0x3c0c134c8fdb29421103e5,41,54),(0x73f23b883f72a432a973e9,42,47),(0x6724cdb372a7a2df8b55c0,42,53),(0x12bfea5c317462103df681a,42,58),(0x44bf20b9653c770d3aef5e,42,59),(0x7fc2a627efbaaad9269415,42,60),(0x449a2a74f1f2494093754,43,43),(0xedf54cb6563fd21adcb1d,43,45),(0x261546a30a33304607eb39,43,51),(0x2bf26af287a9e1cd553dd4,43,58),(0xe76002934efdbf286c4b86,43,60),(0x42d0b726e59b78c10c6a37a,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4836

namespace W113Vega13.C08.N4838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x343c0c37d7a0aa6350e72e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x136659f10f94650cd15630,0x1102001010011,[.raw 2 0x17fddf5 28 0x13202233d233b143446334b2f192c02282d2706201c180a14019b17]⟩,⟨2,0x2201e69311aaf3c661f350,0x1101001010012,[.raw 2 0x177ddf7 40 0x1320201af3d01af3c02c53b02c53505ee332e2b032a0d2802c52701e61f46191e1701a01609c91b]⟩,⟨2,0x347faca0d97057a88e17be,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x5c096a9c527fa4fe75224,0x1211011000011,[.raw 2 0x1d75ff5 16 0x13d013c013a0138012d02230c013002]⟩,⟨2,0x61253fa68d7689223e12c,0x1011011020011,[.raw 2 0x1d75ff5 27 0x323d193b4b3a192f012b192701260a1d0a1914180a0d6417013002]⟩,⟨2,0x2d9d65e33b13f67be46db0,0x200100111100,[.raw 2 0x3fdf55f 16 0x13002013d013c013a0138012d02230c]⟩,⟨2,0x86f082802574dc39f7b14,0x100100111200,[.raw 2 0x37df57f 15 0x13002013d013a0139012f0202020b]⟩,⟨2,0x2c54dd9922e1ecfe56fecc,0x100100121100,[.raw 2 0x37df75f 27 0x13002323d193b4b3a192f012b192701260a1d0a1914180a0d6417]⟩,⟨2,0x24ff8497dd622615997800,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x3aa11bffb9739e5129c78c,0x1011010000211,[.raw 2 0x1d77ff5 14 0x13c0137012f06013b0137013006]⟩,⟨2,0x103469abfe0d8d79de6c20,0x110101011002,[.raw 2 0x35ddd7f 27 0x193d193619341933012b01266424320f01320131012f022402230a]⟩,⟨2,0x1f12f1c6155e297f780a40,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13c0137012f06012c02]⟩,⟨2,0x593e0a23d5992e41177868,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0xf4c96a314affeb877bcec,0x110201011001,[.raw 2 0x35fdd7d 21 0x193d193619341933012b01266424320f013c020104]⟩,⟨2,0x1f3bfbfd983e7c2525bd46,0x110100000112,[.raw 2 0x35dffd7 25 0x1330132012f022408193d193c1936012b012632243223190f]⟩,⟨2,0x50032d11b65ac9f2e82a6,0x100101111200,[.raw 2 0x37dd57f 14 0x13b0137013006013c0137012f06]⟩,⟨2,0xa00f1e9fd11790e6c3bcc,0x12110101100,[.raw 2 0x3dd775f 28 0x233d233b143446334b2f192c02282d2706201c180a14019b17013202]⟩,⟨2,0x540738f15d96800f599c6,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013c0137012f06]⟩,⟨2,0x1cc61fcbf3192c7f740d8e,0x1001011111002,[.raw 2 0x1f7557f 25 0x193d193c1936012b012632243223190f01330132012f022408]⟩,⟨2,0x373cfd3036e0bc802836e2,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4838.length) := [(0x291bfc585d71b3a2c82724,14,14),(0x6cd3b2c3eaf12de802e64,14,24),(0x12bee9fbb46bde5bdf0a3c,14,31),(0xe81b57428b2c8ce6b0b94,14,43),(0xe41b7a6ea5368cd285adc6,14,56),(0x3efe7b402143b510ef0ce,15,43),(0x4f68eac7f3b961cd40d70,16,16),(0xa6c0fe3d838ffab4b6cc2,16,53),(0x217cffd6d974502aea83e,17,43),(0xbe4ccb76be423cc9122dda,17,50),(0x87ec191a3e983b93a78d0,18,43),(0x59e575b4a4b53a31203a6c,19,50),(0xabd263a414b3afc665149e,20,51),(0xf63d2f50454183097f440c,20,60),(0xdc157e48bfcfd7d716556,21,47),(0x8486c779bbe7db685190a8,21,59),(0x3edbeac14b0a9a2ef4cb8c,22,25),(0x50dec87c02f547c6326de,22,53),(0xf4fd2b34c74f2e5d03d76c,22,61),(0x2931bd4746a1ec68fafe,24,40),(0x2f061464821527d75ab4fc,25,25),(0x4517ffa46ca4a5a3a90dc,25,26),(0xed8ff89f1f842c42ccc07c,25,54),(0x188b145b22aee1c5c529da,26,58),(0x255d1b508aa5d36608cbba,27,50),(0x111b6ea753bbcc5504c22,27,58),(0x4ca323b68f671adc070618,27,61),(0x3c519e8c22eec3ede8050,28,43),(0x81ed179d8bb8545ea85230,28,58),(0x1f86bd24d1a8af21862ea0,28,59),(0x486244e61dc205cfbaddaa,28,61),(0x789f239c1af39c18ce6fe,29,43),(0xbe8e9d4fbcf689ebe2bd10,29,50),(0x151cfd9e74f20beffa9653e,29,59),(0xf13db90f8a38cf7de62866,29,61),(0x2fd3a0df34bec7e4d53f54,30,35),(0xc0189cfcb321eceb627a8,31,32),(0x33c801816ae5e50f1504aa,31,54),(0x5f8fdd7b7d30efa6ffe74a,31,56),(0x3d225a7acde327f510254a,31,58),(0x73d6e690db0b3bd8cae1a0,32,51),(0xb917e04279f67e25addd3a,32,59),(0x3ff0e2d9a9073cc8625dca,33,50),(0xc78c5e71a4b13fe512682c,33,51),(0x20298933c96e7006313da0,33,54),(0x54e3c1cbbcb607427d05a,33,58),(0x3881baa7e85e5baae87966,35,38),(0x6c95117c00e6c1e9660a54,36,38),(0x1d398c0dab59ac0fd14eb6,36,41),(0x65f858a2f2729f22e616,38,40),(0x19667080bce9f81279cd28,38,51),(0x3ef4de33741900d3896e70,38,54),(0x3030f1119e8d38a3b20302,38,60),(0x12aa56fdca7d99be2224c6,38,61),(0x1499e98d30ebc63c022b3,40,43),(0x1af2854dd0405fe1304fd,40,52),(0xd8ba71758128509381df5,40,56),(0x98e12d03c869d35a528ef,40,61),(0x1a12097ed99c9f753ea933,41,51),(0x103140164b56d8e01397da,41,54),(0x784970604443e8353d071,41,60),(0x10ea6665e45a91ecbd7688,41,61),(0xe8a9af27fa070e14c641,42,43),(0xae5b6429d6b46f182304b,42,47),(0x2146937139f4676068f1fc,42,58),(0xa4ca185c9aa197a82638,42,59),(0xdd88933258988af26212a,42,60),(0xbdd4f75d9382c675dd33,43,43),(0x1341d728a081407ed44529,43,51),(0x5b1df6476676494218627,43,55),(0x81a30b26db759d3606853,43,58)]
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
theorem conclusion : AffineWireTree.Solves t4838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4838

namespace W113Vega13.C08.N4840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x14fde7551ead92e708dd2640,0x1002101111000,[.raw 2 0x1fdd57f 41 0x13e013601350601e13d323c01963801e1363233643204a62f022b012a0b280196234610640e04d81b]⟩,⟨2,0x12eebd85241cf6322d71c340,0x100100121100,[.raw 2 0x37df75f 27 0x130024b3e193b323864371935642f012b012614190a17140d7d17]⟩,⟨2,0x13d1c415a1f46697ba776a60,0x110210000111,[.raw 2 0x35f7fd5 15 0x1938012b012a1907013e0136013506]⟩,⟨2,0xfea88178d38560279890090,0x112010000111,[.raw 2 0x35f7fd5 41 0x1e13d323c01963801e1363233643204a62f022b012a0b280196234610640e04d81b013e0136013506]⟩,⟨2,0x30a5f1864a2bdced65d0ee10,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x13ebc9f97136a916f82188b0,0x1100100111200,[.raw 2 0x17df57f 14 0x1350132013006013b0137012f06]⟩,⟨2,0x1183070a478f4ed7861a25b0,0x1001201110001,[.raw 2 0x1f7d5fd 23 0x3c23e0c2b072a0a21321f0a173c163c1203db11013802]⟩,⟨2,0x10dbb9036c2c7a1819c2d70,0x1001001110021,[.raw 2 0x1f7d5fd 21 0x23e0137013601320131022f042404230211013802]⟩,⟨2,0x2da3c8bd2d58ac9410f1440,0x102001011011,[.raw 2 0x37fdd75 33 0x136024b3e01e13c4b3a0196354b344b3301962f042b042a03290726461403db19]⟩,⟨2,0x4a4887ff21cb419cd0903c0,0x201001011011,[.raw 2 0x3f7dd75 40 0x1360201fa3d04f13c4b3b04a63a03db3801fa35019633032b022a102801962404a623500e06a01b]⟩,⟨2,0x11af1b884bdd8acd469c9150,0x101002011011,[.raw 2 0x377fd75 10 0x13602013b013a013506]⟩,⟨2,0x11946b0ca49590df4f7d4da0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x4dd386f41559785201de180,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xee04595e4b3a7d3bdb92e90,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x75539da7f922c444aefadc0,0x1001111021,[.raw 2 0x3f7d57d 20 0x13e02360135012f022402230c013c013a013806]⟩,⟨2,0xbde877ea5c60880f50edbe0,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0xcfa2f837a1462deec30a7c0,0x120101010001,[.raw 2 0x37dddfd 18 0x134022404013e013801370131012f02230c]⟩,⟨2,0x10744ac13ed09e8ea04135d0,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x1cbd04e728e77c73599e9c0,0x100101210001,[.raw 2 0x37dddfd 20 0x12d0224022306013e013801370131012f02230c]⟩,⟨2,0x1a833153018dd203a9917e60,0x110210001110,[.raw 2 0x35f7f57 23 0x1380203c23e0c2b072a0a21321f0a173c163c1203db11]⟩,⟨2,0x1825a572a741fc406f49c6f0,0x110110001120,[.raw 2 0x35d7f5f 21 0x13802023e0137013601320131022f042404230211]⟩,⟨2,0x24743810c5256d5ad1e6810,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350132012f06012c02]⟩,⟨2,0x13040254ce277196d3701130,0x21010000111,[.raw 2 0x3f77fd5 32 0x12f0202933e323d323802ac37323532330928012632233220141e321003db19]⟩,⟨2,0x10b16c301bd910106bb94e0,0x21010001111,[.raw 2 0x3f77f55 42 0x1360135012f0603f43e01fa3d05a33a01963801fa354b3401fa3301290a2804264b25461e3c1906d21b]⟩,⟨2,0x14e3cb2ee3187e704381950,0x1210100110,[.raw 2 0x3f777d7 22 0x13e013c01380136012f022402230e01370135012d06]⟩,⟨2,0x7a47099d5f8f8a767c93150,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x57299e6e12898c7e9bc01f0,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x14720c06567a09e46d941e10,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x4334f7cb00e4885fd47d780,0x1021011010011,[.raw 2 0x1f75df5 27 0x4b3e193b323864371935642f012b012614190a17140d7d17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4840.length) := [(0x1f4236af0c654ae655ca3480,3,40),(0x124897112a433ddf26fa1d2,13,43),(0x65ab169e999e8f5f6f8f3ac0,13,54),(0xbdbe9c90f104648e35347c0,14,14),(0x2a22e9fd993c52cee82e158,14,43),(0x1a3eb698c19628584fda9970,14,54),(0x3c30a0451981c26f5a780090,14,55),(0x22f73dfb6d2a7a630ac4ce8,15,43),(0x60e01d5278f72ddeb252910,15,55),(0x142f94e4f040e57a58c83e20,16,16),(0x364033e7cdd0e536bb52578,16,43),(0x523a0d632b11c0cff4242cf0,16,53),(0x2e2a1064e9ae06f8af004b00,16,55),(0x2bf711df27e256b6dda330a0,17,50),(0x32930e10bd1f7ed627415ea,18,43),(0x3c5884e806c8c9731a32140,18,58),(0x44ea9cc08b85293b78c83460,18,62),(0x112c329e35acde4c036d9020,19,62),(0x1fd41104b696ca96e10b2fe0,20,35),(0x43451cdeefe79cc84ae836d0,21,59),(0x1401a88ddf04a11ea5d1a3a0,22,22),(0x3eedc9352ff1c0dcebc0960,22,25),(0xf480d8e1bee4ccefc4ff190,23,47),(0x7c2ff97327e5c97a1ccc480,23,52),(0x3995ccb89239bad1d37a61d0,23,59),(0x8f0e1e4262dce588b7cb3a0,24,32),(0x5a31b99faf1bce8be99716e0,25,47),(0x4202764a4b81aed5acd9ce90,28,62),(0x1afbe1e1b625e3ec9d18ba90,29,59),(0x1682059895a9fc1bb9d6f000,30,31),(0xcbf7ff012c935aa53cf7240,31,31),(0x2bbdb106f815f00e7160c60,31,40),(0x54c07229e2545776a08c08b0,31,52),(0x622ffb2a0dbd4d8dc6ef6630,31,56),(0x13a197a6e578ba37ff03ce90,32,45),(0x6624238f17c7f88b43bb5290,33,54),(0x70760e377236468af4aacfe0,33,61),(0xab64cab13e62efcfbc24f00,35,43),(0x5b5b7b0fdd734231909c9f0,36,38),(0xb5820b7a0420c504600e6f8,38,48),(0x2bd87323e6a46c12f3bbb0,38,49),(0x7c5b5f10ad47506d3aa0e18,38,51),(0x12cfe8ef27d97a7dc4a3aab,40,43),(0x12602fce718ca878cca35f28,40,47),(0x5890aa3382c1fa1754afe58,40,53),(0x108c210625eb46751c9b4dd8,40,55),(0x12d383f8acb469f06249cc0,40,56),(0x130b6c06b770e9edd8e742f8,40,62),(0x1c7a2a95fc3bf2801be9990,41,51),(0x191fde43442433390298ba8,41,54),(0x2435138e726c6af176e4848,41,59),(0x19d7e0a0e7b709a9d66b1610,42,47),(0x7b68dfce5a0d6a00da76e0,42,55),(0x4ca69f7b2cdd1c2a0f70ea0,42,56),(0x187c9c108f353354385bc078,42,58),(0x661be98a3109a86aa5350c8,42,62),(0x2b9d585a00854388b2bf10,43,43),(0xc0934fbc1c689d43ca7d970,43,48),(0x882fa10408b7b60775c1c37,43,50),(0x8ab3661d03bac849e50cc98,43,55),(0x59b830c4da0731c5cca8578,43,58),(0xf1a2e6f6813baaf29146830,59,59),(0x11e62749338fed928fd94c8,59,62)]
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
theorem conclusion : AffineWireTree.Solves t4840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4840

namespace W113Vega13.C08.N4841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,27931,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x132024b3e323d323b32381935323304281927012632230a1001c817]⟩,⟨2,74714,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x3aecd,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x2893b,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,23246,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x1ad28,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e013c013a06012c02]⟩,⟨2,0x19f23,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,49505,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,16595,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x23823,0x210010001111,[.raw 2 0x3df7f55 10 0x13e02013c013a012c06]⟩,⟨2,38868,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4841.length) := [(25234,0,0),(48979,0,1),(49305,0,2),(50435,0,3),(49501,0,4),(51410,0,5),(50523,0,6),(51275,0,7),(49419,0,8),(49483,0,9),(50472,0,10),(49876,0,11),(49451,0,12),(24559,1,1),(49680,1,2),(50186,1,3),(49758,1,4),(51231,1,5),(50216,1,6),(49286,1,7),(50329,1,8),(50063,1,9),(49731,1,10),(50219,1,11),(50466,1,12),(24973,2,2),(49990,2,3),(50086,2,4),(50195,2,5),(49938,2,6),(49326,2,7),(50341,2,8),(50173,2,9),(49795,2,10),(50155,2,11),(50424,2,12),(24905,3,3),(50182,3,4),(49767,3,5),(49724,3,6),(49776,3,7),(49800,3,8),(49734,3,9),(49807,3,10),(49771,3,11),(49800,3,12),(95324,3,38),(0x211328,3,52),(25005,4,4),(49173,4,5),(50260,4,6),(50666,4,7),(50272,4,8),(50600,4,9),(50513,4,10),(50353,4,11),(50222,4,12),(0x12612b,4,59),(24926,5,5),(49778,5,6),(50983,5,7),(49012,5,8),(49178,5,9),(50080,5,10),(49336,5,11),(48883,5,12),(24887,6,6),(49758,6,7),(49763,6,8),(49796,6,9),(49729,6,10),(49769,6,11),(49762,6,12),(0xbb192,6,13),(0x6a35e,6,30),(0xb449d,6,35),(24857,7,7),(49331,7,8),(49113,7,9),(49511,7,10),(49403,7,11),(49390,7,12),(25220,8,8),(50461,8,9),(49830,8,10),(50175,8,11),(50420,8,12),(25221,9,9),(49694,9,10),(50157,9,11),(50438,9,12),(24818,10,10),(49744,10,11),(49845,10,12),(25015,11,11),(50161,11,12),(25173,12,12),(0x214ec,13,54),(99667,13,59),(0x3eeb7,16,58),(0x49aaf,18,36),(0x2ef04,18,54),(0x1d0cd,19,54),(0x610c2,19,58),(0x1e6a7,20,59),(0x45556,24,51),(0x90aac,25,35),(37047,25,43),(0x27096,25,47),(0xbfe7f,25,49),(0x78bbe,25,51),(0x1fd7d,25,54),(0x936ea,25,55),(0x294a8,25,57),(0x69e93,25,62),(33227,26,59),(0x1878e,27,54),(77386,27,58),(80162,28,36),(0x37400,29,58),(0x5f1a2,29,59),(0x3bf66,30,59),(16904,31,58),(0x547c3,32,49),(0x6b46c,32,50),(0x68c8e,32,51),(0xb4f8c,32,54),(0x5cc8b,32,57),(0x264609,35,36),(10451,35,43),(0x16a60d,35,52),(0xc0d35,35,56),(0x212fc,36,40),(0x1a9d6,36,43),(0x1bd40,36,44),(0xfa583,36,51),(0x507a9,36,52),(0x14a230,36,61),(3081,38,43),(17777,38,49),(0x103acf,39,51),(18030,39,52),(0xdd6db,39,53),(397,40,43),(98847,40,47),(62405,40,55),(26134,41,54),(34375,41,59),(36842,42,58),(96817,43,52),(6545,43,55),(84252,43,56),(0x3fd7c,44,54),(0x2d67a,45,54),(0x43d49,46,54),(0x10fb44,46,59),(0x53916,47,59),(0x19e04,48,52),(0x18dd57,51,52),(0xc3ac6,51,56),(0xb37ab,52,55),(0x62615,53,53),(0x30271,53,56),(0xe90f2,55,56),(0x61bad,55,61),(0x5b3de,56,59),(0x1460a6,56,62),(0x110382,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43973,![2,2,-4,0,-4,2,0,-4,4,4,4,-3,0]),(496,![40,0,-11,0,-10,29,0,23,-27,-27,0,-17,-27]),(3176,![1,-40,-19,0,29,27,0,-24,4,-4,-12,0,8])]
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
theorem conclusion : AffineWireTree.Solves t4841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4841

namespace W113Vega13.C08.N4843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3b8c9e7b92093757d2255f74,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,0x51243348d3131a1c1f7423e,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,0x648986aaf0d4135c6787c42,0x120101010001,[.raw 2 0x37dddfd 16 0x134022404013b0138012f0223020c0a]⟩,⟨2,0x9425788587026071e59ce52,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xff4a7be08484c1af8f509d2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x533c095c6779ea08c2d3f50,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1d36a6e18d8032ba83ee1ad8,0x1101001010012,[.raw 2 0x177ddf7 35 0x13202323a01e13503a93301af2f0d2b012a02283227641f461950170a161415048d1b]⟩,⟨2,0x1364cab369d733499ed71a02,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x6f9c4c1755eaad7731bd8f2,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193b012b012a1907013802]⟩,⟨2,0x20183f435956a896c7a1ef3e,0x110210000111,[.raw 2 0x35f7fd5 11 0x1938012b012a1907013b02]⟩,⟨2,0xfdf87c782ad6cf9fbfdbb2a,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013b02]⟩,⟨2,0x8fe986f5be95b1398b8339a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x75fd0b81d7c2ff3043914fc,0x110210001110,[.raw 2 0x35f7f57 11 0x13802193b012b012a1907]⟩,⟨2,0xb294e785cd616835050baf0,0x110110001120,[.raw 2 0x35d7f5f 14 0x13802013b0132012f022402230a]⟩,⟨2,0xa189caeab4c70c0c814f8c,0x1001010101112,[.raw 2 0x1f77757 21 0x137013601320331022f04240423020f0134022404]⟩,⟨2,0x8b6552e84602a9c8e30563e,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x99856fa465ab37f4087464e,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13b02012f020b04]⟩,⟨2,0x13e8c0b3bc3d41bb6516a16c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x3e82a97d2cdeb57354b79b0,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4843.length) := [(0xa50b50e255a264999cc749a,6,40),(0x21c16e228246bd8cf0ba154,6,41),(0x1ad8fa4f3d9d0b910f149e3e,11,43),(0x143c1f0b26972b542479b658,13,14),(0xd136e82a7727c1a5f709164,13,31),(0x406d49e6048df993e2277c4,13,43),(0x15221152b1a3009f6308190a,13,51),(0x573ed39b64efc5e1b53b8ae2,13,54),(0x85bfec2dc4db8c96dea93ec,14,14),(0xc26cf465b74814fc92edd28,14,56),(0x1db56251627bfa353f86305c,15,56),(0xee2af0c19002cb41c5af448,16,16),(0x261d5b29fffbb5025b2c962,16,43),(0x955a34d4dbc293dd393be7e,16,53),(0x223fdb2b8b05ec7aedce3332,16,56),(0xf8969909c770f8bbd5f2c8e,18,47),(0x562a945fb5784754c9dc41c,18,59),(0x21a2a097f04d60a1a8d8326,19,50),(0x39bea04105837c8d4697d44,20,35),(0x33561644b8cf4ac5b00227ea,20,51),(0x1d606c51a42bdbbccb6927c8,21,25),(0x3cc8a1ed63d351f06332afb6,21,47),(0x10478c3887d3c7e6d4f1c5f2,21,58),(0x1b0df4a54e8fa9a2ffdb0550,22,47),(0x2a38a8d1b2c4bb9c9cf24934,22,53),(0x15df9837c22d40abf7c4e10c,22,56),(0x241fd07bdd09d8517c922a62,24,59),(0x167f8c99b3a5b448ddfc0f4,25,42),(0x44c6880f4256dc074a72538,25,57),(0x712b62631118a5ed93f30810,25,58),(0x1d31b2ce555a7d42d0b886e2,26,55),(0x2d6c920ef56a7fbd2817f9a8,28,59),(0x25066d1b9d3ecf140a1a46b8,29,54),(0x5510922244bbba23eb85fb2c,29,57),(0x24a94bfdc32ca8f88a12dd0,29,59),(0x2b4574a3e7231617610e09bc,30,31),(0x618accc9162054494b3786,30,43),(0x1ede281737536837a8062c3c,30,47),(0x57ea0308e206af7b4037d98e,31,47),(0x68e2eb97d4be040cddcca42,31,52),(0x11e09c59fec9b08cfb1d303c,31,54),(0x1985983e1da7f37004282aec,31,56),(0x69d820025bfa64238e6a8bc,32,32),(0x3ff7aa262dc034c49cc5cc46,32,45),(0x1220d5821032044f38cff8e8,33,35),(0x57b5bd26fa58d6943c8fd16c,33,48),(0x39509545490885477a54630,33,51),(0x3c752bd3355707db784ffbbc,33,54),(0xa42e2945958d91d4dd14c8c,35,43),(0x739eb2fefe4e252e1ae62c,36,38),(0x133914d9226aa66e204e14ec,36,40),(0xf8f68497517f02a6d33faee,36,42),(0x597d14c2ffd24954024efb9,38,48),(0xa89403ab660408aff8e0ad6,38,51),(0x2d4165dc988d0c2da13629d,38,57),(0x62b0f2b13fe6d0966bea082,38,58),(0xb1dcbd6e3433d5400a3a06,40,43),(0x108025e02f6574bb531e8094,40,47),(0x20d3ad5d9290ee488118ec7,40,53),(0xc1ef21f37f8009e6d0e20a9,40,55),(0x2c540932d961fdd661627dc,40,56),(0x9f02f4b234ff43724792200,40,59),(0x15d0d79ec55b8623ba2635,41,43),(0x6b75d51c95cca1f7bb206cc,41,51),(0xf849d2de4eeb15d372048e7,42,47),(0xf301e6e2b471efddbc35ba0,42,55),(0x386a67517dfe147dab72f0,42,59),(0x8415dc41966d7b63fb9020,43,43),(0x4ebaae1a72f07b9a8ff7fff,43,48),(0xa016135847fab07403f28f,43,50),(0x8542260ac18cbac55661716,43,56),(0x97cbe4a802ccce133748908,55,58),(0x150968451045ea29cf9323b2,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4843

namespace W113Vega13.C08.N4844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,98021,0x100100111200,[.raw 2 0x37df57f 10 0x1300201390137012f06]⟩,⟨2,6141,0x1101001210001,[.raw 2 0x177ddfd 17 0x193919333232012b01283223320d012702]⟩,⟨2,88469,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x2bdbf,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,84523,0x1102001010011,[.raw 2 0x17fddf5 21 0x13202233a05350a34192f012805270a200c144111]⟩,⟨2,0x1fbc6,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,61429,0x110101010002,[.raw 2 0x35dddff 21 0x1340224040137013601320331022f04240423020f]⟩,⟨2,0x2ca29,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,53025,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,15584,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,98184,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,2160,0x210110001110,[.raw 2 0x3dd7f57 17 0x13802193919333232012b01283223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4844.length) := [(20212,0,0),(40016,0,1),(41076,0,2),(41600,0,3),(41381,0,4),(41716,0,5),(41613,0,6),(41689,0,7),(41383,0,8),(41382,0,9),(41428,0,10),(41654,0,11),(41524,0,12),(21638,1,1),(42414,1,2),(41592,1,3),(39125,1,4),(40708,1,5),(41453,1,6),(42187,1,7),(40993,1,8),(41458,1,9),(41738,1,10),(41658,1,11),(41080,1,12),(20737,2,2),(41294,2,3),(40129,2,4),(40983,2,5),(41241,2,6),(41257,2,7),(41355,2,8),(41479,2,9),(41626,2,10),(41130,2,11),(41084,2,12),(20526,3,3),(41281,3,4),(40977,3,5),(41059,3,6),(41131,3,7),(41033,3,8),(41051,3,9),(41082,3,10),(41062,3,11),(41024,3,12),(21194,4,4),(41893,4,5),(41384,4,6),(40654,4,7),(41826,4,8),(41553,4,9),(41323,4,10),(41125,4,11),(41645,4,12),(20701,5,5),(41055,5,6),(40967,5,7),(41047,5,8),(40835,5,9),(40779,5,10),(41063,5,11),(41164,5,12),(20494,6,6),(41096,6,7),(41039,6,8),(41041,6,9),(41070,6,10),(40988,6,11),(41087,6,12),(0x6aff6,6,20),(0x329bb,6,26),(0x35584,6,27),(0x5ce62,6,30),(0x18c28,6,38),(59574,6,41),(0x4ab987,6,46),(0x24a87,6,47),(0x24bd24,6,56),(20572,7,7),(41104,7,8),(41317,7,9),(41475,7,10),(40935,7,11),(40887,7,12),(20482,8,8),(40877,8,9),(40727,8,10),(41251,8,11),(41205,8,12),(20473,9,9),(40899,9,10),(41289,9,11),(41092,9,12),(20482,10,10),(41268,10,11),(40964,10,12),(20434,11,11),(41052,11,12),(20607,12,12),(0x42480,13,54),(21624,14,56),(9473,16,55),(0x2038c,17,54),(15425,18,55),(0x1be7a,19,54),(0x6a74b,23,55),(38433,24,50),(0x2c157,24,51),(47033,24,57),(0xb4085,25,35),(0x14884f,25,36),(28066,25,43),(0x247d1,25,49),(0xa9d02,25,51),(0x69e3e,25,54),(0xb3567,25,57),(0xa1b7f,25,58),(0xb33cb,25,59),(82283,27,54),(7669,28,54),(93250,29,54),(0x38cf3,30,55),(0x22c6f,31,55),(0x8a1a8,32,36),(0x4fc2a,32,45),(0xa3037,32,50),(0xa8ac2,32,51),(0x2ff01,32,57),(0xfa7e9,32,58),(665,33,54),(0x14fe67,35,36),(13876,35,43),(0x1a2727,35,52),(0x455e69,35,55),(45246,36,40),(36322,36,41),(37545,36,43),(0x231898,36,45),(0x17930f,36,51),(0x17b04e,36,52),(0x398e5a,36,55),(0x201f15,36,59),(3568,38,43),(0x7e554,39,53),(0x1c51d3,39,58),(1116,40,43),(77355,40,47),(2911,43,44),(29168,43,52),(33178,43,54),(58396,43,56),(0xb35a0,44,50),(0x98a8a,45,54),(0x821cd,47,52),(0x63a84,48,55),(0x7f6f0,49,55),(87555,50,50),(0xbef3f,50,56),(0x56f65,51,52),(0x167f1e,51,56),(0xed4d5,52,54),(0x63bd7,52,59),(0x1f6fb,54,54),(21813,55,58),(0xcf1a0,56,59),(0x7287c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(527,![26,18,-40,0,-36,16,0,-40,39,35,37,-32,-2]),(26,![40,0,-13,-3,-9,30,0,23,-29,-27,2,-18,-27]),(3243,![6,-40,-19,-4,29,17,0,-17,9,-4,-11,-4,9])]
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
theorem conclusion : AffineWireTree.Solves t4844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4844

namespace W113Vega13.C08.N4847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,3018,0x1102001010011,[.raw 2 0x17fddf5 27 0x13202193932371936193532341933012b01280a1f0a181e146417]⟩,⟨2,0x2fcb6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,21781,0x101201010011,[.raw 2 0x377ddf5 25 0x14371436193205301e24061f0e1d0219041804133c15013502]⟩,⟨2,0x20211,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,44651,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,34704,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x2a44a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,76266,0x110201010001,[.raw 2 0x35fddfd 27 0x134022404053805370a3605320f31052f0a240219041404101915]⟩,⟨2,16435,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,49252,0x1001011110002,[.raw 2 0x1f755ff 25 0x193919371932012b0128320c190d01360133012f0224020c0a]⟩,⟨2,474,0x1001011210001,[.raw 2 0x1f75dfd 21 0x193919371932012b0128320c190d01330132012706]⟩,⟨2,0x18b0f,0x1001011111002,[.raw 2 0x1f7557f 21 0x193919321931012b0128190b01330132012f022408]⟩,⟨2,28398,0x110100001112,[.raw 2 0x35dff57 25 0x1360133012f0224020c0a193919371932012b0128320c190d]⟩,⟨2,59041,0x1110100001112,[.raw 2 0x15dff57 23 0x1360133012f0224040c0a193919371932012b0128190b]⟩,⟨2,20267,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193919321931012b0128190b]⟩,⟨2,44081,0x1110100000112,[.raw 2 0x15dffd7 27 0x1330132012f0224020c0a32391937193619321931022b0228320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4847.length) := [(11885,0,0),(23624,0,1),(23436,0,2),(23572,0,3),(23193,0,4),(23157,0,5),(23596,0,6),(23647,0,7),(23816,0,8),(23728,0,9),(23936,0,10),(23564,0,11),(23557,0,12),(11896,1,1),(23444,1,2),(23564,1,3),(23249,1,4),(23485,1,5),(23638,1,6),(23111,1,7),(23934,1,8),(23964,1,9),(23950,1,10),(23030,1,11),(23597,1,12),(12404,2,2),(23564,2,3),(23787,2,4),(23209,2,5),(23438,2,6),(23135,2,7),(23330,2,8),(23302,2,9),(23044,2,10),(23698,2,11),(23529,2,12),(11780,3,3),(23559,3,4),(23483,3,5),(23556,3,6),(23541,3,7),(23494,3,8),(23498,3,9),(23578,3,10),(23534,3,11),(23491,3,12),(12049,4,4),(24142,4,5),(23449,4,6),(23494,4,7),(23149,4,8),(23087,4,9),(22789,4,10),(23813,4,11),(23512,4,12),(12299,5,5),(23563,5,6),(22892,5,7),(23357,5,8),(23435,5,9),(22987,5,10),(23131,5,11),(23506,5,12),(11792,6,6),(23321,6,7),(23714,6,8),(23758,6,9),(23760,6,10),(23210,6,11),(23587,6,12),(0xa1a7c,6,29),(12808,7,7),(22877,7,8),(22881,7,9),(23477,7,10),(25177,7,11),(23532,7,12),(0x1b130e,7,50),(0xee0aa,7,54),(12050,8,8),(24098,8,9),(24160,8,10),(22798,8,11),(23539,8,12),(12094,9,9),(24188,9,10),(22788,9,11),(23569,9,12),(0x1ebaee,9,52),(12277,10,10),(23126,10,11),(23577,10,12),(12450,11,11),(23577,11,12),(11765,12,12),(11723,13,43),(0x45728,13,49),(0x247c0,13,50),(0x9d011,13,51),(0x2c222,13,54),(0x24d18,13,55),(6857,14,47),(3627,14,54),(0x31092,15,54),(903,16,43),(0x59ee9,16,53),(8845,20,43),(0x155176,20,49),(0x5de79,20,50),(0xa3cbb,20,52),(24715,20,55),(0x78f94,20,57),(19675,21,54),(26793,22,57),(29897,23,50),(19877,24,43),(0xb8d0f,24,51),(76793,24,52),(0x4694a,24,55),(0x215c5,25,55),(0xbfce3,27,50),(79405,29,45),(0x2441d,29,49),(0x368cd,29,50),(0x24ff9,29,55),(2410,30,54),(98422,31,47),(0x2cea6,31,50),(75358,31,54),(0x5860c,32,52),(0x9fa02,32,54),(0x2fe52,33,50),(0x697a9,33,51),(0x28bc3,33,54),(24087,35,43),(0x28c4e,35,52),(0x5cae02,36,36),(0x37c91,36,38),(0x1624db,36,45),(0x8af487,36,47),(0x803df1,36,51),(0xbf75c,36,56),(42383,38,51),(10820,38,52),(5146,40,43),(60119,40,57),(26524,42,57),(14383,43,44),(89992,43,50),(58377,43,53),(67541,44,55),(0x123f48,47,47),(0x3b4e2,47,50),(0x1e0c4b,47,51),(0xf4199,47,52),(0xe5c7c,47,57),(0x390a8,51,57),(0x47a72,52,52),(0x1165ab,52,55),(0x1fed7,52,57),(0x1a23f,54,57),(0x6eb57,55,57),(45818,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(699,![4,15,-5,0,-11,5,8,-40,23,23,18,-38,0]),(2041,![6,1,40,0,-4,-26,-1,-9,0,0,-1,2,0]),(1213,![21,8,-23,0,-31,-39,3,34,13,13,40,12,0])]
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
theorem conclusion : AffineWireTree.Solves t4847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4847

namespace W113Vega13.C08.N4849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,14007,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1ed2f,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x18e2a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,94540,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,18958,0x101001210011,[.raw 2 0x377ddf5 31 0x193701af3632333232019630012b062a02de230a1e461d501902f717013502]⟩,⟨2,78735,0x1010110102100,[.raw 2 0x1dd77df 6 0x13502013602]⟩,⟨2,0x39b4d,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,1275,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350132012d022308012702]⟩,⟨2,54809,0x110201010001,[.raw 2 0x35fddfd 27 0x134022404053805370a3605320f31052f0a240219041404101915]⟩,⟨2,27345,0x1000101111200,[.raw 2 0x1fdd57f 32 0x13a0201af3701c83601af33323001fa2f072b0129012850105a0e460d03a917]⟩,⟨2,93228,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401350132012f06]⟩,⟨2,0x253ea,0x1010110100102,[.raw 2 0x1dd77df 11 0x1935012b012a1907013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4849.length) := [(11280,0,0),(23766,0,1),(23955,0,2),(23216,0,3),(22496,0,4),(23109,0,5),(23233,0,6),(23139,0,7),(23277,0,8),(23255,0,9),(23159,0,10),(23344,0,11),(23105,0,12),(11454,1,1),(23149,1,2),(23050,1,3),(23336,1,4),(22711,1,5),(23383,1,6),(23169,1,7),(23117,1,8),(23271,1,9),(23569,1,10),(23358,1,11),(22777,1,12),(0x1acc45,1,55),(11195,2,2),(23051,2,3),(24415,2,4),(23660,2,5),(22538,2,6),(23060,2,7),(22945,2,8),(22921,2,9),(22380,2,10),(22689,2,11),(23636,2,12),(11614,3,3),(23256,3,4),(23291,3,5),(23229,3,6),(23287,3,7),(23267,3,8),(23249,3,9),(23303,3,10),(23204,3,11),(23291,3,12),(0x23e782,3,39),(17445,3,41),(0x13e7eb,3,56),(11042,4,4),(22547,4,5),(23809,4,6),(23161,4,7),(23385,4,8),(23349,4,9),(23923,4,10),(23654,4,11),(22519,4,12),(11231,5,5),(23912,5,6),(23316,5,7),(23361,5,8),(23459,5,9),(24264,5,10),(23701,5,11),(22524,5,12),(11433,6,6),(23226,6,7),(23159,6,8),(23157,6,9),(22470,6,10),(22939,6,11),(23874,6,12),(0x8233eb,6,47),(0x104488,6,51),(11641,7,7),(23246,7,8),(23244,7,9),(23244,7,10),(23213,7,11),(23328,7,12),(0x79218,7,57),(11607,8,8),(23202,8,9),(23123,8,10),(23135,8,11),(23358,8,12),(11621,9,9),(23033,9,10),(23115,9,11),(23458,9,12),(11075,10,10),(22677,10,11),(24210,10,12),(0x1607f9,10,55),(11498,11,11),(23671,11,12),(11299,12,12),(0x4ee535,12,47),(5676,13,43),(0x4a226,13,51),(0x666aa,13,53),(0x1521ba,13,54),(0x5ab8c,14,25),(67610,14,36),(0x33da4,14,53),(61920,16,53),(0x1c02e,17,36),(0x1d8de,20,36),(7303,20,43),(0x8d941,20,55),(0x8072b,21,36),(24107,22,55),(4265,24,43),(0xa54f9,24,51),(11278,25,43),(94109,25,49),(0x29e90,25,53),(0x449e8,25,54),(0xdae48,25,55),(0x30241,26,53),(20516,26,54),(0x40891,28,54),(0x24744,29,54),(0x3f0cb,29,55),(0x7b3e0,30,53),(0x23a8c,30,54),(0x5159a,31,51),(0x2accad,32,36),(0x32d57,32,54),(0x823b5,32,55),(64311,33,54),(0x31ce1b,35,58),(0x1138a8,36,37),(93992,36,42),(0xcfee0,36,51),(0x1116d0,36,52),(0xd093c,36,56),(0x24df18,36,58),(4142,38,51),(71467,38,52),(723,38,57),(32047,38,58),(81338,39,43),(0x3ed96,39,55),(546,39,57),(1971,40,43),(43552,40,58),(656,41,54),(2395,43,43),(32541,43,55),(10629,43,57),(0x4c2a1,44,54),(0x1786ed,44,58),(0xdde85,45,47),(0x59ae5,47,47),(0x7da44,47,49),(0x3668e8,47,51),(0xb6e83,48,52),(0x78efe,48,58),(0xfaf31,49,58),(0x221261,50,58),(0x21b56,51,52),(58190,52,52),(0x2afed,53,56),(0x24482,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bb72,![1,2,-2,0,-2,1,1,-4,2,2,3,-4,0]),(79736,![3,1,4,0,-3,-3,-4,-3,1,1,-2,1,3]),(860,![3,15,-25,0,28,33,-27,-2,-5,-8,-40,-19,31])]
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
theorem conclusion : AffineWireTree.Solves t4849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4849

namespace W113Vega13.C08.N4851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2232a4a4bb71df002a8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x5851b6fc188a6266d70,0x101001210011,[.raw 2 0x377ddf5 31 0x193701af3601e133323201963001af2e012b062a0a1e01961902f715013502]⟩,⟨2,0x111e138125f027b3b054,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x176e4b19b3e6a4b40270,0x1200100111100,[.raw 2 0x1fdf55f 10 0x130020c04013a020604]⟩,⟨2,0x23b8d2d13801fb3025a4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x138ca846857a85285b68,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x9c71e13dff760c526d4,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x4e9b8b7816f092b3664,0x1001010110002,[.raw 2 0x1f775ff 16 0x13b0201360133012f0224020c02060c]⟩,⟨2,0x1dfffc880ad2b38be510,0x110201010001,[.raw 2 0x35fddfd 27 0x134022404053805370a3605320f31052f0a240219041404101915]⟩,⟨2,0x92e12b8c12ce24800e4,0x1001010111002,[.raw 2 0x1f7757f 16 0x13b02030401330132012f022402060a]⟩,⟨2,0x1b3bec1718b790505cd4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a020c020606013002]⟩,⟨2,0x31ea19a345c2e0f2118,0x2101111100,[.raw 2 0x3fdd55f 14 0x13801370134020308013a020c04]⟩,⟨2,0x771bb0104e3e7851664,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13b0201330206020106]⟩,⟨2,0x12184d89d7996995e94,0x1012110100100,[.raw 2 0x1dd77df 27 0xf370a3505340533052f0220021d02190214020d280c1417013602]⟩,⟨2,0x14ee030c9951d92e62c,0x1001210100110,[.raw 2 0x1f777d7 27 0x53814370f32052f0a240219041404100a0c191301340224020306]⟩,⟨2,0xbc06b5b7775d649a768,0x101001011012,[.raw 2 0x377dd77 11 0x136021935012b012a1907]⟩,⟨2,0x1b7f0690131729c9dce8,0x110101001112,[.raw 2 0x35ddf57 16 0x1360133012f0224020c02060c013b02]⟩,⟨2,0x11ffd5ee484cbeda844,0x110100201110,[.raw 2 0x35dff57 10 0x133020104013b020604]⟩,⟨2,0x1001e4fe4af1c731580,0x110101201110,[.raw 2 0x35ddf57 10 0x1330206020106013b02]⟩,⟨2,0x9ed666785b359c15f0,0x1100100111002,[.raw 2 0x17df57f 16 0x13b013601330224020c0a012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4851.length) := [(0xf72dd7f2c92f440e9c0,3,38),(0x15dbffebcb3bbc493784,3,43),(0xb91a3f3f2e51b586ff38,6,20),(0x94deede23c6223b29098,6,21),(0x13843d513b7714c614830,6,29),(0x3827e8853dcde16c358,6,38),(0x2c666bfe60ed9a88a0,6,56),(0x84ab634d62a8e4875d4,12,43),(0x7bd983e5895d87afa78,13,51),(0xf9f400895bd750828c4,13,54),(0x11a9ba64a4b5031b9090,14,14),(0x1a01f849eefff1d3fc00,14,31),(0x5a31d7cac077af029e58,14,53),(0x75ad4a2962fc0fddffe,15,51),(0x13441013ce7d9123b09c,15,53),(0x4002eb645f28ff2e8fa0,17,36),(0x1284bc1d40f6d36aed18,18,56),(0x11d654a6c6aad8c0a9e0,21,47),(0xfd1c299b635097b33d8,21,56),(0x6a5a4d274f761fb5270,22,36),(0xc80f770b024bf171b08,22,53),(0x5bbc63b4f93ea2546b8,23,52),(0x115ed08ca749150a0730,24,25),(0x8a1d51847eb5b625720,24,50),(0xe4eee3ff1e4cdd5cb8e,24,51),(0x4d15cb375ba7a3ac574,24,52),(0x1c6e8ef31c7e661f9268,25,25),(0x37f7b3b2f2fcf391dc0,25,38),(0x7faa5e232105d527c8,25,43),(0xa7f2e0705c3bc3a6314,26,54),(0x1cdf4a240116329f0ac,28,54),(0x6181801f698f1903c070,29,36),(0x52860c120310c0dffb7c,29,47),(0x28121a9ceca0727a9bd0,29,54),(0x3f683cf4652c5144d174,29,55),(0x14939788cf25ddb71cc8,30,54),(0x104e9cd7e74c3af40510,31,47),(0xd558ee65348dd7480fa,31,51),(0x180649328b19523d4e84,31,58),(0xf238755db4f5bb0a5528,32,36),(0xb6df8df6d5ef1ebc7fd8,33,36),(0x2a7fff1177487f96a4b6,33,51),(0xa807b57ce93254097b88,33,54),(0x1b23e2cf6c14f0255028,35,43),(0x101c8992c9600b06cc14,36,38),(0x9df0474eee40baf6af0,36,42),(0x2388893cf84da5ca98e4,36,43),(0xd2870e3ca1360380e,38,40),(0x1298ca213108623d3d12,38,51),(0xec95f4e9f546843e946,38,54),(0x26aa3c5830b1944fafc0,39,51),(0x38e19bc4a6653b9494,40,43),(0x721af25148e23f1c71a,40,53),(0x344cf2965f3adc54f8a,40,54),(0x1d4a09158736a1cad34,41,54),(0x3e8d10cd2eeb7c4b42,42,47),(0x3c9d09f018a3999bcca,42,53),(0x67f448a49da8e7ad06c,43,50),(0x88c2168dff8af4ad0cf,43,51),(0x61bd2acf9d8a411f874,43,52),(0x5ab4f33effe930e37320,45,47),(0xe1f52442ba4c3016917e,45,52),(0x243616b6c0331b1a005a,47,47),(0x596a5898113f8c75102a,47,49),(0xdd0cfbd0832e41c7d59a,47,51),(0xa1541d7e8a325db02e3e,49,56),(0xd2b7fa6f5c5041640342,50,50),(0x936e7be7a30db3a18e74,50,56),(0x1b12319d363426e601c89,51,56),(0x80ed82c7c0146da47392,52,55),(0x97c4a495d7a204d60618,55,56),(0x1963a4de9001479a562c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4851

namespace W113Vega13.C08.N4852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x28c772b5af610e868b5304,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x68ecb3cc6c8d803ce24c8,0x100100111200,[.raw 2 0x37df57f 29 0x13002373b1935193414311e2f012b14190218021702150c0e3c0c3c19]⟩,⟨2,0xc1d85a5b21045e7ff43c8,0x120100101100,[.raw 2 0x37df75f 31 0x13302323b0f3a05391e351934052f012b161908180214060d1e0c0a03231b]⟩,⟨2,0x29afeba46e1289c5cd152,0x1010110102100,[.raw 2 0x1dd77df 6 0x13502013602]⟩,⟨2,0x5eff4b9a39ccfb7e34ed50,0x210101001110,[.raw 2 0x3dddf57 10 0x13b0201390223020706]⟩,⟨2,0x75e448a87422c197d3fa0,0x110101001120,[.raw 2 0x35ddf5f 27 0x13b024b3a4b32062b01290196220a1a5a191e181e141e1002c515]⟩,⟨2,0x1d35e8239fc934be07156,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0xfe209382cad5afb5b2f8,0x100100121100,[.raw 2 0x37df75f 31 0x13002323b0f3a05391e351934052f012b161908180214060d1e0c0a03231b]⟩,⟨2,0xf64c50179ae5498cf6c7e,0x1100100121100,[.raw 2 0x17df75f 32 0x130020c0402ac3b7d3a7d35019634192f062b0128192778193c180a0d01af17]⟩,⟨2,0x28d49c22e312961500af7a,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013a020c020606]⟩,⟨2,0x89b8c79df6801281f0110,0x1200100111100,[.raw 2 0x1fdf55f 10 0x130020c04013a020604]⟩,⟨2,0xfda7535dae67d694f89da,0x1001010110021,[.raw 2 0x1f775fd 27 0x4b3a4b32062b01290196220a1a5a191e181e141e1002c515013b02]⟩,⟨2,0x38dcd0cbffe01faa8a780,0x1001210110001,[.raw 2 0x1f775fd 27 0x19391937032b012a012901280a190a180a170a140a106417013b02]⟩,⟨2,0x18d6ffb1eabcb8e79c1a6a,0x1111010000021,[.raw 2 0x1577ffd 27 0x13a020c042d3b0a38053705361433012b05270220121908182315]⟩,⟨2,0x52e9f067f79a2fd60398a,0x1101001010012,[.raw 2 0x177ddf7 31 0x132021937643501c8334b2f062b01281927321f1e1928170a160a1501fa19]⟩,⟨2,0x24bf3a4505f294f13a997c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1ca07c133310ffdcf39550,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1c6119712d78105802716c,0x110101010002,[.raw 2 0x35dddff 29 0x134022404283b0f3a14323c31022b3223041f0a19081604100a0c2d17]⟩,⟨2,0x8c63f309c44209319fd34,0x1210110001,[.raw 2 0x3f775fd 33 0x783a02a2376e2c152b07291a1e021c041846172e140213161003d619013b020c04]⟩,⟨2,0x3f61a790ae0c502d87240c,0x110201010001,[.raw 2 0x35fddfd 32 0x1340224045a3b23390538233723365f31012b021f0e1a26191c141a1001aa19]⟩,⟨2,0x235822f54d4bcf5f607768,0x100200111100,[.raw 2 0x37ff55f 21 0x13002143b053a0a390f350534052f081902170a11]⟩,⟨2,0xac749fa2941794d9409ca,0x2101111100,[.raw 2 0x3fdd55f 14 0x13801370134020308013a020c04]⟩,⟨2,0x2429bc8571d9fc2cc034c,0x11011020011,[.raw 2 0x3d75ff5 32 0x2ac3b7d3a7d35019634192f062b0128192778193c180a0d01af170130020c04]⟩,⟨2,0x12a0a995835e1e443f88de,0x110200101100,[.raw 2 0x35ff75f 21 0x133020a3b0539052f0a24041902180217020d0a11]⟩,⟨2,0x2c7082f00a8f4e771eb9e,0x1010110001112,[.raw 2 0x1dd7f57 25 0x143b0a3a0a350a31012b021f041902141e0c0f13012d022304]⟩,⟨2,0x793b088da710934d442e,0x1211010011,[.raw 2 0x3f75df5 31 0x5a3b1e3a05391e37052f022b1e24041d18190e180e170a0d3c190133020c04]⟩,⟨2,0x121a6946e1fe1469632e5c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4edf5e99b6c6085737f66,0x1011010000112,[.raw 2 0x1d77fd7 26 0x12f020c04323619331931192d012b0128019624642332064b13]⟩,⟨2,0x1ea28690b18385fcfbc180,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4852.length) := [(0x5f9198af81edf50e56c64,3,42),(0x35f915a7df5bfdaab8476c,6,41),(0x45f01cbf42930f3c025c64,13,14),(0xe8e5b44fc383814fbfdc,13,40),(0x5545bbac03065748e3ab6,13,43),(0x73a20cce35d8edefdb9d4,14,14),(0xe0a2ae51e03c4269b7f24,14,22),(0x425d2adba6fc88a33c83c,14,31),(0x119344672b68a8747c2224,14,58),(0x15d24bee084efff7246c18,15,16),(0x18597cceb03e9133a2380,15,43),(0x1619694dce846de12cf78,16,16),(0x7cfc457f8f3fd884388fa,16,43),(0x5c9c2b97fdd5b805bf0fc,17,18),(0x2774b3e656eca14110447c,17,54),(0x9329c38931f64e979b560,18,24),(0x125a728f1c0b83f66144e0,18,43),(0x4853790ae3b3f85980698,20,21),(0x257c39c0a4d948f723c8,20,38),(0x6d28e846a6f2a1e35be8,20,55),(0x4e094431e80d7c948be5b0,21,55),(0x20d54df2e166b41f054c70,22,22),(0x348e44258e8ec096e9c30c,22,24),(0x61a41d2d1f349d102e7452,22,53),(0x3f06cbf70958198ba995c,23,40),(0x1e59781797288caa257f1c,24,25),(0x3a5b02e8798ad637df6a78,25,25),(0x4c1b125e2d370c54e88fe,25,40),(0x5b672047923b51deb78d6,25,41),(0x4b006fb17a3d03a43af9f0,25,55),(0x35a6dc483ca9db903b45e,26,43),(0x1dd3ee576d47316bff3b0,26,55),(0x8c2b0ad53724c9962d3e,27,54),(0x1eb9402d1c5ea5a9ff0a14,28,55),(0x1aa206a1ed3a8be56a1b4,29,40),(0x2917cedf6e761b03807eaa,30,51),(0x107f1fef4193c2bd9107dc,31,31),(0xa8cbcb327a544dbfe5922,31,43),(0xc60a9696762aecacb5b61a,31,58),(0x2adaee84a2329181f63aa,31,59),(0x5b1f3c07d6ce0270d9eb96,36,38),(0x3470ff8b8c53444f605a65,38,49),(0xf217789d4e228f461a3c2,38,51),(0x22d7c30ab5d740b5204491,38,54),(0x5644c051b1fbc5ad35557,38,57),(0x79982f897dfe4525b01a1,38,58),(0x22f75d298ad8570c595d,40,40),(0xb23b00e51f640ae5cd19,40,43),(0x53e33195856c97f9adf80,40,47),(0x13938c2c4c8d15d7f32949,40,52),(0xea6683f3d0ad554cf84e7,40,53),(0x232f858fc059864a5ced9a,40,59),(0x4d5e63f349dffbf7df3,41,43),(0xacf0cac1852f160bf8331,41,49),(0x8307f808cf68054923052,41,52),(0x93583cc953fc063219f17,41,55),(0x15340813bbc9fa3f8bc3c,42,43),(0x7826096e6f0b0adb2ce18,42,49),(0xe71914bc8946bcc898f5e,42,53),(0x29ca127e7d0cfd7c35c626,42,59),(0x5e6b11e4d7ce196fe4c8,43,43),(0x1308857a25e7de953d148,43,57),(0x778b565bc9c9f3701cb3b,43,58)]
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
theorem conclusion : AffineWireTree.Solves t4852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4852

namespace W113Vega13.C08.N4853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24aa65043706,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xacd653107f1e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x785df1c830bc,0x1201001010011,[.raw 2 0x1f7ddf5 30 0x1320201af38193701c833019631062b01280a1f018c1e0a1a500f04bf15]⟩,⟨2,0xb2d34e0e4230,0x1101001010012,[.raw 2 0x177ddf7 25 0x13202053805370a351433012b0a27061f0617021604152315]⟩,⟨2,0xc191e1593f14,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x3570536d01248,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x1f18d5f1bc20,0x1101001210001,[.raw 2 0x177ddfd 35 0x1963801963501fa3302ac32062b012a32230a206e190a123c1101fa0602c519012702]⟩,⟨2,0x386a9b5eb130a,0x200100111100,[.raw 2 0x3fdf55f 14 0x13002013801350132020602010a]⟩,⟨2,0x10eb152c7f9f,0x1200100111100,[.raw 2 0x1fdf55f 14 0x135013201300601380206020106]⟩,⟨2,0x87f567bf0de7,0x1200101111100,[.raw 2 0x1fdd55f 14 0x135013201300206080138020104]⟩,⟨2,0x1d583e7c3600,0x1001010111002,[.raw 2 0x1f7757f 37 0x2d3855367d3519332332022b14231e1912180214041202105f1901330132012f022402060a]⟩,⟨2,0x320c009d0214,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x295f886c82b0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x14126d7402b84,0x110101001112,[.raw 2 0x35ddf57 35 0x136013501330132012f022402060e193819350f331432012b0a2310190a1802133213]⟩,⟨2,0xe1f3757073a0,0x1211010000011,[.raw 2 0x1d77ff5 14 0x138013501320201080130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4853.length) := [(0x149f1bb480432,3,38),(0x2996aa8b58ac2,3,43),(0xc96992de8470c,6,13),(0x2e40d4be8885e,6,14),(0x22f2e8fc95042,6,28),(0x11aeb5ff806568,6,29),(0x1413d3319a229e,6,33),(0x1c4ec041a54b,6,38),(0x35baaafe3b1c,6,40),(0x156792525217b,6,43),(0x1a7bf9daf3bb4,12,13),(0xb7415e0344b88,12,33),(0x10dfb81c7105c,12,43),(0x7dddb67cb348c,13,36),(0x1257270da1c00,13,51),(0x3c658f6aafc3a,13,53),(0x5754dafb092a4,13,54),(0x5f671daae96cc,13,56),(0x75cbb3e70e00,14,14),(0x336bc968d1f0,14,31),(0x225350c73d4e,14,50),(0x34d697cdeb30a,14,53),(0x17bc8c369146a,15,36),(0xbcd2d811f00e,15,50),(0x6a0b4e783b4c,15,54),(0x74d0a8681b10,20,20),(0x469c14b324220,20,49),(0x5622061ba412,20,54),(0x25fc5f9c93206,22,53),(0x2b723b14d7968,24,25),(0xf3a6c35dea5e,24,54),(0x22e9873f05b68,24,56),(0x5789826c35b38,25,32),(0xaf1c5a65d8bc,25,43),(0x6a0b4e783b4c,25,55),(0x48e3de5556490,26,36),(0x2d769a8a0ec5e,26,50),(0x263797be676fc,26,54),(0x346b54e02ccf2,29,36),(0x1416afe042378,29,47),(0xa3e741203b848,30,35),(0xf7fb69604db08,30,36),(0x3705b6186b5b6,30,54),(0x5c534bcbaccbc,31,47),(0x5414f3c055498,32,35),(0x2f28155471460,32,36),(0xda02f5c2376e6,32,49),(0xc2699417b8d44,32,51),(0x218d26a5ad50a,32,55),(0x21eec19fab51a,32,56),(0xef87f70ae66c6,33,36),(0x8c57f392fa68,33,50),(0xdd3d9c2ef734c,33,51),(0x85b28eed91cbc,33,54),(0x44f8673e94682,33,56),(0x6496de8a12d4,35,43),(0x2d4c17247e14d,36,38),(0x43b136a679db,36,41),(0x2d84edbaf4446,36,43),(0x235e1d46a4a8,38,50),(0xbc190ed36ef4,38,54),(0x5342c1366f1e,38,56),(0x47a9654b80790,39,49),(0x28c79c64320a0,39,51),(0x1076cfd88189c,39,55),(0xec6cdbba880,40,47),(0x3ff1cdb4d972,41,54),(0x2b3b7d570603,42,50),(0x3ad5c859f70,43,43),(0x9b5be5405f33,43,50),(0x1ea9e34b380b2,43,51),(0x7a9b5cd3523a,43,52),(0xc7517666fc46,43,56),(0x6a06783439e6e,47,52),(0x54b19a164bc1,47,56),(0x474918a89f27b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4853

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4853 : AffineWireTree.Solves t4853 goal := N4853.conclusion
theorem solve4852 : AffineWireTree.Solves t4852 goal := N4852.conclusion
theorem solve4851 : AffineWireTree.Solves t4851 goal := N4851.conclusion
theorem solve4850 : AffineWireTree.Solves t4850 goal := AffineWireTree.combine t4850 l4850 goal solve4851 solve4852
theorem solve4849 : AffineWireTree.Solves t4849 goal := N4849.conclusion
theorem solve4848 : AffineWireTree.Solves t4848 goal := AffineWireTree.combine t4848 l4848 goal solve4849 solve4850
theorem solve4847 : AffineWireTree.Solves t4847 goal := N4847.conclusion
theorem solve4846 : AffineWireTree.Solves t4846 goal := AffineWireTree.combine t4846 l4846 goal solve4847 solve4848
theorem solve4845 : AffineWireTree.Solves t4845 goal := AffineWireTree.combine t4845 l4845 goal solve4846 solve4853
theorem solve4844 : AffineWireTree.Solves t4844 goal := N4844.conclusion
theorem solve4843 : AffineWireTree.Solves t4843 goal := N4843.conclusion
theorem solve4842 : AffineWireTree.Solves t4842 goal := AffineWireTree.combine t4842 l4842 goal solve4843 solve4844
theorem solve4841 : AffineWireTree.Solves t4841 goal := N4841.conclusion
theorem solve4840 : AffineWireTree.Solves t4840 goal := N4840.conclusion
theorem solve4839 : AffineWireTree.Solves t4839 goal := AffineWireTree.combine t4839 l4839 goal solve4840 solve4841
theorem solve4838 : AffineWireTree.Solves t4838 goal := N4838.conclusion
theorem solve4837 : AffineWireTree.Solves t4837 goal := AffineWireTree.combine t4837 l4837 goal solve4838 solve4839
theorem solve4836 : AffineWireTree.Solves t4836 goal := N4836.conclusion
theorem solve4835 : AffineWireTree.Solves t4835 goal := N4835.conclusion
theorem solve4834 : AffineWireTree.Solves t4834 goal := AffineWireTree.combine t4834 l4834 goal solve4835 solve4836
theorem solve4833 : AffineWireTree.Solves t4833 goal := N4833.conclusion
theorem solve4832 : AffineWireTree.Solves t4832 goal := AffineWireTree.combine t4832 l4832 goal solve4833 solve4834
theorem solve4831 : AffineWireTree.Solves t4831 goal := N4831.conclusion
theorem solve4830 : AffineWireTree.Solves t4830 goal := AffineWireTree.combine t4830 l4830 goal solve4831 solve4832
theorem solve4829 : AffineWireTree.Solves t4829 goal := N4829.conclusion
theorem solve4828 : AffineWireTree.Solves t4828 goal := N4828.conclusion
theorem solve4827 : AffineWireTree.Solves t4827 goal := AffineWireTree.combine t4827 l4827 goal solve4828 solve4829
theorem solve4826 : AffineWireTree.Solves t4826 goal := AffineWireTree.combine t4826 l4826 goal solve4827 solve4830
theorem solve4825 : AffineWireTree.Solves t4825 goal := AffineWireTree.combine t4825 l4825 goal solve4826 solve4837
theorem solve4824 : AffineWireTree.Solves t4824 goal := N4824.conclusion
theorem solve4823 : AffineWireTree.Solves t4823 goal := N4823.conclusion
theorem solve4822 : AffineWireTree.Solves t4822 goal := N4822.conclusion
theorem solve4821 : AffineWireTree.Solves t4821 goal := AffineWireTree.combine t4821 l4821 goal solve4822 solve4823
theorem solve4820 : AffineWireTree.Solves t4820 goal := N4820.conclusion
theorem solve4819 : AffineWireTree.Solves t4819 goal := AffineWireTree.combine t4819 l4819 goal solve4820 solve4821
theorem solve4818 : AffineWireTree.Solves t4818 goal := N4818.conclusion
theorem solve4817 : AffineWireTree.Solves t4817 goal := N4817.conclusion
theorem solve4816 : AffineWireTree.Solves t4816 goal := AffineWireTree.combine t4816 l4816 goal solve4817 solve4818
theorem solve4815 : AffineWireTree.Solves t4815 goal := AffineWireTree.combine t4815 l4815 goal solve4816 solve4819
theorem solve4814 : AffineWireTree.Solves t4814 goal := AffineWireTree.combine t4814 l4814 goal solve4815 solve4824
theorem solve4813 : AffineWireTree.Solves t4813 goal := N4813.conclusion
theorem solve4812 : AffineWireTree.Solves t4812 goal := N4812.conclusion
theorem solve4811 : AffineWireTree.Solves t4811 goal := AffineWireTree.combine t4811 l4811 goal solve4812 solve4813
theorem solve4810 : AffineWireTree.Solves t4810 goal := N4810.conclusion
theorem solve4809 : AffineWireTree.Solves t4809 goal := AffineWireTree.combine t4809 l4809 goal solve4810 solve4811
theorem solve4808 : AffineWireTree.Solves t4808 goal := N4808.conclusion
theorem solve4807 : AffineWireTree.Solves t4807 goal := AffineWireTree.combine t4807 l4807 goal solve4808 solve4809
theorem solve4806 : AffineWireTree.Solves t4806 goal := N4806.conclusion
theorem solve4805 : AffineWireTree.Solves t4805 goal := N4805.conclusion
theorem solve4804 : AffineWireTree.Solves t4804 goal := AffineWireTree.combine t4804 l4804 goal solve4805 solve4806
theorem solve4803 : AffineWireTree.Solves t4803 goal := AffineWireTree.combine t4803 l4803 goal solve4804 solve4807
theorem solve4802 : AffineWireTree.Solves t4802 goal := N4802.conclusion
theorem solve4801 : AffineWireTree.Solves t4801 goal := N4801.conclusion
theorem solve4800 : AffineWireTree.Solves t4800 goal := AffineWireTree.combine t4800 l4800 goal solve4801 solve4802
theorem solve4799 : AffineWireTree.Solves t4799 goal := N4799.conclusion
theorem solve4798 : AffineWireTree.Solves t4798 goal := AffineWireTree.combine t4798 l4798 goal solve4799 solve4800
theorem solve4797 : AffineWireTree.Solves t4797 goal := AffineWireTree.combine t4797 l4797 goal solve4798 solve4803
theorem solve4796 : AffineWireTree.Solves t4796 goal := AffineWireTree.combine t4796 l4796 goal solve4797 solve4814
theorem solve4795 : AffineWireTree.Solves t4795 goal := AffineWireTree.combine t4795 l4795 goal solve4796 solve4825
theorem solve4794 : AffineWireTree.Solves t4794 goal := AffineWireTree.combine t4794 l4794 goal solve4795 solve4842
theorem solve4793 : AffineWireTree.Solves t4793 goal := N4793.conclusion
theorem solve4792 : AffineWireTree.Solves t4792 goal := N4792.conclusion
theorem solve4791 : AffineWireTree.Solves t4791 goal := AffineWireTree.combine t4791 l4791 goal solve4792 solve4793
theorem solve4790 : AffineWireTree.Solves t4790 goal := N4790.conclusion
theorem solve4789 : AffineWireTree.Solves t4789 goal := AffineWireTree.combine t4789 l4789 goal solve4790 solve4791
theorem solve4788 : AffineWireTree.Solves t4788 goal := N4788.conclusion
theorem solve4787 : AffineWireTree.Solves t4787 goal := AffineWireTree.combine t4787 l4787 goal solve4788 solve4789
theorem solve4786 : AffineWireTree.Solves t4786 goal := N4786.conclusion
theorem solve4785 : AffineWireTree.Solves t4785 goal := N4785.conclusion
theorem solve4784 : AffineWireTree.Solves t4784 goal := N4784.conclusion
theorem solve4783 : AffineWireTree.Solves t4783 goal := AffineWireTree.combine t4783 l4783 goal solve4784 solve4785
theorem solve4782 : AffineWireTree.Solves t4782 goal := N4782.conclusion
theorem solve4781 : AffineWireTree.Solves t4781 goal := N4781.conclusion
theorem solve4780 : AffineWireTree.Solves t4780 goal := AffineWireTree.combine t4780 l4780 goal solve4781 solve4782
theorem solve4779 : AffineWireTree.Solves t4779 goal := N4779.conclusion
theorem solve4778 : AffineWireTree.Solves t4778 goal := AffineWireTree.combine t4778 l4778 goal solve4779 solve4780
theorem solve4777 : AffineWireTree.Solves t4777 goal := AffineWireTree.combine t4777 l4777 goal solve4778 solve4783
theorem solve4776 : AffineWireTree.Solves t4776 goal := AffineWireTree.combine t4776 l4776 goal solve4777 solve4786
theorem solve4775 : AffineWireTree.Solves t4775 goal := N4775.conclusion
theorem solve4774 : AffineWireTree.Solves t4774 goal := N4774.conclusion
theorem solve4773 : AffineWireTree.Solves t4773 goal := N4773.conclusion
theorem solve4772 : AffineWireTree.Solves t4772 goal := AffineWireTree.combine t4772 l4772 goal solve4773 solve4774
theorem solve4771 : AffineWireTree.Solves t4771 goal := N4771.conclusion
theorem solve4770 : AffineWireTree.Solves t4770 goal := AffineWireTree.combine t4770 l4770 goal solve4771 solve4772
theorem solve4769 : AffineWireTree.Solves t4769 goal := AffineWireTree.combine t4769 l4769 goal solve4770 solve4775
theorem solve4768 : AffineWireTree.Solves t4768 goal := N4768.conclusion
theorem solve4767 : AffineWireTree.Solves t4767 goal := N4767.conclusion
theorem solve4766 : AffineWireTree.Solves t4766 goal := AffineWireTree.combine t4766 l4766 goal solve4767 solve4768
theorem solve4765 : AffineWireTree.Solves t4765 goal := AffineWireTree.combine t4765 l4765 goal solve4766 solve4769
theorem solve4764 : AffineWireTree.Solves t4764 goal := AffineWireTree.combine t4764 l4764 goal solve4765 solve4776
theorem solve4763 : AffineWireTree.Solves t4763 goal := N4763.conclusion
theorem solve4762 : AffineWireTree.Solves t4762 goal := AffineWireTree.combine t4762 l4762 goal solve4763 solve4764
theorem solve4761 : AffineWireTree.Solves t4761 goal := AffineWireTree.combine t4761 l4761 goal solve4762 solve4787
theorem solve4760 : AffineWireTree.Solves t4760 goal := AffineWireTree.combine t4760 l4760 goal solve4761 solve4794
theorem solve4759 : AffineWireTree.Solves t4759 goal := N4759.conclusion
theorem solve4758 : AffineWireTree.Solves t4758 goal := AffineWireTree.combine t4758 l4758 goal solve4759 solve4760
theorem solve4757 : AffineWireTree.Solves t4757 goal := AffineWireTree.combine t4757 l4757 goal solve4758 solve4845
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    have v4651 : Valid t4651 x := by
      refine push_valid 38 t4650 ⟨l4650, false⟩ x v4650 ?_
      change 0 ≤ evalLinear l4650 x
      rw [e4650]
      exact hpos 6739 (by decide)
    have e4651 : evalLinear l4651 x = signedMass w 4819 := eval_mask w 4819 l4651 (by decide +kernel)
    have v4719 : Valid t4719 x := by
      refine push_valid 38 t4651 ⟨negLinear l4651, true⟩ x v4651 ?_
      change 0 < evalLinear (negLinear l4651) x
      rw [evalLinear_neg, e4651]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e4719 : evalLinear l4719 x = signedMass w 3665 := eval_mask w 3665 l4719 (by decide +kernel)
    have v4720 : Valid t4720 x := by
      refine push_valid 38 t4719 ⟨l4719, false⟩ x v4719 ?_
      change 0 ≤ evalLinear l4719 x
      rw [e4719]
      exact hpos 3665 (by decide)
    have e4720 : evalLinear l4720 x = signedMass w 2643 := eval_mask w 2643 l4720 (by decide +kernel)
    have v4756 : Valid t4756 x := by
      refine push_valid 38 t4720 ⟨negLinear l4720, true⟩ x v4720 ?_
      change 0 < evalLinear (negLinear l4720) x
      rw [evalLinear_neg, e4720]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e4756 : evalLinear l4756 x = signedMass w 2651 := eval_mask w 2651 l4756 (by decide +kernel)
    have v4757 : Valid t4757 x := by
      refine push_valid 38 t4756 ⟨l4756, false⟩ x v4756 ?_
      change 0 ≤ evalLinear l4756 x
      rw [e4756]
      exact hpos 2651 (by decide)
    exact solve4757 x (fun j => hw.nonneg _) (weights_mass w hw) v4757
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
