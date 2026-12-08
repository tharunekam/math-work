import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17626 := AffineClosure.positive t17625 l17625
def l17626 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t17627 := AffineClosure.positive t17626 l17626
def l17627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17653 := AffineClosure.negative t17627 l17627
def l17653 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17654 := AffineClosure.positive t17653 l17653
def l17654 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t17700 := AffineClosure.negative t17654 l17654
def l17700 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17732 := AffineClosure.negative t17700 l17700
def l17732 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t17733 := AffineClosure.positive t17732 l17732
def l17733 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t17734 := AffineClosure.positive t17733 l17733
def l17734 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17735 := AffineClosure.positive t17734 l17734
def l17735 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17736 := AffineClosure.positive t17735 l17735
def t17737 := AffineClosure.negative t17735 l17735
def l17737 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17738 := AffineClosure.positive t17737 l17737
def l17738 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t17739 := AffineClosure.positive t17738 l17738
def l17739 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t17740 := AffineClosure.positive t17739 l17739
def t17741 := AffineClosure.negative t17739 l17739
def t17742 := AffineClosure.negative t17738 l17738
def l17742 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17743 := AffineClosure.positive t17742 l17742
def t17744 := AffineClosure.negative t17742 l17742
def l17744 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17745 := AffineClosure.positive t17744 l17744
def l17745 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17746 := AffineClosure.positive t17745 l17745
def l17746 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t17747 := AffineClosure.positive t17746 l17746
def l17747 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t17748 := AffineClosure.positive t17747 l17747
def t17749 := AffineClosure.negative t17747 l17747
def t17750 := AffineClosure.negative t17746 l17746
def t17751 := AffineClosure.negative t17745 l17745
def t17752 := AffineClosure.negative t17744 l17744
def l17752 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17753 := AffineClosure.positive t17752 l17752
def t17754 := AffineClosure.negative t17752 l17752
def t17755 := AffineClosure.negative t17737 l17737
def l17755 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17756 := AffineClosure.positive t17755 l17755
def t17757 := AffineClosure.negative t17755 l17755
def t17758 := AffineClosure.negative t17734 l17734
def t17759 := AffineClosure.negative t17733 l17733
def l17759 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17760 := AffineClosure.positive t17759 l17759
def l17760 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17761 := AffineClosure.positive t17760 l17760
def t17762 := AffineClosure.negative t17760 l17760
def l17762 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17763 := AffineClosure.positive t17762 l17762
def t17764 := AffineClosure.negative t17762 l17762
def t17765 := AffineClosure.negative t17759 l17759
end W113Vega13.C00

namespace W113Vega13.C00.N17736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ac2a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,93783,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132020b040137020304]⟩,⟨2,0x1aabe,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,19853,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2d7c2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,20255,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,95411,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,61139,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013902]⟩,⟨2,0x3a349,0x1101001010021,[.raw 2 0x177ddfd 25 0x13b020f380f370a3505332824142202180416041032031915]⟩,⟨2,6648,0x1101211001,[.raw 2 0x3f5dd7d 14 0x137020302000601380222020c06]⟩,⟨2,17660,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,6145,0x110210001111,[.raw 2 0x35f7f55 14 0x1350224020b0203080137020c04]⟩,⟨2,3721,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1380222020c0601370203020006]⟩,⟨2,10617,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,21197,0x10110101120,[.raw 2 0x3dd775f 25 0xf380f370a3505332824142202180416041032031915013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17736.length) := [(1839,0,0),(3697,0,1),(4151,0,2),(3699,0,3),(3856,0,4),(3567,0,5),(3281,0,6),(3668,0,7),(3605,0,8),(3560,0,9),(3615,0,10),(3971,0,11),(4042,0,12),(0xb640fa,0,34),(61016,0,40),(0x1b1dd2,0,54),(0x3ae907,0,56),(1876,1,1),(3664,1,2),(3615,1,3),(3595,1,4),(3681,1,5),(3763,1,6),(3621,1,7),(3638,1,8),(3669,1,9),(3804,1,10),(3700,1,11),(3521,1,12),(1650,2,2),(3638,2,3),(4007,2,4),(3139,2,5),(4229,2,6),(3411,2,7),(3758,2,8),(3789,2,9),(3886,2,10),(3804,2,11),(3193,2,12),(0x82a47,2,59),(1865,3,3),(3726,3,4),(3685,3,5),(3687,3,6),(3702,3,7),(3708,3,8),(3723,3,9),(3663,3,10),(0x2529f,3,11),(3730,3,12),(0x4c797,3,17),(0x358a1,3,18),(0x4e578,3,22),(26476,3,28),(47404,3,32),(0x3682c,3,33),(0x2040d,3,40),(0x206f90,3,58),(2081,4,4),(3299,4,5),(3471,4,6),(3350,4,7),(3746,4,8),(3693,4,9),(3655,4,10),(4067,4,11),(3582,4,12),(2008,5,5),(4144,5,6),(3940,5,7),(3756,5,8),(3833,5,9),(3671,5,10),(3164,5,11),(3515,5,12),(1539,6,6),(3754,6,7),(3570,6,8),(3529,6,9),(3557,6,10),(3754,6,11),(3999,6,12),(80530,6,53),(2160,7,7),(3606,7,8),(3591,7,9),(3711,7,10),(3519,7,11),(4420,7,12),(1859,8,8),(3737,8,9),(3618,8,10),(3726,8,11),(3654,8,12),(1848,9,9),(3639,9,10),(3683,9,11),(3621,9,12),(1814,10,10),(3700,10,11),(3835,10,12),(1982,11,11),(3645,11,12),(0x512b0,11,51),(2194,12,12),(0x3bd516,12,34),(0x20b666,12,36),(0x1f77e5,12,53),(0x2299c0,12,59),(0x16aac9,14,36),(0x19cc2,14,56),(0x9bf4d,15,53),(0x29ff9,18,34),(0x8b2ca,18,36),(0xb1b45,18,51),(0x82973,22,53),(0x6873a,23,53),(0x1abe2e,24,35),(0x1ec5a4,24,36),(12361,24,40),(0x19e20,24,43),(0x5449c,24,53),(0xab786,24,59),(9731,26,59),(75489,31,51),(31892,31,53),(38870,32,53),(0xab3f1,32,56),(64969,32,59),(0x12a4e7,33,36),(0x33569,33,53),(0x38fce,33,56),(0x94c72,34,44),(0x338631,34,45),(0x12ee6c,34,58),(0x1bce0,35,40),(0x1a4bfc,35,58),(0x1d2220,35,59),(0x2772f,36,40),(0x15aef1,36,43),(0x86446,36,51),(0x27e567,36,58),(12504,36,59),(21706,40,44),(55584,40,51),(0x1c8b37,43,53),(0x502cb,43,54),(0x7ddea,44,56),(0x20236,44,59),(0xfd6bf,45,56),(0xd2260,45,59),(0x68c34,46,51),(0xa1b59,49,53),(0x79d9f,50,56),(0x1812ba,51,59),(0x2f6d85,53,56),(0x4f29e,54,58),(15865,56,58),(0xe2240,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1818,![7,2,-12,0,-13,2,3,31,-7,-7,0,-3,40]),(1683,![27,1,-33,0,14,-35,40,2,7,7,5,-6,-10]),(28447,![4,-3,1,0,4,-3,0,2,-1,-1,1,3,0]),(39,![0,17,9,0,-3,-4,-8,10,-9,-9,-11,-1,40]),(3419,![26,-1,7,0,30,-40,1,-9,-1,-1,2,24,9]),(1795,![1,-4,8,0,5,6,-2,-24,6,6,-3,8,-40])]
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
theorem conclusion : AffineWireTree.Solves t17736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17736

namespace W113Vega13.C00.N17740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x466c801688de02d379486,0x110201000011,[.raw 2 0x35fdff5 24 0x13e022404012a01290128012701261421141a461801af11]⟩,⟨2,0x53325b9292a9fd4c79932,0x110101000021,[.raw 2 0x35ddffd 10 0x13e022404012f020404]⟩,⟨2,0x613f4e7c8b2da5c556834,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2be387c63ba4ec1b9330a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x26498e97ceaec50b22d2a,0x110101001021,[.raw 2 0x35ddf7d 12 0x13e02240203060139020404]⟩,⟨2,0x229096e3320bb6fed4228,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053e053b0537012814241e230a220a2102121e13]⟩,⟨2,0x26a61fa4bd3d901a03658,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x50d786c0eb47c6de91d0e,0x112001000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x8b671ca66f5871b8f0ce,0x121001000011,[.raw 2 0x377dff5 19 0x13e020a3b0533022102190218040f140c0f0f]⟩,⟨2,0x1c1a21577a478b328fd14,0x111001000021,[.raw 2 0x357dffd 10 0x13e02012f0224020406]⟩,⟨2,0x31852762841c06024a588,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0x15a47cbdb5b1657308dba,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x14c5ca809821ff702a03e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x381281e5f38637b9ace8,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x201267e3014612f73864c,0x110210001110,[.raw 2 0x35f7f57 10 0x13c020137020c020006]⟩,⟨2,0x3889bbd9a5e066d89b98,0x12010001111,[.raw 2 0x3df7f55 12 0x1350203040137020c020b06]⟩,⟨2,0x6cb553449dca82aa336,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x221b7d2eeab872e9e714,0x102101110000,[.raw 2 0x37dd5ff 10 0x137020b040132020304]⟩,⟨2,0x112ad5a8472eadf6ee7a0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9c6a4912f1ded71fee60,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x137020c020006013c022304]⟩,⟨2,0x1ee5fba591f9dbf61540,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x137020c020006013c02]⟩,⟨2,0x13995c966156cba9686f6,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17740.length) := [(0x320fe1f05456908d18efc,0,40),(0x13f53020eacc0950e7134,3,16),(0x20a2fcdf8d4e1bef1058a,3,39),(0x303b9c711b238f26363d0,3,40),(0x1252cf8314ede1dda609c,3,41),(0x18ee0f5b78131d2e6a934,12,38),(0x5106a3f9344f70190bdc,12,39),(0x132c3a774348d4b7fa672,12,41),(0x82b469561672920635a6c,13,45),(0xe24c768cf554afa6fe56,13,50),(0x1305c83757b7d14bcb158,13,61),(0xac9061e4a606f2fe8298,15,25),(0x1346d1679ac416454a35c,15,33),(0x2e8e052cd1483cfac9830,15,35),(0x122b8612d6c3051c6493da,15,45),(0x2c207740326da8d462040,16,61),(0x3a271d07d2159019fcbe0,17,35),(0x3031c8ac49eabc0f165e4,18,18),(0xcaa250da57cb813287f4,18,32),(0x9a381904db3e885befe0,18,55),(0x450add791200cb0bdc8b8,18,62),(0x17d82af610b683c9caeb6,19,61),(0x3e605b480a4a710f64cbe,19,62),(0x14d974a9c9c98a56fd428,21,56),(0x5a85af01ab1d27bdad0c8,22,36),(0x5132efe7d2b3df10d4356,22,56),(0x3272566edd987792ad6,23,40),(0x21dea79776be0ea348e2e,24,49),(0x10d4df4d746b321d9ac8d8,25,50),(0x23ed88fcbf31341703c3c,26,26),(0x22964e33c85d9a90400804,26,35),(0x9b553bb065e64fd40428e,26,45),(0xb9142e4431cc3411171e6,26,56),(0x2832cc7dfcc31009d9cfa,26,61),(0x10c28d3fa5c1ce9714a100,27,56),(0x25bdf4ff63ade5985a50c,28,62),(0x3bb14a940fda6bb963af8,29,62),(0xfff058777ad1d30983d8,30,56),(0x13802fb858b255bfdcb36,31,51),(0x4c5bf5d8a5c2fdeadf5d0,31,53),(0x6c31dfcb772678b160160,32,34),(0x61d0015ae3491f5066bf0,32,35),(0x37aeb701cdfad79f49e1a,32,44),(0x52358120d85575dfd7e58,33,33),(0x415d08cb0beee228cab08,33,35),(0x10f8569a2010b403f141f4,33,36),(0x80954999feda1b61b6806,33,56),(0x23014fb485b41b723cc22,33,60),(0x697668a777e31910255c0,33,61),(0x71564758c6022e1489d60,33,62),(0x1a121719b95561452d6e0,35,38),(0x2e38aef3e18ce7c72c32e,35,42),(0x218ab51597cf2c9dc4ae6,36,38),(0x1cec921703ad1a28ddbf4,36,40),(0x4f05e19cffea9af0e90aa,36,42),(0x1616756f1396ad5ef41e,39,61),(0x3cb9f8d01bbba5b1545e,40,43),(0x1c7b5af08cd10eb2ff4cc,40,51),(0x37e3d6cf5a647f1c74dd,40,53),(0x3672e209e99149c0f225,40,59),(0x870033e2c11ef5bf11b6,41,56),(0x18421828b2e62a98f0228,42,62),(0x2fce0745bdcde0bb39f9,44,44),(0x52d034a04aab3a1916bac,44,55),(0x324c2c0045a4b67344967,45,45),(0x8a60254b2de278d3d6427,45,53),(0x1a1ebc283b9b2c5782ea57,51,54),(0x79c8af40c2bff5f9cffef,51,60),(0x137641e94e090c4f62d3d5,55,55),(0xbdd7aafa1a869d8f74d16,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17740

namespace W113Vega13.C00.N17741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,12194,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x38621,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,23853,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2d857,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,10999,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,0x2fd3f,0x111021000011,[.raw 2 0x357dff5 10 0x13d013b013606013e02]⟩,⟨2,0x1b863,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,30884,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013902]⟩,⟨2,0x1aa07,0x110210001110,[.raw 2 0x35f7f57 10 0x13c020137020c020006]⟩,⟨2,23478,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,63488,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e02013d013b013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17741.length) := [(5974,0,0),(10595,0,1),(11385,0,2),(10706,0,3),(10451,0,4),(11271,0,5),(10038,0,6),(11186,0,7),(10020,0,8),(10386,0,9),(11414,0,10),(10538,0,11),(10935,0,12),(65823,0,13),(72555,0,40),(0xe6493,0,51),(0x2cc9a,0,56),(0xc6201,0,60),(5439,1,1),(11053,1,2),(10765,1,3),(10822,1,4),(11537,1,5),(10757,1,6),(10079,1,7),(10248,1,8),(10669,1,9),(10553,1,10),(11353,1,11),(10502,1,12),(5780,2,2),(10855,2,3),(10971,2,4),(11190,2,5),(10054,2,6),(10300,2,7),(10263,2,8),(10448,2,9),(10892,2,10),(11204,2,11),(10717,2,12),(0xcc28f,2,36),(0x36064,2,60),(0x680f6,3,3),(10707,3,4),(10809,3,5),(10727,3,6),(10781,3,7),(10749,3,8),(10727,3,9),(10720,3,10),(10757,3,11),(10761,3,12),(0x10ac9c,3,15),(0x503ed,3,18),(95327,3,24),(0xa4b2c,3,26),(31054,3,40),(0x15e4e9,3,53),(48533,3,54),(0x19a56d,3,60),(6427,4,4),(9436,4,5),(10903,4,6),(10397,4,7),(10736,4,8),(10306,4,9),(11117,4,10),(11067,4,11),(11284,4,12),(5506,5,5),(9798,5,6),(11094,5,7),(11071,5,8),(11026,5,9),(10304,5,10),(10466,5,11),(10709,5,12),(5722,6,6),(11050,6,7),(11591,6,8),(11082,6,9),(10472,6,10),(10274,6,11),(10703,6,12),(6023,7,7),(10221,7,8),(10544,7,9),(11452,7,10),(9924,7,11),(11383,7,12),(5499,8,8),(11004,8,9),(10525,8,10),(11135,8,11),(10224,8,12),(5512,9,9),(10454,9,10),(10884,9,11),(10395,9,12),(5715,10,10),(10296,10,11),(11281,10,12),(5692,11,11),(10507,11,12),(0x16b6e8,11,51),(5813,12,12),(0x111044,12,53),(0x4f7c9,12,61),(0x597ae,13,36),(89345,13,61),(0x1dfac3,14,35),(0x10141e,14,36),(0x629d7,14,56),(0x13c880,15,36),(12870,15,56),(0x442ca,16,56),(0x4d770,16,61),(21610,17,56),(0x4972e,17,61),(0x31514,18,35),(0x4202b,18,61),(0x35db6,19,61),(0x32eb6,24,35),(0x1533fd,24,36),(0x1fb6f,24,61),(1438,26,40),(0x366b0,26,56),(95474,27,56),(36064,29,36),(0x41d23,31,61),(0x149395,33,36),(5139,33,40),(0x1bb1c,33,54),(0x4ee8c,33,56),(0x20ca5,33,61),(0x10ae9e,34,44),(0x1010dc,34,57),(0x27b7f6,34,62),(0xcb8ab,35,46),(0x6730e,35,57),(0xc37f3,35,59),(0xd5b7b,35,62),(39035,36,38),(21487,36,40),(0xdbd68,36,44),(0x717aa,36,51),(0x2d3ae6,36,53),(22976,40,50),(24349,40,51),(19228,40,53),(21093,43,53),(91552,44,60),(0xa5048,45,60),(49249,46,56),(27330,46,59),(0x92a38,47,53),(0xf8304,50,53),(0xcf619,53,54),(0xf3684,53,56),(0xc170d,53,62),(0x2c8a1,54,61),(0x5a56f,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85,![14,-3,16,0,40,-15,-12,-4,-14,-16,19,8,15]),(10,![12,-35,-22,0,-5,-11,22,40,-1,-4,30,-33,10]),(723,![20,5,21,0,-39,40,-38,21,-27,-10,9,-1,31]),(551,![8,36,5,0,-6,-40,-23,22,24,6,-12,-23,13]),(0x1fcd2,![2,1,3,0,4,-2,-1,-1,-1,-1,-1,2,1]),(753,![0,12,-10,0,11,-18,1,40,-7,-6,3,-30,35]),(116,![40,5,18,0,-26,20,-25,13,-15,-4,9,-10,-5])]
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
theorem conclusion : AffineWireTree.Solves t17741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17741

namespace W113Vega13.C00.N17743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,45263,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2ab3d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x349e1,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x21190,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,43758,0x110210001110,[.raw 2 0x35f7f57 10 0x13c020137020c020006]⟩,⟨2,84489,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013d020b04]⟩,⟨2,3076,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,31129,0x111001020011,[.raw 2 0x357dff5 8 0x13002013d020c04]⟩,⟨2,22258,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x25141,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,18761,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020136020c04]⟩,⟨2,46469,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013b02]⟩,⟨2,26922,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17743.length) := [(7356,0,0),(13931,0,1),(14885,0,2),(14252,0,3),(14956,0,4),(14255,0,5),(14041,0,6),(14528,0,7),(14237,0,8),(14222,0,9),(14688,0,10),(14847,0,11),(14822,0,12),(0x14b7ca,0,60),(7591,1,1),(13648,1,2),(14715,1,3),(13523,1,4),(14833,1,5),(14963,1,6),(14169,1,7),(14744,1,8),(14743,1,9),(13941,1,10),(13604,1,11),(13725,1,12),(7561,2,2),(14155,2,3),(15331,2,4),(14038,2,5),(13884,2,6),(14611,2,7),(14144,2,8),(14155,2,9),(14921,2,10),(15088,2,11),(15003,2,12),(7490,3,3),(14172,3,4),(14390,3,5),(14578,3,6),(14420,3,7),(14608,3,8),(14527,3,9),(14316,3,10),(14237,3,11),(13932,3,12),(0x32f54,3,53),(7725,4,4),(14014,4,5),(13724,4,6),(14708,4,7),(14078,4,8),(14033,4,9),(14992,4,10),(15255,4,11),(15152,4,12),(7252,5,5),(14761,5,6),(14329,5,7),(14516,5,8),(14555,5,9),(14224,5,10),(14145,5,11),(14216,5,12),(7405,6,6),(14301,6,7),(14641,6,8),(14624,6,9),(14042,6,10),(13870,6,11),(14032,6,12),(7212,7,7),(14386,7,8),(14331,7,9),(14512,7,10),(14663,7,11),(14558,7,12),(7261,8,8),(14555,8,9),(14232,8,10),(14166,8,11),(14150,8,12),(7275,9,9),(14245,9,10),(14138,9,11),(14163,9,12),(7342,10,10),(14875,10,11),(14816,10,12),(7552,11,11),(15035,11,12),(0xa4709,11,35),(0xa034f,11,61),(7554,12,12),(75731,12,40),(26519,12,53),(0x2b39a,12,54),(0x3d0c6,12,57),(0x11391d,12,60),(0x6c37e,13,53),(0x1471d3,14,36),(0xd1f0d,15,36),(0x8223b,15,53),(0x31244,15,56),(0x27217,15,61),(0x76d44,15,62),(0x1ba4b,18,34),(0x108a52,18,35),(0x58e4f,18,51),(81408,18,57),(13451,22,53),(0x49c39,23,53),(0x3bd3b,24,34),(0x1a4ae8,24,35),(0x12aeec,24,36),(0x4157a,24,62),(40985,25,53),(0x30b81,26,36),(0x59703,26,53),(0x187ac,26,56),(0x23330,29,62),(0x302ff,31,53),(0x3cf55,32,36),(0x72f67,32,56),(0x6019c,33,36),(55989,33,53),(51557,33,56),(0x1e203,33,62),(0x1b770a,34,44),(0x12fd61,34,50),(0x32957,34,57),(0x1a37ed,34,59),(66186,35,40),(0x181b5b,35,46),(0x103a76,35,53),(0x21bbdb,35,56),(0xe23da,35,57),(3978,36,40),(0xa1a57,36,44),(0x11732a,36,45),(0x112559,36,51),(0x10c1ae,36,62),(6607,40,51),(10074,40,61),(49574,40,62),(0xc219b,43,53),(0x2d370,44,56),(0xb1423,44,62),(56787,45,56),(2153,45,61),(21769,46,58),(37560,48,61),(0x10c831,50,56),(0x9ce7e,50,61),(0x1a88c2,50,62),(0x50259,51,56),(0x35b89,51,62),(0x198d5f,53,56),(8383,54,58),(0x9b514,56,56),(0x3dbd0,56,61),(0x19d34f,56,62),(0x31fee,57,57),(0x172d66,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(463,![21,-35,33,-13,40,-15,-25,9,-13,-14,21,32,29]),(468,![15,-20,-27,13,4,-5,31,40,-14,-14,19,-30,13]),(81536,![0,2,1,2,-3,2,-2,2,-1,-1,-1,1,4]),(1244,![1,0,-7,-40,-6,11,9,-6,-5,3,-5,-5,22])]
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
theorem conclusion : AffineWireTree.Solves t17743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17743

namespace W113Vega13.C00.N17748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x236b5,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,1160,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x366d5,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,27364,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,5862,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,9100,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,84674,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013d020b04]⟩,⟨2,0x3a8b4,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,83675,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,90216,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,85156,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,4987,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17748.length) := [(5801,0,0),(10615,0,1),(10306,0,2),(11018,0,3),(11204,0,4),(10346,0,5),(10971,0,6),(10597,0,7),(11361,0,8),(10805,0,9),(10523,0,10),(10150,0,11),(10905,0,12),(0x1af7ef,0,66),(5435,1,1),(10987,1,2),(10619,1,3),(10813,1,4),(10596,1,5),(10821,1,6),(10878,1,7),(10436,1,8),(10806,1,9),(10780,1,10),(11003,1,11),(10850,1,12),(4562,2,2),(9901,2,3),(10490,2,4),(10857,2,5),(12048,2,6),(9559,2,7),(11496,2,8),(11094,2,9),(10477,2,10),(10382,2,11),(10627,2,12),(0x1a0b35,2,36),(0x24c3e,2,66),(5485,3,3),(11268,3,4),(10517,3,5),(11339,3,6),(10165,3,7),(11310,3,8),(11113,3,9),(10231,3,10),(10504,3,11),(11499,3,12),(0x2a6cd,3,13),(0x41b6f,3,51),(0xb36dc,3,53),(0x5172d,3,54),(0x624bd,3,56),(0x7183e,3,65),(0xe38e3,3,66),(5242,4,4),(10854,4,5),(10641,4,6),(10725,4,7),(10801,4,8),(10889,4,9),(11079,4,10),(10504,4,11),(10111,4,12),(5515,5,5),(10679,5,6),(10710,5,7),(10994,5,8),(10644,5,9),(10418,5,10),(10774,5,11),(11303,5,12),(5182,6,6),(11923,6,7),(9078,6,8),(10782,6,9),(11241,6,10),(10933,6,11),(10200,6,12),(4988,7,7),(11138,7,8),(11046,7,9),(10480,7,10),(10271,7,11),(10646,7,12),(5968,8,8),(10087,8,9),(10944,8,10),(10843,8,11),(10866,8,12),(5466,9,9),(10782,9,10),(10935,9,11),(10846,9,12),(5273,10,10),(10911,10,11),(11238,10,12),(5757,11,11),(10887,11,12),(0x4af0e,11,33),(0x94e70,11,51),(0x2b7bb,11,63),(0xeedd1,11,64),(4963,12,12),(0x26a67,12,46),(0x210f4,12,60),(0xb2eeb,12,66),(0x3474b,13,53),(0x3dfa8,13,63),(11823,15,46),(12850,17,66),(0x9adf3,18,34),(0x222240,18,35),(19189,18,56),(0x1f183e,24,35),(0xa80de,32,36),(16300,32,54),(52237,32,56),(0x22d38,33,36),(0x420fd,33,56),(0x10c901,34,57),(0x13e362,34,62),(0x62e53,34,64),(0x16945d,35,36),(2768,35,40),(0x47c7a,35,46),(0x2ca2a8,35,53),(0x2be92b,35,56),(0x1100bf,35,57),(0xd27ae,35,62),(0xd4875,35,63),(0xaea31,35,66),(0xf3261,36,44),(0x14b668,36,50),(0x1e13af,36,53),(0x78793,36,58),(0x155472,36,64),(3615,40,46),(974,40,61),(0x31243,44,60),(0x19ccc,44,66),(59240,46,64),(83122,46,65),(0x616db,50,54),(55048,50,61),(8203,53,54),(0x11e009,53,56),(0x5e8e0,53,61),(41026,53,63),(76386,54,58),(39727,54,59),(82326,54,64),(0x1a9b0,56,63),(3106,56,64),(0x35adb,58,66),(87275,59,66),(88240,61,62),(0x43b5f,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56,![7,-9,2,4,2,8,-27,0,33,-15,7,-40,-13]),(30565,![3,1,2,1,3,-2,-2,4,-2,-2,0,4,1]),(1044,![36,-6,-8,17,8,-7,15,11,-10,6,-4,-40,-18]),(518,![15,-8,-11,14,8,2,-18,-12,40,-4,-8,-3,16]),(22667,![0,1,3,0,-2,3,-2,4,-2,-2,-3,1,4]),(609,![10,-4,-9,-12,4,5,14,-3,-40,31,-4,13,2]),(636,![11,1,40,28,-20,15,-37,34,-33,-7,25,2,-38]),(185,![10,-2,8,-35,-3,-5,-19,6,40,-30,9,-11,-15]),(772,![2,6,-40,0,-19,10,21,-25,13,11,6,-16,-29]),(0x3cde6,![2,1,-1,1,2,-4,1,-1,0,1,1,2,1]),(1240,![21,12,-12,6,17,-40,14,-8,-3,12,11,20,6])]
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
theorem conclusion : AffineWireTree.Solves t17748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17748

namespace W113Vega13.C00.N17749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,33619,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020142013d013a06]⟩,⟨2,20428,0x1001010110201,[.raw 2 0x1f775fd 10 0x142013d013206013a02]⟩,⟨2,841,0x110102001110,[.raw 2 0x35dff57 10 0x13a020142013d012b06]⟩,⟨2,0x22359,0x110101001210,[.raw 2 0x35ddf77 10 0x13a020142013d013206]⟩,⟨2,0x27263,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,85514,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013d020b04]⟩,⟨2,24570,0x111001020011,[.raw 2 0x357dff5 8 0x130020140022404]⟩,⟨2,0x393f5,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,1942,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13b020142020104]⟩,⟨2,62043,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,29220,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,48848,0x110101000211,[.raw 2 0x35ddff5 12 0x142013a0135022408014002]⟩,⟨2,28026,0x1001010111200,[.raw 2 0x1f7757f 12 0x140020142013a0135022408]⟩,⟨2,59626,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,33337,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,30822,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,6203,0x1101001210011,[.raw 2 0x177ddf5 8 0x142020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17749.length) := [(6430,0,0),(12876,0,1),(12840,0,2),(12489,0,3),(13034,0,4),(12388,0,5),(12927,0,6),(12692,0,7),(12306,0,8),(13046,0,9),(12756,0,10),(13121,0,11),(12843,0,12),(6091,1,1),(12106,1,2),(12539,1,3),(12842,1,4),(12920,1,5),(12845,1,6),(13028,1,7),(12770,1,8),(13244,1,9),(12700,1,10),(12659,1,11),(12677,1,12),(6234,2,2),(12774,2,3),(13160,2,4),(12801,2,5),(12479,2,6),(13302,2,7),(12870,2,8),(12647,2,9),(13026,2,10),(12479,2,11),(12691,2,12),(6056,3,3),(12596,3,4),(12891,3,5),(12332,3,6),(13300,3,7),(12778,3,8),(12926,3,9),(12680,3,10),(12623,3,11),(13391,3,12),(0x3d5d8,3,13),(0x1fe41,3,15),(26075,3,40),(0xa6f17,3,51),(0x1d3351,3,53),(6730,4,4),(12235,4,5),(12669,4,6),(12722,4,7),(12246,4,8),(12705,4,9),(12924,4,10),(13097,4,11),(12977,4,12),(6377,5,5),(12869,5,6),(12909,5,7),(12902,5,8),(12597,5,9),(12934,5,10),(12691,5,11),(12438,5,12),(6492,6,6),(12393,6,7),(12552,6,8),(13410,6,9),(12337,6,10),(12998,6,11),(13066,6,12),(6321,7,7),(13159,7,8),(11916,7,9),(12822,7,10),(12413,7,11),(12727,7,12),(6550,8,8),(12427,8,9),(12927,8,10),(12512,8,11),(12742,8,12),(6588,9,9),(12523,9,10),(13228,9,11),(12431,9,12),(6286,10,10),(12539,10,11),(13231,10,12),(6503,11,11),(12846,11,12),(5963,12,12),(0x52b79,12,54),(0x3b734,13,53),(0x37330,13,63),(0x2deaf,15,60),(0x1370ec,18,35),(0x7c26c,24,34),(0xb1459,24,35),(1776,24,66),(0x412c0,26,65),(0x29bed,32,36),(0x7d450,34,56),(0x180d7f,34,61),(0xbbb84,34,63),(0x1ac2db,34,64),(0x19063,35,36),(27123,35,40),(0x144fc1,35,46),(0xc17ce,35,53),(0xe2197,35,56),(0x13b567,35,57),(0x32718,35,60),(0x19032e,35,62),(0x12a343,36,50),(0x1dd4db,36,53),(0x3ab6ca,36,58),(0x7370d,36,59),(0xe7f8f,36,62),(0x55c01,36,63),(0xbec13,36,64),(0x3e0c00,36,66),(4218,40,51),(11782,40,58),(0x20db9,43,61),(98615,43,63),(0x6b401,43,66),(0x6b118,46,62),(0x3ebe9,47,56),(0x248d9,50,54),(7572,50,56),(0x1b5d0,50,60),(0x37a21,51,53),(0xa047e,51,56),(85849,51,63),(0xbece1,51,66),(33724,53,56),(0x903d9,53,60),(0x7051a,53,63),(0x61908,54,66),(0x3e836,55,62),(0x2ce25,55,66),(0xb0faf,56,58),(0x32b6b,56,59),(40556,56,62),(0x5263b,56,63),(97346,57,57),(0x4a879,57,66),(0x432ff,58,61),(0x60d09,60,63),(0x25091,60,64),(0x1385d7,60,66),(0x3900a,65,65),(0xa3631,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(977,![14,-4,21,2,40,-18,-15,4,-13,-17,10,4,12]),(771,![25,8,-17,-8,19,-14,31,-35,-30,40,-13,29,-4]),(815,![32,-36,-27,-2,25,40,-25,-14,25,16,-34,-27,33]),(53901,![3,0,0,2,3,-3,-2,4,-1,-1,0,3,2]),(195,![3,40,40,-3,-1,4,-14,-29,-4,-17,-21,3,35]),(56495,![2,-2,2,0,-3,4,-3,0,1,-2,1,3,-1]),(224,![13,11,3,40,9,-6,18,-28,4,-18,7,3,-34])]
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
theorem conclusion : AffineWireTree.Solves t17749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17749

namespace W113Vega13.C00.N17750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21542,0x1001010100120,[.raw 2 0x1f777df 12 0x139020141013c0130020c08]⟩,⟨2,98521,0x1001010200110,[.raw 2 0x1f77fd7 30 0x139024b41323a3230012a09286424019623019622322114203200029317]⟩,⟨2,93178,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404014002]⟩,⟨2,36337,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,77908,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b0201410140013a012c020b020b]⟩,⟨2,0x1f7d4,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013d020b04]⟩,⟨2,63385,0x120111100,[.raw 2 0x3fdf55f 8 0x13d02012b020b04]⟩,⟨2,0x2519b,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,23679,0x110101011021,[.raw 2 0x35ddd7d 12 0x141013c0130020c08013902]⟩,⟨2,45310,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,18648,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,43839,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,72807,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,8931,0x110210001110,[.raw 2 0x35f7f57 23 0x13c020f41053e0f371432052c02130612020d1e0c1e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17750.length) := [(4898,0,0),(8886,0,1),(8598,0,2),(9116,0,3),(10168,0,4),(7598,0,5),(8664,0,6),(8787,0,7),(8224,0,8),(9354,0,9),(9160,0,10),(9542,0,11),(8077,0,12),(5227,1,1),(8164,1,2),(9298,1,3),(8930,1,4),(7927,1,5),(9493,1,6),(8443,1,7),(8828,1,8),(8790,1,9),(8256,1,10),(8288,1,11),(9647,1,12),(5417,2,2),(8422,2,3),(9144,2,4),(9569,2,5),(7853,2,6),(8861,2,7),(9068,2,8),(7102,2,9),(8462,2,10),(8429,2,11),(9535,2,12),(4163,3,3),(8536,3,4),(8994,3,5),(9716,3,6),(9255,3,7),(8224,3,8),(8388,3,9),(7900,3,10),(8451,3,11),(10107,3,12),(0x148512,3,54),(90414,3,61),(5337,4,4),(7684,4,5),(8646,4,6),(8633,4,7),(7998,4,8),(8924,4,9),(8744,4,10),(9731,4,11),(8391,4,12),(4911,5,5),(7972,5,6),(8890,5,7),(9654,5,8),(8280,5,9),(9249,5,10),(8174,5,11),(8553,5,12),(4542,6,6),(8830,6,7),(8916,6,8),(9410,6,9),(9143,6,10),(8525,6,11),(8525,6,12),(4834,7,7),(8588,7,8),(8278,7,9),(8767,7,10),(8322,7,11),(9358,7,12),(4556,8,8),(8350,8,9),(8338,8,10),(8403,8,11),(9368,8,12),(5363,9,9),(9196,9,10),(9999,9,11),(7324,9,12),(25764,9,56),(4308,10,10),(9421,10,11),(8587,10,12),(5048,11,11),(0x23650c,11,12),(0x1ec63,11,32),(0x1ae55,11,33),(0x655dd,11,44),(0x2a3c1,11,50),(0x946dd,11,51),(0x1240b8,11,64),(5072,12,12),(0x23fff3,12,53),(0x1329c8,12,64),(54531,13,53),(0x1a73f,15,60),(22347,15,65),(0x32945,17,56),(30439,17,65),(0xade0b,18,34),(0x78c80,18,35),(0x2992f,18,57),(71943,20,56),(0x1454c6,24,34),(3330,24,56),(55816,24,65),(1159,26,40),(7498,26,54),(42653,26,64),(56923,28,56),(0x3e4cb,28,65),(60456,29,56),(0x83520,32,65),(0x9cfef,33,36),(0x42069,33,60),(0xcef27,34,60),(0x1e9b16,34,62),(0x2a8b9,34,65),(0x1bf107,35,36),(27612,35,40),(0xfd810,35,46),(0x1bf2fa,35,53),(0x13f246,35,57),(0x1251f2,35,60),(0xf2524,36,53),(0x1ab7c,36,64),(6082,37,56),(773,38,56),(16917,38,65),(6048,40,53),(0x224c9,44,60),(10365,47,54),(34398,47,64),(0x9746e,48,56),(0x9df2e,50,54),(0x1ee12,50,56),(0x161437,50,65),(69841,51,54),(0x1d169,53,54),(0xd5d2e,53,56),(0x85c50,53,60),(0x9c675,53,63),(0x4083d,53,65),(0x2353f,54,54),(36416,54,64),(0x26ea2,55,56),(0x527bc,55,57),(0xe6fb0,55,65),(0xe9a16,56,62),(0x6c5a7,57,57),(49255,60,64),(67833,61,64),(60130,62,65),(0x5cf64,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(590,![23,1,32,1,40,-17,-13,4,-11,-24,-5,5,10]),(798,![9,-27,-12,15,-2,1,4,40,-18,-1,8,-4,5]),(590,![6,40,-24,21,3,-27,22,5,-5,1,-11,-16,24]),(749,![26,-1,-27,-9,25,-23,8,-11,-17,40,10,35,-35]),(192,![14,-2,-6,-40,-4,22,24,0,-19,-3,-27,11,23])]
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
theorem conclusion : AffineWireTree.Solves t17750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17750

namespace W113Vega13.C00.N17751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x192cfd1e54c2f8fff848,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013d020b04]⟩,⟨2,0xe5236a99dc647ef797c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a1411665d6698733e7c,0x1111021000011,[.raw 2 0x157dff5 8 0x12b020b04013d02]⟩,⟨2,0x37224e5edeb95f8c26cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x682f2ddd30fdb43ba60,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013702]⟩,⟨2,0xa073ca4f82370f163dc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x152a0c83355bf3c63208,0x111001020011,[.raw 2 0x357dff5 8 0x13002013d020c04]⟩,⟨2,0xc02237ed53fe92f15e0,0x1111001020011,[.raw 2 0x157dff5 8 0x130020c04013d02]⟩,⟨2,0x41b78168c83128be0f44,0x110201000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x1ecad1880d7889362a10,0x110101000021,[.raw 2 0x35ddffd 8 0x14002012f020404]⟩,⟨2,0x112adaff11cdd46bf608,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x1c66ed56625899a42950,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2b5d773aa8d52491474,0x1110210001110,[.raw 2 0x15f7f57 10 0x13c020c040137020004]⟩,⟨2,0x33f564f775f89703f01c,0x120111100,[.raw 2 0x3fdf55f 8 0x13d02012b020b04]⟩,⟨2,0x1ec5c1087af5b7a36804,0x1001010201110,[.raw 2 0x1f77f57 32 0x12f025040143e4b334b2c03281e2446232822022002190812180f7800019b1b]⟩,⟨2,0x12de1166a1526bad4034,0x20110100100,[.raw 2 0x3fd77df 10 0x13e020130020c020306]⟩,⟨2,0xb392f40e1c8edf7dbc,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x131624ddc7dec82ad334,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0x1105940b24d658140764,0x110201001011,[.raw 2 0x35fdf75 19 0x140020304053e0532052c06180213020d0f0d]⟩,⟨2,0x13866c47864763a935b8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x1529f07463eeca9ee688,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x245bf0dad73003a08b48,0x12010000111,[.raw 2 0x3df7fd5 8 0x135020131020b04]⟩,⟨2,0x5c646301daed768604c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x121f99dfb2c766a42bf8,0x110101001021,[.raw 2 0x35ddf7d 10 0x1400203040139020404]⟩,⟨2,0x1ebf95fc3b7f36fa65c,0x21001011011,[.raw 2 0x3f7dd75 12 0x133020304013e020c020b06]⟩,⟨2,0x2243d847d835175b3d8,0x110101210001,[.raw 2 0x35dddfd 32 0x5040143e4b334b2c03281e2446232822022002190812180f7800019b1b012f02]⟩,⟨2,0x8a7752df53f11cb54a8,0x110101211001,[.raw 2 0x35ddd7d 29 0x2340053d053b053302280a241e230a2208210c200a1a04123c19013902]⟩,⟨2,0x106acacaff483b838844,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3506c6028b8a6bcf588,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020132020304]⟩,⟨2,0x75bc4030d1013800d58,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0xdf49a3733cf6543990,0x1100101110200,[.raw 2 0x17dd5ff 10 0x12c020c040135020304]⟩,⟨2,0x48c30d9b6c46d07c52c,0x110102000011,[.raw 2 0x35dfff5 21 0x14002053f0a3805330a23061804120a0c0a030a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17751.length) := [(0x6130ebcfc64b88026470,0,15),(0x10644cebd021d4188bac,0,40),(0x63303c8f0db9f3f84ae8,3,22),(0xac424cf5e8ff47092c0,3,40),(0x4c3d56185dcfe29c7f0,13,26),(0x33824fe02894de2f5d10,13,54),(0x97b165cd1d147ee9be94,13,63),(0x9c3b85bea463b3525d64,14,56),(0x4d5909b4c765d63cf90,15,15),(0x314c076cbe6f8a852888,15,33),(0x356c84db1610d062bdf0,15,45),(0x60141b821d1e7a97fc44,15,53),(0x90a4007a852e06e5be38,15,61),(0x666fd8e1e00d8d440f3c,17,56),(0x2113343cc40e5637f898,17,57),(0xd650f093c56d8fd2974,18,51),(0x86b2653819c0ee377658,21,64),(0xb72d31a52f63a8dbdd40,22,35),(0x71ca05cfc41184698924,22,56),(0x5179c64b6aa3b75bc28,22,61),(0x18127bcff84635635350,22,63),(0x126ab58c593ae7950364,23,64),(0x44da087be562372b696c,25,53),(0x8e49f6eb6d5d7c977398,26,35),(0x13cfd570d8c0c50c21e0,26,56),(0x5d737b15f0203f8a8bd8,27,35),(0xb9d9bc6118cc39da9a9c,27,64),(0x3b046b2d6770529c7d98,28,35),(0x1a89cdd69caaed45351c,28,64),(0x4a70ba43970287a2b0b4,29,64),(0x15a4c97337b157830180,31,35),(0xf3852e3000dfe07c1454,32,61),(0xa27bbd48d39e816eb8c,33,33),(0xff47165d93cb8fa23bf0,33,35),(0x39b562e39caab1921e6c,33,48),(0x72ac6012e90c296a1e6c,33,56),(0x139c72b03f6ec2c0fb3c,33,60),(0x14e3df51665f0a2b519e0,33,64),(0x14e6d35b199f85a9ec74,34,63),(0xb0da12a607de611545c,35,40),(0xf11661bd5ff197410a8,35,41),(0x20d612f0db090e70b2f4,35,42),(0xa5bc69428540c12e4a6,38,61),(0xc5d24a77e2b49f0302a,38,64),(0x4ea33511f356f8aa5d,40,40),(0x40906ee09591c8ce508,40,51),(0x2a3a3f0910adec06660,40,63),(0x3ff5210c0c5fcfe2bf6,42,56),(0x1110297326d286b7304e,45,53),(0x763da3d017dd2fc0c,47,47),(0xaf6395abe892f8866744,48,54),(0xaf1d5234bfd7c760c7e8,50,61),(0x488e1b020415769b3af6,51,54),(0xd1acbe2ebbdedc42b9ee,53,56),(0x111955138a9651d8da10a,53,61),(0x20bb558ad0e8d265a78de,53,63),(0x153ea2748b148de158c0e,55,55),(0x9c9191d7b5a4269b431d,57,57),(0x2cfb296a9ed7ba70c794,60,63),(0x8ccdf49337dc8ef180f8,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17751

namespace W113Vega13.C00.N17753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9cb058f,0x110201000110,[.raw 2 0x35fdfd7 12 0x14002013f013d012b020008]⟩,⟨2,0x41b40aa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xdc45aa3,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x9b1e1e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1604599,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x1188e7f,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013f0132012d020308]⟩,⟨2,0x16f7f27,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x284ac9f,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x101309e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x1237aaf,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6ab7b6,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x5643741,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x459fdec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6801832,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b02013f013d012d06]⟩,⟨2,0xccafe5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8c5df5,0x110210001110,[.raw 2 0x35f7f57 10 0x13c020137020c020006]⟩,⟨2,0x4c14cee,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17753.length) := [(0x8e67f,0,0),(0x11d39e,0,1),(0x11d29e,0,2),(0x11d2f1,0,3),(0x11ccf2,0,4),(0x11d5c4,0,5),(0x11d349,0,6),(0x11d005,0,7),(0x11d39f,0,8),(0x11d488,0,9),(0x11d179,0,10),(0x11cf42,0,11),(0x11d014,0,12),(0x2273994,0,60),(0x78fcf56e,0,61),(0x2301b7fd,0,63),(0x8e8e4,1,1),(0x11cf14,1,2),(0x11d201,1,3),(0x11d752,1,4),(0x11cd0a,1,5),(0x11d4d7,1,6),(0x11d08f,1,7),(0x11d30b,1,8),(0x11d5d2,1,9),(0x11d489,1,10),(0x11d54c,1,11),(0x11ce24,1,12),(0x8e51e,2,2),(0x11d2a4,2,3),(0x11d336,2,4),(0x11cf99,2,5),(0x11d9e4,2,6),(0x11d293,2,7),(0x11d290,2,8),(0x11d83f,2,9),(0x11d485,2,10),(0x11ce80,2,11),(0x11ccc0,2,12),(0x8cd6f95d,2,36),(0x8a72dbdf,2,63),(0x8e979,3,3),(0x11d2a4,3,4),(0x11d2ce,3,5),(0x11d27a,3,6),(0x11d344,3,7),(0x11d24e,3,8),(0x11d26d,3,9),(0x11d2b7,3,10),(0x11d2de,3,11),(0x11d31b,3,12),(0x24b4332e,3,15),(0x2b7659d,3,24),(0x38c50f5,3,26),(0x396aa967,3,33),(0x1155f478,3,44),(0x42fba906,3,63),(0x8e52e,4,4),(0x11d623,4,5),(0x11d2b4,4,6),(0x11cd6d,4,7),(0x11d577,4,8),(0x11d4b4,4,9),(0x11cf29,4,10),(0x11d056,4,11),(0x11d042,4,12),(0x8e898,5,5),(0x11d457,5,6),(0x11d8e3,5,7),(0x11d15c,5,8),(0x11d29b,5,9),(0x11d475,5,10),(0x11d103,5,11),(0x11d415,5,12),(0x8e5bf,6,6),(0x11d448,6,7),(0x11d31a,6,8),(0x11cd85,6,9),(0x11d124,6,10),(0x11d720,6,11),(0x11d828,6,12),(0x8e9e4,7,7),(0x11d0cd,7,8),(0x11d16e,7,9),(0x11d35c,7,10),(0x11cc75,7,11),(0x11d2ed,7,12),(0x8e89b,8,8),(0x11d280,8,9),(0x11d3df,8,10),(0x11d454,8,11),(0x11d1ca,8,12),(0x8e72f,9,9),(0x11d20e,9,10),(0x11d755,9,11),(0x11d66b,9,12),(0x8e7c2,10,10),(0x11d22f,10,11),(0x11d47b,10,12),(0x8e746,11,11),(0x11cd46,11,12),(0x8e67a,12,12),(0x5e24e7e5,12,54),(0x1734d02c,12,60),(0x12a3df6a,12,63),(0x591b504,14,63),(0xdb421e0,15,53),(0x1a02a327,17,34),(0x14ebdc74,17,36),(0x74dd106,18,34),(0x3f659302,18,35),(0x7541309,18,53),(0x253ef2ae,24,34),(0x5e8662ac,24,35),(0x1076f91f,24,36),(0x1a2986e,24,63),(0x1343ec34,26,53),(0x1eecf5d4,26,56),(0xb8bb1e,30,53),(0x217b84d,31,53),(0x4b9d87d5,32,36),(0x52eb552,32,53),(0xb219cc7,32,54),(0x11a6c6c5,33,56),(0x385919a4,34,44),(0x266d2df3,34,53),(0x5a424e30,34,56),(0x12280b81,34,59),(0x226b82e4,35,46),(0x42f45c8c,35,53),(0x22aa58c7,35,56),(0x333f54b5,35,57),(0x2723f020,35,63),(0x1d5accd4,36,44),(0xb741be03,36,50),(0x96f9d2,40,53),(0x713e5b,40,54),(0x80c0686,44,60),(0x6cdc59a,45,51),(0x4cbd37a1,45,53),(0xc631b0,46,56),(0x2b93e21,46,62),(0x388c9aa,50,54),(0x76e397e,50,61),(0x1bc84f9,51,54),(0x163753e9,51,56),(0x3bfeae91,56,56),(0x11e52a5b,56,64),(0x969d69b,58,61),(0x18bc9f13,59,61),(0xd040532,59,63),(0x262110bb,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x50d86,![21,-10,15,0,40,-15,-16,17,-12,-16,7,23,14]),(0xa53b84,![2,3,4,0,-1,1,-2,-4,1,-2,-2,2,0]),(0x21bcbda,![1,3,-3,0,0,-4,4,-2,-3,4,0,4,2]),(0x9308ac,![1,-4,-3,0,-4,2,1,4,1,1,1,0,0]),(0x4d352,![32,-3,21,0,8,-1,-23,27,-5,-23,-2,40,34]),(0x10461a,![23,-1,-27,0,22,-40,12,12,21,16,-8,-2,1]),(0x246bc,![25,-9,-11,3,40,-28,10,-15,-10,-4,37,11,-3]),(31176,![13,34,32,5,7,-8,-20,-15,-1,-20,-8,14,40]),(0xc2ffe,![7,31,1,0,25,-40,-2,-38,11,11,0,26,-6]),(0x9a01c,![19,-6,-32,0,9,-4,40,-4,-19,13,5,-17,-15]),(0xb0fc4,![2,-16,-27,0,25,-40,21,9,-4,30,11,12,-4]),(0x1b4477d,![3,0,2,1,2,-1,-1,1,-2,-2,1,2,4]),(0x3d792,![30,-3,20,13,15,-11,-11,15,-15,-19,10,22,40])]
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
theorem conclusion : AffineWireTree.Solves t17753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17753

namespace W113Vega13.C00.N17754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x1c8aa4ce471a441fe5b2,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x8a702e1bacfae61d99c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x140020881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x1931e69ee20365c0d88,0x1001010121001,[.raw 2 0x1f7777d 31 0x140020a3f053a05390f380f3305320a2c14240421021d0218020f0a0c191b]⟩,⟨2,0x74f9ae50911cdc81ade,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013f0132012d020308]⟩,⟨2,0xdbd382cfce58e4f47c,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13702013c020c020006]⟩,⟨2,0x26c7c731dbc9de54502,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x137020c04013c020004]⟩,⟨2,0x425d0236421454f136e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xd029fb744b97a4255b8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02014002]⟩,⟨2,0x879a1f9f8bcc8cea2c0,0x110101020110,[.raw 2 0x35ddfd7 31 0xa3f053a05390f380f3305320a2c14240421021d0218020f0a0c191b014002]⟩,⟨2,0x1e5914ad05923d0e8de,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x15c07d69b29a7809caa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4eee07ae6034284b5bc,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x9e34ae897a46512a908,0x1001010110021,[.raw 2 0x1f775fd 12 0x14001390130022408013a02]⟩,⟨2,0x37c0d01b33954c514c2,0x1120111000,[.raw 2 0x3f5f57f 12 0x140013c013706012d020c04]⟩,⟨2,0x7f5ad834a82d913bdec,0x102100111100,[.raw 2 0x37df55f 12 0x13f0135012c020308012b02]⟩,⟨2,0x3b9159cf2aa57655984,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13f013d012b06012d02]⟩,⟨2,0x8e2b1019ce29958fbe,0x110010201111,[.raw 2 0x35f7f55 12 0x12d02220203060137020c04]⟩,⟨2,0x169c9fc5e08b380bdb4,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013f0135012c020308]⟩,⟨2,0x12a23bd5b1fa436b4462,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x15fbc64d9ff90e1bef6,0x12010000111,[.raw 2 0x3df7fd5 21 0x13502053f053805340a31041202110210020d1911]⟩,⟨2,0x33544f4c718db2c83a0,0x10010201111,[.raw 2 0x3df7f55 16 0x13502240223020308013f012c012b06]⟩,⟨2,0x6ac659203457c29e4e,0x11010000211,[.raw 2 0x3d77ff5 10 0x13502012c020c020306]⟩,⟨2,0x45e7ec77be92748dd28,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xa76e749e812046e1dd4,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x7c882d4e9d2927d92,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0xba43c9d04ec43b9dbe,0x110010201110,[.raw 2 0x35f7f57 12 0x13c0223040137020c020006]⟩,⟨2,0x718a5adcaae68784c8,0x1110010201110,[.raw 2 0x15f7f57 12 0x13c0223020c060137020004]⟩,⟨2,0x46af57e854a67319944,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x29215349ccf2f0c620c,0x111001020011,[.raw 2 0x357dff5 8 0x13002013d020c04]⟩,⟨2,0x1cebed432ae8a957494,0x110210001110,[.raw 2 0x35f7f57 10 0x13c020137020c020006]⟩,⟨2,0x2e413c90eea96793840,0x110210001111,[.raw 2 0x35f7f55 10 0x13c0200040137020c04]⟩,⟨2,0x44d8d9f634ba0883e28,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17754.length) := [(0xe84a9d38a10ae03c650,13,51),(0x1fc9e930360b7f7cd67a,13,64),(0x98e6e3fdd93d6e134c0,14,54),(0xc69eb5b76acff3f48e8,14,56),(0x14851f0c690d5eb93270,14,64),(0x28d4a182f28bde0a420,15,33),(0x7c957af4b42f2a06f9c,15,34),(0x28df2ad5dcbbf8fca8d4,15,53),(0x5d28cfa4133cdea2224,17,36),(0xfe126f1ee49996746fe,17,56),(0x4d3e05f42cfd668cf4c2,17,63),(0x156ca808b09896c46a3c,18,55),(0x25f20d2bc68146f31680,18,56),(0x133a024954a0f0392e2e,18,62),(0xb858ded4fd43d0ed040,18,63),(0x2faf775162be6a55f1c6,19,50),(0xedbec5b6a10ba1535d0,20,36),(0x36943ff01c118db836ec,22,56),(0x21b7ed7afb8d74bf6596,22,57),(0x2252475e25b349820744,22,62),(0x1a77c102ef7d13dab1f2,23,63),(0x9b35ffabeac412560ad4,24,35),(0xbe60633d624c43ee5b4,24,36),(0x9151b72231dffd40436,25,50),(0x3f94ac21ca2c6c722c84,26,34),(0x944431a186f9ffd8a0,26,35),(0x10883cebafe58296188c,26,50),(0x3246a33467bfa0dd1cac,26,63),(0xe7960ea0aa676eb818e,26,64),(0x848153c1ca4eae06526,28,56),(0x157ec29ea9ac53dcc604,28,63),(0x1c4600bf99e5e0380554,32,34),(0x204d739d0d954e58fce,32,57),(0x15fe77855935320bea34,33,33),(0xd9ff596f7ad1699d94c,33,36),(0x3bfbbe9cf9ac2e17e28,33,60),(0x4568883067538105f9e,33,61),(0x629f781ce4058775532,33,63),(0x4bf7d795c1946159a368,34,44),(0x1f616c662d49570af02,35,38),(0xaa51b7b1d83ecaebda10,35,57),(0x1912239138ccce50cb24,36,38),(0x4e0a398a0f5bec6face,36,42),(0x8e41a643f9eaaeb9af8,39,56),(0x11ae0f85341a404bcc6,39,63),(0x1b53aeb340fadd36c5b,40,51),(0x3898b3774a36ad319b0,40,53),(0x2e7fa764f80dfb9d5bc,40,63),(0x7f6b6c7ff412fde52c8,40,64),(0xb3be6a6bcbb29b024a,41,53),(0x10c9e99565042d57588,41,63),(0x80aea7b0d1310e3a55,42,57),(0x3b01a031cb6823583922,43,43),(0x1c49b70d3c5d071b3b66,44,46),(0x304601223058e8b9a57c,46,62),(0xbea9b2bf9ba5373fa0f9,48,56),(0x7681b8b7456256cd7290,55,55),(0xd46155c638588d41918,55,58),(0x254ad91d2ea278527376,59,59),(0x100742158bd5c4a51989,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17754

namespace W113Vega13.C00.N17756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x76cd761,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x2e472dc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x7ed3a6,0x1001012110001,[.raw 2 0x1f775fd 27 0x1e3c143805360532052e01281424041a0219041802172817013a02]⟩,⟨2,0x62ad6f6,0x110102001110,[.raw 2 0x35dff57 27 0x13a021e3c143805360532052e01281424041a0219041802172817]⟩,⟨2,0x510bd23,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x9f026f8,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x1a06ef,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0x654eb3,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013b020c04]⟩,⟨2,0x4e69e62,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x713d5d8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13d02012c020c020306]⟩,⟨2,0x4793c0a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x4723156,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x3d4a398,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020c04013b02]⟩,⟨2,0x210c8fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x544d3d,0x1101001210011,[.raw 2 0x177ddf5 10 0x13c020b020106013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17756.length) := [(0x24d62,0,0),(0x49ace,0,1),(0x49d7c,0,2),(0x49d3e,0,3),(0x49bc6,0,4),(0x49b60,0,5),(0x49b9c,0,6),(0x4994d,0,7),(0x49b5c,0,8),(0x49bc0,0,9),(0x49b79,0,10),(0x49cd7,0,11),(0x49bc8,0,12),(0xdf9e65e,0,15),(0x28db13c,0,56),(0x24d74,1,1),(0x49c04,1,2),(0x49bde,1,3),(0x49b84,1,4),(0x49bb3,1,5),(0x49c01,1,6),(0x49a4b,1,7),(0x49c08,1,8),(0x49b2e,1,9),(0x49b61,1,10),(0x49c69,1,11),(0x49b66,1,12),(0x24d00,2,2),(0x498d3,2,3),(0x49bdc,2,4),(0x49a34,2,5),(0x49a71,2,6),(0x49def,2,7),(0x49c00,2,8),(0x49a91,2,9),(0x49dc7,2,10),(0x4997a,2,11),(0x49dc8,2,12),(0x24c13,3,3),(0x49c45,3,4),(0x49b51,3,5),(0x49b2d,3,6),(0x49e1c,3,7),(0x49a8d,3,8),(0x49c3d,3,9),(0x49bb0,3,10),(0x49b57,3,11),(0x49d7b,3,12),(0xe55f7ad,3,15),(0x73dbab,3,40),(0x7515f63c,3,53),(0x1be91a28,3,54),(0x24fbe,4,4),(0x496e6,4,5),(0x49cc3,4,6),(0x498a1,4,7),(0x49be7,4,8),(0x49cd2,4,9),(0x49d39,4,10),(0x49d20,4,11),(0x49c06,4,12),(0x250a5,5,5),(0x499f7,5,6),(0x49f7d,5,7),(0x49a55,5,8),(0x49a8d,5,9),(0x49986,5,10),(0x49856,5,11),(0x499b7,5,12),(0x24e0b,6,6),(0x49b8a,6,7),(0x49bc7,6,8),(0x49bec,6,9),(0x49b7a,6,10),(0x49b87,6,11),(0x49aa6,6,12),(0x24d14,7,7),(0x49ac4,7,8),(0x49ba5,7,9),(0x498ca,7,10),(0x49d8b,7,11),(0x49a57,7,12),(0x24f51,8,8),(0x498f1,8,9),(0x49b96,8,10),(0x49aa3,8,11),(0x49baf,8,12),(0x24f43,9,9),(0x49ba4,9,10),(0x49d76,9,11),(0x49b78,9,12),(0x24e79,10,10),(0x49cbd,10,11),(0x49d2d,10,12),(0x24d3e,11,11),(0x49b20,11,12),(0x226685e7,11,15),(0x1147195e,11,26),(0x19184d854,11,36),(0x1001129d8,11,51),(0x7255754d,11,54),(0x9a9286b2,11,56),(0x76478f,11,60),(0x24e3e,12,12),(0x70f9f50,12,60),(0x156409ae,13,53),(0x13a25b2f,13,60),(0x7af51ad,14,34),(0x2978d8bd,15,36),(0x5c4ef01,15,53),(0x728b9b3f,18,34),(0x58006b52,24,34),(0x35c1c779,24,35),(0x30a3e095,24,36),(0xe48b7a,24,45),(0xf7ed919,24,48),(0x987b5c4,24,56),(0x4dd498e,24,58),(0x176f9fb6,24,60),(0x3dc9d8f,24,61),(0x1e960b2,25,53),(0x185f1b,26,40),(0x9fc1fbf,26,56),(0x16bd5d9,26,61),(0xdce88e5,29,36),(0x13190a0b,29,56),(0x26e60f92,29,60),(0xde08c3a,32,36),(0xd4ef05,33,36),(0xf9eb211f,34,53),(0x4e1f3821,34,56),(0x1e1549b9,34,57),(0x2ed9073d,36,44),(0xac1b27e8,36,48),(0x71ca666d,36,53),(0xd9f20f2,36,56),(0x298229be,36,60),(0xd80b0,39,60),(0x15ee8e,40,53),(0x32b636,40,54),(0x792ba9,40,60),(0x605669c,43,60),(0x14b8131d,44,56),(0x1ec7414,46,56),(0x472ead53,50,56),(0x2522484e,53,54),(0x3f03ec64,53,56),(0x1fc05771,54,56),(0x3874ae85,54,60),(0x88fdb35,54,61),(0x85756b,56,60),(0x1d197700,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x806638,![1,0,-2,-1,2,-1,1,0,1,1,-2,0,-4]),(0x18b2dac,![1,1,2,0,-1,0,-1,0,0,0,0,-4,-2]),(0x47e4d,![6,1,9,1,32,-40,5,-24,5,5,23,8,13]),(22214,![21,10,-28,-18,4,-17,-10,40,1,1,14,-21,13]),(0xa6c98,![5,-7,-6,1,4,-7,9,-6,6,6,4,-21,-40]),(0x4a439bf,![2,1,-3,0,2,-4,0,3,0,2,0,1,2]),(0xa070b,![16,5,-25,-3,17,-40,2,29,4,16,3,13,17]),(0x3885e,![21,2,25,5,-27,12,-39,31,-35,7,27,-22,40]),(0xde71ec7,![2,1,2,1,2,-4,1,-2,1,0,0,2,1]),(0x58b499,![0,0,1,-1,-1,0,-1,0,4,-4,1,-2,1]),(0xf479f,![4,4,11,-12,-10,-2,-9,3,38,-40,7,-24,13]),(0x75ad55b,![1,0,-1,0,2,-4,2,-1,1,1,1,1,0]),(0xef707,![11,4,-12,2,23,-40,17,-9,10,10,7,7,-1]),(0x2eb0d3,![18,4,-4,-14,-5,-9,-6,18,-1,-1,10,-40,-6]),(88054,![8,0,-15,-40,6,7,4,6,-2,-2,-9,14,21])]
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
theorem conclusion : AffineWireTree.Solves t17756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17756

namespace W113Vega13.C00.N17757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x5ce2e4b44a0fe584ed17ae,0x1100100121100,[.raw 2 0x17df75f 19 0x13d020a3b05360f33021f02190218040d140f]⟩,⟨2,0x295d0409dce3bdcbe26170,0x1100100111200,[.raw 2 0x17df57f 34 0x13d0201fa3c7d38643702de3501e133642f0127042601b41f32182815280e05a319]⟩,⟨2,0x41c32618da165784c3240e,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020130020c04]⟩,⟨2,0x16ddcebb9ef36d179eae08,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b02013c020b020106]⟩,⟨2,0x510011429683ddf8ab984a,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013002]⟩,⟨2,0x627b75111f79433106e8b2,0x1101210000,[.raw 2 0x3f5ddff 12 0x13702012d0222020c020308]⟩,⟨2,0x351bea0bf72b6c2a8e68e6,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13902013c013b01300224020b02030c]⟩,⟨2,0x576ad5b0289cf1d1964900,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x828dc9da8b9f49e6332c44,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x15c24853bb6e81e405828c,0x110110000112,[.raw 2 0x35d7fd7 12 0x1350224020b06013c020304]⟩,⟨2,0x115308e3f36b0bf2ad8518,0x110110200110,[.raw 2 0x35d7fd7 31 0x7d3d7d3b19390196387d2e04290128322432223c1d3210029317013c020304]⟩,⟨2,0x168c7120ddf83f1635991c,0x110112000110,[.raw 2 0x35d7fd7 30 0x881380b2a03290b2707b6241e216e1f01be1d01dc180a9413013c020304]⟩,⟨2,0x64b9bd688b334173db41e6,0x110110001112,[.raw 2 0x35d7f57 12 0x1350224020b020308013c02]⟩,⟨2,0x7c51d394334007709bb12,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350224020b06013102]⟩,⟨2,0x4ada20d37aab2f3932ae68,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x1873a4b5aff9b990d26142,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x33b16ff9808ec615c62bde,0x1101211000,[.raw 2 0x3f5dd7f 12 0x137020304012d0222020c06]⟩,⟨2,0xe7d916fb04e786fc61eb4,0x100110121100,[.raw 2 0x37d775f 12 0x13d013b0136060133020c04]⟩,⟨2,0x8e9ce644379f79e73d664,0x1100110121100,[.raw 2 0x17d775f 29 0x643d0a39323819360f35052f03285024041f0e1a0e1804106e19013302]⟩,⟨2,0x27c32f3917ad667e0f98e8,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020136020c04]⟩,⟨2,0x5365a38632faf983552764,0x120100111100,[.raw 2 0x37df55f 10 0x13d013b013006012b02]⟩,⟨2,0x29ef7c92266d0b6e6849ca,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13d0137013206012d020304]⟩,⟨2,0xecef159dcfcd5fa54dcb2,0x11001020011,[.raw 2 0x3d7dff5 29 0x13302643d0a39323819360f35052f03285024041f0e1a0e1804106e19]⟩,⟨2,0x27b094715e8960db60d61c,0x11011000211,[.raw 2 0x3d75ff5 34 0x1fa3c7d38643702de3501e133642f0127042601b41f32182815280e05a319013d02]⟩,⟨2,0x11db5b978ff55211964b1a,0x11011020011,[.raw 2 0x3d75ff5 19 0xa3b05360f33021f02190218040d140f013d02]⟩,⟨2,0x62fa8b7253d6c9989f0dce,0x11211000011,[.raw 2 0x3d75ff5 12 0x1350134012b022408013d02]⟩,⟨2,0x176fd994041fad05a112f0,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013b020c04]⟩,⟨2,0x63610b4ecbcda3833cab5e,0x110102001110,[.raw 2 0x35dff57 27 0x13a021e3c143805360532052e01281424041a0219041802172817]⟩,⟨2,0x1082269885a1c412d70494,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x31ace70b018f073912fa1a,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013902]⟩,⟨2,0x70202d25f2e63bc2e74f54,0x1001010110201,[.raw 2 0x1f775fd 31 0x233d1e3c0f38053623350532052e052d01281424041a02190618281b013a02]⟩,⟨2,0x4d0867ac944b92eb4d866c,0x1101001210011,[.raw 2 0x177ddf5 10 0x13c020b020106013b02]⟩,⟨2,0x585cbd307c51b41eb4a7a,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13c020a3b053605340530052e02210810140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17757.length) := [(0x31db41a357642c87b89d94,3,38),(0xdca99045c7492b1c9249f0,3,40),(0xfde7372b80e6a620302e0,3,41),(0x3e0f395469f1785f12f1c4,13,13),(0x110eb4eb7903481dc239d50,13,53),(0x522e602cc41865f7558290,15,53),(0x1b0363b6265d0474ff672ee,15,61),(0xf1b68d363cd0a3e76bf44,16,35),(0xcd40deb6ae851cc5c652b4,16,59),(0xf82b737da62dfa87c754fa,18,55),(0x1080f2bbf1f099d6b151876,18,56),(0xb8e78c677d8e7fb03e3bd8,22,47),(0xb179641817573d2d84bf4,22,53),(0x267662639082c564e2044e8,24,34),(0x61f412c474e449031dab244,24,35),(0xee501effebe3c15ec8466,24,40),(0x144e3ef28602cf58f90f1c,24,51),(0x575c31d9cec1af6dca8340,25,43),(0x21bf64dfc64efe1935f76c,25,47),(0x588ca1a236a49dce716220,26,34),(0x15bacd706f4a6f20ca41b0,26,43),(0x4b1d772a655b84bba01d64,26,53),(0x13b1d60d13b5413bef6e1c6,29,56),(0x4bdab23f045b5ef50a6d6c,29,61),(0x14ace476628ac3334385a8,31,33),(0x27cad8150f93dba3836e57a,31,53),(0x2f1da1e5eed1e28b64dd7b8,33,36),(0x78311f182d91198874a0b8,33,53),(0x2411fde01fe2d1c76cf767c,33,61),(0x1a8d243ca7b804737861c,34,39),(0x3797db79f19dbead5d3674,34,40),(0x2ca8e89247178bf08368,35,39),(0x13b7390e34f7c279d64da84,35,47),(0x73a00263188230c98168fda,35,57),(0x9c173c267bd0b2561f7dea,36,38),(0x1ad4706411cbf0753802c0,36,40),(0x1a7f79d37531e9c575b7d2,36,42),(0x5bd74e08cec2c7bfa86b8,39,55),(0x34cf1f903fba4cdd59e44a,39,56),(0xda2ef1cb28f0d25c93657,39,59),(0x122bcaaf7224234e32f0e4,39,60),(0x10e366ea303b93170aafb,40,40),(0x3bd74d310e3c2b1f3fc737,40,51),(0x172c6b1d4dd68dc8466cb2,40,53),(0x1bd53fc3db8fb5a1bd4aa5,40,54),(0x1560808582a5480cd8f5e6,40,60),(0x196c45bded74269d934ff6,40,61),(0x54a853079490b6e734b603,41,53),(0x4618ac64c05f9afcbea25d,41,60),(0x316fa1e2f4e7d2bbe3f08,42,61),(0x1739df5210c233394e73f6d,43,43),(0x64a461f688e8cc399e7491,43,51),(0xed976f23d66fc9dfeea34c,46,46),(0x1d5b3e5384739cad5106d1d,47,47),(0x3da5baacc5e292e21797390,48,54),(0xf1b79c70eb336e0690a273,54,54),(0x377b6694f197ab013cbfc96,55,55),(0x1e164d1eae62fa1f04aba49,58,58),(0x393597eb40e81655550eccd,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17757

namespace W113Vega13.C00.N17758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x34bc5,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201300224020306]⟩,⟨2,0x20d47,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1b927,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x13a020a380531041f021d021802100a030f0f]⟩,⟨2,18394,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13a0203040881380b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x35388,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,174,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132020b040137020304]⟩,⟨2,1535,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013702]⟩,⟨2,28892,0x1110010201110,[.raw 2 0x15f7f57 14 0x1380222020c0203080137020004]⟩,⟨2,52506,0x110210001111,[.raw 2 0x35f7f55 14 0x1350224020b0203080137020c04]⟩,⟨2,12311,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,53098,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13702000401380222020c020308]⟩,⟨2,22574,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,91767,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,21030,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,16317,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17758.length) := [(11349,0,0),(21981,0,1),(22189,0,2),(22184,0,3),(22818,0,4),(22503,0,5),(22344,0,6),(22345,0,7),(22676,0,8),(21906,0,9),(22668,0,10),(22888,0,11),(22106,0,12),(0x116bd5,0,56),(11536,1,1),(22924,1,2),(22829,1,3),(21895,1,4),(22318,1,5),(22669,1,6),(22384,1,7),(21887,1,8),(23207,1,9),(22071,1,10),(21605,1,11),(22887,1,12),(11443,2,2),(22622,2,3),(22293,2,4),(22175,2,5),(22645,2,6),(22360,2,7),(21977,2,8),(22948,2,9),(22073,2,10),(21903,2,11),(22715,2,12),(11342,3,3),(22153,3,4),(22359,3,5),(22540,3,6),(22344,3,7),(22216,3,8),(22939,3,9),(22186,3,10),(22012,3,11),(22711,3,12),(0xcfa94,3,16),(0x494ff,3,24),(0x20c76,3,40),(0x8120e,3,47),(0x322d6a,3,50),(0xb822e,3,53),(11431,4,4),(22724,4,5),(21962,4,6),(22347,4,7),(22669,4,8),(21658,4,9),(22844,4,10),(23114,4,11),(22304,4,12),(11123,5,5),(22595,5,6),(22489,5,7),(22673,5,8),(22354,5,9),(22325,5,10),(22541,5,11),(22226,5,12),(10915,6,6),(22591,6,7),(22452,6,8),(22416,6,9),(22712,6,10),(22534,6,11),(23054,6,12),(11165,7,7),(22399,7,8),(22600,7,9),(22365,7,10),(22443,7,11),(22195,7,12),(11361,8,8),(22058,8,9),(22602,8,10),(22871,8,11),(21916,8,12),(11542,9,9),(22212,9,10),(21419,9,11),(23215,9,12),(0x1766d2,9,58),(11191,10,10),(22708,10,11),(21836,10,12),(11440,11,11),(21628,11,12),(0x480f4,11,35),(0x1e1609,11,36),(0x4bf9e,11,46),(0x260097,11,51),(0x112f01,11,57),(11180,12,12),(0x13e717,12,43),(0x1501f2,12,54),(0x154dce,12,57),(0x6e409,14,36),(55422,14,56),(0x35274,17,36),(0x3f92f,18,58),(16140,20,58),(0x5de25,22,58),(0xbe4c6,24,34),(0x1d38e1,24,35),(0x125cab,24,36),(0x33406,24,43),(90869,24,51),(27707,24,58),(44523,28,56),(23508,29,29),(0x420f4,29,36),(604,29,40),(31938,29,43),(0x3d074,29,56),(0x8f284,29,58),(37448,33,36),(0x27b998,34,56),(0x6061e,34,57),(0x69639,34,58),(0x4e638,35,56),(0x14e7f3,35,57),(0x13f9d8,36,36),(57064,36,38),(0x3af082,36,50),(0x2dd78f,36,53),(10666,38,57),(50192,39,57),(18844,40,47),(3689,40,51),(4138,40,54),(40459,40,56),(25786,40,58),(0x697c3,43,50),(0x5ec84,43,56),(0x5ee4c,45,56),(0x3ef54,47,47),(0x82219,47,50),(0x22ea8,47,58),(0x3bcdf,48,56),(0x35829,49,58),(0xc7b4c,50,51),(0xfebd5,50,54),(0x9e548,50,56),(0x1d5596,50,58),(0x190e4,51,53),(80911,53,53),(0x14e7c5,53,56),(321,53,58),(0x4eccb,55,55),(0x78654,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76097,![1,1,4,0,4,-1,-1,-3,-2,-2,-1,0,1]),(75,![12,5,40,-1,38,-9,-7,-25,-25,-18,-7,2,12]),(1711,![10,17,-10,0,16,-40,0,20,20,4,-10,11,18]),(1597,![0,5,11,3,-20,13,-40,11,7,-14,24,15,36]),(1257,![1,3,0,-8,-3,2,-6,-16,-8,35,-4,40,-2]),(47,![21,-36,-23,-21,28,8,-7,1,22,-40,17,38,-27])]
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
theorem conclusion : AffineWireTree.Solves t17758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17758

namespace W113Vega13.C00.N17761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a64e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,7619,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040137020304]⟩,⟨2,0x1affb,0x1112010001111,[.raw 2 0x15f7f55 10 0x132020b020306013702]⟩,⟨2,18504,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132020b040137020304]⟩,⟨2,0x29880,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x40b83,0x120101011001,[.raw 2 0x37ddd7d 19 0x13902013801370132012f0222020c020a020f]⟩,⟨2,73121,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,53023,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,27888,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201320224020b020308]⟩,⟨2,57695,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,42714,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17761.length) := [(15910,0,0),(31436,0,1),(31816,0,2),(31931,0,3),(31479,0,4),(31411,0,5),(31206,0,6),(31894,0,7),(31404,0,8),(31399,0,9),(32012,0,10),(31637,0,11),(32036,0,12),(15828,1,1),(31508,1,2),(31365,1,3),(31571,1,4),(31769,1,5),(31546,1,6),(31464,1,7),(31772,1,8),(31509,1,9),(31410,1,10),(31479,1,11),(31105,1,12),(15890,2,2),(32023,2,3),(31211,2,4),(31193,2,5),(31726,2,6),(31332,2,7),(31201,2,8),(31810,2,9),(32082,2,10),(31839,2,11),(32639,2,12),(0x340524,2,56),(16157,3,3),(31168,3,4),(31216,3,5),(31193,3,6),(31705,3,7),(31196,3,8),(31561,3,9),(32451,3,10),(31806,3,11),(32753,3,12),(16048,4,4),(31757,4,5),(31570,4,6),(32075,4,7),(31755,4,8),(31380,4,9),(31031,4,10),(31322,4,11),(30769,4,12),(15720,5,5),(32280,5,6),(31261,5,7),(31450,5,8),(31942,5,9),(31003,5,10),(31594,5,11),(31554,5,12),(15473,6,6),(31490,6,7),(32288,6,8),(31142,6,9),(31408,6,10),(31299,6,11),(30193,6,12),(16280,7,7),(31294,7,8),(31361,7,9),(31474,7,10),(31463,7,11),(31813,7,12),(15703,8,8),(31930,8,9),(31002,8,10),(31593,8,11),(31564,8,12),(15697,9,9),(31721,9,10),(31486,9,11),(31055,9,12),(16291,10,10),(31947,10,11),(33187,10,12),(15831,11,11),(31779,11,12),(0x2870f6,11,35),(0x134bda,11,58),(16287,12,12),(86665,12,18),(0x90bd00,12,36),(0x24a49e,12,43),(0x9e5d1b,12,46),(0x2b55c4,12,47),(0xfbeed,12,57),(0x1c028d,12,59),(0x32ff69,13,36),(98944,13,43),(0x5d3ae,13,46),(0x501d5,13,57),(0xacfd8,14,34),(49558,14,58),(59704,15,36),(78386,15,46),(0xaff24,15,57),(0xc4bde,15,58),(0xac170,17,34),(0x7cdfe,17,58),(0xc6736,17,59),(0xa747c,18,34),(0xaa9f6,18,51),(0xd3891,18,55),(95948,18,56),(65582,18,58),(50379,19,56),(0x2fae0,19,57),(31896,21,34),(0x3cb9b,21,59),(0x6c866,22,59),(82539,23,57),(65613,24,53),(0x5483c,25,53),(0x1fcac,25,57),(4054,26,56),(0x706d2,28,56),(0x2bf9b,29,56),(0xa96fb,31,34),(42459,31,57),(0xbc45c,31,59),(0x547cf,33,56),(0x38479,33,57),(55101,33,58),(0x1120c3,34,45),(0x85a66,34,47),(0x3e61c7,34,58),(74419,35,40),(56448,35,42),(0xd3ebc,35,45),(0x1b67f1,35,46),(0x51561,35,54),(0x13f83e,36,44),(0xbdca3,36,51),(0x224a3d,36,55),(14341,40,43),(77226,40,50),(10654,40,53),(0x64b1e,44,58),(0x15db11,46,51),(0x3d19c,47,59),(0x3027b,48,58),(8400,49,59),(0x16e6a9,50,56),(0x11300b,50,58),(0x5e003,51,56),(0x28a9c,53,53),(0x1afabf,53,54),(0xc1fb5,53,56),(0x95115,53,58),(33235,57,57),(0x1d2ba7,57,58),(0xae1cd,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(918,![11,-5,-9,3,20,-8,-7,40,-8,-10,-4,-6,2]),(82835,![3,-2,4,-3,1,0,0,-1,0,-1,-2,2,0]),(2624,![13,-8,19,28,-17,-11,-16,2,-11,-2,34,9,40]),(6633,![0,1,2,4,1,-2,-2,0,-2,4,-2,2,-4]),(8441,![4,8,-17,-4,8,-23,40,-6,-23,22,-16,7,32])]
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
theorem conclusion : AffineWireTree.Solves t17761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17761

namespace W113Vega13.C00.N17763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x31d9e2f0638ec7c4d9b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x502243264795b175ac34,0x1101001020011,[.raw 2 0x177dff5 23 0x13c021939193805370a331e240a231e220e1806161913]⟩,⟨2,0xdba4e518ae6c575522c,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x22509f059239e72d474,0x110101021001,[.raw 2 0x35ddf7d 27 0x139020a3c0a380a3305320a2f052c0a24142202190618020f1417]⟩,⟨2,0x17f3424f5136cc413da2,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,0xe0543f7ac1e98c9e042,0x110102011001,[.raw 2 0x35dfd7d 10 0x13902012f012c012b06]⟩,⟨2,0x4057b40005698a5dd9a4,0x112101010001,[.raw 2 0x35dddfd 12 0x13901370132020b08012f02]⟩,⟨2,0x2c816795b6d1d44f0bc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x1601986fb6a779f1a718,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x358aef9f633096dce46,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013902]⟩,⟨2,0x1a3fbac9b085b982810e,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13702000401380222020c020308]⟩,⟨2,0x5166cc12d00fe55a456,0x1001101210001,[.raw 2 0x1f5ddfd 37 0x323c03db3b03f43705bc3201e12c012a092807e82432224613641207b61701380222020306]⟩,⟨2,0xa78a031e19d00b3d496,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012d020c04]⟩,⟨2,0x2ff759c01f92e535b5ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x103e149ba27d24cb4c6a,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x1ed23b7de8fa45a2596,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132020b040137020304]⟩,⟨2,0x103933645e099a49ae4e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x2323206b4f35d66d5e26,0x1012010001111,[.raw 2 0x1df7f55 10 0x1320203040137020b04]⟩,⟨2,0x7777fdfe8de8b849f22,0x110110200110,[.raw 2 0x35d7fd7 29 0x323814371935282e192c012832243c22121d02182410060f7319013b02]⟩,⟨2,0x58e5c84098d71854ba6,0x110021000110,[.raw 2 0x35fdfd7 27 0x138020f3b1e3a0537053623350a2f052e0228642428220e183717]⟩,⟨2,0x14500d3fa9486f7c6e2,0x110112000110,[.raw 2 0x35d7fd7 28 0x881380b2a03290b2707b6241e216e1f01be1d01dc180a9413013b02]⟩,⟨2,0x35ef1d7c68384b15396,0x10110101120,[.raw 2 0x3dd775f 25 0xf380f370a3505332824142202180416041032031915013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17763.length) := [(0x9974ccdc7dedf0c2e6ec,11,26),(0x72dc0e55b12a71629800,13,53),(0x22a9eb1b0d165dc8c0c,14,24),(0x74505749c1b74117538e,15,46),(0x780f3ec8febe83a59a7c,15,53),(0x7ef37b0a9353a644f478,15,57),(0x590f671453c5efde839c,15,60),(0x2bf9d7d7ad36fca940ce,16,58),(0x21defe0bbb92f3614594,16,59),(0x149098edfcf9f09e0526,17,60),(0x1e0b903745667bf6f2a08,18,34),(0x156caf15594bb7ee6089c,18,51),(0x10081f4e8f495ed46e4f6,18,55),(0x176cb33ae4db41844bda,18,58),(0xed7e7af571f01f044cec,19,60),(0xc34d16b1fcebe1f95a08,21,53),(0x20bdeff49c914918b25a,23,60),(0x3c9d30da9719e39c3bd8,24,26),(0x6e63437b1370b98aede,24,40),(0x2cc3b4132828be7279e8,24,45),(0x2b5f0cdf30c3bb2a0578,24,47),(0x32ec95273c25b4fa8d58,24,50),(0x3b7cf29a15b37ee539fe,24,56),(0x42b9144f6f3aff650c3a,24,59),(0x774055344e8cbb789362,25,46),(0x79c9f98e5c491b8b8a62,25,53),(0xa3efc3f45403b1940912,25,60),(0xab71492128031d038570,26,56),(0x65731b508635a4aaeb88,27,56),(0x92f940bd9b17de8cab4c,27,57),(0x28a18c76b384ba996834,28,36),(0x10f2c665009d128b88904,28,56),(0x6016dd77b4005ec07806,28,57),(0x64f280f4db60bd3295da,29,56),(0x216e7a8acb743a278bb6,30,53),(0x2812d7d352ad1dfa096c,31,34),(0x2f5e2b0aca0e0370a316,31,51),(0x92b627176fc5aad9866a,31,57),(0x3d9a6781ea28a9769788,31,60),(0x836bd91aa89ea21f4b3c,32,34),(0x1cee1a89871c5c314f76,32,46),(0x1b970df67b1ca9f57d44,32,57),(0x414be94ed00d2a5ebb5a,33,57),(0x21028a0e20e6846fd63a,34,40),(0x33ec43390276d69b20cc,34,42),(0x4c8a441f777f9209730e,36,38),(0x4c4c4fc13b9514d12c06,36,41),(0x1065a7aa9733dfdda9a2,36,42),(0x6a9a03a86503896731b,38,53),(0xd5eb223e24ea34ccab3,38,56),(0x1651092c55b18d0dfea,38,60),(0x1879a2dbbf61afe63ad,39,47),(0xb0cf1c37dcf649a9182,39,55),(0x3dd056b5c61c274604e,39,60),(0x817a97ac55837c696a,40,40),(0x8d7dc9ae487048d1f18,40,53),(0x85c2e898b09ea36e3a9,40,57),(0x18a07a07756fbafcce1e,40,59),(0x3f4d89e7b2e0bf7a50e,41,57),(0x25376445cd6ed999798,42,51),(0x154bcbf4ceaffcdae29c,42,56),(0x5e6015e66a9a781402f,42,57),(0x1327e71561e416df86de4,43,43),(0x88d71b01715066d76a,44,44),(0x89d3aa2d257a303f2b8b,44,56),(0xcc637568f562d5e3d8c0,45,54),(0x1626af1cafce9122ee6ee,46,51),(0x335fd2c834086c65b3bf,53,56),(0x311c4e935c650a1d4db3,54,59),(0x11f4df4f844a342e92e6c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17763

namespace W113Vega13.C00.N17764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d9e1,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c013a012c06]⟩,⟨2,21292,0x120101011001,[.raw 2 0x37ddd7d 29 0x13902053c1e38283719333c32192f01271e2346220410080f460c5a19]⟩,⟨2,84543,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,33500,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c013a012d020c08013702]⟩,⟨2,40073,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,0x1b748,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013c02]⟩,⟨2,0x2c3e9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,15430,0x110012001111,[.raw 2 0x35f7f55 12 0x13c013a012d060137020c04]⟩,⟨2,4685,0x1112010001111,[.raw 2 0x15f7f55 12 0x13c013a0132020b08013702]⟩,⟨2,16577,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013902]⟩,⟨2,0x19882,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x1e30f,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013c013a012d020c08]⟩,⟨2,0x22578,0x20110101100,[.raw 2 0x3fd775f 8 0x13c020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17764.length) := [(13723,0,0),(28097,0,1),(27706,0,2),(27757,0,3),(27305,0,4),(27731,0,5),(27821,0,6),(26949,0,7),(27961,0,8),(27985,0,9),(27715,0,10),(27618,0,11),(27508,0,12),(13618,1,1),(27554,1,2),(27453,1,3),(28229,1,4),(27635,1,5),(27606,1,6),(28533,1,7),(27333,1,8),(27371,1,9),(27620,1,10),(27751,1,11),(27984,1,12),(14123,2,2),(27888,2,3),(27832,2,4),(27579,2,5),(27506,2,6),(27543,2,7),(27692,2,8),(27690,2,9),(27654,2,10),(27780,2,11),(27681,2,12),(14360,3,3),(27876,3,4),(27639,3,5),(27373,3,6),(28401,3,7),(27431,3,8),(27407,3,9),(27731,3,10),(27737,3,11),(27415,3,12),(13562,4,4),(27755,4,5),(27835,4,6),(26571,4,7),(28097,4,8),(28155,4,9),(27751,4,10),(27625,4,11),(27421,4,12),(0x1185c8,4,36),(13852,5,5),(27711,5,6),(27882,5,7),(27648,5,8),(27634,5,9),(27705,5,10),(27703,5,11),(27736,5,12),(13892,6,6),(27851,6,7),(27644,6,8),(27648,6,9),(27668,6,10),(27699,6,11),(27812,6,12),(13232,7,7),(28320,7,8),(28254,7,9),(27871,7,10),(27439,7,11),(27032,7,12),(13713,8,8),(27436,8,9),(27630,8,10),(27785,8,11),(27941,8,12),(13719,9,9),(27624,9,10),(27785,9,11),(27951,9,12),(13843,10,10),(27701,10,11),(27710,10,12),(13852,11,11),(27624,11,12),(98904,11,26),(0x1de004,11,34),(0x106d52,11,35),(0x20d3f0,11,36),(0x6a2d3,11,44),(0x3443ef,11,51),(0x3311c9,11,56),(0xc3f90,11,57),(0x4e2979,11,58),(13807,12,12),(0x5d5a2,12,24),(50021,12,40),(0x310767,12,53),(0x43a5e8,12,58),(0x4db2d,14,36),(20135,14,54),(0xcb38d,15,36),(0xaa061,15,53),(0x849f9,15,56),(0x20203,16,53),(0x1c8de,16,56),(90086,17,34),(0x5e375,17,36),(0x2243b,18,24),(0x30730c,18,34),(0x1e582,18,51),(0x7ba3b,18,56),(0x227a7,18,57),(0x25ebe,19,36),(0x1c99d3,24,34),(37902,24,35),(0x1cab1,24,46),(0x85ae5,24,56),(0x1106d6,24,58),(0x8d541,25,53),(0x949e4,26,36),(0x483a5,29,46),(0x27bfc,29,58),(0x22615,31,56),(0x5e34f,33,56),(0x275f1b,34,46),(0x1d113c,34,47),(0x46bcf,34,53),(0x13ca39,34,56),(0x8b821,34,60),(29328,36,39),(89817,36,41),(0x10359b,36,50),(0x36347,36,54),(0x1bb2f9,36,58),(7603,39,58),(11138,40,50),(18818,40,59),(0x45c12,43,43),(58129,43,58),(0x222ae,44,55),(0x60ff2,46,53),(0x59e20,46,55),(0x203a2d,46,56),(0x21752d,46,57),(0x16b304,47,53),(0xa9879,50,53),(0x123b45,50,54),(0x144416,50,58),(0xa9b4b,52,56),(0x8c80f,53,54),(0x10ef4a,53,56),(0x42968,54,56),(0x15f264,54,59),(0xc9e20,55,55),(0x1975ab,55,58),(0xb2959,56,58),(0x1ffd7e,57,57),(39542,57,58),(0x1481ea,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(946,![18,-23,-1,-10,28,-4,-5,40,-17,-17,-4,6,14]),(924,![1,-8,40,-4,13,-8,-9,-20,1,1,-4,11,6]),(1589,![4,2,-9,-40,2,1,10,-11,4,4,-3,-1,12])]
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
theorem conclusion : AffineWireTree.Solves t17764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17764

namespace W113Vega13.C00.N17765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x53f03,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,0x2b35582,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x2135a35,0x120101011001,[.raw 2 0x37ddd7d 35 0x13902193a7d3801af377d330293327d2f0127042601962302ac223c1002ac0c03a919]⟩,⟨2,0x8ff5e86,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2361a77,0x110210001111,[.raw 2 0x35f7f55 16 0x1390135012f0224020b0a0137020c04]⟩,⟨2,0x3266825,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013902]⟩,⟨2,0x5555b74,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x99692b0,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0139012f060130020c04]⟩,⟨2,0x813e23b,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x953b00,0x110012001111,[.raw 2 0x35f7f55 12 0x139012f012d060137020c04]⟩,⟨2,0x6897fc8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020139012f012c06]⟩,⟨2,0x5d869e,0x1110012001111,[.raw 2 0x15f7f55 12 0x139012f012d020c08013702]⟩,⟨2,0x4529d8a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x137020c040139012f012d06]⟩,⟨2,0x545be33,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5e8ca2,0x100102111100,[.raw 2 0x37df55f 10 0x139012f012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17765.length) := [(0x619b1,0,0),(0xc344d,0,1),(0xc3738,0,2),(0xc391f,0,3),(0xc3229,0,4),(0xc3bd9,0,5),(0xc34e3,0,6),(0xc3535,0,7),(0xc39d8,0,8),(0xc3885,0,9),(0xc3d27,0,10),(0xc341c,0,11),(0xc31e2,0,12),(0x3812cdba,0,56),(0x61ad1,1,1),(0xc36e5,1,2),(0xc3902,1,3),(0xc354e,1,4),(0xc3893,1,5),(0xc3825,1,6),(0xc3636,1,7),(0xc37a3,1,8),(0xc3960,1,9),(0xc39b0,1,10),(0xc36df,1,11),(0xc36ed,1,12),(0x61c7a,2,2),(0xc3701,2,3),(0xc36cd,2,4),(0xc37a4,2,5),(0xc3525,2,6),(0xc36c1,2,7),(0xc396e,2,8),(0xc3702,2,9),(0xc390f,2,10),(0xc365c,2,11),(0xc35f4,2,12),(0x1cd062e,2,54),(0x61d33,3,3),(0xc3922,3,4),(0xc343e,3,5),(0xc383b,3,6),(0xc3974,3,7),(0xc3391,3,8),(0xc3af5,3,9),(0xc367a,3,10),(0xc38d3,3,11),(0xc3833,3,12),(0x2603c661,3,54),(0x61acb,4,4),(0xc39a9,4,5),(0xc3a04,4,6),(0xc3532,4,7),(0xc375b,4,8),(0xc3935,4,9),(0xc3828,4,10),(0xc38c1,4,11),(0xc385d,4,12),(0x61aa2,5,5),(0xc37f8,5,6),(0xc39ad,5,7),(0xc378b,5,8),(0xc34d6,5,9),(0xc3599,5,10),(0xc36e0,5,11),(0xc3a18,5,12),(0x61f34,6,6),(0xc36d0,6,7),(0xc3405,6,8),(0xc38bf,6,9),(0xc31bf,6,10),(0xc3bed,6,11),(0xc3bd3,6,12),(0x61b6b,7,7),(0xc3794,7,8),(0xc38c4,7,9),(0xc39bc,7,10),(0xc365f,7,11),(0xc34c3,7,12),(0x61da3,8,8),(0xc338e,8,9),(0xc3889,8,10),(0xc3547,8,11),(0xc3685,8,12),(0x61d2a,9,9),(0xc35ae,9,10),(0xc39e7,9,11),(0xc3969,9,12),(0x61c84,10,10),(0xc34f7,10,11),(0xc3433,10,12),(0x61dab,11,11),(0x130470310,11,12),(0xd32d3ba,11,24),(0x1e23fdb5,11,35),(0x4e186c4c,11,44),(0x260441fe,11,47),(0xa3521fb7,11,51),(0x4a2c181b,11,56),(0x61c01,12,12),(0x428b1bc,12,47),(0x5912f348,12,54),(0x82a4e13,13,53),(0x2bd79423,15,36),(0x6ca41a6,15,56),(0x952491f7,18,34),(0x13537fb1,18,51),(0x26ef88c,18,55),(0x1e66f605,24,34),(0x3b39791d,24,35),(0x347b30e3,24,36),(0x15177173,24,46),(0xd536379,24,48),(0xdb6434f,24,56),(0x2c4b7dd,24,57),(0x1833e825,25,53),(0x67c816e,26,53),(0xe566677,27,56),(0x195eae88,29,36),(0x1da0f9f9,31,34),(0xba641fa,31,56),(0x24b548b5,32,36),(0xf2c87c2,33,36),(0x53465e3,33,54),(0x13eb4b0c,33,56),(0x6d1127d2,34,36),(0xa0054d57,34,46),(0x36ee9cb4,34,47),(0x6115cef0,34,53),(0x92ecf026,34,56),(0xdd1b0,35,40),(0xd5736a7,35,54),(0x4084925b,35,58),(0x11bf0e0,36,48),(0x670fb208,36,51),(0x19a4e6b1,36,53),(0x8277436,36,56),(0x3949429,36,57),(0x3a9257e2,44,57),(0x7871c49,46,55),(0x663c1625,46,56),(0x371549be,46,57),(0x2d9fd2e8,50,54),(0x936ff62,51,58),(0xa1d37a,53,53),(0x55579364,53,56),(0x4aa7db0,53,57),(0x6a97a04,54,56),(0x54347334,54,57),(0x5975209,56,57),(0x47fe5c81,57,57),(0x18128f3d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15b6a1,![11,4,15,18,-9,-13,-40,10,9,-1,26,-4,-4]),(0x297f3,![12,8,-12,19,1,-27,11,2,-34,40,9,10,17]),(0x188ed88,![4,3,1,0,3,-2,-1,2,-1,-1,-3,1,1]),(24691,![40,28,8,-2,29,-24,-10,20,-12,-12,-27,11,9]),(0x788cd,![30,-4,-40,-3,-24,-1,9,38,-9,-9,29,-31,18]),(0xb8dfd,![6,-6,29,40,-11,-6,-35,4,-6,-6,29,6,12]),(61153,![15,-2,-5,-13,13,1,7,1,-19,15,-7,-22,-40]),(0x74c15,![11,-12,11,-39,-18,14,-29,-9,40,-32,28,-27,-15]),(0x9301e7f,![4,0,-1,1,0,-1,-1,3,-2,-1,1,0,2]),(0xfa780,![27,18,-10,-40,33,-22,21,3,-9,17,-37,1,-10]),(0x3c4c5,![8,-13,-2,16,2,22,-1,3,-39,19,-1,3,-40]),(0x37c11,![32,0,-6,-11,1,-34,5,22,-6,-2,14,-14,40]),(0xcc85e0,![1,1,3,0,3,-2,-4,0,1,0,-1,3,0]),(0x79e53,![24,3,3,0,-4,-3,-19,8,-5,5,14,-33,-40])]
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
theorem conclusion : AffineWireTree.Solves t17765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17765

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17765 : AffineWireTree.Solves t17765 goal := N17765.conclusion
theorem solve17764 : AffineWireTree.Solves t17764 goal := N17764.conclusion
theorem solve17763 : AffineWireTree.Solves t17763 goal := N17763.conclusion
theorem solve17762 : AffineWireTree.Solves t17762 goal := AffineWireTree.combine t17762 l17762 goal solve17763 solve17764
theorem solve17761 : AffineWireTree.Solves t17761 goal := N17761.conclusion
theorem solve17760 : AffineWireTree.Solves t17760 goal := AffineWireTree.combine t17760 l17760 goal solve17761 solve17762
theorem solve17759 : AffineWireTree.Solves t17759 goal := AffineWireTree.combine t17759 l17759 goal solve17760 solve17765
theorem solve17758 : AffineWireTree.Solves t17758 goal := N17758.conclusion
theorem solve17757 : AffineWireTree.Solves t17757 goal := N17757.conclusion
theorem solve17756 : AffineWireTree.Solves t17756 goal := N17756.conclusion
theorem solve17755 : AffineWireTree.Solves t17755 goal := AffineWireTree.combine t17755 l17755 goal solve17756 solve17757
theorem solve17754 : AffineWireTree.Solves t17754 goal := N17754.conclusion
theorem solve17753 : AffineWireTree.Solves t17753 goal := N17753.conclusion
theorem solve17752 : AffineWireTree.Solves t17752 goal := AffineWireTree.combine t17752 l17752 goal solve17753 solve17754
theorem solve17751 : AffineWireTree.Solves t17751 goal := N17751.conclusion
theorem solve17750 : AffineWireTree.Solves t17750 goal := N17750.conclusion
theorem solve17749 : AffineWireTree.Solves t17749 goal := N17749.conclusion
theorem solve17748 : AffineWireTree.Solves t17748 goal := N17748.conclusion
theorem solve17747 : AffineWireTree.Solves t17747 goal := AffineWireTree.combine t17747 l17747 goal solve17748 solve17749
theorem solve17746 : AffineWireTree.Solves t17746 goal := AffineWireTree.combine t17746 l17746 goal solve17747 solve17750
theorem solve17745 : AffineWireTree.Solves t17745 goal := AffineWireTree.combine t17745 l17745 goal solve17746 solve17751
theorem solve17744 : AffineWireTree.Solves t17744 goal := AffineWireTree.combine t17744 l17744 goal solve17745 solve17752
theorem solve17743 : AffineWireTree.Solves t17743 goal := N17743.conclusion
theorem solve17742 : AffineWireTree.Solves t17742 goal := AffineWireTree.combine t17742 l17742 goal solve17743 solve17744
theorem solve17741 : AffineWireTree.Solves t17741 goal := N17741.conclusion
theorem solve17740 : AffineWireTree.Solves t17740 goal := N17740.conclusion
theorem solve17739 : AffineWireTree.Solves t17739 goal := AffineWireTree.combine t17739 l17739 goal solve17740 solve17741
theorem solve17738 : AffineWireTree.Solves t17738 goal := AffineWireTree.combine t17738 l17738 goal solve17739 solve17742
theorem solve17737 : AffineWireTree.Solves t17737 goal := AffineWireTree.combine t17737 l17737 goal solve17738 solve17755
theorem solve17736 : AffineWireTree.Solves t17736 goal := N17736.conclusion
theorem solve17735 : AffineWireTree.Solves t17735 goal := AffineWireTree.combine t17735 l17735 goal solve17736 solve17737
theorem solve17734 : AffineWireTree.Solves t17734 goal := AffineWireTree.combine t17734 l17734 goal solve17735 solve17758
theorem solve17733 : AffineWireTree.Solves t17733 goal := AffineWireTree.combine t17733 l17733 goal solve17734 solve17759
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v17626 : Valid t17626 x := by
      refine push_valid 38 t17625 ⟨l17625, false⟩ x v17625 ?_
      change 0 ≤ evalLinear l17625 x
      rw [e17625]
      exact hpos 5767 (by decide)
    have e17626 : evalLinear l17626 x = signedMass w 1619 := eval_mask w 1619 l17626 (by decide +kernel)
    have v17627 : Valid t17627 x := by
      refine push_valid 38 t17626 ⟨l17626, false⟩ x v17626 ?_
      change 0 ≤ evalLinear l17626 x
      rw [e17626]
      exact hpos 1619 (by decide)
    have e17627 : evalLinear l17627 x = signedMass w 5255 := eval_mask w 5255 l17627 (by decide +kernel)
    have v17653 : Valid t17653 x := by
      refine push_valid 38 t17627 ⟨negLinear l17627, true⟩ x v17627 ?_
      change 0 < evalLinear (negLinear l17627) x
      rw [evalLinear_neg, e17627]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e17653 : evalLinear l17653 x = signedMass w 1671 := eval_mask w 1671 l17653 (by decide +kernel)
    have v17654 : Valid t17654 x := by
      refine push_valid 38 t17653 ⟨l17653, false⟩ x v17653 ?_
      change 0 ≤ evalLinear l17653 x
      rw [e17653]
      exact hpos 1671 (by decide)
    have e17654 : evalLinear l17654 x = signedMass w 5420 := eval_mask w 5420 l17654 (by decide +kernel)
    have v17700 : Valid t17700 x := by
      refine push_valid 38 t17654 ⟨negLinear l17654, true⟩ x v17654 ?_
      change 0 < evalLinear (negLinear l17654) x
      rw [evalLinear_neg, e17654]
      exact neg_pos.mpr (hneg 5420 (by decide))
    have e17700 : evalLinear l17700 x = signedMass w 7311 := eval_mask w 7311 l17700 (by decide +kernel)
    have v17732 : Valid t17732 x := by
      refine push_valid 38 t17700 ⟨negLinear l17700, true⟩ x v17700 ?_
      change 0 < evalLinear (negLinear l17700) x
      rw [evalLinear_neg, e17700]
      exact neg_pos.mpr (hneg 7311 (by decide))
    have e17732 : evalLinear l17732 x = signedMass w 3270 := eval_mask w 3270 l17732 (by decide +kernel)
    have v17733 : Valid t17733 x := by
      refine push_valid 38 t17732 ⟨l17732, false⟩ x v17732 ?_
      change 0 ≤ evalLinear l17732 x
      rw [e17732]
      exact hpos 3270 (by decide)
    exact solve17733 x (fun j => hw.nonneg _) (weights_mass w hw) v17733
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
