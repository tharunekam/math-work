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
def t4854 := AffineClosure.negative t4756 l4756
def l4854 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4855 := AffineClosure.positive t4854 l4854
def l4855 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t4856 := AffineClosure.positive t4855 l4855
def l4856 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4857 := AffineClosure.positive t4856 l4856
def t4858 := AffineClosure.negative t4856 l4856
def l4858 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4859 := AffineClosure.positive t4858 l4858
def t4860 := AffineClosure.negative t4858 l4858
def l4860 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4861 := AffineClosure.positive t4860 l4860
def t4862 := AffineClosure.negative t4860 l4860
def t4863 := AffineClosure.negative t4855 l4855
def l4863 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4864 := AffineClosure.positive t4863 l4863
def t4865 := AffineClosure.negative t4863 l4863
def t4866 := AffineClosure.negative t4854 l4854
def l4866 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t4867 := AffineClosure.positive t4866 l4866
def l4867 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t4868 := AffineClosure.positive t4867 l4867
def t4869 := AffineClosure.negative t4867 l4867
def l4869 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4870 := AffineClosure.positive t4869 l4869
def t4871 := AffineClosure.negative t4869 l4869
def l4871 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t4872 := AffineClosure.positive t4871 l4871
def l4872 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4873 := AffineClosure.positive t4872 l4872
def t4874 := AffineClosure.negative t4872 l4872
def t4875 := AffineClosure.negative t4871 l4871
def t4876 := AffineClosure.negative t4866 l4866
def l4876 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t4877 := AffineClosure.positive t4876 l4876
def t4878 := AffineClosure.negative t4876 l4876
def l4878 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,1]
def t4879 := AffineClosure.positive t4878 l4878
def t4880 := AffineClosure.negative t4878 l4878
def l4880 : Linear 13 := ![1,-1,-1,1,1,-1,-1,1,-1,-1,1,1,-1]
def t4881 := AffineClosure.positive t4880 l4880
def t4882 := AffineClosure.negative t4880 l4880
def l4882 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t4883 := AffineClosure.positive t4882 l4882
def l4883 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4884 := AffineClosure.positive t4883 l4883
def l4884 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4885 := AffineClosure.positive t4884 l4884
def t4886 := AffineClosure.negative t4884 l4884
def l4886 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4887 := AffineClosure.positive t4886 l4886
def t4888 := AffineClosure.negative t4886 l4886
def t4889 := AffineClosure.negative t4883 l4883
def t4890 := AffineClosure.negative t4882 l4882
def l4890 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,1,-1,-1,-1,-1]
def t4891 := AffineClosure.positive t4890 l4890
def l4891 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4892 := AffineClosure.positive t4891 l4891
def t4893 := AffineClosure.negative t4891 l4891
def l4893 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4894 := AffineClosure.positive t4893 l4893
def t4895 := AffineClosure.negative t4893 l4893
def t4896 := AffineClosure.negative t4890 l4890
end W113Vega13.C08

namespace W113Vega13.C08.N4857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x12c68e5d13ec6c3599f0be,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0xcd1aba28c3203b6d41c10,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4da906a4a1bfdfe09542f0,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x3ff491e40719311704076e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x239c00180f3d9de90de520,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x139020604193001af2f01962c062b0128501e0a1d0a1a018c1002f713]⟩,⟨2,0x1f64dbd5953220381490b0,0x1000100120100,[.raw 2 0x1fdf7df 35 0x1380203a92f322e03c22c112b012819270126141f01aa1e141a02e80d0dd603079d19]⟩,⟨2,0x5bfa6fe747b6a30ab4f51a,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x138020534052f052c021f021e021a040e14030f11]⟩,⟨2,0x1026782bc04dad11159a9a,0x1000100111200,[.raw 2 0x1fdf57f 21 0x137020534192f192c012b0c1e021b021a160e3c11]⟩,⟨2,0x26a6768c59a9f1fb1b309e,0x1001010110002,[.raw 2 0x1f775ff 18 0x13902070401330132012f0224020602030c]⟩,⟨2,0x3260ac8cb5b69c6db0b84,0x1001010111002,[.raw 2 0x1f7757f 18 0x139020702030601330132012f022402060a]⟩,⟨2,0xa33efc9f7fea25ca713f8,0x10110120100,[.raw 2 0x3dd77df 14 0x138013401270207080132020304]⟩,⟨2,0x14c8d2989f14f77304ec3e,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x6e81ad3bf63076c28975e,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x33b7a27dd2610bff1f0c3a,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1390203041938012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x603a7fe09c04f56501ca74,0x1001000210001,[.raw 2 0x1f7fdfd 24 0x13902012a012801260f21471e0f1a05140513050d01a513]⟩,⟨2,0x23b91b9b01898fb532c400,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x165a3df662288da8a75aca,0x10110101102,[.raw 2 0x3dd775f 25 0x5360f352833142f012b081f021e06190a1702162d15013202]⟩,⟨2,0x358fb902985c2eefa4559a,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x67fb37c127bade308887c,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0xfb3ddeec14f501142322,0x10110201110,[.raw 2 0x3dd7f57 29 0x127020539143805331e320531142d01285023021f0412060e0a063c19]⟩,⟨2,0x23f33814a1763dbfaacb0c,0x110110201110,[.raw 2 0x35d7f57 29 0x193001af2f01962c062b0128501e0a1d0a1a018c1002f7130139020604]⟩,⟨2,0x5652409ff7c8de5b168e,0x110111200110,[.raw 2 0x35d5fd7 30 0x41380f341930192f022a01290420481e0a1b0a19140d01a5170139020304]⟩,⟨2,0x8821673f9e3897ebdeaf8,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x3e165de6dc6a891513384a,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0xba86e6c3e91fbc6579c72,0x1001210101110,[.raw 2 0x1f77757 12 0x13201310127060134022404]⟩,⟨2,0xe024b30fd70daf5ac1b54,0x110110000112,[.raw 2 0x35d7fd7 14 0x12f0224020b0601390206020306]⟩,⟨2,0x1592f589f38c0fbaee6d00,0x1001010100112,[.raw 2 0x1f777d7 29 0x539053805330a320a310a2f0a23041f041902100f1501340224020306]⟩,⟨2,0x3027639020f4fb4d255874,0x111010000211,[.raw 2 0x3577ff5 10 0x12f020b040137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4857.length) := [(0x5e8b0b7a07123e2277b544,3,40),(0xe09e7c383bc1134c6be,6,38),(0x19f588d91e550be723d282,6,42),(0x591d4a857810b4d94a1728,12,43),(0x845987c0261e6a25133004,13,14),(0x3f5c2e2bd00e5231401d0,14,14),(0x58fb807d4960c975bf74f4,15,51),(0x385db18d9d14db6a46f7ae,15,55),(0x25f2a3095ddcf4314f9a78,16,16),(0x1a239bb62d87dfd3b45f44,16,50),(0x19952075b262da34ee58,18,55),(0x400096e4c969eb59ba8478,20,20),(0x19f3c8d644d84466cc3098,20,29),(0xa34cd1e1f88ba7fa883f4,20,44),(0x1107d5493f2e433b6260150,21,49),(0x128361917341521221b384,23,44),(0xd751d317f600d858548a6c,23,47),(0xbf379936c5855bfe5530e0,23,52),(0xe2212d621309c3d4c95c3c,24,44),(0x7b362aec39360eb69520c,24,57),(0x4594005119640c243b9718,25,25),(0x90dcb4d9c94ccde8ce608,25,38),(0x3466e24290fea78317a6e,25,40),(0xdef20d3cb0476619e7362c,25,44),(0x982b5d23f0e7bae808f884,25,49),(0x508518cda33f0d5f866068,25,57),(0xe270f5878b419191d7f3b4,26,55),(0xf895002ebdeebc5c9227a,26,57),(0x7c8118ff49fd39f316e6b4,27,47),(0x13f56ef43337b8b38f4f3b2,29,45),(0x192aaea74267d7bb271e2,29,49),(0x159e301f6628241489b40c,30,30),(0x13eff4871379342c314478,30,32),(0x50d407463cef08c374242,30,38),(0x4752db0cf48946d1884fba,30,44),(0x7fa2777c671acb3160b352,30,56),(0x16763f29365863cca24140,31,33),(0x26101972a8a1c101a47c6,32,38),(0xd4a9e36e09091719313b3a,32,45),(0x2f782f7f082ec9af0bf2c4,36,38),(0x4be1a65295d29033ae36a,38,39),(0x1ef05e1c7a7b380a71b9e,38,53),(0x21f57a6604704001bf27d9,38,55),(0x5598e1c3df20cda0663d5,38,57),(0xe8d09760d6718f43dedc,40,43),(0x44e9dc8434fb846e29e93,40,47),(0x7944187d6806ef96a08d7,40,53),(0x2d9aab068292d4c82a05e,40,55),(0xea2b2361daafe9a7f8a0,40,57),(0x1d9ce74e28f865ce7d1be,41,44),(0xaa21365e80648ec136386,41,51),(0x280e44eaed71a71ba9ac4,41,56),(0x1d4c7363d75bac47a64aac,42,47),(0x3e970dd946af87d0e4dee,42,52),(0x183e37e1389d0b32b34ffc,42,55),(0x105c0e15922c828f2f67a,43,43),(0x7bb251253a14e54e9add1,43,45),(0x5f335089143c066c24d54,43,49),(0x12578d0b0b7ebf89494df3,43,50),(0x6da56ae19708a65f9d6b1,43,51),(0xec24e3cc3e6f68bc6a5ab,43,54),(0x9bda965858bc3f9cf28c7,43,56),(0xe7801d0d72551c0a38240,43,57),(0xe9c5f58ab28ca6ba4264dd,48,56)]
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
theorem conclusion : AffineWireTree.Solves t4857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4857

namespace W113Vega13.C08.N4859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x199d4cac6af4631fb90,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xe859206999373b9452,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x11d1c40389ad0c82b2a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x11828231fec4d3d93f8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x1ceb1a3362930f94e26,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1f03ed33ab8202952cc,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x6aa51d2e1a50390ae2,0x10110120100,[.raw 2 0x3dd77df 30 0x2ac3a01963619347d2f042b05290426321e3c0d32070293150132020304]⟩,⟨2,0xcbda5c2a9329a60272,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1496d8aced1963f56a0,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x100972d836c90b882ec,0x1000100120100,[.raw 2 0x1fdf7df 29 0x13802193901962f192e01962c062b01283c1e0a1a780d04d80302c515]⟩,⟨2,0xa88b42f6c39f3d3666,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x183fefa89967ab6c45c,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x138020a390a340a2f0f2c0a23061f041a0216080e1e032315]⟩,⟨2,0x3b6c55ebc9d2a3f040,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x80e43c9b1be7e3d588,0x1100100110200,[.raw 2 0x17df5ff 12 0x138020b04012f0206020306]⟩,⟨2,0xd180c11c9f09460392,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201350132012f06]⟩,⟨2,0x250c522bb4517bbdb16,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x15c4c4f8d75e66f11e2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020135020104]⟩,⟨2,0xb3de2552c3c1935a0,0x1102101110000,[.raw 2 0x17dd5ff 15 0x1380132012c01250209012f020304]⟩,⟨2,0x275e325c8cb27cf954a,0x110111001210,[.raw 2 0x35d5f77 37 0x1390203903a03c23803a93403a93203a931192f132b092a03c22301b4161411500e078419]⟩,⟨2,0x1572168eae662ee6a4,0x111011020011,[.raw 2 0x3575ff5 30 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15013702]⟩,⟨2,0x2234936136c8d473450,0x1100101110002,[.raw 2 0x17dd5ff 28 0x193619334b321931192d012b0128019624642332064b15012f020304]⟩,⟨2,0xd65142d350b940b184,0x100101110200,[.raw 2 0x37dd5ff 18 0x1390138012d02230801350132012f020308]⟩,⟨2,0x7c26a4e484119f792a,0x1111211000011,[.raw 2 0x1575ff5 14 0x132012f0125022402030a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4859.length) := [(0x222604f985c1a540ea6,3,38),(0xcc02dc6d322a634514,3,40),(0x18e7ea29d8ce4ce4bbc,3,43),(0x1d83e70eeca79313446c,6,29),(0xb62eed38451d19540c,6,30),(0x992dcfc21bffd1a7814,6,31),(0xf2fcd27fb86d694912,6,42),(0x83d7c786489df04440,14,14),(0x82e1841ebc7f898bd9a,14,50),(0x27173dbb1e72f23f9c,16,40),(0x302003b79083be2fcdc,16,50),(0x41103143dcd73ff6de2,16,55),(0xfd90a2aea797e3ce10,16,58),(0xcbaa5fca2ecf6263a,17,50),(0x2f8d4b9cd4680761e48,18,45),(0x23ebbdeb4a2c2bd0a34,18,51),(0x2ad74e0ea5788285314,19,51),(0x12f3bce28f0d5a311b4e,19,58),(0x882eb866531db5923f0,20,51),(0x7e806c4137f66a3dc44,21,36),(0xacf5005b1262971086,21,45),(0x161d26ec0a673c080b8,21,47),(0x772cd18a4523183836c,21,49),(0x6fbaea90cd1bc66aa68,22,36),(0x54503d62f31436b0144,22,49),(0x11ae29ab26e6af1e3ce,24,51),(0x25d20e12a3c5f72e4e0,24,58),(0x39d63466c5261f29c4c,25,25),(0xa6116a3070cc1c65f30,25,36),(0x53ad4d9a25c6ae3ee44,25,49),(0x3924fde05c7d503f38e,25,58),(0x1ea36601e2526e96b78,28,36),(0x1f24175097fe21b4b1a,28,45),(0x1907c85c39906097c74,28,49),(0xe9b1a6a7184a7df11c,29,29),(0x72994b583d60f7fd47c,29,45),(0x68b216c818b32f5e7a,29,51),(0xddd8a186a60e9a8e52,29,52),(0xc84cf8c689effcf6874,30,36),(0x78c3d9713d84c1cb114,30,58),(0x11003b1b5a84a197af8,31,31),(0x7d3f73a0bc422d965f8,31,35),(0x1c49e107f401b9a465c,31,50),(0x8845c79352f8f8963e4,31,51),(0x5552dcd8b04956c2d46,31,52),(0x129d8d2e0e4785a3c94c,32,36),(0x8e4beab36cb5ad20b6e,32,49),(0x2c6821919fae4e4b5da,33,51),(0x446087510e7a1cb672,36,38),(0x68c05845272c54d840,36,41),(0x117a71c75e18844f70d,38,58),(0x16af3dd047fc7af61,40,40),(0x2fd19bb623daa38292,40,51),(0x5129e06128bafbaa46,40,58),(0x1a9e7b798aa17c8d26,41,58),(0x966465ec1ae015ea0d,42,51),(0x370cc5d6f9e46a7ec6,42,58),(0x1046bc5814f2b52b2c,43,43),(0x90567c014bfd4b4d46,43,49),(0xfc42486c992d2d1918,43,50),(0x15200c83268b190e913,43,51),(0x75b8ad0308dde3da36,43,53),(0x3a82ce1c192a24119ae,44,45),(0x9822a00de18c9d6594,47,47),(0x8f32a339026bf453439,47,53),(0xbb9a0ca1fb3b228c57f,48,58),(0x762b651bbf0551b774a,50,50),(0xa4e495cb0464b5d8feb,52,54),(0x746449dad235e3e3bf5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4859

namespace W113Vega13.C08.N4861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x22b88eb648cc1c9d555d18,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xbc654bbf52f90bba04756,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xa6a171ccb014417fbd4be,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x4c69a127cf706784ebdde,0x1101001210001,[.raw 2 0x177ddfd 27 0x53b143805331e320531192d01280a245a230412080e4117012702]⟩,⟨2,0x12fa339c054b555726681a,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x7209d92f8349956fe800c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x65586086baa07816063cc,0x1000100111200,[.raw 2 0x1fdf57f 21 0x137020534192f192c012b0c1e021b021a160e3c11]⟩,⟨2,0x7ca942d88063a0f24d8a6,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013a02]⟩,⟨2,0x31765634564e82c2026d6,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13702013a02]⟩,⟨2,0xd8966be2962319824e558,0x1000200110100,[.raw 2 0x1fff5df 12 0x13802013a012d0127020308]⟩,⟨2,0x2837ea5ace1edf0669a2e,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x138020534052f052c021f021e021a040e14030f11]⟩,⟨2,0x11177c1faeafd7a9b50254,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x11468bac766d5498dae5a2,0x1020110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x501f4c9f80fbb1d113ffa,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x9279f05b740b7dbeb374a,0x110101011002,[.raw 2 0x35ddd7f 18 0x134022402030601320131012f022402230a]⟩,⟨2,0xf02ab2a2734d80efbb5ca,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0xee612f727c1bcc0633d7c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x8619fb30cf123b74e45c2,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x6c341a7dfc55cd08d87a6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x5ec4c1053d9f1b9b44c96,0x111211000011,[.raw 2 0x3575ff5 10 0x13a012d012706013702]⟩,⟨2,0xf1a52f2e38828644f698,0x111211001011,[.raw 2 0x3575f75 12 0x13a012d0127020308013802]⟩,⟨2,0x27961d2479b1d228f1d6bc,0x110110000112,[.raw 2 0x35d7fd7 10 0x12f0224020b06013b02]⟩,⟨2,0xa25c9f02c8c911d7efbfc,0x1001001111002,[.raw 2 0x1f7d57f 10 0x13b02012f0224020b06]⟩,⟨2,0x6e5aa8103051d8bd485a0,0x100101110200,[.raw 2 0x37dd5ff 16 0x1390138012d022308012f020c020306]⟩,⟨2,0x2f1153d8d343744650b0c,0x1001210101110,[.raw 2 0x1f77757 10 0x1310201040134022404]⟩,⟨2,0xbf6703a790fe65888dad2,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x4959393f5fd26733ed4d0,0x12110101100,[.raw 2 0x3dd775f 10 0x1340131012706013202]⟩,⟨2,0x3920c8c19c5b5a81eb8cc,0x10110101102,[.raw 2 0x3dd775f 25 0x5360f352833142f012b081f021e06190a1702162d15013202]⟩,⟨2,0x1aa80c094936e61bb7c4d4,0x1001000110201,[.raw 2 0x1f7f5fd 42 0x3903b0baa38048d34039033079d32079d31079d2f3f2b0d2a0baa23028416028411500e13c41b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4861.length) := [(0x7a69816fa72a10afd1c98,3,40),(0x9b4f105f4abca0f908934,3,41),(0x436035aa71f3f9e5f9af6,3,43),(0x268b2ecdf481bb4e3a26a8,13,58),(0x268abddcab9dd565795ca,14,43),(0x2a133d2db3274d339c9e8,14,50),(0xff748087788190d8a10ec,15,51),(0x38804f2ffd91c6ebd4c8d4,16,55),(0x1f2703899563ff0afc83fe,16,56),(0x13548272b64e32995a77ec,20,20),(0x2a85b439374c60246f2462,20,47),(0x19fa55deb10b68729bf55c,20,49),(0xd360e06ac67c00d1fedc8,20,51),(0x347675a2ae7e64f9a8bd1e,20,52),(0x13d2820404e1c355e14086,20,54),(0x37c2f8b93d503a701ec596,20,59),(0x77a103ff21625ee7d67e6,21,49),(0x2a51cc8a152e0b3beaef46,23,44),(0x62a5adda8c2723fff65876,23,47),(0x3f1d21ea3e83106504c992,23,52),(0x3476d7fa98970585a86712,24,56),(0x3bcdc4503bdeab0556552a,24,59),(0x139feb51ac82afcb95f228,25,25),(0x29e6f480138fd2b92918,25,38),(0x498cef63b9aba727849704,25,44),(0x23c0b1d663d4b5b427d328,25,59),(0x7326de77c0a75cd4b3e14,26,50),(0x19898dc84b108dc621c3d6,26,59),(0x4fbd1ad9c2784edb07ede,27,47),(0x9826a5f4635c8d58b3d7d4,29,45),(0x12b0bb08598b5ecc487e48,30,30),(0x12697c42c60b7879188dfc,30,31),(0x3b82f803c959d310aaeeb4,30,45),(0x88eb60ca8557dccd72804,31,31),(0x60247e2a636544986454ec,32,45),(0x307fa6aae4b8f528431cc0,32,49),(0xa8c2584ed1d44dbbe01ca,33,45),(0x724b5f1df8623d5fae484,33,50),(0x88220e287fe836106ba4d8,33,51),(0x529aefdb70b074aafdf0e,35,40),(0xb0ee13fc2f59cb4b09584,36,38),(0x480fc7da850fc0854b2b0,36,41),(0x3d14e9a09cd51b9e5fcd,38,43),(0x21c4aade0c67f38183588,38,51),(0x674dff352cbc1f504293,40,43),(0x5a1b0e7ce8b212bd1607e,40,51),(0xff455048b74c0e1121d8,40,53),(0x4912ac5729933c0314180,40,55),(0x4353d1e3f7ad581c49a3c,41,51),(0x4db74918c752e12c76cf8,41,55),(0x82364bb6d705f044cabee,41,59),(0x1197494ed9f5b42bfef665,42,47),(0x11d68090a21874f4da70fb,42,56),(0x6d09b0c26219518ca6476,42,57),(0xaba815aa2480ed10b22a,43,43),(0x72b3265709c4aa81427cd,43,49),(0xfa940bc0c023ecf31268b,43,50),(0x22dd05272f2f535a4b8c4,43,52),(0x771e446b7a59ef1b9e263,43,55),(0x86f65f7a81b562bf9caad,43,58),(0x20a58a49450ca2d979785b,44,44),(0xf54e03a7c9d75649f2bcac,48,55),(0x13cee828d40edbf4b81653,50,50)]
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
theorem conclusion : AffineWireTree.Solves t4861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4861

namespace W113Vega13.C08.N4862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,9753,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,35116,0x210110100100,[.raw 2 0x3dd77df 19 0x13b01360133012d02230207020d0132020304]⟩,⟨2,46712,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,18936,0x1101001210001,[.raw 2 0x177ddfd 25 0x193a1938193332321931192d012b0128642332064b15012702]⟩,⟨2,42273,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x187b2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,5390,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,38189,0x1201001011011,[.raw 2 0x1f7dd75 19 0x132020304013b01360133012d02230207020d]⟩,⟨2,0x1b95d,0x100100110200,[.raw 2 0x37df5ff 21 0x13b01380130012d0223020b012f020c0206020308]⟩,⟨2,0x1af33,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,46470,0x100101110200,[.raw 2 0x37dd5ff 21 0x13b01380130012d02230406020d012f020c020306]⟩,⟨2,0x3218a,0x210110000110,[.raw 2 0x3dd7fd7 21 0x13b02193332321931012b01283223320632033211]⟩,⟨2,18326,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,28215,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13702013a02]⟩,⟨2,8894,0x1000200110100,[.raw 2 0x1fff5df 12 0x13802013a012d0127020308]⟩,⟨2,41482,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,29325,0x1201001110001,[.raw 2 0x1f7d5fd 27 0x193a1938193332321931192d012b0128642332064b15013b020304]⟩,⟨2,21271,0x1201001111001,[.raw 2 0x1f7d57d 21 0x193332321931012b01283223320632033211013b02]⟩,⟨2,15299,0x1001010121110,[.raw 2 0x1f77757 34 0x373b0a3937373232282f0a2e052c01265a2316190e18061401b403501b0134022404]⟩,⟨2,63429,0x1001010100112,[.raw 2 0x1f777d7 18 0x1320131012f022402230a01340224020306]⟩,⟨2,2075,0x1001010101112,[.raw 2 0x1f77757 18 0x1320131012f0224022302030c0134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4862.length) := [(28051,0,0),(54512,0,1),(54508,0,2),(54500,0,3),(53824,0,4),(54807,0,5),(54505,0,6),(53359,0,7),(54876,0,8),(54981,0,9),(54964,0,10),(53913,0,11),(55381,0,12),(27285,1,1),(54564,1,2),(54612,1,3),(54486,1,4),(54591,1,5),(54599,1,6),(54563,1,7),(54596,1,8),(54543,1,9),(54580,1,10),(54589,1,11),(54615,1,12),(27319,2,2),(54618,2,3),(54484,2,4),(54503,2,5),(54588,2,6),(54507,2,7),(54586,2,8),(54517,2,9),(54564,2,10),(54629,2,11),(54639,2,12),(27292,3,3),(54498,3,4),(54563,3,5),(54560,3,6),(54555,3,7),(54556,3,8),(54541,3,9),(54566,3,10),(54573,3,11),(54537,3,12),(83700,3,40),(33852,3,42),(5066,3,43),(0x19e590,3,50),(0x2d5a6,3,52),(27728,4,4),(54329,4,5),(54483,4,6),(55339,4,7),(54196,4,8),(54191,4,9),(54156,4,10),(54851,4,11),(53883,4,12),(27335,5,5),(54572,5,6),(54274,5,7),(54637,5,8),(54744,5,9),(54685,5,10),(54418,5,11),(54742,5,12),(0x4ebc6,5,55),(27271,6,6),(54600,6,7),(54570,6,8),(54576,6,9),(54590,6,10),(54545,6,11),(54576,6,12),(0x1fd8b5,6,25),(0x105720,6,31),(0x106c62,6,44),(0x145dfa,6,45),(0x238ffc,6,47),(0x1abb68,6,49),(0xa8fac,6,50),(0x29d2e8,6,51),(0x1b1cc5,6,59),(27789,7,7),(54243,7,8),(54186,7,9),(54167,7,10),(55074,7,11),(53826,7,12),(27349,8,8),(54713,8,9),(54716,8,10),(54413,8,11),(54781,8,12),(27389,9,9),(54737,9,10),(54360,9,11),(54874,9,12),(27371,10,10),(54405,10,11),(54863,10,12),(27414,11,11),(54234,11,12),(27575,12,12),(26618,15,56),(0x725a6,18,52),(0x1222fb,18,55),(0x32bbf,19,55),(0x1c120,20,49),(9412,21,55),(0x2039f,23,52),(0x36645,24,51),(0x48d1b,24,56),(0x42116,25,25),(34049,25,45),(0x2460c,25,47),(0x35395,25,49),(0x9f77d,25,51),(0x6b2f5,25,52),(0x4b49b,25,55),(0x2fe44,28,55),(88392,29,35),(0x5164f,29,49),(0x77459,29,52),(0x219b1,30,56),(95588,32,56),(0x3115f,34,55),(0xa069e,35,45),(0x28d925,35,47),(0x19f6e3,35,55),(0x3e019,36,44),(0x539fb,36,45),(0xfb06a,36,47),(0x12e115,36,49),(0x1de0c6,36,52),(0xf520f,36,59),(34036,37,55),(0x2e34f,39,49),(7434,40,47),(12204,40,52),(1025,43,43),(90576,43,59),(0x3a748,44,50),(0x602cc,45,46),(0x258fd,45,50),(0x36321,45,52),(0x1e9834,47,49),(0xd6cdb,47,50),(0xcbb42,47,51),(0x9e6b3,47,58),(93596,49,54),(0xab1f6,50,50),(0xe7847,51,52),(0x2cad4,51,53),(0x158f4c,51,57),(0x1e32f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13194,![4,0,0,0,-3,1,0,-3,1,1,1,-2,3]),(1277,![40,1,1,0,-29,9,0,-35,12,14,14,-17,26]),(579,![5,10,40,0,-5,-35,0,-5,-17,-20,-3,22,26])]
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
theorem conclusion : AffineWireTree.Solves t4862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4862

namespace W113Vega13.C08.N4864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x13e80b2c565a6d097f42c96,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x9851356f5de76f5e0279ce,0x1102001010011,[.raw 2 0x17fddf5 10 0x1320201340131012706]⟩,⟨2,0x2793bda400bd0375ace6834,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1370201380136013206]⟩,⟨2,0x14d726c29fcfe4f10fa7ee8,0x1000200111100,[.raw 2 0x1fff55f 27 0x137020f38053205310f2f0a2d0a251e24021e041d021902101e17]⟩,⟨2,0x26c526460fd8aea007fb73e,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x1f8eb4ce7e45546b9fa99b2,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13902060419383230192f012b0129141e0a1414106411]⟩,⟨2,0x139e72b3b6b72abed46e9c,0x210110101100,[.raw 2 0x3dd775f 10 0x1380136013006013202]⟩,⟨2,0x103767c5c64dd0a6791f3a,0x1001010110002,[.raw 2 0x1f775ff 20 0x1390207040138013701330132012f022402060e]⟩,⟨2,0x313e6cd760667d3dce2efaa,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201380136013206]⟩,⟨2,0xa2cc2e48a8e7b9c74b252e,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1431c3a69f1c16a4a75a1cc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xfd6f7a36c53cba9872ce32,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x78ff41e7122ed9f1d330da,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1370136012e06013802]⟩,⟨2,0x2bafa04c929350b3732dea,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x2e7ec9a63f57f258b9e2c62,0x1001000210001,[.raw 2 0x1f7fdfd 24 0x13902012a012801260f21471e0f1a05140513050d01a513]⟩,⟨2,0x1b48f12da4c733a2bf7d648,0x1001000211001,[.raw 2 0x1f7fd7d 21 0x139013801370605360530041e021d0219020e0a0d]⟩,⟨2,0x1843e07ffaa2260b1e2b946,0x1001000111002,[.raw 2 0x1f7f57f 32 0x13901380137060293360293320b2b012a0a21781f6e1e781b0a190a0f04d815]⟩,⟨2,0x3ae563a7c4a2564694ab90,0x2101001011011,[.raw 2 0x377dd75 10 0x1380137013206013602]⟩,⟨2,0x3b7d0514b4b8082731ae02,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x281a0baff0805377dc93218,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x23e20e113dbeffbca98db8,0x110111200110,[.raw 2 0x35d5fd7 21 0x5360530041e021d0219020e0a0d01390138013706]⟩,⟨2,0x40908867255ac1b2b3f2f4,0x10110201110,[.raw 2 0x3dd7f57 31 0x12702193914360533323205311430142d01285023021f0412060e3206501b]⟩,⟨2,0xb911d24343342eeea6237a,0x111211000011,[.raw 2 0x3575ff5 27 0xf38053205310f2f0a2d0a251e24021e041d021902101e17013702]⟩,⟨2,0x44c0389c770ab0a66f0eb6,0x1020110100100,[.raw 2 0x1fd77df 10 0x1360201380137012e06]⟩,⟨2,0x9f06715689e159fb9fcba2,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x656708826ec4eeddafed42,0x1001010101112,[.raw 2 0x1f77757 29 0xa390a380f370f320f310a2f05271423061f0219021014170134022404]⟩,⟨2,0xbf6fbebb83f60e4436911c,0x110110000112,[.raw 2 0x35d7fd7 16 0x12f0224020b06013901380137020608]⟩,⟨2,0x139c1ab52f25b8f0c98c180,0x110110001112,[.raw 2 0x35d7f57 31 0xf380a370533053205310f2f0a2d012b0a1f021d02180e1028190139020604]⟩,⟨2,0xd653ea129eee044a151e88,0x111010000211,[.raw 2 0x3577ff5 10 0x12f020b040137020604]⟩,⟨2,0x41eeeb71b445ac97b98388,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801380137012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4864.length) := [(0x1c245f73bba713bf68e6ee,3,38),(0x5110e0af99fd636058d3cc,6,41),(0x15e15522c74f3b368525ea,6,42),(0x2f4235d728cca7793666ba0,12,43),(0x2820c458d84cf710b165fd8,13,14),(0x33323afcd5ffe928e90e60,13,40),(0x594e28fb8fa7a713fb201ac,13,56),(0x160f2ab8e8cfdb576e6905c,14,14),(0x71dbc0fb63a13491740bb14,15,55),(0x2bf3ad4bed3667a73b828bc,16,16),(0x16bc896e54ffb9bf49b78b8,16,32),(0x8a56a20a856069c29def2e4,18,55),(0xa94bb568a9cd41ae341aaa,19,55),(0x30ae2d249a6431c8930bbdc,20,20),(0x4446b638722e51f03aaec7c,21,49),(0x16b71ed13569b100207a264,21,56),(0x238536640b83122a2825c0c,22,50),(0x1060bf4a8ea666ce620fe0,23,24),(0x1ab78b3d6fc5a4ac4e0b62,23,38),(0x980a18f96f2ff5f8f9d6fd8,23,47),(0x19f1f32abe95183e85f8cb0,23,52),(0x192dddd2c583cd6def5c038,24,44),(0x200f50fd383dac4b586c280,25,25),(0x3f6a2f850ab7265590c8a6,25,38),(0x156d46f699ee9bf210a3f2,25,40),(0x9b5086bd56a00d39e08c8b8,25,44),(0x1029edc8e43ea63cc633696,25,57),(0x8b247d7ff74f65363a055e,26,50),(0x132536aaadef1cc891387c,27,29),(0x49bd986394d233eb79f2c8,29,29),(0x11581ffe1b675a6ceba51ec,29,30),(0x160c2fb765a73e5e4236138,29,31),(0x1e44a26cfbdac26b69e1c0,29,42),(0x9707d29ebd1128ee37b1e4a,29,45),(0xefdad1cef4ebce61078434,30,30),(0x1288f2a36feaa7da246554,30,38),(0x58b004998cd8261a48da1e4,30,44),(0x7d538b6d83bd44a91afa10,31,31),(0x2338c044fc121c7d8a46af8,31,52),(0x31ea6f2fe2d79d828ba1970,32,44),(0x2fc7d50446ae848af621036,32,45),(0x1eacb992d18a03874dc4266,36,38),(0xf1ef7ace3fcc117e706216,36,43),(0x885834bb804dd63824dad5,38,39),(0x9ad79258a93fc11f1268b3,38,44),(0xb5e45e2d1b2a775ef638d0,38,56),(0x3be7081258e12159ec4d24,38,57),(0x9dbb6fac0b0ec0ba9284a,40,43),(0x4ad556fa1ef0b530424c83,40,47),(0x7989aa64125f0a0731b2af,40,52),(0x29305d83afdf0badfb92279,40,55),(0x12adf43c17419fc4642126b,40,56),(0x35717d5591ccea3d2f1f7a,41,44),(0x8fbd175da173271f3ba0c0,41,57),(0x122234de2e688fe14f3b1fc,42,47),(0xba741ad70fe05b806e1891,42,52),(0x17bbaf46fdfa123b43c4ac5,42,55),(0x4249a961deb6ede51a723,43,43),(0x871e3f279e03af2395634f,43,50),(0x4acd123bf3c915adc2b754,43,51),(0x1448f49acb79d9a154a6017,43,56),(0x10e2a476452e1e4acbfa491,43,57)]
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
theorem conclusion : AffineWireTree.Solves t4864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4864

namespace W113Vega13.C08.N4865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e5c062,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x39bd9dd,0x210110101100,[.raw 2 0x3dd775f 10 0x1380136013006013202]⟩,⟨2,0x2ead2e9,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x80caf47,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x34f11a3,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201380136013006]⟩,⟨2,0x213f863,0x1101001210001,[.raw 2 0x177ddfd 23 0x193619334b321931192d012b0128642332064b13012702]⟩,⟨2,0x6d98e7,0x110101010002,[.raw 2 0x35dddff 20 0x1340224040138013701320131012f022402230e]⟩,⟨2,0x34f9a4f,0x110101011002,[.raw 2 0x35ddd7f 20 0x1380137013402240801320131012f022402230a]⟩,⟨2,0x2dcfe96,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x14a773a4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5a1e69,0x1000200111100,[.raw 2 0x1fff55f 27 0x137020f38053205310f2f0a2d0a251e24021e041d021902101e17]⟩,⟨2,0x625c65f,0x110111001210,[.raw 2 0x35d5f77 21 0x139023237193419321931192f012b012a32233211]⟩,⟨2,0x1fd1954,0x1001010100112,[.raw 2 0x1f777d7 20 0x1320131012f022402230a013801370134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4865.length) := [(0x1faa2,0,0),(0x3f113,0,1),(0x3f53f,0,2),(0x3ed94,0,3),(0x3f36d,0,4),(0x3e8ae,0,5),(0x3ed78,0,6),(0x3eaf6,0,7),(0x3ec08,0,8),(0x3ebae,0,9),(0x3ed0e,0,10),(0x3efa0,0,11),(0x3edde,0,12),(0x1f81d,1,1),(0x3f129,1,2),(0x3ef6c,1,3),(0x3efd2,1,4),(0x3ec45,1,5),(0x3ed97,1,6),(0x3ef5f,1,7),(0x3eef8,1,8),(0x3ef33,1,9),(0x3ee0a,1,10),(0x3eff4,1,11),(0x3f051,1,12),(0x386a38fd,1,45),(0x1f977,2,2),(0x3ef76,2,3),(0x3ed86,2,4),(0x3e7ab,2,5),(0x3e8c3,2,6),(0x3eb83,2,7),(0x3f10e,2,8),(0x3f0fd,2,9),(0x3f195,2,10),(0x3eda1,2,11),(0x3f2bf,2,12),(0x7319122a,2,36),(0x1f7f5,3,3),(0x3edad,3,4),(0x3efde,3,5),(0x3efe2,3,6),(0x3eff2,3,7),(0x3efea,3,8),(0x3f009,3,9),(0x3efe4,3,10),(0x12e86782,3,11),(0x3f002,3,12),(0x441ee7bd,3,15),(0x14ea7d9f,3,24),(0x95c83a0,3,28),(0x2a233a7c,3,30),(0x4eda577f,3,37),(0x118daaed,3,45),(0x1f7db,4,4),(0x3f043,4,5),(0x3f0d9,4,6),(0x3eabf,4,7),(0x3f115,4,8),(0x3f0dd,4,9),(0x3f101,4,10),(0x3e98b,4,11),(0x3ef43,4,12),(0x1fca4,5,5),(0x3f3bc,5,6),(0x3f5fa,5,7),(0x3ef14,5,8),(0x3efb6,5,9),(0x3eda2,5,10),(0x3f0a8,5,11),(0x3ecbe,5,12),(0x1f732,6,6),(0x3f4aa,6,7),(0x3efc6,6,8),(0x3f068,6,9),(0x3edb2,6,10),(0x3efbc,6,11),(0x3eeb4,6,12),(0x745bf590,6,25),(0x145b02636,6,36),(0x25e74529,6,45),(0x9747e064,6,47),(0x388ccc80,6,49),(0x42172a9c,6,50),(0xb9687225,6,51),(0x1f86b,7,7),(0x3f320,7,8),(0x3f348,7,9),(0x3f054,7,10),(0x3ec64,7,11),(0x3f0ba,7,12),(0x87bada09,7,55),(0x1f61b,8,8),(0x3ec7e,8,9),(0x3ec27,8,10),(0x3f491,8,11),(0x3ede2,8,12),(0x1f65c,9,9),(0x3ec10,9,10),(0x3f424,9,11),(0x3edee,9,12),(0x1f803,10,10),(0x3f456,10,11),(0x3edb0,10,12),(0x1f54a,11,11),(0x3f294,11,12),(0x1f7ed,12,12),(0x23c7bd85,12,47),(0x32dc28,13,43),(0x2a8ca1d1,13,45),(0xda3c704,13,56),(0x11e76f00,14,56),(0x220c42d5,16,55),(0x306bca39,18,55),(0x83758aa,19,55),(0x1e8400c,21,36),(0x6d527d,23,25),(0x1c044540,23,51),(0x1e36703c,23,56),(0x8f552f,24,43),(0xf7f64a5,24,55),(0x908fa8d,25,45),(0x26a93399,25,47),(0x16c8dd63,25,49),(0x14a05742,25,51),(0xaa0cfa,25,52),(0xb1b68f4,25,54),(0x806f79a,25,56),(0xee163c,26,56),(0x4857ef5,28,55),(0x4ba483a,29,45),(0xbdc5004,29,56),(0x179bb667,32,45),(0x12ec7e38,33,56),(0x6f4a9f36,34,55),(0x221e92cc,35,36),(0x8750d067,35,47),(0x2ded539,36,43),(0x5e9c37c5,36,47),(0x5af6b26e,36,49),(0x9b97a082,36,51),(0x60d5c41b,36,52),(0x74adaee3,36,54),(0x136e9561,37,55),(21139,40,43),(0x130d002,40,47),(0x44ab1d,42,55),(0x2ad6ff,43,43),(0x1f91db5,43,44),(0x34d863c,43,50),(0x24790a80,44,45),(0x65127a77,44,55),(0xdebc17f,45,50),(0x25358466,45,57),(0x93852d86,47,49),(0x195f6283,47,50),(0xa2a82b27,47,51),(0x5e8058d9,49,52),(0x8296d6a1,51,52),(0x75e5e7c0,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13e4dd3,![4,1,2,0,-4,0,0,-3,2,2,0,-3,2]),(0x1d4a4ad,![2,-2,-1,0,-4,-1,-1,-1,4,4,3,-3,4]),(0xd657f,![13,8,25,0,6,-40,-18,-15,-8,-8,5,9,11]),(0x96838,![5,-20,-24,0,38,-5,-40,23,-23,-21,-2,24,-17]),(0x116b1f,![14,2,40,0,-21,-39,-40,-19,2,-9,26,12,4]),(0x467e6,![20,-3,-34,0,-20,11,-18,-13,32,32,29,-40,16]),(0x3ee4e,![14,26,40,0,-24,-25,13,-19,11,11,-14,-11,17]),(17517,![26,-10,12,0,16,-31,-40,-26,-14,-14,29,7,-11])]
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
theorem conclusion : AffineWireTree.Solves t4865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4865

namespace W113Vega13.C08.N4868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,43833,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,37595,0x100100121100,[.raw 2 0x37df75f 10 0x1300201390136012e06]⟩,⟨2,0x2fa06,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,38496,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,37444,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x287c1,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,27986,0x110101010002,[.raw 2 0x35dddff 20 0x1340224040139013301320131012f022402230e]⟩,⟨2,51521,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,12140,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,52142,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,92526,0x1001011210001,[.raw 2 0x1f75dfd 16 0x1390136012d02230801330132012706]⟩,⟨2,48588,0x1010210101100,[.raw 2 0x1df775f 10 0x135020132012d012706]⟩,⟨2,32495,0x1001010101112,[.raw 2 0x1f77757 20 0x139013301320131012f022402230e0134022404]⟩,⟨2,19001,0x1001011111002,[.raw 2 0x1f7557f 23 0x19391931012b012832233206320d01330132012f022408]⟩,⟨2,0x237b3,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f02240819391931012b012832233206320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4868.length) := [(16489,0,0),(32967,0,1),(33342,0,2),(33393,0,3),(33288,0,4),(33483,0,5),(33762,0,6),(33507,0,7),(33310,0,8),(33516,0,9),(33433,0,10),(33514,0,11),(33377,0,12),(16769,1,1),(33429,1,2),(33424,1,3),(32857,1,4),(33468,1,5),(33433,1,6),(33382,1,7),(33417,1,8),(33363,1,9),(33350,1,10),(33381,1,11),(33334,1,12),(0x9d459,1,56),(16658,2,2),(33347,2,3),(33244,2,4),(33333,2,5),(33244,2,6),(33313,2,7),(33307,2,8),(33289,2,9),(33295,2,10),(33264,2,11),(33315,2,12),(16650,3,3),(33291,3,4),(33312,3,5),(33235,3,6),(33276,3,7),(33312,3,8),(33256,3,9),(33284,3,10),(33267,3,11),(33264,3,12),(0xa06a8,3,13),(39339,3,38),(0xe551c,3,47),(0x52154,3,48),(0x1d071b,3,57),(16870,4,4),(33115,4,5),(33244,4,6),(33403,4,7),(33349,4,8),(33489,4,9),(33451,4,10),(33420,4,11),(33611,4,12),(16881,5,5),(33891,5,6),(33256,5,7),(33098,5,8),(33150,5,9),(33060,5,10),(33265,5,11),(32722,5,12),(17087,6,6),(33193,6,7),(32930,6,8),(33042,6,9),(32889,6,10),(33176,6,11),(32407,6,12),(0x1d9909,6,47),(16616,7,7),(33296,7,8),(33230,7,9),(33254,7,10),(33227,7,11),(33262,7,12),(16712,8,8),(33344,8,9),(33397,8,10),(33282,8,11),(33566,8,12),(16617,9,9),(33273,9,10),(33220,9,11),(33370,9,12),(16681,10,10),(33255,10,11),(33496,10,12),(16613,11,11),(33245,11,12),(16963,12,12),(39615,12,43),(0x180860,12,47),(0xa9e58,12,54),(0xa75f0,13,51),(20398,14,25),(1940,14,43),(0x2ce42,14,50),(0x45547,14,57),(0x431ea,15,51),(44840,15,57),(0x67912,16,51),(0x740a5,20,49),(0x212ea,20,56),(0x35445,21,47),(0x12e475,24,36),(59017,25,49),(0x4c1ad,25,52),(0x63988,25,56),(0x1b949,28,57),(91353,29,49),(0x19aa1,30,51),(0x1334de,31,36),(0x69f32,31,50),(0x25c07,31,51),(65996,31,55),(0x7e8db,32,45),(0x70023,32,51),(0x2d8e3,32,57),(10715,33,50),(63362,33,51),(36950,34,56),(5632,35,43),(0xb89d3,35,48),(0x2ebe3e,35,57),(0x8ddf2,36,36),(0x1e46d,36,45),(0x167a80,36,47),(0x239135,36,50),(0x1ce1f,36,51),(0x1e4544,36,52),(886,38,43),(92530,39,45),(490,40,43),(27183,40,57),(877,43,43),(15229,43,48),(43500,43,49),(35749,43,53),(7359,43,57),(95511,44,56),(0xd2157,45,46),(0xc3846,45,52),(0x59ea9,47,47),(0x5185d,47,49),(0x68d9f,47,50),(0x2ce6c4,47,51),(0xec21b,47,55),(0xcd7a4,48,50),(0x7a3a5,48,51),(0x18ef4,49,52),(0x82d86,49,56),(0xfa247,50,50),(0xceb24,50,56),(0x2b66cf,51,56),(0x4ec27,52,57),(0x2a92d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48609,![0,1,-1,0,-1,1,2,-4,2,3,3,-4,1]),(954,![7,3,-1,0,-10,27,40,-1,-14,-7,-13,-1,-34]),(98606,![1,-2,-4,0,2,4,-2,-1,-1,-2,1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t4868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4868

namespace W113Vega13.C08.N4870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x16f766bf7cef0de089c02ac,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x80683930fb22104140df0aa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x45cfd6646a484228ce244fa,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13601320130060137020304]⟩,⟨2,0x486fbb8fa33649cb2ac6da6,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370135013206]⟩,⟨2,0x5df4a92d7f3a97fcc7320e8,0x1002100111100,[.raw 2 0x1fdf55f 23 0x53a0a380a330a32052f021d061802140a031413013702]⟩,⟨2,0x3fffdb127d825a910944512,0x1001010110002,[.raw 2 0x1f775ff 18 0x13a02070401330132012f0224020602030c]⟩,⟨2,0x11b45353a6b72149bed43f2,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13a02070401330206020106]⟩,⟨2,0x3d8ece3adff609edd858af4,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13a02070206060133020104]⟩,⟨2,0x30ea400f4698c3e70c94efc,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013602]⟩,⟨2,0x61a7d307eba61e353d54bf8,0x1101001010012,[.raw 2 0x177ddf7 25 0x13202053914352333142f012b081f021e06190a1702162d15]⟩,⟨2,0x157f1595bb14b876bdd7072,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x53f62d61ea87eb9be8eb68e,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x27d8b2978ba79b8aa68fc38,0x1101001210001,[.raw 2 0x177ddfd 31 0x193a193919383c320a310f30192d02286423041f061902120c0e691b012702]⟩,⟨2,0x7b2ec8ed0998761f19501c6,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x7d5f2b16aee867bf7eaceda,0x112011000011,[.raw 2 0x35f5ff5 23 0x13702053a0a380a330a32052f021d061802140a031413]⟩,⟨2,0xcb193ba888bbe64f504130,0x110101001112,[.raw 2 0x35ddf57 18 0x1330132012f0224020602030c013a020704]⟩,⟨2,0x275a27966ac22952ab21f50,0x110110200110,[.raw 2 0x35d7fd7 31 0xa3905370530052f0a24021e021902180210020d0a010f17013a0206020306]⟩,⟨2,0xcd419f21715cb3a77b7cbe,0x110110201110,[.raw 2 0x35d7f57 30 0x46374630192f012b2d271e1e0a1d0a1c0a1a0a183a1001d717013a020604]⟩,⟨2,0x508420049e6b06a6317522,0x111010000211,[.raw 2 0x3577ff5 26 0x4b37193332324b307d2f012b01280a181410140e019615013802]⟩,⟨2,0x16b031b05cfa1a2427ff3ec,0x1000101111200,[.raw 2 0x1fdd57f 26 0x138024b37193332324b307d2f012b01280a181410140e019615]⟩,⟨2,0x1a4e5c9a84cca7d9ca53a46,0x1001210101110,[.raw 2 0x1f77757 10 0x1310201040134022404]⟩,⟨2,0x2b269a8768fd03ce3ca2a20,0x1010210100100,[.raw 2 0x1df77df 10 0x13602012d0203020106]⟩,⟨2,0xa7dedaa70853830ba4c37c,0x10110101102,[.raw 2 0x3dd775f 25 0x53914352333142f012b081f021e06190a1702162d15013202]⟩,⟨2,0x2779e9aae9caf50701141f8,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xdd0b89695e11a3d9da36c6,0x12110101100,[.raw 2 0x3dd775f 10 0x135012f012c06013202]⟩,⟨2,0x3b73fadb63cd4bfc8401cba,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13a02022901260a210a1f421e0a1a0a160a1101a511]⟩,⟨2,0x4f1e2bbc376f08be21e9c94,0x1001000111002,[.raw 2 0x1f7f57f 30 0x13a020304193801e13601e1320b2b0129641f641e6e1b0a100a0e048d15]⟩,⟨2,0x1e7672b0dd67af056fbf1aa,0x1001010101112,[.raw 2 0x1f77757 18 0x1320131012f0224022302030c0134022404]⟩,⟨2,0x51d5792c1142517adee4,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020104]⟩,⟨2,0xb88a1faf62a831d2833274,0x110111201110,[.raw 2 0x35d5f57 22 0x22901260a210a1f421e0a1a0a160a1101a511013a02]⟩,⟨2,0x1ab8d48cbe1cdb8048215d0,0x110110001112,[.raw 2 0x35d7f57 37 0x1933193202932f01fa2d0b2b012801821f0a1d0a1a0a1801dc1003f40304bf19013a020604]⟩,⟨2,0x497624417656eb620a1c30,0x110111000112,[.raw 2 0x35d5fd7 30 0x193801e13601e1320b2b0129641f641e6e1b0a100a0e048d15013a020304]⟩,⟨2,0x37377f22e030d694f0a582,0x110111001112,[.raw 2 0x35d5f57 20 0x22901260a214c1f0a1a0a160a1101a50f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4870.length) := [(0xdd7cdfe655c46cf7da55c24,3,38),(0x1a014da3b35afc19684f04,3,40),(0x5c1021649e7d1a84135617a,3,43),(0x61e3a682efc771119e4f12c,13,14),(0x241e866ed5b841deafe5a2,13,40),(0xe52f38266b5b96ce2a63a,14,47),(0xa6fb92adc62042bb7fc4f3a,15,51),(0x8d8d893c94e9e542d811368,16,16),(0xf975f79dd829e9f3396a8e,16,43),(0xaa83f59aab7f8305ca601ac,16,50),(0x166a4cba8b65306d74bf91a6,17,56),(0x693f660acdc189576b7d498,18,56),(0x79011cea38d3b27c650ea84,20,20),(0x1a1ab3e17d9d81b7dcfbf978,20,49),(0x47840afa14437fbd9ab2232,20,56),(0x215febeffa21a0cc11133e8,22,36),(0x1b01ee608e719dd82e4aa776,23,47),(0x2718ff0394e5103ef21e4936,24,56),(0xfa4886c48860935b72237a2,24,58),(0xf3c4450a9d310054ae8500,25,25),(0x79482405fd058bc9826ac,25,38),(0x1c89f1a51d0a7f66f43cd9e6,25,44),(0x1d8031b05511f7a8b9c5494c,25,58),(0x98b0e849614e5cf3c8a6434,26,56),(0x5f8bf9b74d795464ea9ac20,28,36),(0x154d5c0ad8c5daaa02c3c65e,28,56),(0x256074e45fc63fae49bef8c,29,29),(0x173d16bf0d6f324fd619a164,29,45),(0xb3d4764f6bd15362fdd7052,29,55),(0x5d71c76cb1b0dd42d94fcb8,30,44),(0x86d1f59affdda0f67c84d20,30,57),(0x3a9b5192bba0ae243247660,31,33),(0x210d3a8f80a25a429b134a6,31,43),(0x9c6f0590d79b6e71d01ecd8,31,52),(0x9a8e777d499fb86e8b3e648,32,36),(0x2b7e72fde0b45d5636a6880,32,44),(0x16fadd5624c3586b10cee662,32,45),(0x72eea867711709807c49b74,33,50),(0x8dec99d4afa8c6461fbd476,36,38),(0xfd63fb7c49803e6c0d9230,36,42),(0x17e61dddb8c0d57a10c01e8,38,39),(0x61e92a1110c9efc5a381c59,38,55),(0x3f6c3578b4f8c38dc3ce15,38,56),(0x51cc05402109f5dc6e1cbe6,38,58),(0x917535b4535670ac6e7807,39,40),(0x369640cfcf9c74f82bf6bd,40,43),(0xbcec0044710aa1e5da33b,40,53),(0x44f6aaab949df4ec3c75e4,41,57),(0x125df600e04460837f16d9d,41,58),(0x4b71f8bc265035bcc5367ae,42,47),(0xf79801ba06d31ba1c6a5d8,42,50),(0x318dd9464bf7414bab55a87,42,56),(0x204fc44605d2458982db9db,43,49),(0x7421863fbd9be0cc28e97cf,43,50),(0x12b738670c8307c6d6cc798,43,51),(0x3956ea2df482e95f550c25c,43,53),(0x5d07cdef8ecd7528b7f531f,43,58),(0xd9fb6906191fc5985c40cf8,44,44),(0x133f37ec199578fed9de9204,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4870

namespace W113Vega13.C08.N4873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x147f6dcc74dda0f2a74,0x1101001210001,[.raw 2 0x177ddfd 21 0x19391938193732321931012b012832233211012702]⟩,⟨2,0xd6ec4a5c3b4164f118,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0x24e806ef6d5612a0c8e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0xc8efd07902c8137f0e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x7ddaa07592319c6b34,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013602]⟩,⟨2,0x3f5dcdd185ec839f588,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x398134d1b3216e6d66,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x1a9a163431fc5745f22,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x2d6f1f380fa4ef207f0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x1d422609c3bfd38c68c,0x100100111200,[.raw 2 0x37df57f 12 0x1300201380137012f020c08]⟩,⟨2,0x36a015b646f611433a,0x12110100100,[.raw 2 0x3dd77df 12 0x136012f012c060132020304]⟩,⟨2,0xc0ab8c76731f12a37a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x66221d77f7a6e4bc2,0x110211001110,[.raw 2 0x35f5f57 10 0x13a02013c0135012d06]⟩,⟨2,0x38725d08fdb5e6d42a6,0x110011001112,[.raw 2 0x35f5f57 10 0x13b02013c0135012d06]⟩,⟨2,0x107cfca416abcc7213e,0x1001200110001,[.raw 2 0x1f7f5fd 10 0x13c0135012d06013a02]⟩,⟨2,0x5c2c93a0482c92be32,0x1001010211011,[.raw 2 0x1f77d75 35 0x463c4637052c032b041a1c191a18021702141e10020d02980301961901390138013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4873.length) := [(0x52e139954cf4be2d4a8,3,14),(0x1d0216bf0336ecc1eb0,3,15),(0x6803cad7cac0e4ea12c,3,22),(0xcbc32516d2e6273290,3,26),(0x919fd1acca2ee67ef10,3,33),(0x3931cb2e96e631a737e,3,38),(0x62ba54482e04d5c50,3,43),(0x522fd6b8ab740240d48,6,29),(0x2e6409fffed4d2ed76e,12,43),(0x4bfb524433acdf9b30,13,49),(0x7121fb2a5133e721c8,16,50),(0x62e727066c019e5c98,20,49),(0x17366717ed3baa1b194,20,56),(0xac9ac948adf14cba8d4,20,60),(0x45e1a45aa8455ab64fe,21,47),(0x88ce769e816e9c5354,23,47),(0x13c683980041cf04c34,23,52),(0x1a1c02eb844d396cea6,23,60),(0x20307d062198a82f5fe,24,56),(0x2eccdec48862da7a38c,25,36),(0x1c3e3ab79e182adff02,25,39),(0x9c869feca6207bfe0be,25,44),(0xdac9557f9d20b524c6,25,45),(0xc3342a05ecea359676,25,57),(0x10062633309ca801a60,26,56),(0x869eb0937f7ece55e70,29,45),(0x10e75b56f2b9fdffeac,29,51),(0x5b8797ee1abc110651c,29,55),(0x29105427c8c9cd9df98,30,36),(0x618db1a94126d95faa6,30,51),(0x3ad2d4597805c93df90,31,47),(0x717d6e0e5a9e41e77c,31,51),(0x268174b6ccdacb90d8a,32,51),(0x164cee571efc5af899e,33,51),(0x18b2300cc1b0ab7eff2,35,43),(0xa2cc80556371b7dfc6,36,43),(0xb8c9ab51656cac0f99e,36,44),(0xf69a80c9b5bdefe7114,36,57),(0x3f156df616318ce1960,36,60),(0x1dabeaac9b38a0a22711,39,45),(0x704fbae8307fc205dd6,39,55),(0x11d6d9b36b78d21754,40,43),(0x2bfcff7327a322916d,41,56),(0xf74da43537cc280861,42,56),(0x38ea1926bf1e43b8b,43,43),(0xcbff47b968657a63fa,43,48),(0x481e97aa2628a6e22f,43,49),(0x21c938a3a218f1ab711,43,50),(0x54ed8c1dd616ec0dd2,43,59),(0x1308aca0d40aa756b339,44,56),(0x70d3f68d8d1ef25a02,44,57),(0x1e966b0d2fa2b3fec7ef,45,52),(0x1328822099d09cb7018,45,57),(0xd45276a4189b8fff70a,45,60),(0xb0d813496d6e393692,47,49),(0x48cbf2278ccb1a4791e,47,53),(0x1476d0d9637dca5f04ca,47,55),(0x243de54ad75029aaa40,47,56),(0x8422b817b5f6031583a,48,48),(0xd6b73ca565c62199ab2,48,59),(0xa4cd7649ef5397213e2,49,52),(0x3f1b84f3e2151a5e657,49,54),(0x37ed5f1366119b15eff,49,60),(0xc7e65122e7d5d9bcbe7,50,50),(0x3cec770438c1b03c17d,50,57),(0x8c4f8d0e6a0fc58c8e6,50,59),(0x8b08fc3a152dff1dfe9,51,58),(0x327789dab091d9b53f9,52,52),(0x14972d0c626f1d5851,52,53),(0x1246e4f52dabf0bca460,53,53),(0x407f443f0baf19840eb,53,60),(0x171bd7aca68283bbb215,54,60),(0x11e8dcb8c718dcfc0665,55,56),(0x65a29186c8f16ab6013,56,57),(0x5913e351b4a53cdbc6c,56,60),(0x7b50237d117a5122c0b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4873

namespace W113Vega13.C08.N4874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2ac9661c25c7da5fbbba,0x1101001210001,[.raw 2 0x177ddfd 31 0x193c4b39193819347d323231022b0228019623141914120a0e01af19012702]⟩,⟨2,0xbe9685ec936eac364d6,0x10110201110,[.raw 2 0x3dd7f57 31 0x12702193c4b39193819347d323231022b0228019623141914120a0e01af19]⟩,⟨2,0xdd120ec6c21748aaaf0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x5bc004f12a1f8eabdd0a,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x5da21dc561bfd974954,0x10110101102,[.raw 2 0x3dd775f 27 0x53c0a36053528330f2f012b0527081f06190a1704162d17013202]⟩,⟨2,0x568e995f81afecd6af5a,0x100100111200,[.raw 2 0x37df57f 12 0x1300201380137012f020c08]⟩,⟨2,0x85fca956d41d3f04db6c,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x13202643c19397d3701af331931062b01283223141e141932183210029319]⟩,⟨2,0x48fd0e7f2507d92a7c8e,0x1101001010012,[.raw 2 0x177ddf7 27 0x13202053c0a36053528330f2f012b0527081f06190a1704162d17]⟩,⟨2,0xeceebe693c76cf828d0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2370dd79c58e616e60a4,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020104]⟩,⟨2,0x30ab725c668debc51518,0x110100200110,[.raw 2 0x35dffd7 30 0x139020104323c1938193419323231022b0228322328190a160196037d17]⟩,⟨2,0x18961ce092383054c29c,0x12110100100,[.raw 2 0x3dd77df 12 0x136012f012c060132020304]⟩,⟨2,0x1d5264d0828098a0bab4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xc69c744aed89783914a,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x631b542524399ed88bc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x2a68a350ee888d347ca,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13601320130060137020304]⟩,⟨2,0x537016c47b146ccaf194,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0x1be8e4d329728d7d4728,0x1001011211001,[.raw 2 0x1f75d7d 30 0x323c1938193419323231022b0228322328190a160196037d170139020104]⟩,⟨2,0x7a0803eb1d4e69ec798,0x100101110200,[.raw 2 0x37dd5ff 25 0xf3c0f390a380a320f30052f021d08191411012f020c020306]⟩,⟨2,0x2b3a28f7661bac4bf6dc,0x1001010101112,[.raw 2 0x1f77757 18 0x1320131012f0224022302030c0134022404]⟩,⟨2,0x8f4b4eb577a62983ea2,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x259323c52005c356fd62,0x110100000112,[.raw 2 0x35dffd7 34 0x1330132012f022408323c1938193419323231022b0228322328190a160196037d17]⟩,⟨2,0x5ab6368a07f47845020e,0x110100001112,[.raw 2 0x35dff57 48 0x1330132012f022402030a03c23c01af3902c5387d3603c2347d32068731202b1a28012604d82305bc19018c0e0eec1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4874.length) := [(0x49a20685a6688d31c860,3,38),(0x45def6b59e895013800,3,40),(0xaeb4b280c50164f96b10,13,51),(0x113e2a4fa2b182be891c6,14,50),(0x15abcdc1fa4e99c3d5394,15,36),(0x68643dbed97821eb5c80,15,51),(0xc89cc1489c006442e80,16,16),(0x6653702108a52552878,16,43),(0xb0c279c64557607acd34,16,50),(0x11c546c608b046a97850,18,56),(0x2ce92314837b99485b12,19,56),(0xf8d51366f8c9eb05d808,20,51),(0xff14e6f7cd87e418f286,21,47),(0x10b6d3524c79cfc52aa2e,22,56),(0x542fd20f25bbe323d690,23,47),(0xc7ddffc0809aaf412cd4,23,52),(0x1d46b0ba2f79c099c338,25,25),(0x228eed3239693d9aa0988,25,35),(0x2082b57a54b0ea04e6822,25,44),(0x1a10834a1497dc4b3a36,25,45),(0x462d54e06cfe7eca7d3e,25,59),(0x6171a57ab24258e0938c,25,60),(0x42c084fd34eee3df863a,26,60),(0x194a6c21b33685d1d10e2,29,45),(0x13aa181962746139d2162,29,47),(0xa6b4637a61e1cad5cacc,29,56),(0xf1c8d5df64ea06893d0,30,31),(0x1996404c6f47105dd308a,30,57),(0x231322c07f56df86f731e,30,60),(0x30cb84d5ec1887b9554,31,31),(0x9cacf71c5e3f11faf260,31,47),(0x68f55e7b921f6e8815dc,31,50),(0x23c329b8a870362ebab8,31,55),(0x96e225114a63316abb0,31,58),(0x916e5daa87b5c3c9f2d0,31,59),(0x520c4f682d9cf86985b0,32,45),(0x83cdaf7f506938ef569c,32,49),(0x368779eaffd3bada34e,32,57),(0x8935f0223ea12b8aea80,33,50),(0x1f26bb99dab1be5dbe18e,33,51),(0x8fb76a04a3d56b437df4,35,43),(0x158940e722f38fa7d908,36,38),(0x561ffe6e518ecfcd91a4,36,43),(0x1c1e3b6892ce6468e5db,39,57),(0x2ca7da518c4b3e4b604,40,43),(0x96607f125f7f0a13c7e,40,60),(0x4d3cc7a46ad6e5761b6,41,50),(0x41af7b596b92519cdaa,41,57),(0x82970e556d0a55cee0b,42,47),(0x17a565c8cf508f8cd3,42,50),(0x1911c782342ff6952fbc,42,56),(0x177c33851fa4c87a53b,43,43),(0x196e650df086605ebe7,43,48),(0x266ba43c35beae158e29,43,49),(0x514ae6576be8cf2f2c33,43,50),(0x4054dc5de67e394da4a,43,51),(0x98acd92847acdf3bbd5,43,57),(0x5b3399a941f61ad0140b,43,60),(0x1820a5c96ffb6896e67fa,44,56),(0x1f8672ec10ded43e0c033,44,60),(0x23fe4405bedb3cb4d231a,45,52),(0xfd58b3c7e14d23b4a739,45,56),(0x1b2ec9b6962b07c05f322,48,48),(0x1445aabf66c44fb82a2c3,48,59),(0xb07874f21b0a60058f46,48,60),(0xfbab6c8de53627523ec6,49,56),(0xcb17922bf7c6c74aadd6,54,54),(0x10e81f0cf2927c173d6d4,55,55),(0x17617bbaef4cedb7d4e0a,55,60)]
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
theorem conclusion : AffineWireTree.Solves t4874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4874

namespace W113Vega13.C08.N4875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1a0f75dfc5124a4db81a80,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13b0203041e37192f012b02200a1e021b021a0a110c0e3c13]⟩,⟨2,0x33774a3b5b1ff46d64fd68,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13b02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x7506dcfee6defaedb51142,0x1001200110000,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0x33a7312daa44d3227f2e98,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x6743f8aaff8a5b712062a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x177e782cbc9cde940d23e6,0x1002100111100,[.raw 2 0x1fdf55f 25 0xa3b053805330532052f02210418021602110a031415013702]⟩,⟨2,0xa58371d11ab2dc6fa3400,0x100100211100,[.raw 2 0x37dfd5f 20 0x13002013b0137012f02240223020c0206020310]⟩,⟨2,0x166503f6918cfd82dbbbd6,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13b020304492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x1892224b188dae5b9f4094,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x41bff95acb47529d518eb8,0x110100200100,[.raw 2 0x35dffdf 29 0x139020538052c0421061e061a16190417041602140412080d5a034619]⟩,⟨2,0x3544881828434a14238a,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xf4992c8a3c1c59c4468a,0x1100100110200,[.raw 2 0x17df5ff 14 0x1360132013006012f0206020306]⟩,⟨2,0x39cd966084ce84cce65f8,0x1101001210001,[.raw 2 0x177ddfd 19 0x193932321931012b012832233206320f012702]⟩,⟨2,0x19adf42c869efef083f28c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x45de571d307589365092c4,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x1633cd508d1f3d56f1d036,0x1001000110021,[.raw 2 0x1f7f5fd 16 0x13b0132012f0224022302030c013a02]⟩,⟨2,0x11c1349de7699c6c5e5f0c,0x1001200110001,[.raw 2 0x1f7f5fd 19 0x413b022b012a081f081602140a12460f013a02]⟩,⟨2,0x22fc303f389175624f5c4c,0x110101011002,[.raw 2 0x35ddd7f 18 0x134022402030601320131012f022402230a]⟩,⟨2,0x2e346ac971473b37a34c8,0x100200111100,[.raw 2 0x37ff55f 18 0x13002013b0137012f0224020c020602030e]⟩,⟨2,0x1be0fb6464909fbb0f0f76,0x10110200110,[.raw 2 0x3dd7fd7 29 0x13b013a012f022402230a193332321931012b01283223320632033211]⟩,⟨2,0x125dbaa282110303988468,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3cb43a7b7d0b558b81cf44,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013b020304]⟩,⟨2,0x16ca37e7dd653019c8729c,0x110211000111,[.raw 2 0x35f5fd5 13 0x193a012b012a1907013b020304]⟩,⟨2,0xbd61fdee30aea36d2e0f8,0x110211001110,[.raw 2 0x35f5f57 19 0x13a02413b022b012a081f081602140a12460f]⟩,⟨2,0xff40fa5dbc2a3ff563920,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020104]⟩,⟨2,0x1e17e584755ed68cdd43e4,0x1001210100110,[.raw 2 0x1f777d7 22 0x13b013a01320131012f022402230e01340224020306]⟩,⟨2,0x5caafb24f4e5e83d255fa8,0x1001010210011,[.raw 2 0x1f77df5 24 0x1963b019637062b0129461a3c193c1002c50f0133020604]⟩,⟨2,0xb3f5cc5006cab92c19a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4875.length) := [(0x4157d3f4aae859f1575a36,3,38),(0x9988fc28994756dc5c6470,13,14),(0x2cfd121a8c42f72d5b4984,13,31),(0x2d0d3fdf402f42ecc4b7a,13,43),(0x17e1e2c5b351a7db9aa270,13,55),(0x2674d3e86a916dd2b5cba4,14,14),(0x739d8a9e5e01ce0319362,14,43),(0x4e31227969c7f790e82270,16,16),(0x17c67629a9e9c275b48806,16,43),(0x13439c7cee9d39565b7418,17,25),(0x4161ff922da975ca9650cc,17,48),(0x170626d6e699065fcfe360,17,59),(0xdcde6f7e98be120a1b724,18,43),(0xec5deda74020615e3dea,18,50),(0x2b7ea87d59e879dd9c1846,19,48),(0x1181f1fb2f6017298b9458,20,25),(0x26585140c3635938078078,22,22),(0x61ea34259c8a9f40b023e8,22,24),(0x48ec10eda2a6e66f798b0,22,53),(0x16ed22079849ce8c71c694,23,25),(0x417e9eb5e6356e11232788,23,59),(0x558ea70a9625bbd88c1ab4,24,25),(0x33121c6eb7d33aab3d9c6c,25,25),(0x4f62d1bba1f9b41d73c13c,25,28),(0x8ad4b68a4fab296b1f434,26,26),(0x38245e56cc12b9521ca3e,26,43),(0x7d7c54df34ed9231a64f00,26,56),(0x8b2da4a9f36aadb72402,27,43),(0xa9ec34b3253b268217d60,28,43),(0x4932f445b904cf71d8dc18,28,56),(0x3151118005b327963e39a8,29,55),(0x1adca8edada7a326fd3ea8,30,30),(0x1148a24cdea8881c3eb194c,30,31),(0x15e5cae8b43465c36f36f8,30,32),(0x104842076b301ef88b47ec,31,31),(0x13066a7cdab84f741d7ff0,31,43),(0x17e1e2c5b351a7db9aa270,31,55),(0xeebf204ca7b460000a0b4,32,32),(0x60dc9a3b935457f395b686,32,45),(0xdbcc8f5d81e135fb38519c,33,57),(0x1b1e004dd92befd4c408d8,35,38),(0x46d29fb934beffe7dd1fb0,35,42),(0x4a26c290782092a9e7be57,38,51),(0xa812053f497f533d8ff4a,38,56),(0x288abeb0673127b3c829be,38,59),(0x1b7a736a4fe80479d2d86,40,43),(0x459773fbc30d8fc8f9c07,40,47),(0x1548886981519640a33ec5,40,52),(0xa325d9548588fad86d5be,40,56),(0x322fbc0f419096f15222ef,40,58),(0x1a32096add29b241ceac06,40,59),(0x15d09e4707235ea2c02f4b,41,47),(0x5c7d975e0757088f04563,41,51),(0x14987d3cf42b9187fb974f,41,56),(0x2ad3bd2654f50a3af986f,41,59),(0x1267967bdc4e35b408411b,42,47),(0x11b8f79229e324116a270,42,56),(0x6f5211d50244950e7b52e,42,57),(0x1954f6418d2ca7cdc79064,42,58),(0xe058bc28ad4630ba8e510,42,59),(0xd54b266932179e2a6e52,43,43),(0x12602d16034714ee63bf61,43,48),(0x12a2c94261f67dd90a1778,43,55)]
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
theorem conclusion : AffineWireTree.Solves t4875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4875

namespace W113Vega13.C08.N4877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x4bc0c8d5d39cc8749eb3a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0xe15bbaf728ce648a1056,0x100100211100,[.raw 2 0x37dfd5f 18 0x1300201390137012f02240223040c02030e]⟩,⟨2,0x8bf8e5afaf69ddf22c66,0x1100100211100,[.raw 2 0x17dfd5f 20 0x130020c0401390137012f02240223020c02030e]⟩,⟨2,0xfa2cf430de57a8273974,0x1002100111100,[.raw 2 0x1fdf55f 14 0x1390130012f040c02030a013702]⟩,⟨2,0x35894ce95b3149c8dc8,0x1102001010011,[.raw 2 0x17fddf5 31 0x13202193919330f312d2f052c012814270126041f0418041602141e034b1b]⟩,⟨2,0x13b41d4e7d5dcdf24ba72,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x1992b9713a8172e349fa,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x138f37f2e9e0a5f0c6812,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x1ba61ed0178fa71a348c8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xc6d3758244a5c11d89a2,0x2101110000,[.raw 2 0x3fdd5ff 35 0x1390201af3801963301af320b2b01281421501814163214461001be0e07840303f419]⟩,⟨2,0xc5a6f4f7602ffcec754e,0x2101111000,[.raw 2 0x3fdd57f 25 0x13902030419380f330f32022b06180a1404110a101a0e4113]⟩,⟨2,0x25aa4cd05af516a83ee6c,0x1201110000,[.raw 2 0x3f7d5ff 31 0x1390201e138193201fa310b2b01286421641f0a146e100a0e07840c03f417]⟩,⟨2,0x113d90e77a204ba777598,0x1101001210001,[.raw 2 0x177ddfd 23 0x193619334b321931192d012b0128642332064b13012702]⟩,⟨2,0x1b7ddfc46bf22e5bdc274,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x20bb3c4b3518c2788afb6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x578790b20c673456e428,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x184d840a8da6bd5b70e4,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401360132012706]⟩,⟨2,0x362b3782cbf2e62b8a98,0x1101211000,[.raw 2 0x3f5dd7f 33 0x139020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x17c463ca3af370c5ed03a,0x1001210101110,[.raw 2 0x1f77757 12 0x13201310127060134022404]⟩,⟨2,0x9ec5ee5a4f3b764b4ff2,0x112010001111,[.raw 2 0x35f7f55 31 0x69383730372f01260a210a1f0a1a0a160a11160e01dc0301a0170139020c04]⟩,⟨2,0x17ef517e28a5109fb54e2,0x1112010001111,[.raw 2 0x15f7f55 35 0x1af3801963301af320b2b01281421501814163214461001be0e07840303f419013902]⟩,⟨2,0x68e506e6a54e66c86e24,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b384b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0xb9075e7384bc9963c2c6,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x203005aad17f56df120fc,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0xe82aac2bc6c8ddefc7e,0x102100111000,[.raw 2 0x37df57f 18 0x13901380130020c02030a012f020c020606]⟩,⟨2,0x10970b56fb82aa99ee46e,0x110210000111,[.raw 2 0x35f7fd5 29 0x1438143614321430142f012b2824081f0a1b0a1041150139020c020306]⟩,⟨2,0xac6480431ce93294c0ca,0x110210001111,[.raw 2 0x35f7f55 28 0x4b384131032b1e21201f021b0418021602122010019b150139020c04]⟩,⟨2,0x18b4472c76a008cb7c03a,0x1110210000111,[.raw 2 0x15f7fd5 27 0xf38233623321431012b0621081f021d0a10020e28150139020304]⟩,⟨2,0x21be2f3eed9dc2f4245a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xec6b5fea3f518de0eb72,0x1010110200110,[.raw 2 0x1dd7fd7 14 0x1360132012706012d0223020306]⟩,⟨2,0xb16ff4a71db4b0a79654,0x1110100200100,[.raw 2 0x15dffdf 28 0x1360133013206322f052e322c022b161e021a2819021701c8036913]⟩,⟨2,0x1fb028927ade35a5aa,0x110200000111,[.raw 2 0x35fffd5 18 0x1330132012f0224080139020c0207020308]⟩,⟨2,0x1ba1d543979cd2f275ba,0x1011011200011,[.raw 2 0x1d75ff5 18 0x1390137012f02240223040c02030e013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4877.length) := [(0x4c65da51f476f5a7b8f6,1,42),(0x7612ab2576b6e8c609228,3,38),(0x288c5959d2c1ac989484,3,40),(0x509bf4b948d2c13d8afc,3,41),(0x16d10b9273bc43214b568,6,40),(0xa54be1f99d99d64e769c,13,22),(0x23df755b007d727457fe8,13,31),(0x47810fbee2b90b0171d60,13,47),(0x14dd6e8a20b15d283dc56,13,55),(0x2952b3b4b1f3d1ac97a56,13,56),(0x3c7d9069dbfeb6a07f784,14,14),(0x916d692ae5c1bf92f0,14,43),(0x4f13f6e9e54552a5837b4,16,16),(0xaaa84e79416e6717f91c,16,43),(0xd8c6a9ea6305b2ee48736,17,50),(0x5eb16f3c7dc470c409dc,18,43),(0x303f8a239354fb3519efc,20,25),(0xd80469721714f05a4900,22,24),(0x2f0fc4954dca85835786e,22,39),(0x1fa5ee43444a568aa3aa0,24,25),(0xf32a9905b08a5740f9b98,24,35),(0x9cda61449ac0fb3948e74,24,53),(0x56e7108fe5a8dce4ebf4,24,54),(0x402346c70def962168bc,25,26),(0x29365a2835cd7e1fab0a4,25,33),(0x4b4c21650b6ccc4a0acc4,25,47),(0x2cd6278a83f04446e9da0,26,50),(0x2b1d722eb8ca7bf98b68c,29,57),(0x217b41bbd06b527ea0d60,30,31),(0xa2e33929004006629542,30,43),(0x4a4072e47ca4d5d91e7dc,30,48),(0x179b51cfced3ca92bcdbc,31,32),(0x253425bbc4ee84bd947e8,31,33),(0x24bd739c01c08198e7e,32,42),(0x172979502143ba0dcc912,32,49),(0x174460fbada648afa80ff8,32,51),(0x74f0a4a55bc71f3bbfe14,32,56),(0xb3c2b0d663dcff181102,35,43),(0x15b16386be0b0371ed15e,36,38),(0x1cc9fe5607f2cfbb1728,36,42),(0x5aca42f75117da0b4120,36,43),(0xa8a76aff89bca388737d,38,50),(0x5e969efdc3a10a97c493,38,53),(0x19132830487161a1e8837,38,57),(0x7422431b452a0cdc358c,39,42),(0x236f2297bed114e13d1b,40,43),(0x9c279e774b0d6b688f3d,40,47),(0xacbdb613e1f8b35bcbe8,40,50),(0x5a2ce84b70f2274efa8,41,47),(0x248a8bfcd9086b95b2b,42,43),(0xf284f6540a31cae87c2,43,43),(0x195149827cc7172249a3,43,48),(0x29cd04979f2ea2f716201,43,50),(0x121016243a1cbcb78d3fc,43,51),(0x56b2ab69ef61593050fc,43,54),(0x3d9137c5ed8a0b17fb511,48,48),(0x1ff41bbb60c4c01d45243f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4877

namespace W113Vega13.C08.N4879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc9d292791cad69380,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x1008cc84651de2662,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020135012f012c06]⟩,⟨2,0x28eacd306ca5ce590,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x13202193a323819364b331931032b01280226281e0a18019615]⟩,⟨2,0x5ef6cc3bb289ba8b2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x96e94d3d202af4614,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xcf92c781026dd187e,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x174dc5a5be78e3f42,0x110101011002,[.raw 2 0x35ddd7f 39 0x13402240203064b3a193601a533018c327831323001912f012b5a2456191e150a14021301f51b]⟩,⟨2,0x1e39db115a64993b0,0x1001010101112,[.raw 2 0x1f77757 25 0x53a0a3305320a31052f0221061902160a030f130134022404]⟩,⟨2,0x14af0f392db1a0a56,0x1101001210001,[.raw 2 0x177ddfd 23 0x53a0f360a340f320a2d28230219061202112313012702]⟩,⟨2,0x28b20d3625bde49fc,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x280d4351ec86b8118,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0xa3d3e721f6bfbf73e,0x1001210101110,[.raw 2 0x1f77757 10 0x1310201040134022404]⟩,⟨2,0x6c7220bf974727ae,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xacc8533bd565f6d8a,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370135013206]⟩,⟨2,0x75ab70a6ecfcff8bc,0x200101111100,[.raw 2 0x3fdd55f 12 0x13002060401380135013206]⟩,⟨2,0x165c4212e7243e0c6,0x1200101111100,[.raw 2 0x1fdd55f 19 0x53a053505320a240420021904110f0f013802]⟩,⟨2,0x18850206846dadf60,0x1001011111002,[.raw 2 0x1f7557f 34 0x193a193532341931012b012632231e19141732060196037d1701330132012f022408]⟩,⟨2,0xb231da41b243166c,0x1211010000011,[.raw 2 0x1d77ff5 12 0x13801350132060130020604]⟩,⟨2,0x6279badadceef755c,0x1001011210001,[.raw 2 0x1f75dfd 21 0x53a05360a3405310220061902170f0f0133020104]⟩,⟨2,0x3bb2c9a5808aef6e2,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020104]⟩,⟨2,0x2f1b2a085c687e414,0x10110101102,[.raw 2 0x3dd775f 25 0x5360f352833142f012b081f021e06190a1702162d15013202]⟩,⟨2,0xcb50567715cdc004,0x100100111200,[.raw 2 0x37df57f 12 0x1300201350132012f020608]⟩,⟨2,0x29b146ea9a784a3f2,0x110100000112,[.raw 2 0x35dffd7 34 0x1330132012f022408193a193532341931012b012632231e19141732060196037d17]⟩,⟨2,0x8de28d9642f39f2a2,0x110100001112,[.raw 2 0x35dff57 27 0x1330132012f022402030a053a05360a3405310220061902170f0f]⟩,⟨2,0x3cb548e5882b8e764,0x210010001111,[.raw 2 0x3df7f55 14 0x13a013401270601360132012c06]⟩,⟨2,0x509224239b1188b72,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13a0136012e06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4879.length) := [(0xe20ad9c3a4f4d9408,3,38),(0x5a36bec6a4755dfcc,3,40),(0x182ecd7bb73f61b30,3,43),(0xa295dd7c94ecd131c,6,13),(0xa7e6bf85412a8fc34,6,27),(0x22eeeb73403f44218c,6,29),(0x375f62192b02dac160,6,30),(0x49d69f0cc902603a0,6,41),(0xad1f58649dbd849ce,6,43),(0x3eb0ae4ca22505498c,6,56),(0xbfcd952808a6cf702,13,47),(0x14333f74e383adde66,13,51),(0x1153abd3e10c557e46,13,58),(0x31e4851b8aa4ad314,15,58),(0x2e5a11e3cf59b5ccb8,16,58),(0xe1d38c293fd3a00fe,17,39),(0x1b80c6f96555758138,17,50),(0x32042ec7969400db4,20,20),(0xfce5867ab25c75826,20,47),(0xf07cbe81275b4d050,20,49),(0x2162659b1ee955122,20,53),(0x543e141ec5e95590a,20,54),(0xce575b6560580a88,22,53),(0x37d70eee37089218,23,47),(0x3677a84893983141e,23,52),(0x14d189b90c66f1dc40,24,25),(0x1a9b683eb5a758539a,24,50),(0x38abf697f9563970f2,24,51),(0xa2ee06a6fbc5a4f38,25,25),(0x149edea2576b987514,25,32),(0x36a3cd48946d3a4d40,25,35),(0xd86449ce64c693d0,25,38),(0xe68802822fdf1b4e,25,43),(0x771b9931b2b3dcac8,25,47),(0x1d088652fdaec210d2,25,48),(0x275351c6a7bc393b9e,25,52),(0x11de5069ce0130ecbe,25,58),(0x14da629aa94d541f18,27,50),(0x1a926f0da951a5932,29,45),(0x741e2b613c277d12c,30,30),(0xc54fb57266fd1026a,30,58),(0x151239a997845cb130,31,47),(0x1963cf69c11c419310,31,52),(0x149205afc745fd80a0,32,36),(0x3e335f9348e667f122,32,45),(0x812e2d7f5e4e42e77c,32,51),(0x2443317eaa9b833d0a,32,58),(0x16d4066e17e75a1e6,33,58),(0x2a35d31b9956926d8,36,42),(0x47a3792b76284800c,36,43),(0x5774e882cea3fc0eaa,36,51),(0x389580622304522a6,36,52),(0x20674962e2b306bc28,36,56),(0x60f2e6f9764ba9d391,39,49),(0x597a2e2ff84c33d41d,39,51),(0x67e2907d29a31039,40,43),(0x11ff1c7ff8c2b1fe,40,52),(0x12b59383c372e5848,43,45),(0x70bf0918032db21a2,43,51),(0x2dfea5f3dde09a996,43,52),(0x5696c466434b8b03c,43,58),(0x1de74bbd99bf9a0f80,45,46),(0xec47cee4ee13c3273,52,55),(0x4284849cc6225cd101,53,53),(0x117cdebf917249f275,55,55),(0x2636adda3c81dd5b10,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4879

namespace W113Vega13.C08.N4881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,33852,0x1201001010011,[.raw 2 0x1f7ddf5 30 0x1320201963b1938193601963332311930012b052a0126461e281802de17]⟩,⟨2,23357,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,86489,0x1102001010011,[.raw 2 0x17fddf5 27 0x132020a3b0f3a053319310f2f052c0220021f021e021602142317]⟩,⟨2,71952,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,60014,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,34178,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0x31869,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,47279,0x1001011210001,[.raw 2 0x1f75dfd 36 0x4b3b5f364b341932018731142d032b502358190e120611060e028e0602981b0133020104]⟩,⟨2,30616,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,10978,0x12110101100,[.raw 2 0x3dd775f 27 0xa3b0f3a053319310f2f052c0220021f021e021602142317013202]⟩,⟨2,0x21ba9,0x1001011111002,[.raw 2 0x1f7557f 41 0x7d3b7d3401fa31062b012602ac236e1946170a0e01fa0c03f40604d80304bf1901330132012f022408]⟩,⟨2,72804,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,40978,0x110100000112,[.raw 2 0x35dffd7 41 0x1330132012f0224087d3b7d3401fa31062b012602ac236e1946170a0e01fa0c03f40604d80304bf19]⟩,⟨2,0x1e8ac,0x110100001112,[.raw 2 0x35dff57 42 0x1330132012f022402030a4b3b5f364b341932018731142d032b502358190e120611060e028e0602981b]⟩,⟨2,21394,0x1001010100112,[.raw 2 0x1f777d7 18 0x1320131012f022402230a01340224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4881.length) := [(7548,0,0),(13353,0,1),(13528,0,2),(14366,0,3),(14741,0,4),(13363,0,5),(14023,0,6),(15019,0,7),(14264,0,8),(13708,0,9),(14712,0,10),(14759,0,11),(13777,0,12),(7845,1,1),(15407,1,2),(14283,1,3),(13362,1,4),(15082,1,5),(14504,1,6),(13548,1,7),(14045,1,8),(15307,1,9),(14187,1,10),(13986,1,11),(14748,1,12),(0x20eca1,1,49),(0x2a9e40,1,51),(7687,2,2),(14309,2,3),(13562,2,4),(14773,2,5),(14419,2,6),(13658,2,7),(14456,2,8),(15100,2,9),(14041,2,10),(13998,2,11),(14736,2,12),(7143,3,3),(14341,3,4),(14280,3,5),(14270,3,6),(14308,3,7),(14302,3,8),(14271,3,9),(14310,3,10),(14259,3,11),(14286,3,12),(0x5ad0a,3,14),(0x144f68,3,24),(0x52c9f,3,32),(0x1ea3a,3,52),(0xbd174,3,53),(0x1a976a,3,54),(0x5a329d,3,59),(7531,4,4),(14077,4,5),(14250,4,6),(14574,4,7),(14658,4,8),(13542,4,9),(14046,4,10),(14431,4,11),(14138,4,12),(7931,5,5),(14694,5,6),(13517,5,7),(14009,5,8),(14703,5,9),(13840,5,10),(13761,5,11),(14853,5,12),(8028,6,6),(13658,6,7),(14622,6,8),(14684,6,9),(14515,6,10),(13790,6,11),(13204,6,12),(0x118490,6,35),(0x14ee9a,6,39),(63941,6,43),(0x92856,6,47),(0x50ec27,6,51),(0x169447,6,56),(0x360e8,6,58),(0xbfd4a,6,59),(7571,7,7),(13951,7,8),(13823,7,9),(14794,7,10),(14733,7,11),(14132,7,12),(7718,8,8),(14069,8,9),(13676,8,10),(14195,8,11),(14330,8,12),(7563,9,9),(14448,9,10),(14039,9,11),(14266,9,12),(7570,10,10),(14423,10,11),(13590,10,12),(7269,11,11),(14351,11,12),(7806,12,12),(37215,12,43),(0x18ddf,14,36),(0x2a7ff,24,25),(0x58663,24,35),(0xd8149,24,51),(18108,25,32),(8952,25,43),(0x1b465,25,52),(0x9751d,25,59),(0x19878,26,50),(0x4aa5e,27,50),(0x96781,28,50),(0x228d5,31,36),(0x5a13b,31,47),(0x72560,31,50),(0x16b187,32,36),(0x24400,32,45),(0x856f9,32,49),(0xd0cf3,32,50),(0x9ee44,32,51),(0x187a1,32,56),(0x7026d,33,51),(18066,35,43),(0x3968d,35,58),(0xc9ad4,36,47),(0xc4b8b,36,52),(0x79e31,36,54),(0x1cb30c,36,59),(18332,38,47),(0x4ac4b,39,49),(0x61196,39,51),(1912,43,49),(59990,43,52),(15964,43,53),(23849,43,54),(0x10e10e,45,54),(0x1577ad,45,59),(0x567b0,47,50),(0x14cc23,47,51),(0x20cd5,47,52),(0x20f41,47,53),(0x103b83,47,54),(0x1cd32,47,55),(0x9042b,47,59),(0x1fa37,49,54),(0x153a4a,49,58),(0x1cfcc,49,59),(24659,51,53),(0xdebc0,51,54),(0x3edac,51,58),(0x28b450,51,59),(0x131283,53,53),(0xd2440,54,56),(0x37b99,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46945,![1,-1,-2,0,0,0,-1,-3,2,2,4,-3,3]),(2704,![4,7,22,0,-12,-40,-5,-1,33,9,-5,8,-2]),(5284,![2,-1,-2,0,-1,-2,40,-7,3,8,14,-8,-34]),(101,![32,-40,-33,0,23,-32,-11,28,1,-27,11,14,-15]),(1172,![9,18,5,0,-27,-15,-16,19,-40,19,34,9,-9])]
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
theorem conclusion : AffineWireTree.Solves t4881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4881

namespace W113Vega13.C08.N4885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1599fd6fc3b01829c8ced6,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201370135013006]⟩,⟨2,0x37fc121dad565c240da00c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x53e2437679937c76b71126,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205360f352833142f012b081f021e06190a1702162d15]⟩,⟨2,0x3e5c8b0881ebd20bf0ba52,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020306013702]⟩,⟨2,0xaf1333aaa53e3adf5755fe,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370135013206]⟩,⟨2,0x165f2476aa229defd6c498,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132013006013702]⟩,⟨2,0x28aade503d098a5d6d170,0x1102000011011,[.raw 2 0x17ffd75 27 0x13c02053e053d0f3a0a370f361431142f0a2d0420061e28062817]⟩,⟨2,0x16d7073a9b0f92cef367c8,0x2101000011011,[.raw 2 0x377fd75 8 0x13c020136020604]⟩,⟨2,0x1ca8a27bbcaabc8a3620c,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013602]⟩,⟨2,0x33680ae5e234220e1c28e6,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d0224040137020304]⟩,⟨2,0x2d4071ffb9248c5dfcc454,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0xe5e14d6497344ecd99f6be,0x1001010210001,[.raw 2 0x1f77dfd 20 0x13e013d0138022402030a013301320127020608]⟩,⟨2,0x1149333e88cdf963778b2a,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401350132012f06]⟩,⟨2,0x212d99a140e893060622fc,0x1101000210001,[.raw 2 0x177fdfd 35 0x1913e0f3d283c143964383c36143341320531693001280412081001a01b0127020604]⟩,⟨2,0x65e5fa4e357c8460b6e1e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x87b795891ee03535f2e7fe,0x110201010001,[.raw 2 0x35fddfd 29 0x1340224040f3c0f3b05380f310a27041f021e04190618021402102817]⟩,⟨2,0x1c71c4ba37e76bba730926,0x1110010001112,[.raw 2 0x15f7f57 10 0x13902013e012d012706]⟩,⟨2,0x342da0d6bc62ca4850bf82,0x112010000011,[.raw 2 0x35f7ff5 13 0x13802193b012b012632031909]⟩,⟨2,0x28ef14b228f7d3c6621a52,0x112011000011,[.raw 2 0x35f5ff5 27 0x13702233c283b053a19350f340a33052f012b0820141814034617]⟩,⟨2,0x249240c18a4842a6522aac,0x110110201110,[.raw 2 0x35d7f57 28 0x7d387d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117013e02]⟩,⟨2,0x4e42a468bd1db6da03f2e,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d013201270601340224020306]⟩,⟨2,0x42893c0b481549847a3a8a,0x1001210100110,[.raw 2 0x1f777d7 31 0xf3d053c193b1438053105271e24021f021904180210231701340224020306]⟩,⟨2,0x8f6fcbea83f7b4d89ac4c,0x101201010011,[.raw 2 0x377ddf5 10 0x132012d012706013502]⟩,⟨2,0x1fa11a97fab826b13c6268,0x110100000211,[.raw 2 0x35dfff5 16 0x1330132012f022408013d0206020306]⟩,⟨2,0x139d6fb3474eb6c0403ffe,0x110100000112,[.raw 2 0x35dffd7 16 0x1330132012f022408013e0207020306]⟩,⟨2,0xedf1e254ccebd3f2065a4,0x110100001112,[.raw 2 0x35dff57 16 0x1330132012f022402030a013e020704]⟩,⟨2,0x29954d1564de677bad22c2,0x110101001112,[.raw 2 0x35ddf57 24 0x1330132012f0224020602030c013e013d0138022402030a]⟩,⟨2,0xda9f4eabe1aa84da35c7c,0x10110201110,[.raw 2 0x3dd7f57 36 0x1270203db3e0196370196364b3304a6324b31039030022a0d280390231e1f320e06a019]⟩,⟨2,0x43e4babc2d3f4c07664f6,0x1010110200110,[.raw 2 0x1dd7fd7 16 0x1360132012706013e01370130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4885.length) := [(0xdda88c8c61c012091b511a,3,38),(0x29850c92e4da4f72b7f610,3,40),(0x10f791e002d4b84ea5fc78,6,40),(0x31acf99d5854c65754ed46,13,51),(0x9956786f982d8fa08dfd7e,13,60),(0x10f3a3b2b2af409a2243cd8,13,62),(0x375fedae61e60e34fa78bc,14,31),(0x18f72a1a1ed7ae9ed3dd020,14,47),(0xa29c009b264d25e52c1f4c,15,51),(0x3958d24df4a425c49102f0,15,60),(0x17a468f56d96a4b72998d8,16,16),(0x82ebcc34be0ffb5853a75a,16,48),(0x219f2cdde88b17c95544be,16,59),(0x60638a12133b7070284620,17,59),(0x500ba789257a7bf6ac9f88,17,60),(0x23e95963b85a36acbc6a10,19,32),(0x7afa396fb65b87843234a8,19,50),(0x405ad26ef8e2005410aa80,20,24),(0x8c8671fc664095e7d0d266,20,53),(0x156d76fbd9df4475420535c,20,59),(0x2fbe2c864c738b3513d7e4,22,53),(0x159435ac9a5a1ff27e330c,24,24),(0xdf0a1977a08e30657c29a2,24,59),(0xdeaa2cd09b41a5d404b41e,24,62),(0x93a65370dbfa5165734db8,25,35),(0x915f4629693989cc55812,25,44),(0x6832404ba82497ff61cc6,25,48),(0x81167d61df743440c95812,25,49),(0x1d6c93d27c6aa40d40794a,25,51),(0x6227703ed86edc929f1af2,25,61),(0x868b82f628821b6f32814a,25,62),(0xe02f4f9f928b71147781a,26,60),(0x695f1f9b6629fc1620e740,29,52),(0x258d52f45554ffe99048f4,30,32),(0xd506acf9c3adc34c6d3626,30,51),(0x5ad0d74363fd580e87df94,30,62),(0xe9970276310b17660005c,31,43),(0xb9d4ad8c13b9fb8af28732,31,52),(0x153d61dcdad8245c3bfa5a,31,54),(0xc0c4a79eabb98dfc470854,32,36),(0x49dc9d8d000a1a0c813ae0,32,44),(0x9d8a21e4ce9b7749ca467c,32,45),(0xf8a54487818ceb3c8e3532,32,48),(0x6da813c83d5b2efb7b4b8e,33,59),(0xd6abe1e6994adfc858a6fa,36,38),(0x2ee3cca157595222aafb1c,36,42),(0x10a2e67cb88daf94d8481b8,36,43),(0x18073fc7fe00d57ef04aeb,38,51),(0x231f80269b5dc11f05b6e7,38,56),(0x49274f00920179fb714b2,38,60),(0x67a31d236e17e5009d7a82,38,62),(0xaf49f61f1caf9d904414,40,43),(0x304ec17cae1b685dfcc4fb,40,47),(0x74ed9f98434b830efab7a,40,53),(0x1508377d07556cb5c5b386,43,45),(0x3036ebd1ad13c3826c541e,43,49),(0x49d44b8592072706a772cb,43,51),(0x1c1f304fd234b4e0f77972,43,53),(0x3d8789eb311f5ee26ca04c,43,56),(0x582f608ed388da42b261fb,43,60),(0xbc969170ebaa9232be50ff,43,62),(0x271c47ca1bd85e1d185bc4d,57,57),(0x1c2cb64d81179e990ca009,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4885

namespace W113Vega13.C08.N4887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x43f6deca40d702014d2f59c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x6115af5ce9901d64c6e66c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0xcc5830fa429e9c914dafa,0x1002100111100,[.raw 2 0x1fdf55f 27 0x233c283b053a19350f340a33052f012b0820141814034617013702]⟩,⟨2,0x1c6a9d3fe24501a6d8eca4,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13d02240206020308013802]⟩,⟨2,0x6234e8b30e5e859cd468b5e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1d95472b269cfb59b904d0,0x1102000011011,[.raw 2 0x17ffd75 25 0x13c02013d043a043602340531052f032d0223021e0c060a15]⟩,⟨2,0x327709f05c1624521db552e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2018efe3fda4819068c193a,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193b012b01281907013e02]⟩,⟨2,0xe619989a06e58035894e9a,0x1101000021011,[.raw 2 0x177ff75 33 0x13c0201963e01af3d01af3a01af36062b01260a214620501f501901fa0602de17]⟩,⟨2,0x8324b1f755729d8419a4f4,0x1101001021011,[.raw 2 0x177df75 26 0x132020304323e4b3d323a4b36062b192701261e1e0a1d019613]⟩,⟨2,0x164c331e71eb78bc7abaa78,0x110201010001,[.raw 2 0x35fddfd 31 0x1340224040f3e0f3c0f3b1e310a27021f021e021a06190218041402133719]⟩,⟨2,0x2cd2889dc8bfa06cfb6e460,0x110201011001,[.raw 2 0x35fdd7d 41 0x134022402030603a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c184610088119]⟩,⟨2,0x167f1fa7f003492ed5f6cf0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0xae8af84ce48cb3eb7040d2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502012e02]⟩,⟨2,0x4110d5c2e615f0f8d4d3f2,0x210010001111,[.raw 2 0x3df7f55 10 0x13f0201360132012c06]⟩,⟨2,0x2bf1de0d5b86f1b4170e720,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13f0136013206012c02]⟩,⟨2,0x5637ada54985cfcee0d62a2,0x110010001211,[.raw 2 0x35f7f75 11 0x13f02193b012b01261907]⟩,⟨2,0x415b0187790e93af6c88d80,0x110010001112,[.raw 2 0x35f7f57 11 0x13f02193b012b01281907]⟩,⟨2,0x6e47493a97865a43be063a,0x1001010110200,[.raw 2 0x1f775ff 14 0x13d02013f013b0134022402030a]⟩,⟨2,0x39ba7577348ec48b8b7028,0x1001010111200,[.raw 2 0x1f7757f 14 0x13d020304013f013b0134022408]⟩,⟨2,0x27a1e7d5b8be3d39929be32,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d013201270601340224020306]⟩,⟨2,0x5b3aa32cae1310c491b954,0x1001210100110,[.raw 2 0x1f777d7 41 0x3a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c18461008811901340224020306]⟩,⟨2,0x39178bd06a22c79d052fb80,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4ab22131bb984d49a5d76ac,0x1001010210011,[.raw 2 0x1f77df5 35 0x4b3d4b3c0196380c2b0229019622141a01b4191e183c141e133c10058a190133020604]⟩,⟨2,0xa17f26aaafd07a825c6b40,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401360132012706]⟩,⟨2,0x11f267efb76650e43780d18,0x10111201110,[.raw 2 0x3dd5f57 14 0x127020604013c0136012d022308]⟩,⟨2,0xd62afb353ce9c92bab29de,0x12111100100,[.raw 2 0x3dd57df 25 0x13d043a043602340531052f032d0223021e0c060a15013c02]⟩,⟨2,0x95abb7d301635e4351a21e,0x10111100102,[.raw 2 0x3dd57df 27 0x28363233192f0f2d012b02200c1f1019061702155a063717013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4887.length) := [(0x4b30e645c79962ce5e12b5a,3,38),(0x23fff51f48f65c490b80be6,3,40),(0x41258330f1fd14cf81d2fd8,3,41),(0x9d4d4c0811a6b8c2ac2b3bc,6,31),(0x31f44e401c01ffbd6caec08,13,52),(0xc2e517e355de6b66a19c,16,43),(0x491f649208832da6b33752e,16,51),(0x19fc59773e1f9ad341b2108,16,54),(0x745d683e46d65436feabf6c,16,59),(0x61f3033ffced2e8616fb0ca,17,60),(0x4f294fe2045f94371f0beac,18,62),(0x27f5c5a06e73761ee1b6946,20,47),(0xf1aac3390ccb3a4d6a79bcc,20,54),(0x74dbacee7dea1312ba5da46,20,59),(0xbd67b10e32b4f8f0acf6b46,20,60),(0x923a4029f13745b1db08eee,22,53),(0x91913bfaeccf23dc9def71e,22,54),(0x9da9e85f00e7638c647c1c,22,60),(0x4f325473790fdbe01d6ffbc,23,47),(0x9ad5ae7bb993ef99ac678ae,23,58),(0x32384760739b477cb917482,23,62),(0x33e95ce4085093922217b34,24,25),(0x25731aabf2ac182838124aa0,24,35),(0x5ce10ea748e902763e1c1a6,24,60),(0x51da4c321a15d8217ff381a,25,39),(0x750c09e5565e629c155e98,25,43),(0x185f6f95b53bc0aee74b0e,25,47),(0x8d54216006761999c51d544,25,59),(0xd9151a1590950fe6917edf8,30,36),(0x5a2311f091325680feb7fde,30,59),(0x13afbe9f04698b550e4dd302,31,47),(0xbc46fde3cd9721c240c8f0,31,63),(0x9ca67cee336388e4878c8f4,32,45),(0x1cb887427928bd8c667321fc,32,51),(0x4f1a009e21505e6ccefd4a4,33,56),(0x6bc8639bc93c1edc431c102,35,43),(0x498c7f957eab69f0a05edc0,35,48),(0xab1c760e73a7b185a982a0,36,38),(0xa2fb83feb273475d84e572,36,41),(0x33121afc2007fbc765cff88,36,42),(0x909cffdbaba16757cac8450,36,43),(0x29f8d245bbc45f4eca4dfa3,38,53),(0x18f92cb2bda7c0ed02b35d7e,39,49),(0x2ae4176f3c36ec9e8dd7e9,40,43),(0x23c73bad43da53b1a4f87f,40,47),(0xcc1f266c529740fee6cd1,40,53),(0x1782dc1eda58d3f81941e85,41,59),(0xc441f845214152288081d5,42,60),(0x2329ab66ebdbfccf28c2ec3,43,49),(0x34575066fb283897b55c7e7,43,50),(0x2cf55b30c7acc733cbc8def,43,54),(0x1a0cff8653f2f8d960bc7bb,43,56),(0x2fb93a68019935b8a1cd3b,43,57),(0x3179dde5262457777ee0d6e,43,60),(0x359b14fbf4238d4c23e95fa7,45,58),(0x37b0cfdf83e70e662dd444a1,47,55),(0xba6f498b3b373b4dbbb1958,51,62),(0x41b7f8ecf26ef99f6f689a4,53,56),(0x2b32d6e26e144fc66c5636c,54,54),(0x2813c231ea52b44d8e1af8e,56,58),(0xc2228258c9984052d33b483,58,58),(0x2de10972c16477b35474c37e,59,61),(0x880d7b9d846074c4d76314c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4887

namespace W113Vega13.C08.N4888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x90150a11d92dc4c53f618,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x6e27f6427e5e2433d4596,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x52aa0fb668891735c2adc,0x1001101120000,[.raw 2 0x1f5d7ff 25 0x13f02283e0f390f34012b0a230820021f0a1a0419040d2d15]⟩,⟨2,0x94518d2d73cb6463da64,0x1002101111000,[.raw 2 0x1fdd57f 27 0x13f02030423381e30192f0220021d041b041a0216020f0e0e4615]⟩,⟨2,0x39633847434deddefa126,0x100100211100,[.raw 2 0x37dfd5f 18 0x13002013f0137012f02240223020c02030e]⟩,⟨2,0x24efd5a0639438f7aea58,0x1002100111100,[.raw 2 0x1fdf55f 31 0x1e3f323c193b193505331431192f012b022112200e1802160211551b013702]⟩,⟨2,0x7192a8c3cb9e6cfcdfd6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020306013702]⟩,⟨2,0xd97092fe316ffb1298be,0x1001210110000,[.raw 2 0x1f775ff 24 0x13f013d0138022402030a01330132012f0224020602030c]⟩,⟨2,0xa8025b72b570296003f2,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193b012b01281907013e02]⟩,⟨2,0x8b7abca33d8691e7400d0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x547479804e6bcc21abcb0,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c0136012d0223080127020604]⟩,⟨2,0x1c2f5b2db4edf90734cde,0x1101000211001,[.raw 2 0x177fd7d 29 0x193c193319321931012b01283223320f013f013e012f0224022302060c]⟩,⟨2,0xbe974f0f88d4d1dd5ab6,0x1101001210001,[.raw 2 0x177ddfd 23 0x193619334b321931192d012b0128642332064b13012702]⟩,⟨2,0x35302b0df19dd693a2aa2,0x1001010110200,[.raw 2 0x1f775ff 16 0x13d0201330132012f0224020602030c]⟩,⟨2,0xc43a93610b98fbaea810,0x1001010111200,[.raw 2 0x1f7757f 16 0x13d02030401330132012f022402060a]⟩,⟨2,0x6cabb003d824f69007d0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x69415c19fb5afbf6ee98,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x12ce6fd2fc2ce5d80aac2,0x110101010002,[.raw 2 0x35dddff 29 0x1340224041e3c143b0a3932310a2f012b052746230e1f081906164617]⟩,⟨2,0x299c6b5ca571161a94032,0x110201010001,[.raw 2 0x35fddfd 31 0x1340224040f3e0f3c0f3b1e310a27021f021e021a06190218041402133719]⟩,⟨2,0x72f131622b929ca224aa,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d013201270601340224020306]⟩,⟨2,0x1e2e6fb2d4adaec9d5ca,0x1001010121110,[.raw 2 0x1f77757 14 0x13d013201270203080134022404]⟩,⟨2,0x2ea40d247686327b3e482,0x1110010001211,[.raw 2 0x15f7f75 12 0x13902013f0130012f020608]⟩,⟨2,0x4699dea156cb2253184a,0x1110010001112,[.raw 2 0x15f7f57 29 0x139021e3f053b05371e330f2f0a2d052c012b061f0a19021714032319]⟩,⟨2,0x6aec4b0b9048484346048,0x110010020111,[.raw 2 0x35f7fd5 27 0x193e0f3d053605320f2e022b0a23061e0410060e2315013f020304]⟩,⟨2,0x25f00be7af72696c2d7d4,0x110210000111,[.raw 2 0x35f7fd5 13 0x193e012b012a1907013f020304]⟩,⟨2,0x16f0527f063398cb3898e,0x112010000111,[.raw 2 0x35f7fd5 27 0x23381e30192f0220021d041b041a0216020f0e0e4615013f020304]⟩,⟨2,0xae9bc50a58abf9979ba,0x112010001111,[.raw 2 0x35f7f55 30 0x503c0a383237053305313730552f052c03261e23221f1616019619013f02]⟩,⟨2,0xe0ddbc2b54d598c98a6a,0x12110101100,[.raw 2 0x3dd775f 10 0x135012f012c06013202]⟩,⟨2,0x754492a912ae39cd1c1c,0x1001210100110,[.raw 2 0x1f777d7 41 0x3a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c18461008811901340224020306]⟩,⟨2,0x58309da972216ff39f3a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x40282fe5495c908b95440,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x4dd0ca562ecb2610cd356,0x1001010210011,[.raw 2 0x1f77df5 35 0x4b3d4b3c0196380c2b0229019622141a01b4191e183c141e133c10058a190133020604]⟩,⟨2,0x30b5f8362f78424633460,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x63bd823d0f4aa37a091f2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4888.length) := [(0x2722ce2840eff25a7676a,3,38),(0x65b401d969a38f60ee0b0,3,40),(0x2ffda59618eb78ba1ca34,6,40),(0x85b527a7c0f672b55dcd4,13,31),(0x7bf33ef54f96bf47dca8,13,43),(0x6afc5ae5bc1506d2fb3e,13,52),(0x97a97b645eb1509c59286,13,56),(0x6d1fee0ddf9c3792f41d6,13,60),(0x48be52f88d0ecd846ef38,14,14),(0x135221135fa14f478bc5c,14,43),(0x89bf55e4a51dc8da9ef40,14,56),(0xf6f13779f7793a3fc5542,15,51),(0x80a52671754b0f6443ad4,16,16),(0x2ea9a1fdbfee26f5bc55c,16,43),(0xf5277f60720d62cab6f86,17,60),(0x21a63d28f482528cdb282,18,43),(0x2d21b7fbe0eccdf3aae2e,18,63),(0x1b842062feac6e20eece4,19,59),(0xa2ce4bf0cf77f78ed3dbc,20,25),(0x16a9fc8f0587e57f0b715e,20,53),(0x16a9fc8f0587e57f0b715e,21,47),(0x247c462aebb91309507a8,22,24),(0x3bfa98d7888bd00975e9c,23,25),(0x68986d1bc960f13729c70,24,35),(0xf03b0c35542efa3ab016,25,43),(0x537b1a5d94140c611e580,25,47),(0xf6301f4ed2589f1c28e4e,25,59),(0x560e6b96ea7dbc0715e22,26,60),(0x20c95100f26075b1a2d18,27,35),(0x41ab5af4270d6fbc787a2,28,63),(0x1b71195ef09ef08c7847c,30,30),(0x3328719779a5712bf3730,30,31),(0x1188b5050d7e133e70,30,43),(0x32ba333ff2e6c790bcdf4,31,31),(0xce1f8704dcb682b880e6,31,55),(0x34c96283d9420790f06bc,31,56),(0xac77cfc58f66537c12e6a,32,45),(0x12ad4dcb12370679cc3c82,32,48),(0x55f5b406ac306abe3deda,33,56),(0x110a1bbcc8f83a56949fe,35,38),(0x9e59be0ff80290f5ae14,38,51),(0x53150fa3492f6fc963bb,38,60),(0x18a9cd9888845c7af0729,38,63),(0x342d9e9d012f1ac6cb7e,40,43),(0x246349d178eaa628413a0,40,47),(0x72b2e23c7270ebca976c,40,52),(0x23bfbd294145d776ab6a,40,53),(0x29f53fe073b0d16d7a6fa,40,63),(0xade5c4480ee2b0db891,41,43),(0x190ddadbf29691dd064c,41,51),(0x167a5ccfb9b8123150e20,41,60),(0x27bccdf251514167fe98a,42,62),(0x20c8f80ff6aea4d49a20,43,43),(0x25fd45af8030933890bde,43,48),(0x396badbd8a800842b7b4b,43,50),(0x332b53982ac503b7d97e8,43,56),(0x1bab8abb6220fdb42cb0a4,57,57),(0xaf0af2bdc64d66d5724f6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4888

namespace W113Vega13.C08.N4889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd957b6a7df47064a404,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3ad7c11a6e96f9a15c6,0x1102001010011,[.raw 2 0x17fddf5 25 0x132020a3a0a3705350f3305310f2f021e0618021714031e15]⟩,⟨2,0x3e33ae6685d28ef71a44,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x1c3b12fb325a5eb6d74e,0x112011000011,[.raw 2 0x35f5ff5 27 0x13702233c283b053a19350f340a33052f012b0820141814034617]⟩,⟨2,0x33f779d6dca775a6a16,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0x496f48bfe86a64cd37a,0x112010000011,[.raw 2 0x35f7ff5 13 0x13802193b012b012632031909]⟩,⟨2,0x28894d2bdceaca1b47e,0x100101211100,[.raw 2 0x37ddd5f 38 0x13002060402ac3d02f73c4b3b01e13a03c23805a3360229032802ac2301d21901c816088117]⟩,⟨2,0xcdfd3c64521ff188f2,0x1002100111100,[.raw 2 0x1fdf55f 27 0x233c283b053a19350f340a33052f012b0820141814034617013702]⟩,⟨2,0x1c95551d093bdcb7a1f7,0x1001010210011,[.raw 2 0x1f77df5 25 0x193c193819361930012b01290a1a1e190a1464130133020604]⟩,⟨2,0x23c7720abd2ce74c1d3,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x4e4fdf94b682bac1ede,0x112010001011,[.raw 2 0x35f7f75 13 0x138020304193b012b01261907]⟩,⟨2,0xa6bf43be81d7aae1a98,0x1002101111100,[.raw 2 0x1fdd55f 13 0x193b012b012632031909013802]⟩,⟨2,0x8c5895a10fe4b789e73,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c0136012d0223080127020604]⟩,⟨2,0x125127c2ad2d7ee2da5,0x1101001210001,[.raw 2 0x177ddfd 23 0x193619334b321931192d012b0128642332064b13012702]⟩,⟨2,0x2baab69770c4217fa164,0x110201010001,[.raw 2 0x35fddfd 29 0x1340224040f3c0f3b05380f310a27041f021e04190618021402102817]⟩,⟨2,0x610fd8d41ecad60513a,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x641c3b2eaf2d0e5a094,0x110101201100,[.raw 2 0x35ddf5f 25 0x133020604193c193819361930012b01290a1a1e190a146413]⟩,⟨2,0x34bec52228c98b93686,0x110101001012,[.raw 2 0x35ddf77 21 0x13d020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x5bf13983535b6f55c76,0x1120010001111,[.raw 2 0x17f7f55 6 0x13902013a02]⟩,⟨2,0x5a873c1f830e8653d0e,0x10110201110,[.raw 2 0x3dd7f57 23 0x12702193619334b321931192d012b0128642332064b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4889.length) := [(0xf8c3e5d68c49ad7b0,3,40),(0x46d2ca24d7fa14c315b0,6,17),(0xeb347d192ccbc822ad4,6,38),(0xfb18a7e82da6f573c4e,13,56),(0x23a7dccbb412afb1ffdc,13,60),(0x9bcc2b8acf12ed869d0c,13,61),(0x24ee415e9edd1e4b7d80,14,47),(0x1bab9a871b2cb378c808,14,50),(0x110bbb6faea8edad34,16,43),(0x1651fe9a9e5a3b1ea1ec,16,60),(0x309a8749763c632c441a,17,50),(0x1a4c8f98ebf02da5b8e,18,43),(0x17fb27530c1afbc2c234,19,36),(0x557daca0eae473abc0a8,20,49),(0x14c430068f2527605f0,21,43),(0x2e4d25edaa7536e16420,22,36),(0xbce5dc6d84c57e70700,23,24),(0x8be8b969ebd95948808,23,60),(0x4b9460aab16cd9f650e4,24,25),(0x4fce4320d5d208e7133c,24,49),(0x24d51e67ee72ab6b8258,24,53),(0x2595caaf16aaa19d4378,24,60),(0x3b20e2b781d64c639062,24,61),(0x65c537f901467752efc,25,32),(0x2eb29080787b04fbb834,25,33),(0x350982037d1aad01eba0,25,39),(0x4dc89b42c7512a589d0,25,44),(0x28adcb459c8bb77ab284,25,48),(0x31d7d761e6589c0bbc56,25,58),(0x10215ae7fb74d074fb26,25,59),(0x151bb64108e88e27ab1c,26,61),(0xd0cccdbba16fd7266f0,29,61),(0x6035f287bfea91c82ebc,30,61),(0x13ae7d95a7c1a9949f5c,31,47),(0x33e5e49bf680dc297672,31,50),(0x6749e649044c841ff7d8,31,52),(0x68583356be9fa2c259f2,31,54),(0x8464b53421ef860b2e2,31,58),(0x1a533cceb060fdf40bf0,31,60),(0x179ae37cbaf81d4b2ca,32,43),(0x978a63cd6795c9ac94e,32,45),(0x41f22c1d3a07bcd1b3c2,32,48),(0x7c947d9f3eb16e1f833a,32,49),(0x6759bb1cda2e801e275c,32,51),(0x2d4307946a46efb289bc,32,61),(0xedede48a77a08172dc8,33,45),(0xa093657e5da533c73686,33,49),(0x6b107fc0f577ae04ab0,33,54),(0x9590a4ef5684ac222594,33,61),(0xdc474f0184fb1c1d554,35,43),(0x92d53b2f8ac3d259148,38,52),(0x1a09c949d5289333893,38,53),(0x47aacf4176da5c694f0,38,54),(0xaa003fce5b8e02156e5,38,61),(0x2074fad4ec2fe45724b5,39,51),(0x868faa8fb677ec68cd,40,43),(0x1f65ca359356a2abe35,40,47),(0x1b420236826ec99b767,40,60),(0x16ae3ea659468014ff,41,43),(0x3adcca9194351200bf,42,43),(0x731661ddd2746c8ea1,43,43),(0x12382f89181929321790,43,50),(0x35679631206e5ac3b6b,43,51),(0x1d83317169652da1a88,43,54),(0x7e68af22e3c5a51e79b,43,61),(0x1374e90429af726cd4d,45,58),(0x268b1594cba8bdd86fa2,47,61),(0x77098932e864dafd698e,48,48),(0x20fd893b27b6189c8c2b,50,50),(0x1be67e4145f0c9e64a67,54,57),(0x534fff4cecf681d81a22,57,57),(0x207415518ae63cb52f36,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4889

namespace W113Vega13.C08.N4892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2b565e38b4590d59fad98,0x1101002010011,[.raw 2 0x177fdf5 8 0x13202013c020304]⟩,⟨2,0x2c21bdab93cc4a082c1b4,0x1101001010012,[.raw 2 0x177ddf7 25 0x132020a3c0538053614330531012b0527061f061706162315]⟩,⟨2,0x7601881af801b26000a56,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xd11cf29d6c93663e2b34,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13601320130060137020304]⟩,⟨2,0xae7477026724ea75987a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132013006013702]⟩,⟨2,0x697d5bc7adbc453273168,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13e02070401330132012706]⟩,⟨2,0xb8d1d4ff3e5c55966d16,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013602]⟩,⟨2,0x14fa2689729cb059323ac,0x1102001011011,[.raw 2 0x17fdd75 41 0x1320203044b3e0cd93c01963b0baa3a0dbd387d360ca73319310bf52f4b2d312a012609b01824aa1b]⟩,⟨2,0xa8a462798e0842282c2ac,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370135013206]⟩,⟨2,0x648a1c5da91ae012bf94,0x10110101102,[.raw 2 0x3dd775f 25 0xa3c0538053614330531012b0527061f061706162315013202]⟩,⟨2,0x3093d1a595796af502616,0x1001010211011,[.raw 2 0x1f77d75 31 0xa380a32052c012b0a220c19041802160414061046032817013c0133013206]⟩,⟨2,0x51d3236b4d1ae54cbec6,0x1101001210001,[.raw 2 0x177ddfd 31 0x7d3e323d193919384b3301af3219313230012a042864230a0e01e119012702]⟩,⟨2,0xe09463dde03430c37174,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013502]⟩,⟨2,0x10da64ecc6b3b40392888,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013602]⟩,⟨2,0x32d0a4ffb3e548b64d5b8,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13d01350132020308013802]⟩,⟨2,0x3e4e06a38a39b96e6708,0x1001011111002,[.raw 2 0x1f7557f 16 0x13e020702030601330132012f022408]⟩,⟨2,0x8fb9215280631df854568,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,0x182a5b62622759ed2cf3a,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201350132012706]⟩,⟨2,0x1258b6ec9f3ae792d7976,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401360132012706]⟩,⟨2,0x518f5aa7b03afb2f28c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370135013206013002]⟩,⟨2,0x472b5520f9ca006916b32,0x1110010001112,[.raw 2 0x15f7f57 10 0x13902013e012d012706]⟩,⟨2,0x1ddee7ea8bdfc9453b3a,0x1001001211001,[.raw 2 0x1f7dd7d 34 0x13e02030401af3d01963b02c5381930192f062b012a46200a1d0a1901961002f717]⟩,⟨2,0x2674a3605dd0d36527e38,0x1001210101110,[.raw 2 0x1f77757 12 0x13201310127060134022404]⟩,⟨2,0x241ab63c9f7953a0ec1c4,0x110110200110,[.raw 2 0x35d7fd7 34 0x1af3d01963b02c5381930192f062b012a46200a1d0a1901961002f717013e020304]⟩,⟨2,0x28b18576ae8d975199714,0x110100001112,[.raw 2 0x35dff57 16 0x1330132012f022402030a013e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4892.length) := [(0xf05cde1277dfebcee651e,3,38),(0x36211905e40976e180b54,3,40),(0x1b82e7ea1a32ec781c7ec,3,42),(0x2c4df4c80accd1cea8bfc,3,43),(0x12ef785a1fddf52aa0dba,6,43),(0x928ad7bf57890715a3050,13,45),(0x58b7137c9e7bdad509398,13,49),(0x3f87e883368b4eab44d4c,13,59),(0x90493cd55bd7371fd155e,13,62),(0x1252e87756ee2f2c95cb0c,14,47),(0x66dde7959df270e0b19b0,15,36),(0x1354227ac64f6c4ab17ad0,16,48),(0x10c68c982f02e87d3093f8,16,51),(0x13d723bafc6d43e556be2,17,50),(0x60db7774499211eae9dc2,18,50),(0x311ae13a9b51328832d66,20,49),(0x7c2cb99be736ec1171d3a,20,53),(0x1175d89ebd48e18c87d4fe,20,54),(0x12cd0d74cc121e81a75730,20,59),(0x2fcce66f57fc00404ca4,24,57),(0x26d19be724532825a31ca,24,59),(0xa473ac030059b1d0be2aa,24,62),(0x4decbc2d0601fab04e83c,25,45),(0x94d35c6311750e725a152,25,48),(0x22cf302c7f1c390042d4,30,43),(0xfe0ee460e73bfda24d2ae,30,61),(0x398bdcc4fac349c957d54,31,31),(0x279859a2e7d612aa916cc,31,33),(0x3ebb01e45ff75488429e,31,43),(0x359c539dc4cef52703192,31,47),(0x1706259a61e5751580b5c,31,50),(0xe49b4ed028597d6b6d84e,31,52),(0x717b9f9895c291ace72dc,31,60),(0x37228ab9e25d95b646d50,31,61),(0xee4c1f52e9f0b902ffd6e,32,45),(0x20c06d71de056d7ff19dc6,32,51),(0x79bba160e5705a3695466,32,56),(0x92e387472abeeb1ddda04,33,45),(0x5cf01912ae5ee2c8928e8,33,49),(0xdc9e42f9f295ab2a7c2f2,33,50),(0x58e155b957465904d6d8c,33,62),(0x53378fb2b40dac225f6ce,36,38),(0x8eed33f66223291c01f6,36,41),(0x5e906e89a0fec9a05f028,36,43),(0x8e2db0003305cd2d3da0,38,59),(0x21e756e250c9371831181,38,62),(0x2794d821504b6ecf8895c,39,49),(0x2a68463aff9d556ece7c,40,43),(0x1e31090633fb6ab72f0a8,40,47),(0xec282a42d709f742f711,42,50),(0x28e0103ab7a6bbf780d0d,43,49),(0x49fc39f76f06574de6a6e,43,50),(0x392a8b8def33cc36a97d4,43,51),(0x963a213b76b781f61517,43,55),(0x2ff28b3ec38430fba4b45,43,57),(0x5fba94540fedb7820f0fc,43,62),(0x2878ff772ebfd73827e352,45,58),(0xdc4f1bad39971fdf1859b,45,60),(0x19ca37f316c33144b4fe6b,45,61),(0x25ceaa1ff6c573148d56b,48,48),(0x25506e0e768399297dfa6f,51,61),(0x10c4e30baad990c71887c4,55,60),(0x2b0bcce37d300abb1b6bb,55,61),(0x120ce9301402c9b0939711,56,58),(0x9839ef06480a266d6c4e6,57,57),(0x31d9b72c2587bdfd0bdc5c,58,62),(0x4e68988e2b2f8f1a7f3ca3,61,62)]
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
theorem conclusion : AffineWireTree.Solves t4892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4892

namespace W113Vega13.C08.N4894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x53663b90733a6f315a6066344,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x296fe6e651fdcc4669cfe25d4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013702]⟩,⟨2,0x5776277079491d167d77d34,0x1101002011011,[.raw 2 0x177fd75 8 0x132020304013c02]⟩,⟨2,0x4a9cf72060d29c677d7d8c682,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2be9e97854fac26f0ee752f00,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2ecf1f4b77f489572a34872bc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013202]⟩,⟨2,0x1f495eb1b551680712122c2c8,0x10112100100,[.raw 2 0x3dd77df 8 0x13c020132020304]⟩,⟨2,0x304844654392f1f925339ce0,0x10110120100,[.raw 2 0x3dd77df 32 0x1c83e193d7d3a01c83664307d2f082b032628205019140f02de170132020304]⟩,⟨2,0x387e2d1fe70d50f3534d6b832,0x110201010001,[.raw 2 0x35fddfd 35 0x1340224045f3e553b193819326e311930022b041a2219181404120a1001960301cd1b]⟩,⟨2,0xda58222187a01631c8cdc43c,0x110201011001,[.raw 2 0x35fdd7d 41 0x134022402030603a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c184610088119]⟩,⟨2,0x2817718b7aee515b64a871fc,0x110101011002,[.raw 2 0x35ddd7f 31 0x13402240203060a3f193b0a390f38053614310530012b14230619020e2317]⟩,⟨2,0x15a4522f7668b76c030ad6a7e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x772783060cb5d147e1d9bb62,0x1010120101100,[.raw 2 0x1ddf75f 12 0x13502013d01380132020308]⟩,⟨2,0x2e0f24a23d9bd5d776a6ed024,0x110010001211,[.raw 2 0x35f7f75 11 0x13f02193b012b01261907]⟩,⟨2,0x41bef7d3b8c5febfde2d73d38,0x110010001112,[.raw 2 0x35f7f57 11 0x13f02193b012b01281907]⟩,⟨2,0x1a2e1705300fbb83f1ff977c8,0x210010001111,[.raw 2 0x3df7f55 10 0x13f0201360132012c06]⟩,⟨2,0x79e4660590340246f7a5a996,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13f0136013206012c02]⟩,⟨2,0x1f36097f128dceac0a636b24,0x1000121111100,[.raw 2 0x1fdd55f 10 0x13d020c020306013802]⟩,⟨2,0xca3f75b2ff3cc62f5374de22,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1ac26c23c83498f209f179bd6,0x1001210100110,[.raw 2 0x1f777d7 41 0x3a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c18461008811901340224020306]⟩,⟨2,0xbdaff96ada409c39b7f725a4,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193b012b01281907013e02]⟩,⟨2,0x2caf82511519d70039eec26b8,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b384b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x856f7c4ceec5e1f10670160,0x1001010211011,[.raw 2 0x1f77d75 31 0xa380a32052c012b0a220c19041802160414061046032817013c0133013206]⟩,⟨2,0x12c76b388452eba4b3f5a227c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x344661513e335968631a90f0,0x110210001110,[.raw 2 0x35f7f57 11 0x13e02193b012b01281907]⟩,⟨2,0x9527f41e2e973c5842c41136,0x1010110200110,[.raw 2 0x1dd7fd7 14 0x1360132012706012d0223020306]⟩,⟨2,0x365dc957265ec3cffef73de,0x1010110201110,[.raw 2 0x1dd7f57 10 0x127020c04012d022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4894.length) := [(0x7ca6cbbe7c250dab0a6f65e7e,3,38),(0x1e626ea3a23bfbee64f3d11a6,3,40),(0x21371d0a945685f670958cbd0,3,41),(0x11a852869fb687793b3b91a414,6,31),(0x3a70b662f0152ad2a973f4824,13,47),(0x343d9c79181f3782a84737a88,14,52),(0x8d6ff82d5362ddfc1fd0431b8,15,36),(0x3edceeef66c807c96db7c3702,16,51),(0x84162d00df2f759142707a7c0,16,59),(0x5e66254b5c1d0c789cac16fa4,17,50),(0x6b80609d89b7e8c7a8d27be42,18,62),(0x32de944195b07c5af2c96a78c,20,47),(0xc61b0c2b065ce206d1589ba12,20,54),(0x18a670f8040823f4ab7357f6,20,56),(0x3abca992fbb074d8c3d20ce2c,22,53),(0x3ad3c251e9e39af3d1f8b7004,23,47),(0x4a5d8282f650f90177f4ba152,23,58),(0x17f2ac29c560eecd1e25381db8,24,35),(0x1213b0a1e677f864cb3677abc,24,54),(0x933e6b543c197e9bb7e06db20,24,59),(0x2d77eb4ea90c73c12f290fec,25,25),(0x2ff9501c50174c52deb55156a,25,39),(0x36d839cd11f1b8e93f1ab844c,25,44),(0x67ad3971a6714ca36dfd9f5be,25,59),(0xa2a7deea931a6178813356e,25,60),(0x390f845932e8047f3f5ae0b9c,26,36),(0x105d4735af7c8f1775809b912,30,59),(0x863a63680cfc2694b56ba048,30,60),(0xb7a504e2400d30f94770696f4,31,47),(0x5825122f5cbe2e92f30f9bc06,31,60),(0x21f458e3e5748995ffc3a97ec,31,62),(0x7813f9189d6eea1fc1e0904ec,31,63),(0x12cf73bd261eb38c0f61661554,32,36),(0x6d5d41aa37ae485ca8e0f9b58,32,45),(0x597786c033f89a4e6112f9bfa,32,49),(0x14ca913dabecd6717c34939830,32,51),(0x43c701ba2cd05923ea9da0ffa,33,56),(0x5111d70d0cb2842e733946338,35,43),(0x3ea020167ac429336f788d70a,35,48),(0x30e2b9796e20498e1e3f1e3412,35,61),(0x10da61bf2451ba7d4c49d224a,36,41),(0x78694d4c451c9d1cf10fa1d96,36,43),(0x1138510badda497784e8ed00b,38,53),(0x6b9119622685c8e1d52d952,38,59),(0x18e77061f5e0214c1f92329796,39,49),(0x25c46206808725459b1af421,40,43),(0x2005997be0e2a27bc3d24c79,40,60),(0x154e19d3ac270147198d7edc0,41,59),(0x521e14fdf820797c90096de9,42,50),(0x460348b02f3004ec76d08fe,43,43),(0x1c3495366d794e1f9fe1d6212,43,49),(0x313800cce2215f95b81745624,43,50),(0x418253041774c3499446dc71,43,51),(0x18020e70aaebb84018f0f7eb4,43,56),(0x361e9ed54e433b61cf2853d6,43,57),(0x26e4bc05da7a19b51410ea86ce,45,58),(0x13c2580cdb583441d63f1a4d71,47,55),(0x14ec82a91ef92d10bce5cef84,48,48),(0x5aed0d62a9efb26040cc9b68d,48,59),(0x1812cc95f646131526e59ab98a,53,56),(0x64fbe1f29004486b2e4e98d1a,54,54),(0x34aae94d70a683fb356de6ddf,58,58),(0x3c09c772af80d893c319d0a4,58,60),(0x2964b1262574afc46b0ff3d16,59,62),(0xb4b5076cc963ae91d9677ffb2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4894

namespace W113Vega13.C08.N4895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x1758b9dfcaaadc7558bb98,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x18985bf2e82307efef0e50,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0x957522384b0c365440410,0x1002101111000,[.raw 2 0x1fdd57f 27 0x13f02030423381e30192f0220021d041b041a0216020f0e0e4615]⟩,⟨2,0x73d7f3d289a21ab9dbf58,0x1001101120000,[.raw 2 0x1f5d7ff 25 0x13f02283e0f390f34012b0a230820021f0a1a0419040d2d15]⟩,⟨2,0x1f9ed886fb799c96e2ff98,0x100100211100,[.raw 2 0x37dfd5f 18 0x13002013f0137012f02240223020c02030e]⟩,⟨2,0x66b8c88ee5ff8839e2c20,0x1001101121000,[.raw 2 0x1f5d77f 31 0x13f020304463e1e3d053623321e303c2f052b46230c2016100c0e180d7d19]⟩,⟨2,0x12d0994efed365bc5c9878,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3edd9164ee863cac71f78,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x5f4f4eb538b8fbe2a7558,0x1101002010011,[.raw 2 0x177fdf5 8 0x13202013c020304]⟩,⟨2,0x331eac2c68ce7cebab8f0,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13f0130012f020c02030a013702]⟩,⟨2,0x6852a027b6313462baf8,0x1211110000,[.raw 2 0x3f755ff 22 0x13f013d013802030801330132012f0224020c02030c]⟩,⟨2,0x57581e0eac78a16ccf800,0x1001211110000,[.raw 2 0x1f755ff 16 0x13f02070401330132012f022402030a]⟩,⟨2,0x330e4d1e5ac008ed25ba8,0x10110101102,[.raw 2 0x3dd775f 25 0xa3c0538053614330531012b0527061f061706162315013202]⟩,⟨2,0x28d743946c2e34623bdb8,0x1001001110021,[.raw 2 0x1f7d5fd 16 0x13f0132012f0224022302030c013e02]⟩,⟨2,0x8bba4ab0c6dcf400c4ae8,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xb5f00a14ff97be680d1c8,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3122858a1f8173dac26a8,0x12110100100,[.raw 2 0x3dd77df 23 0x53f1e3c193a1e381e331e2f012a161855110132020304]⟩,⟨2,0x48bf09af9540b616f5e48,0x1101001210001,[.raw 2 0x177ddfd 19 0x193c19334b321931012b01283223320f012702]⟩,⟨2,0x2689b0c8d5feed50629a8,0x110101010002,[.raw 2 0x35dddff 29 0x134022404193b14390f3819310530052f012b1e23021f06193c032817]⟩,⟨2,0xe2e9efd467ee66598780,0x110101011002,[.raw 2 0x35ddd7f 18 0x134022402030601320131012f022402230a]⟩,⟨2,0xfe829dbca2ff67d9f2ef8,0x110201010001,[.raw 2 0x35fddfd 35 0x1340224045f3e553b193819326e311930022b041a2219181404120a1001960301cd1b]⟩,⟨2,0x1e16382a784284248ffb70,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xe5fd715861e4b3d340da0,0x110010020111,[.raw 2 0x35f7fd5 31 0x463e1e3d053623321e303c2f052b46230c2016100c0e180d7d19013f020304]⟩,⟨2,0x16b2413405ea5daf3ef680,0x110210000111,[.raw 2 0x35f7fd5 13 0x193e012b012a1907013f020304]⟩,⟨2,0x71d06bccdeb38061d6828,0x112010000111,[.raw 2 0x35f7fd5 27 0x23381e30192f0220021d041b041a0216020f0e0e4615013f020304]⟩,⟨2,0xebfcee29b8c15262a2208,0x1110010001211,[.raw 2 0x15f7f75 19 0x13902013f013d013b01340130012f0203020f]⟩,⟨2,0x9c20548d0d783ece05600,0x1001200110001,[.raw 2 0x1f7f5fd 33 0x3c3f143b2d38193305321931042b1e240616041408120410280c501b013e020604]⟩,⟨2,0x2db79291124353ba28ed0,0x1001200111001,[.raw 2 0x1f7f57d 31 0x143f0a380a330a320a31012b142404160214021228031917013e013c013206]⟩,⟨2,0x40c2dd37422d347e37778,0x1001210100110,[.raw 2 0x1f777d7 41 0x3a93e05d53b03a93801fa367d3201fa317d300c2b022a01aa19018c18461008811901340224020306]⟩,⟨2,0x3c626ee11bcacd4e07ee0,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x1334db4e5732b6fa0dc2b0,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b384b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x172f95298d55d632336f8,0x1001010211011,[.raw 2 0x1f77d75 33 0xa3f0f380532052c012b041a0a19021802160214081046032819013c0133013206]⟩,⟨2,0x60102ad70ce348234fba0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x2af9e644ccbb19fe97f0,0x1011010200011,[.raw 2 0x1d77ff5 20 0x13f0138012f02240223020c02030e0130020604]⟩,⟨2,0x7e7e4b9d50a00d1cbba8,0x1011011200011,[.raw 2 0x1d75ff5 18 0x13f0137012f02240223020c02030e013002]⟩,⟨2,0x55a2517b8561b3fbdd620,0x1012010100110,[.raw 2 0x1df77d7 16 0x13f013e012f0223020c0a012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4895.length) := [(0x126f78b54f72ea9a0aa9c8,3,38),(0x1f6b0466fecc9389569220,3,40),(0x54aec8832f76127b9c018,3,41),(0x1a09d20051c727b5f96870,13,31),(0x1cc0947f4a6356550b46,13,43),(0x84c1ee731b7a402514368,14,14),(0x1c4101d3bafff7ee15c74,14,43),(0x10fb313ea2b90de7cc72a8,14,52),(0x320b94eb3d4fc49f036610,14,56),(0x2098ac718f34804e0848f0,15,51),(0x2cdfc2d75864469656f5f0,16,16),(0xa9ee0204015734e9f29a8,16,43),(0x2e6e92da6f792c6b085ea0,17,50),(0x5b4d8aaf1d973892500ca,18,43),(0x15b62259a057504599c490,18,50),(0x12861a96b68d2c75643230,20,25),(0x1bff43856c552ad64f0c8,20,54),(0x58de2dfc3bb128bf6dbad8,21,47),(0x1c4809a88ceb562f558020,22,54),(0x9623638558399c256f180,23,25),(0x3802f6ca1ffe8e4242a050,24,35),(0xdf1fb8ec090511a7fcf60,24,59),(0x3a1a61ed5ab167bd6ebe8,25,43),(0x2901df949d08d53131cf68,25,47),(0xf72247a52f9d64489df50,25,49),(0x2df4f59ada137043bb0248,25,59),(0x17b476bfe0a32ec4e5d340,29,50),(0x5356aee6994f7f6dceaa8,30,30),(0x1e4bb920b352d8c512c9a0,30,31),(0x29eaa9a45efa1d7ef30b4,30,43),(0x401ffd5e67eba0d34f438,31,43),(0x3990799a0f7ae987956ba8,31,55),(0x1d3cde0c4ab5c287912a60,31,62),(0x5a9a88931d910f990d9ea0,32,45),(0x2f9da80139c807906a76f0,32,48),(0x510d3233d62bc02b34bd20,32,51),(0x29fded2d75c4c833c6f7a0,33,56),(0x13f680b1ebced38324c90,35,38),(0x43a335e44e34861627900,36,38),(0x41f71f962cc7eb93680bc,38,51),(0xe143fb7c708e8ccfe2bf,40,43),(0xc9aa2702b885c9a8697a0,40,47),(0x122752ced7a072c2617ddc,40,63),(0x23499369923f2da667aa,42,43),(0x2593c57a10b4046b6f6a8,42,47),(0x4641d6b83b55f237aa038,42,50),(0xb5e2f260242417f5de3a0,42,62),(0x1551d5da181d3707a8464,42,63),(0xb2011b6c6685f8e1fa88,43,43),(0x104b1b9a539207d990213f,43,50),(0xeb3ba63527c0dca3394f2,43,56),(0x1b8ecacb72595422369b6,43,57),(0xd59600d5ae77a3eb41634,52,52),(0x6af2cf38b0c6300b776f6,53,53),(0x50aeb822013e446cced9ce,57,57),(0x5b5c98f5e640f767d6c5d2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4895

namespace W113Vega13.C08.N4896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1cf6f47ba249c868a3fb18fc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x116e1cbc8a90aa4b1e090b14,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020137020c04]⟩,⟨2,0xcc262f891707f6ebea1957c,0x1002100111100,[.raw 2 0x1fdf55f 19 0x143d143b012b08201018021402112d0f013702]⟩,⟨2,0x27d4a69a314ca6072abb8914,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b384b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x1604e47caad36308d062533c,0x112011000011,[.raw 2 0x35f5ff5 19 0x13702143d143b012b08201018021402112d0f]⟩,⟨2,0x5ac8456a2096c65e468dd5c,0x200101110100,[.raw 2 0x3fdd5df 12 0x13c0132013006013d020704]⟩,⟨2,0x88d51498ada309127306c94,0x200101111100,[.raw 2 0x3fdd55f 17 0x130020604013d0138013601320207020b]⟩,⟨2,0x84817db5ab0545d16f6cfa0,0x1101001210001,[.raw 2 0x177ddfd 19 0x193c19334b321931012b01283223320f012702]⟩,⟨2,0xb0dfa82886e179029eb505c,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x52023c7f846a5af59195ac,0x1200101110100,[.raw 2 0x1fdd5df 14 0x13c01320130020c080138020304]⟩,⟨2,0xcabbd0d475c8f28cd830e54,0x1110010001112,[.raw 2 0x15f7f57 27 0x13902143d1e3c143b053805310a2d192c022b0527041902172817]⟩,⟨2,0x26b8e9e2bb0c572ea9f0f44,0x1002101110100,[.raw 2 0x1fdd5df 13 0x193b012b012619070138020304]⟩,⟨2,0x42408615cfdbeee46f0564c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2425177c3ecf4f550564fc0,0x110110201100,[.raw 2 0x35d7f5f 54 0x4b3c323901af387d353233323101c830012b032803263223141f281e03901b643d5f3b042b022128205219021502140213021101cd15]⟩,⟨2,0x408754d22bd320f0371da84,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193c19334b321931012b01283223320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4896.length) := [(0x20a4140ba0ae3a4029d69d28,3,26),(0x3160345730b03483d64dd8ac,3,38),(0x497e68ef50b0056f69899b4,3,40),(0x52c20d4667ff5e02fb69470,3,41),(0x33798371d7c2ff6e6401dc4,3,42),(0x6988f6515ea0d3373f6449d8,6,24),(0x3c3ef4a210278bdd21b34b0,13,36),(0x26c8fb75901da14869dcd6e,13,43),(0x39c74f7c8c1f3ae0f951948c,13,45),(0x4b9e5326bc105696c6e6b84,13,49),(0xdcec701837a2ab24692b60,13,59),(0x6984f714f0ede17e21644fc4,13,61),(0x3c41a1e01577b0453fa35e,14,43),(0x363363b3afd0e7ddff7ba3b0,14,47),(0x1ccc989cc612329e308da020,14,50),(0x2e9d8ac546f51ba79bf7fd8,15,43),(0x20cc2a7f497adffc21bb2508,15,60),(0x13261ba2662d46c3d1a7498,17,43),(0xd74e77474e259f83af5a7dc,17,50),(0x21280e4bf75a4da66b3edba,18,43),(0x27741d6fa6d62912065634e8,18,50),(0xf9964067f6e08170de615e,19,43),(0x3dc129310a8628ac5e5349c8,20,25),(0x3ceea7996c26f6ea8704b2e0,20,36),(0x382b85f31456e6c7a3c15f2c,20,60),(0x1f95ebcfdee9c804682e0b08,20,61),(0x1c803b1be6ba564a83fb2c6,23,43),(0x132e3f391535db340dca13b0,23,47),(0x21a854b36c3eb18f31031c38,23,50),(0xe5d70d89133bc7e09435b8,24,31),(0x413660a6a884fe3b0ca14450,24,36),(0x52c5abcea02bfb9551bd196,24,43),(0x74c8c7ccd7c193453372c208,24,49),(0x6a8aa9dd3890d296d8452f68,24,59),(0xb1524ce0be77039e0726f1c8,24,61),(0x7c276997c2c169f6fe7f250,25,25),(0x18e35c43fe09c6b109777db8,25,29),(0x12caafc6cce5d19ae2864c28,25,31),(0x2de73bbc4f3a5d6a0486648,25,39),(0x3fa31efecdc45c850af0112,25,43),(0x3801a95b1f1f15ab5d8eae0,25,59),(0x2e3c7eda26d08d82d2cd6098,26,36),(0x27ef696175440cac28fdfda,26,43),(0x1cf59b38413fa64275ca8068,26,59),(0xe65d417ce042239b04296e8,26,60),(0x63b3820cc00be4395ed8f728,27,36),(0x11add21372a3d1f865b80c,29,45),(0x384f1c23176339668bcf0dd4,29,60),(0x426419983c04be0e26c1aa8,31,31),(0x1ed93574e89d6c29a2424b8,31,36),(0x199039e03ef886fc441fa64,31,43),(0x2c79aebe2bf45a02c730f6a4,31,47),(0x121a93dd39ce2215a3f31ef4,31,50),(0x301ae1dc6c13de640cb91f04,32,45),(0x2787eb145f871a9dbb40e5e4,32,48),(0x1d885410d51f67333f3df864,32,60),(0x6752b108e86597dce9558528,33,36),(0x2cd78308b2942a6794d99e58,33,49),(0xa3b62765e2393978039eb58,33,59),(0x94334646ddf3d2ec6874aa9c,33,61),(0xe5d4956b19140e18535732,38,59),(0xb16fb9bc3463b9b622a6ef2,38,60),(0x43fe118c3c5a8025063f7100,39,45),(0xd0ff86698853449e7eda6d1e,39,49),(0xa450dd8d9ad20dde47497d92,39,61),(0x1d45df7ac0afc7d7b3dc35,40,43),(0x12a31125de82fe645ced0b,43,43),(0xde9049a472753722fcfcc6,44,44),(0x30b1c9057e6b270eb3b311bc,45,50),(0x7dcb55832cb201f78742ca4e,45,58),(0x4da9673d30b5be0ce7a9daec,47,61),(0x197497206de16d91444d65b6,48,48),(0x33481c3a302cf5f083965d32,49,57),(0x138d5822c5f82f1b993015e8,50,59),(0x1cb662a2842fdfd1cecf0a6,57,57),(0x17712067084831028c654db4,57,61),(0x24a9f302568209890e327c0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4896

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4896 : AffineWireTree.Solves t4896 goal := N4896.conclusion
theorem solve4895 : AffineWireTree.Solves t4895 goal := N4895.conclusion
theorem solve4894 : AffineWireTree.Solves t4894 goal := N4894.conclusion
theorem solve4893 : AffineWireTree.Solves t4893 goal := AffineWireTree.combine t4893 l4893 goal solve4894 solve4895
theorem solve4892 : AffineWireTree.Solves t4892 goal := N4892.conclusion
theorem solve4891 : AffineWireTree.Solves t4891 goal := AffineWireTree.combine t4891 l4891 goal solve4892 solve4893
theorem solve4890 : AffineWireTree.Solves t4890 goal := AffineWireTree.combine t4890 l4890 goal solve4891 solve4896
theorem solve4889 : AffineWireTree.Solves t4889 goal := N4889.conclusion
theorem solve4888 : AffineWireTree.Solves t4888 goal := N4888.conclusion
theorem solve4887 : AffineWireTree.Solves t4887 goal := N4887.conclusion
theorem solve4886 : AffineWireTree.Solves t4886 goal := AffineWireTree.combine t4886 l4886 goal solve4887 solve4888
theorem solve4885 : AffineWireTree.Solves t4885 goal := N4885.conclusion
theorem solve4884 : AffineWireTree.Solves t4884 goal := AffineWireTree.combine t4884 l4884 goal solve4885 solve4886
theorem solve4883 : AffineWireTree.Solves t4883 goal := AffineWireTree.combine t4883 l4883 goal solve4884 solve4889
theorem solve4882 : AffineWireTree.Solves t4882 goal := AffineWireTree.combine t4882 l4882 goal solve4883 solve4890
theorem solve4881 : AffineWireTree.Solves t4881 goal := N4881.conclusion
theorem solve4880 : AffineWireTree.Solves t4880 goal := AffineWireTree.combine t4880 l4880 goal solve4881 solve4882
theorem solve4879 : AffineWireTree.Solves t4879 goal := N4879.conclusion
theorem solve4878 : AffineWireTree.Solves t4878 goal := AffineWireTree.combine t4878 l4878 goal solve4879 solve4880
theorem solve4877 : AffineWireTree.Solves t4877 goal := N4877.conclusion
theorem solve4876 : AffineWireTree.Solves t4876 goal := AffineWireTree.combine t4876 l4876 goal solve4877 solve4878
theorem solve4875 : AffineWireTree.Solves t4875 goal := N4875.conclusion
theorem solve4874 : AffineWireTree.Solves t4874 goal := N4874.conclusion
theorem solve4873 : AffineWireTree.Solves t4873 goal := N4873.conclusion
theorem solve4872 : AffineWireTree.Solves t4872 goal := AffineWireTree.combine t4872 l4872 goal solve4873 solve4874
theorem solve4871 : AffineWireTree.Solves t4871 goal := AffineWireTree.combine t4871 l4871 goal solve4872 solve4875
theorem solve4870 : AffineWireTree.Solves t4870 goal := N4870.conclusion
theorem solve4869 : AffineWireTree.Solves t4869 goal := AffineWireTree.combine t4869 l4869 goal solve4870 solve4871
theorem solve4868 : AffineWireTree.Solves t4868 goal := N4868.conclusion
theorem solve4867 : AffineWireTree.Solves t4867 goal := AffineWireTree.combine t4867 l4867 goal solve4868 solve4869
theorem solve4866 : AffineWireTree.Solves t4866 goal := AffineWireTree.combine t4866 l4866 goal solve4867 solve4876
theorem solve4865 : AffineWireTree.Solves t4865 goal := N4865.conclusion
theorem solve4864 : AffineWireTree.Solves t4864 goal := N4864.conclusion
theorem solve4863 : AffineWireTree.Solves t4863 goal := AffineWireTree.combine t4863 l4863 goal solve4864 solve4865
theorem solve4862 : AffineWireTree.Solves t4862 goal := N4862.conclusion
theorem solve4861 : AffineWireTree.Solves t4861 goal := N4861.conclusion
theorem solve4860 : AffineWireTree.Solves t4860 goal := AffineWireTree.combine t4860 l4860 goal solve4861 solve4862
theorem solve4859 : AffineWireTree.Solves t4859 goal := N4859.conclusion
theorem solve4858 : AffineWireTree.Solves t4858 goal := AffineWireTree.combine t4858 l4858 goal solve4859 solve4860
theorem solve4857 : AffineWireTree.Solves t4857 goal := N4857.conclusion
theorem solve4856 : AffineWireTree.Solves t4856 goal := AffineWireTree.combine t4856 l4856 goal solve4857 solve4858
theorem solve4855 : AffineWireTree.Solves t4855 goal := AffineWireTree.combine t4855 l4855 goal solve4856 solve4863
theorem solve4854 : AffineWireTree.Solves t4854 goal := AffineWireTree.combine t4854 l4854 goal solve4855 solve4866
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    have v4854 : Valid t4854 x := by
      refine push_valid 38 t4756 ⟨negLinear l4756, true⟩ x v4756 ?_
      change 0 < evalLinear (negLinear l4756) x
      rw [evalLinear_neg, e4756]
      exact neg_pos.mpr (hneg 2651 (by decide))
    exact solve4854 x (fun j => hw.nonneg _) (weights_mass w hw) v4854
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
