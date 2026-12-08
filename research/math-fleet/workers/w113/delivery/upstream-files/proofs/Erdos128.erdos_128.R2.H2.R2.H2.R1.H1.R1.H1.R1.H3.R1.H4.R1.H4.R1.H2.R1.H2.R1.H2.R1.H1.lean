import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
def t4721 := AffineClosure.positive t4720 l4720
def l4721 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4722 := AffineClosure.positive t4721 l4721
def l4722 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,-1]
def t4723 := AffineClosure.positive t4722 l4722
def l4723 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t4724 := AffineClosure.positive t4723 l4723
def t4725 := AffineClosure.negative t4723 l4723
def t4726 := AffineClosure.negative t4722 l4722
def l4726 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,-1,1,1,-1]
def t4727 := AffineClosure.positive t4726 l4726
def l4727 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t4728 := AffineClosure.positive t4727 l4727
def l4728 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t4729 := AffineClosure.positive t4728 l4728
def t4730 := AffineClosure.negative t4728 l4728
def l4730 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t4731 := AffineClosure.positive t4730 l4730
def l4731 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4732 := AffineClosure.positive t4731 l4731
def t4733 := AffineClosure.negative t4731 l4731
def t4734 := AffineClosure.negative t4730 l4730
def t4735 := AffineClosure.negative t4727 l4727
def l4735 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t4736 := AffineClosure.positive t4735 l4735
def t4737 := AffineClosure.negative t4735 l4735
def l4737 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4738 := AffineClosure.positive t4737 l4737
def t4739 := AffineClosure.negative t4737 l4737
def t4740 := AffineClosure.negative t4726 l4726
def l4740 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t4741 := AffineClosure.positive t4740 l4740
def t4742 := AffineClosure.negative t4740 l4740
def t4743 := AffineClosure.negative t4721 l4721
def l4743 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t4744 := AffineClosure.positive t4743 l4743
def t4745 := AffineClosure.negative t4743 l4743
def l4745 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4746 := AffineClosure.positive t4745 l4745
def l4746 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t4747 := AffineClosure.positive t4746 l4746
def l4747 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t4748 := AffineClosure.positive t4747 l4747
def t4749 := AffineClosure.negative t4747 l4747
def l4749 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t4750 := AffineClosure.positive t4749 l4749
def t4751 := AffineClosure.negative t4749 l4749
def t4752 := AffineClosure.negative t4746 l4746
def l4752 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t4753 := AffineClosure.positive t4752 l4752
def t4754 := AffineClosure.negative t4752 l4752
def t4755 := AffineClosure.negative t4745 l4745
end W113Vega13.C08

namespace W113Vega13.C08.N4724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,26696,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x18e95,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x2de7a,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,4261,0x1102001010011,[.raw 2 0x17fddf5 10 0x1320201340131012706]⟩,⟨2,56614,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,54145,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,68625,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x27e49,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,55149,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013502]⟩,⟨2,0x449d6,0x1110001001112,[.raw 2 0x15fdf57 32 0x1380232374b3432334b31192f192d012b0128322701962428190a183207641b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4724.length) := [(16167,0,0),(33105,0,1),(33860,0,2),(33860,0,3),(33444,0,4),(34304,0,5),(34260,0,6),(34256,0,7),(34053,0,8),(34213,0,9),(33745,0,10),(34246,0,11),(33953,0,12),(16760,1,1),(34025,1,2),(33787,1,3),(33531,1,4),(33839,1,5),(34003,1,6),(34543,1,7),(33383,1,8),(33499,1,9),(33176,1,10),(34525,1,11),(33758,1,12),(16492,2,2),(33402,2,3),(33510,2,4),(33920,2,5),(33816,2,6),(33646,2,7),(34172,2,8),(34120,2,9),(34067,2,10),(33458,2,11),(33137,2,12),(16774,3,3),(33872,3,4),(33934,3,5),(33824,3,6),(33386,3,7),(33887,3,8),(33823,3,9),(33745,3,10),(33512,3,11),(33479,3,12),(16750,4,4),(33758,4,5),(33620,4,6),(33884,4,7),(34277,4,8),(34253,4,9),(34461,4,10),(33478,4,11),(33803,4,12),(16506,5,5),(33300,5,6),(34312,5,7),(33279,5,8),(33247,5,9),(33707,5,10),(34056,5,11),(33789,5,12),(16726,6,6),(33788,6,7),(33545,6,8),(33544,6,9),(33839,6,10),(33695,6,11),(33795,6,12),(0x113e90,6,14),(0x3705d,6,16),(0x72cd9,6,20),(0x8e0d0,6,29),(0x3b7a1,6,37),(2297,6,38),(0xd2d92,6,51),(15740,7,7),(34188,7,8),(34166,7,9),(33939,7,10),(32122,7,11),(33973,7,12),(16524,8,8),(33000,8,9),(33169,8,10),(34295,8,11),(33832,8,12),(16518,9,9),(33117,9,10),(34263,9,11),(33836,9,12),(16490,10,10),(34297,10,11),(33690,10,12),(16214,11,11),(33807,11,12),(16642,12,12),(0x237b9,12,43),(0x9105a5,12,49),(0x11acdb,12,53),(0x23590,13,49),(0x4a049,13,53),(0x3dad7,14,53),(0x37cfd,14,54),(63399,17,55),(0x1fd09,18,36),(98132,20,25),(0x58a5a,20,49),(0x83b05,20,53),(0x5baf7,23,52),(0x654c1,24,52),(0x67544,25,25),(0x266f70,25,36),(0x79611,25,47),(0xe9bab,25,49),(0x843c5,25,51),(0x1422d8,25,52),(0x6ed85,25,55),(0x33130,25,56),(0x7d164,28,36),(0x27254,29,52),(0x14400c,30,36),(0x3108b,31,54),(1564,32,38),(0x9db3d,32,49),(0x4df71,32,51),(0x72980,32,53),(0x2558d,32,55),(0x74ad6,32,56),(0x2c1bd,33,55),(0x2b46b,35,51),(0x39c833,35,54),(29941,36,40),(88524,36,41),(11311,36,42),(0x1de51,36,43),(0x20005,36,45),(0x28549f,36,51),(0x12b20b,36,52),(0x247379,36,54),(0x1f0c50,36,55),(12044,37,43),(0x195b82,37,47),(3917,38,43),(76924,38,51),(4634,38,53),(50493,38,54),(0xba76d,39,52),(0xd19e0,39,56),(9896,40,47),(17086,43,51),(20550,43,52),(80875,43,55),(38347,43,56),(0x3a148,44,52),(0x97339,45,52),(0xadc1c,47,47),(0x624d2,47,49),(0x253bfd,47,51),(0x3d298,47,56),(0x20bd9f,49,54),(1566,50,53),(0xb7b3f,50,55),(42161,51,54),(0x6396c,52,53),(0x28a495,52,54),(0xfa91f,55,56),(0x9dde9,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(878,![4,22,-12,-7,-13,14,2,-40,22,22,20,-36,1]),(231,![2,11,-30,-2,-29,-12,-6,40,15,15,25,10,-21]),(2259,![29,28,30,20,-21,-40,-30,0,-14,-14,18,-10,28])]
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
theorem conclusion : AffineWireTree.Solves t4724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4724

namespace W113Vega13.C08.N4725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2db18,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,7388,0x100100121100,[.raw 2 0x37df75f 14 0x1300201380136012f040c02060a]⟩,⟨2,93960,0x110201000111,[.raw 2 0x35fdfd5 20 0x1330132012f022402060a013801360131020c08]⟩,⟨2,61257,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x28e4d,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,47892,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,92443,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,32003,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,34513,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x1e579,0x110200000111,[.raw 2 0x35fffd5 20 0x1330132012f022408013801360131020c02060a]⟩,⟨2,25590,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013502]⟩,⟨2,16002,0x1012110101100,[.raw 2 0x1dd775f 8 0x131020a04013502]⟩,⟨2,11255,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,22621,0x1001210111000,[.raw 2 0x1f7757f 20 0x13801360131020c0801330132012f022402060a]⟩,⟨2,76135,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4725.length) := [(5235,0,0),(10447,0,1),(12167,0,2),(12008,0,3),(12133,0,4),(11836,0,5),(12030,0,6),(12148,0,7),(11862,0,8),(11860,0,9),(11865,0,10),(12230,0,11),(11977,0,12),(5531,1,1),(12600,1,2),(11945,1,3),(11720,1,4),(11855,1,5),(12067,1,6),(12153,1,7),(11765,1,8),(11769,1,9),(11844,1,10),(12253,1,11),(11990,1,12),(0x2b1e7,1,49),(5908,2,2),(11559,2,3),(11156,2,4),(11653,2,5),(11592,2,6),(11363,2,7),(11619,2,8),(11557,2,9),(11666,2,10),(11427,2,11),(11522,2,12),(5779,3,3),(11607,3,4),(11630,3,5),(11537,3,6),(11608,3,7),(11604,3,8),(11602,3,9),(11599,3,10),(11542,3,11),(11591,3,12),(0x19a8d,3,38),(0x136f37,3,56),(5821,4,4),(11713,4,5),(11525,4,6),(11329,4,7),(11823,4,8),(11833,4,9),(11758,4,10),(11297,4,11),(11592,4,12),(5780,5,5),(11595,5,6),(11796,5,7),(11521,5,8),(11489,5,9),(11495,5,10),(11714,5,11),(11593,5,12),(5776,6,6),(11587,6,7),(11582,6,8),(11590,6,9),(11561,6,10),(11552,6,11),(0x57936a,6,12),(3922,6,13),(0x240a4,6,20),(84118,6,25),(0x7d3a7,6,29),(0x6e926,6,37),(17011,6,41),(0x39960a,6,56),(5589,7,7),(11822,7,8),(11822,7,9),(11853,7,10),(11224,7,11),(11591,7,12),(5742,8,8),(11437,8,9),(11473,8,10),(11776,8,11),(11567,8,12),(5755,9,9),(11415,9,10),(11784,9,11),(11637,9,12),(5718,10,10),(11773,10,11),(11568,10,12),(5626,11,11),(11579,11,12),(0x6760e6,11,36),(0xdbb1b,11,54),(5811,12,12),(0x3b34b,12,43),(26761,12,48),(0x2674ca,12,49),(0x3af58,14,47),(0x35073,14,54),(4953,16,49),(0x3785c,17,36),(64859,17,54),(0x2ec38,18,36),(0x77105,18,54),(0x5c7b9,21,47),(4267,24,40),(0x1bb22,24,49),(0xf1da1,24,51),(0x85b01,24,53),(0x2f81e,24,55),(0x300bf,25,47),(0x7018e,25,49),(0x36984,25,51),(0x2af18,26,54),(0x46abb,27,54),(0x283d0,28,36),(0x5ed58,31,36),(0x7dad7,31,54),(35427,32,52),(0x47920,32,53),(0x114db1,35,36),(14264,35,43),(0x33a5c,35,52),(0x19b184,35,54),(11874,36,42),(0x15be38,36,47),(0x58740,36,48),(0x346eb1,36,51),(0x2af85,36,52),(0x120a27,36,53),(1431,37,43),(1353,38,38),(658,38,43),(10119,38,45),(8777,38,48),(49305,38,49),(3683,38,51),(6858,38,56),(0x55ade,39,49),(0x99e3f,39,51),(344,42,54),(71954,43,54),(0x193bf,43,56),(0x37f9c,47,47),(0x1951ad,47,51),(81342,48,52),(0x3bf24,49,56),(71065,50,53),(0x96e8c,50,55),(0x1086bf,51,54),(0x93686,52,55),(0x40bf9,55,55),(0x1e720,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(564,![20,16,-21,-1,-24,16,0,-40,23,23,24,-33,0]),(821,![3,40,30,-3,-24,-3,0,1,-8,-8,-6,1,0]),(93996,![4,1,0,0,-4,1,0,-1,0,0,1,-1,0]),(45911,![0,2,3,0,0,1,0,-4,-1,-1,-1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t4725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4725

namespace W113Vega13.C08.N4729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x31bc88152103faf93a76,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x11287a3a9a7e53d5cd2a,0x110101010002,[.raw 2 0x35dddff 18 0x13402240401320131012f0224022302030c]⟩,⟨2,0x2bcd01c08db056fe933c,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x19f96b2b413ac5dd044c,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x23b9959c3c4917facf66,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0x194b22f96fa5a3776c9c,0x201001010011,[.raw 2 0x3f7ddf5 23 0x13502193a193732331931012b01281e100a0f0a0e7d13]⟩,⟨2,0x1d9ff88e9d97d0db5084,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0x7043f5a59c8ed69823c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x2b0cb704888bdac562,0x1110201010001,[.raw 2 0x15fddfd 14 0x1340224020c0601350131012706]⟩,⟨2,0x2ce0ffae7f9369217888,0x110100001112,[.raw 2 0x35dff57 37 0x1330132012f022402030a01963a7d377d340196337d31062b012601aa190a170a1503c215]⟩,⟨2,0x1ba8f2983559f9e0716c,0x1001010111002,[.raw 2 0x1f7757f 43 0x1963a04bf387d377d3406eb310d2b0728012602ac2301b4190a16320306871901330132012f022402060a]⟩,⟨2,0x5b4b5c5cbe38985520,0x110100000112,[.raw 2 0x35dffd7 32 0x1330132012f0224081e3a1e371e341931012b3c23021a16190e1701aa037815]⟩,⟨2,0x128f43d4635fabae82f6,0x101000010211,[.raw 2 0x377fdf5 10 0x1320130012f06013702]⟩,⟨2,0x138ae5737bc505cd8d30,0x1001011210001,[.raw 2 0x1f75dfd 31 0x1963a7d377d340196337d31062b012601aa190a170a1503c2150133020104]⟩,⟨2,0x6b8431adf23c26ab2f6,0x1100100111002,[.raw 2 0x17df57f 29 0x143a28383c3314322831012b502410190a120210280c4117012f020604]⟩,⟨2,0xceb730f1fbce0271334,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x42cfdb7178c12e401c4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4729.length) := [(0x2747cb62dcfb1b379aac,3,38),(0x2f6c24d79ec358a99942,6,38),(0x11bc88f5bbe6f64738c70,13,49),(0x5eae31d22ef52df2a6e0,13,51),(0x158394bb62a674893bc,14,31),(0xbc41b21d32fff2948a7a,14,47),(0x3fbf5e1c92244306b5a8,14,56),(0x96e3d59aa7bd1b187d5e,14,57),(0x2d6cbb144fe7e82c1c06,15,54),(0x5584cc6ffbf0fc857ac8,16,54),(0x2c3a0b77a038c827d5dc,16,57),(0xdd0fb3332bd06fa195c,17,24),(0xa4a3a5af877fd52dc880,17,36),(0x26783457440504c302c2,17,53),(0x1071b93ebfacfcdd73a8,18,47),(0x7c75fcc6829f74267270,18,56),(0x27335f0d13174136876,18,57),(0xbcb20eeeb74c1942787a,20,49),(0x74c5be053fef5fdd2dd6,21,52),(0xf87a8a9a9b40e7d9308,22,55),(0x4bc8dece572b799248d0,23,52),(0x52e6380f80d0aa3cda6,24,43),(0x6adf6f3e3b3ed5c1fa6,24,48),(0x3f2065dbaca72a9d462a,24,49),(0x38b5bda3a4d56837154,24,50),(0x1a415df836f1cf7bc4bba,24,51),(0x36b45e14259f6e6109fa,24,58),(0x4425fa96f642f0019850,25,25),(0x32137d0c1ea5d061205c,25,35),(0x1a847af70722a0d1d5c,25,40),(0x1049c57535b16c4f7e16c,25,49),(0x80ba5bcab115b56c1c1c,25,52),(0x3a6b19623039393ad36,25,58),(0x2f329d02ba4aeda69de,28,55),(0x462f9585d8488a3fb5b0,29,45),(0x4753df4ab4e23eb06450,29,52),(0x6823fa1b540a5768a518,30,56),(0x1c9d65bca4a4e7294660,31,31),(0xb03227e2c53f714874e4,31,36),(0x159e7eb2d5895ac7bea8,31,57),(0xc2e0721e570052fbb05c,33,49),(0x82c417697be07c7b5ba6,33,50),(0x486ec4d6d61418c8b64e,33,51),(0x7c74a1209eb541a07c18,33,53),(0x4303dcace851fd047a74,36,38),(0x27a5d7441f12b525e96c,36,42),(0x1dd077be4d33ff0a8bd4,36,43),(0xec4254d4652384ef514,38,49),(0xb917f6a83d58737bfa1,38,51),(0x1c838df29b1e93e9a6f7,38,53),(0x6c7d0efa6431592689,38,58),(0x454ef0678c167f728dba,39,51),(0x6012ddf98c3999f5fe2,40,55),(0x5d3e45c8be1e73427ee,40,56),(0x9b8cc1acb34d139f5c4,40,57),(0x1d74449560c500a0b1d,41,53),(0x1173d7ee6de148613f9,42,47),(0x44151b17545587209d3,42,54),(0x164f807ed30b4e27317,42,55),(0x40dcd1aee251fbe54c0,42,57),(0x2e5f6436304b141517,43,43),(0xb94f0505187bdf69858,43,44),(0x959800d2750e5691575,43,52),(0xc2cb5af9a435cc15f6b,43,55),(0x1dc02a918a2bf5fd1854,43,56),(0x35199c4be57fdaa9bfc,43,58),(0x5cd423a0998acbb83799,45,47),(0x17a80ecc34edfa8c97e39,47,51),(0x76282fe8853036cf56,47,52),(0x53fae580215c21e497d5,48,48),(0xca727303f0b46dc836ee,48,57),(0xfa42a76f9ce0cd99e351,48,58),(0x3b6c04008f4668b4af6b,51,54),(0x109a00f8c195fb5652af1,51,55),(0xf8b461efcd293501dbac,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4729

namespace W113Vega13.C08.N4732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x152c1a9b17e84741ee20cf6,0x1110011000211,[.raw 2 0x15f5ff5 29 0x13c01370132062d3a283514342831052f052c012b0820121802114615]⟩,⟨2,0x1a015565a6d2ccca8d893e,0x1110010000211,[.raw 2 0x15f7ff5 30 0x13c020c04373a373519343231052f012b0c2016180217021101a0065517]⟩,⟨2,0x5c8e11c8302bc61c6885fa,0x110011000112,[.raw 2 0x35f5fd7 17 0x13c020604193a19321931012b0128190b]⟩,⟨2,0xcc4abc71995703e40dd7c0,0x110010000211,[.raw 2 0x35f7ff5 27 0x13c02373a1e37193437321431052f012b161802170e1164065517]⟩,⟨2,0xf5e6e0d9dcaf86ce5bb8f4,0x110010001112,[.raw 2 0x35f7f57 44 0x13c013601310603db3a01e13701e13401af3301e131058a2d0b2b012a19250284190a120a110a940c05bc1b]⟩,⟨2,0xef18ec3af75031fcf09588,0x110101020001,[.raw 2 0x35ddffd 23 0x134022404053b053a053605350a2302190618020e0a11]⟩,⟨2,0xb9c8ce3e79f7b330e1cc58,0x1001100111200,[.raw 2 0x1f5f57f 25 0x283a143414321431012b101802140a11280c4113013c020604]⟩,⟨2,0x513b776f02916fe8b68db6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x10d9c6f993d422a613d6198,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0x5ca20a3a30cce91b6b95aa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x461417c9ffcbb4c2c3b184,0x101001020011,[.raw 2 0x377dff5 26 0x135022d393237042b2d2702260221021912181614160f019615]⟩,⟨2,0x12051360c2c29b39c7bd5e,0x101000210011,[.raw 2 0x377fdf5 8 0x135022204013702]⟩,⟨2,0xc991784b63e0c77c6ef08,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x55f5f9028b08e27a8b2c9c,0x101000012011,[.raw 2 0x377fdf5 10 0x1380135013106013702]⟩,⟨2,0xf008ce79ebaa596ee792a4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0xeacfc35f57b66a80fdf210,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x88880e86b85be26001c208,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x9fed3d22bada1f2c90b456,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2dab1d8a9f2d9be680ee70,0x1001100111002,[.raw 2 0x1f5f57f 17 0x193a19321931012b0128190b013c020604]⟩,⟨2,0x310871eed6bfe6e7bde83c,0x1110210001110,[.raw 2 0x15f7f57 32 0x13b0202ac3a7d377d340196337d3103c22d062b012601aa190a170a1503c217]⟩,⟨2,0x332026b77e7fae83dcee00,0x1001101110002,[.raw 2 0x1f5d5ff 44 0x3db3a01e13701e13401af3301e131058a2d0b2b012a19250284190a120a110a940c05bc1b013c0136013106]⟩,⟨2,0x22890261e1e184973462f2,0x1001110021,[.raw 2 0x3f7d5fd 29 0x503a3c3519341931192d012b3223022020190217021528066e19013b02]⟩,⟨2,0x12ed2e6e4f07c4e7f5c4dc,0x1201110001,[.raw 2 0x3f7d5fd 32 0x2ac3a7d377d340196337d3103c22d062b012601aa190a170a1503c217013b02]⟩,⟨2,0x98468e1257dce3cab37e5c,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xdd1254b3ddc9ef7b88efc2,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xad126981fa693cf0f4510,0x201011010011,[.raw 2 0x3f75df5 10 0x1350207040133020c04]⟩,⟨2,0x878a27c8a98de1b2d36e54,0x101011020011,[.raw 2 0x3775ff5 15 0x135020704193a012b0126320c1909]⟩,⟨2,0xbf60ceb1ce712ad65774c0,0x1110001020011,[.raw 2 0x15fdff5 30 0x1390204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x8602ec25c98f94de61ce36,0x1101000011012,[.raw 2 0x177fd77 35 0x138013201310601c83c643a03c23701e1337d2f02c52d062b012a0a1e01821902de15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4732.length) := [(0xbe1a9e4c4c7e0fd02cc68,3,38),(0x43da521c8a14dc2665335c,6,41),(0x1486824210722967f1b480c,14,14),(0x187f0556cb4295fcdadbe20,14,31),(0x2a091b7d7cf0770896c00e,16,43),(0xc804f0ab26a713b285eaec,17,17),(0xa0f678adef8fa059201c78,18,50),(0x4f92fc8995ef18d3f457962,18,56),(0x12acc845cd5b264a9ecc506,18,57),(0x24c5ff339f97cfd04968360,19,53),(0x823c9bc7058cfed0eb2a7a,20,49),(0xfbc23ee5c59fcbc1f6dad0,21,47),(0x54bc4e7d53415839a78e08,22,25),(0xd087dbf2a6cfd1695ee9a2,22,59),(0x1549742e6353efe08f67774,23,25),(0xa5d4fc1eede554979cf54,23,40),(0x2400249ef0a0e82c5e130d8,24,24),(0x361738b290f690e0156dc4,25,42),(0x1e5d841f130f64ae185a48,25,43),(0x9285b0814e3b46fafa9ae6,27,52),(0x16d1c08534e46b3c1b8a584,28,53),(0x1380e070275d1afc1d3596a,29,52),(0x204f3a003e2f251973edeb8,30,31),(0x2ed2a2bb70ac191ba6acec0,30,58),(0x43bf41744cd4d1854d9550,31,31),(0x1480ac737b76136c8dd6e8,31,54),(0x3d07e13ed644769fc196ee,31,56),(0x1360837901147188a0c14f6,31,60),(0x7bc6cf61cc7d56b544ceb4,32,45),(0x486cfede6069a88569d6e0e,32,48),(0x10cc08fb03d496a12406526,32,53),(0x411fc0dc7ee0a1cd868ae00,33,56),(0x8cbd06ba0f76cb2a3c8d96,36,42),(0x1bf21be01f6c8db1811cc4,36,43),(0x1e21e8514348e10d029290,37,43),(0x221f249aceab8496123f7,38,43),(0x91220c561ff08e66a67b63,38,45),(0x4c98d4aa25eae41c3f6f13,38,52),(0x2afa02f0c9cafda67a21db,38,54),(0x4950e995c7d358b1dfd973,38,55),(0xd8bea6dfcd33f4c8d1bcfd,38,58),(0x9d4fb9e052326ab23b896,40,43),(0xbc0183825aa23714e44ce,40,45),(0x68313c97133c3b2c7cf465,40,47),(0x2345f1a5cbd4be1a039089,40,52),(0xb87d227f8f53abd3f903a,40,54),(0xa9d92a1cde9803befadced,40,55),(0x2023daa739ad3aaf2744bc,40,57),(0x5a00d0d0e402be6db351eb,40,58),(0xb0e0e919be8520fae2e8a9,41,45),(0x58eb29f2338c15e7dbb03d,41,49),(0x20c86c90a0f327959b69d7,41,55),(0x71c374121764a14d6117e8,41,58),(0x2cffd0c32dd1e2c4a2adf7,42,52),(0x4ce39aea94bca4cb64e679,42,53),(0x1fba729b33e12177b3f4df,42,54),(0xdea07521fb4f3299070cb,42,55),(0x1fbc0b9a569d98828b6560,42,57),(0xd361594feb19452185c2aa,42,58),(0x4b7bff753ee1d6571bc7b,43,49),(0x4a1ecb6adb924c3664da4f,43,53),(0x4e50f19d1394384ef1cfe6,43,59),(0x7f43fadfdbb269ca74e6fd,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4732

namespace W113Vega13.C08.N4733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1410261538ade62a678e4686,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x3f38f3d3816c3a37073a3b8,0x110101020001,[.raw 2 0x35ddffd 23 0x134022404053b053a053605350a2302190618020e0a11]⟩,⟨2,0x23809d4f3bc3afc71a44d1a,0x120101010001,[.raw 2 0x37dddfd 14 0x134022404013c013b012f022308]⟩,⟨2,0x7978fe096b490555a098f4,0x110201010001,[.raw 2 0x35fddfd 31 0x134022404233b1e3a23354631041f021e041a0e1902180814041302115a19]⟩,⟨2,0x75d67427cfb314cbff04880,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0x5adbe03ad5a533524b1d07c,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0x8d5580416de897e81fbdebc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x35fb70d2be6c21a6e2d0602,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5c22cdc11db2ed39c9d84a4,0x1100100111002,[.raw 2 0x17df57f 23 0x1938193332323231012b0128642432233211012f020604]⟩,⟨2,0x15014d5476f27604835b044,0x10100121100,[.raw 2 0x3ddf75f 13 0x193a012b012619070132020704]⟩,⟨2,0xd115ff3ed93d367c2be247c,0x110210000111,[.raw 2 0x35f7fd5 25 0xf350f33282f192d012b4624021e1210080e1e073c15013c02]⟩,⟨2,0x9029e483fa5182ffde1098,0x1001110021,[.raw 2 0x3f7d5fd 30 0x193c503a3c35192f322d012b642302202019021702152806018719013b02]⟩,⟨2,0x59ba6541314485329b3722,0x1110210001110,[.raw 2 0x15f7f57 34 0x13b0201963c01963a7d3702933301962f03a92d062b012a0a2001aa190a1703c217]⟩,⟨2,0x3d010ad5fa7d1b311803908,0x1110110001120,[.raw 2 0x15d7f5f 30 0x13b02193c503a3c35192f322d012b642302202019021702152806018719]⟩,⟨2,0x7d9d819b5a316e81d4e7864,0x1201110001,[.raw 2 0x3f7d5fd 34 0x1963c01963a7d3702933301962f03a92d062b012a0a2001aa190a1703c217013b02]⟩,⟨2,0x7d8f6d7cbe89143baad9a38,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013c02]⟩,⟨2,0x2b1685349d2365f3c7014,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4a05e49e125b5ff7673409a,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f022408013c020704]⟩,⟨2,0x299e64b3af7ab78151319e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x62be0e5103bd674a6748a58,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2c9d3ed115934b8af6c59b4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0xe8cfafa68213b41003c866,0x1001010210011,[.raw 2 0x1f77df5 27 0x193819321931192f012b012932221e190a180a1064150133020604]⟩,⟨2,0x2a57199d6ab2079aaa4da5c,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa3c0539053705360f2f0a2402190218060d1413013002]⟩,⟨2,0x205ca478c9930b62d452998,0x1110001020011,[.raw 2 0x15fdff5 30 0x1390204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x7e039a78c51fc96dfa4028,0x1110011020011,[.raw 2 0x15f5ff5 29 0x139020704143c193a283514331431192f052c012b0820121802114617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4733.length) := [(0x76ea85b620213be4a8c12d0,7,43),(0xe30ed2e51627d667054844c,13,14),(0xc264e889aa77560d826dce4,13,31),(0xaa3f50eb903b1393510bf6,13,43),(0xcc9a46db701dc5551770294,14,31),(0x4d43d6db8315317cfe3646,14,43),(0xb3ae8d4a7bf65d50fc12992,14,53),(0x1f967921bb565f22a1064e8,14,56),(0x1a705bdc956f2f39be75dac,16,16),(0x8a212fe801a3ee0c9b6ae38,16,31),(0x26b5e08f2b12de3fbdd7162,16,43),(0x189644d46da63874d4ed283c,16,56),(0x187622a96d49461837d23132,16,59),(0x18a118127310daf67d27928,18,54),(0xfe5984f938562366a2c7560,18,60),(0x3ed25ba04b84daf5ee31c94,19,53),(0x77f1afe0409cb619ac0c1e0,20,49),(0x16e10d086f87a567e5149776,20,55),(0x22ad7ccf5e8b90a03e5448d4,21,47),(0x1c153f5682aae45739059ec,22,22),(0x18263f1f863a773c8033a2c,24,24),(0x1ab584d4a5aa82e3d3bef92,24,55),(0x7a0187e1e24b2fe4138e28,25,40),(0x10d97c0f8617f51f99d4f64,25,42),(0x90374a6729167ac8b14b2,25,45),(0x7e71514df0c5e107a5e5014,25,49),(0x31bec1efb4f1f89e875921a,26,56),(0x2324f648f28f72a3bc96678,27,31),(0xc6a2b76ed8323a951fbd23e,29,53),(0x5c3c48c3d5a90d2e6f8b280,30,31),(0x38d37ca8d2dece654ca356c,30,47),(0x4d06cc545b80e591ecda7f0,31,31),(0x3d4d0ca9b7244386d0108e,31,38),(0xe0144ebf60bf5224706d9c0,31,47),(0xcc25d4eb2b4d8f995ba7350,31,56),(0x18e66e78e5db154cfa3c678,32,38),(0x1963f4c89c61da2131476548,33,48),(0xed8582676b892d3c575c8b0,33,51),(0x239171e0a24862a769b50062,33,53),(0xd05acc8f52c96a5b241dbcc,33,56),(0x33d3d84e036d211913db2d6,36,38),(0x6b4f280159a211cdf4caeb4,36,40),(0x6f41b663ac2e63eb76ddcf0,36,42),(0x379c0087aa7a029f30c1f9b,38,45),(0x18027772b04277f024fd3c6,38,48),(0x16097a1fee6d6f6453cf3fa,38,49),(0xfed4da3db1f0357d03fc19,38,51),(0x4ae3a8b6292c1ac91b93ae,40,43),(0x7c3f1bed4aa595ca49a77cf,40,47),(0xcf02acc74bf58192dfab1,40,52),(0x49c2d62cdf545a4b8aa30d9,40,54),(0x57dd9d950fc97002a84e37,40,55),(0xd2c6faef3becbf49fb0a3f,40,57),(0x5cccf3dd38a88c200515265,40,60),(0xfe7e8bcaf3a489b502b501,41,49),(0x2fd46806b2f130b55a635cc,41,51),(0x152f3a2f2dfea297cfe78e,41,55),(0x373bd5ca64a2126aa5a01b8,42,47),(0xf9b95442d5aef3128e7f9a,42,53),(0x1ba2a8cf7aa2d69aca8d36c,42,54),(0x27fcfc0327d0e0809978cf0,42,56),(0x1c62b1b84ff521596816db7,42,58),(0x1b368196a86145611cc64f,43,43),(0x2d476bec7b33a87a280b704,43,48),(0x55cb911c73100112042d3e3,43,53),(0x25bf26cbb3416049c6fc2b5,43,56),(0xcd5156abbbf5930fb3bf99,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4733

namespace W113Vega13.C08.N4734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xd4dfd58a3724663b4058,0x201001010011,[.raw 2 0x3f7ddf5 10 0x135020133020c020706]⟩,⟨2,0x12458bc93f4d073e845c0,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0xc4fc1b2d32ee72851d10,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0x24909aa2ae3f0c887f2a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x66ebb5a01fd191188a0a,0x1101001010012,[.raw 2 0x177ddf7 31 0x13202233a05383c37018c335031502f062b03280a24261f2819061001af19]⟩,⟨2,0xc31b738c90d8241055b0,0x101001010021,[.raw 2 0x377ddfd 29 0x135020a3a053905380a37052f0a24021f04190418041406100a0c2319]⟩,⟨2,0x15eb5ac23d811ff83a8a,0x1001011210001,[.raw 2 0x1f75dfd 30 0x13b020c020706503a193837355033012a0a1e0a1d0a1a0a11201001b915]⟩,⟨2,0x33fd62d3bde10bd3f664,0x12110101100,[.raw 2 0x3dd775f 25 0x193b323a19384b314b2f192d0228192703260a1e7d15013202]⟩,⟨2,0x171a345451df7075a38c4,0x1001010111002,[.raw 2 0x1f7757f 43 0x13b01380131020c02070a7d3b04a63a7d357d3301963202932d062b012a089a243c203c1f02c00e06b919]⟩,⟨2,0x105a4fef5c0c743dcce3e,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x6d7589614bc966c0812e,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x12eee4253342138a2ae4a,0x110110001112,[.raw 2 0x35d7f57 26 0x4b384131032b201f201b0418021602122010019b13013b020c04]⟩,⟨2,0x344ad031a488d7512b30,0x110201010001,[.raw 2 0x35fddfd 25 0x134022404053a053505320a31021f02190218021402100f13]⟩,⟨2,0x5b24d9e2c8f9590bdf8,0x1011210001,[.raw 2 0x3f75dfd 30 0x13b020704463a19392d332d32012b0a140a120a1126100a0e280c018c17]⟩,⟨2,0x2104e0a15a406ae57ce6,0x1011110002,[.raw 2 0x3f755ff 32 0x13b020704283a2838193319322831142d012b28240a1f0214100e01820c4119]⟩,⟨2,0x764257284aaa85b91f7e,0x1110201010001,[.raw 2 0x15fddfd 14 0x1340224020c0601350131012706]⟩,⟨2,0x2b50bf68791c1751e92e,0x101000210011,[.raw 2 0x377fdf5 8 0x135022204013702]⟩,⟨2,0xfd2708dd15c7315a677a,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x13b020c0419383230642f4b2c022b012901281927321e0a1b0a1a5010029319]⟩,⟨2,0x592ecc2cc3e239638e08,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x8f5554cdc46506adfdb8,0x1100101111200,[.raw 2 0x17dd57f 10 0x1370132013006012f02]⟩,⟨2,0x1f4855d77683dd9217a8,0x1100121100,[.raw 2 0x3f5f75f 29 0xa3b143a05380a3505340533052f052d021f0e18041123170139020704]⟩,⟨2,0x4e3c6ab114c90807bc14,0x110110201110,[.raw 2 0x35d7f57 32 0x19383230642f4b2c022b012901281927321e0a1b0a1a5010029319013b020c04]⟩,⟨2,0x290e38897b9d8c706090,0x110111200110,[.raw 2 0x35d5fd7 42 0x4b3a193901e13501c833193001af2f022a0d2604d824501e78191e10320e02de1b013b01380131020c08]⟩,⟨2,0x127c598a04ec88f591a00,0x1110011020011,[.raw 2 0x15f5ff5 29 0x1390207040a3b143a05380a3505340533052f052d021f0e1804112317]⟩,⟨2,0x519497291d2ec3045d84,0x1001000211001,[.raw 2 0x1f7fd7d 42 0x13b01380131020c084b3a193901e13501c833193001af2f022a0d2604d824501e78191e10320e02de1b]⟩,⟨2,0x10698dfa976a493324ede,0x101000010211,[.raw 2 0x377fdf5 10 0x1320130012f06013702]⟩,⟨2,0x15ff4620de6b1cf6180,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4734.length) := [(0x408a57570627cc00056e,3,43),(0x1678488a6cc2779fee014,13,14),(0x102b1c31da2c804f5708,14,14),(0x9fa4e86ae5e9cca57d44,14,20),(0x1f296965f936493cfa6a0,14,24),(0x46fc9ea8e002616496b8,14,33),(0x3db41df471b98b008196a,15,54),(0x319d1789fc289368d2ec,15,56),(0x871f8366a4ff4297af82,16,56),(0x32a276df5beac01192cf0,16,57),(0x4f075b610521e11c67bec,17,53),(0x2394aadb81a9192940820,18,24),(0xea79d9f2f277004e210e,18,57),(0x4c702566fe4683231926,19,53),(0x973b91339550d115b6936,20,49),(0x1ab08d8962223229f106,20,59),(0x41a264163a38bf65bd330,21,47),(0x2019f718f994ab9cbe00,24,38),(0x12595b7e8121145c0242,24,40),(0x8cc751b92f8e51df2b68a,24,51),(0xe0e6e7b41568e14ca158,24,55),(0x27fd80339a45edc96d22,25,40),(0x31621b0f5ec5fbd1018e2,25,49),(0x722dcadc2a389493097c8,25,59),(0x311e3ded7e434a3290750,26,56),(0x3305bea7c3b18ce6015e,26,57),(0xa23806595c93245eeb1c,29,45),(0x5877bcc23f7929ae83510,29,52),(0x2b43a094d8306cc39dee,29,53),(0x219885cc3ef3f4e9d7e7a,29,59),(0x4cb696ee4f6cd1428fdc4,30,56),(0xd7db8c67f73d2463fce4,31,31),(0x2783680375a94e1476c4,31,33),(0x2691ee4b51f81240e038,31,38),(0x59df64ebbbc9e194cce36,33,45),(0xdfd4aa9b59c86b1f52a6,33,50),(0x373c13bf8bcd8f6097146,33,51),(0x16423c45732d97887e82a,36,38),(0x1511fc4a359c8ea300214,36,42),(0x2aa06ff44a595bab78a,38,43),(0x906043a9c60d3849b715,38,48),(0x3c61e162310c652460b0,38,49),(0x393ba33c029fe3d3fb6a,38,55),(0xe8218beac6239235244f,38,59),(0x5000078b27436059d76c,40,47),(0x100ba5d1d0ddea3e8759,40,54),(0x52c05dd8cdecd97fcf7d,40,55),(0x5e5b0d3ee7d57290b4c1,40,56),(0x7ac43f0e2b63b167eb49,40,57),(0x18d2e8ddfeb7e7cfb688,40,58),(0x41301e8c9bc793119b63,40,59),(0xa02dd7d19e2c4e83570d,41,49),(0x4e8dd69a71301ef87ce6,41,56),(0x5aa3bd012c56ddb42afe,42,47),(0x979ef7746ddf4d824a32,42,53),(0x8a70a52b5309394dd9f4,42,57),(0x592c687bc6a30b6eaf6c,42,58),(0xb216693da54a86433e4,43,43),(0x10c6b6781b6d3968562e,43,48),(0x1d2ba4c1c61879dff2f26,43,49),(0x130c448f91d9d6a119399,43,50),(0x778e09ec536f3f60d2c9,43,51),(0x73eea289471aa238ffc1,43,56),(0x34752d17558bc450d7da,43,57),(0xa2390b928cc68e18131,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4734

namespace W113Vega13.C08.N4736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xca6343c3e49e94b1b0,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x2d3e0b2044c60e7cf6a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xa91dc217b0498c2ab8,0x1012110101100,[.raw 2 0x1dd775f 23 0x1937193419333231022b0128012628140a0e7d13013502]⟩,⟨2,0x6ba716f5d4d04bde3e,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0xbb8227265d3f003c3c,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x4d92b5cbefb30c2b00,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2aedd56b1573fd7f230,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2be1b078f2f7dfb5b8e,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x1087abe3ea9fb9b4d96,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0xc993b1b6c050912306,0x100100111002,[.raw 2 0x37df57f 25 0x1938323519333231012b012864243223321101370132012f06]⟩,⟨2,0x2a80341e947765ff64,0x100101111002,[.raw 2 0x37dd57f 14 0x12d02240223020308012f020c04]⟩,⟨2,0xaef2dba7474089fd3a,0x1100100111002,[.raw 2 0x17df57f 23 0x1938193332323231012b0128642432233211012f020604]⟩,⟨2,0x203302446c57ce2430c,0x1111010000211,[.raw 2 0x1577ff5 28 0x4b38193332321931322f022b022a19251e181410320e019617013a02]⟩,⟨2,0x1f09e338dbee678b51c,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02053a05380537052f0a240219041404100a0c1413]⟩,⟨2,0x62003bee6f1ea0ce08,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1227169e129f45fb768,0x1000101111200,[.raw 2 0x1fdd57f 25 0x13a020c0419394b3519334b2f012b012814100a0f140e6413]⟩,⟨2,0xcb834d99c11a96f714,0x110101010002,[.raw 2 0x35dddff 27 0x134022404053a0a3814321e310a2f14241e23041f021904161915]⟩,⟨2,0x83030ff44fde6725c4,0x111010000211,[.raw 2 0x3577ff5 25 0x19394b3519334b2f012b012814100a0f140e6413013a020c04]⟩,⟨2,0xd95836ed9f11773cf4,0x101121100,[.raw 2 0x3fdd75f 25 0x13a0232381932192f012b0129192514180a100a0e0a0d4b15]⟩,⟨2,0x7205b2dd93bef2b16a,0x1000101121100,[.raw 2 0x1fdd75f 27 0x13a020c0405390f380f350f2f0a250a2402190218040f020d1415]⟩,⟨2,0x6f224c61e3fd416a06,0x101101010002,[.raw 2 0x375ddff 27 0x12d02053a0f3805370a31052f1e24142302190416040e0a0c1417]⟩,⟨2,0x1badf132c33cf5179c0,0x1111010020011,[.raw 2 0x1577ff5 25 0x32381932192f012b0129192514180a100a0e0a0d4b15013a02]⟩,⟨2,0xf84e1b8b1e97f019a2,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d0224022306012f020c020306]⟩,⟨2,0x2fead2be2842a458f6,0x111210000011,[.raw 2 0x3577ff5 18 0x13801350131012f012502240c013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4736.length) := [(0x7e9c7d115e52053e8,13,40),(0x54e9b5cea8eff163108,14,14),(0x16cbf6e319215f4b3ce,14,52),(0xd406ed9271dba41f908,15,56),(0xda645206402ddb84d6a,15,58),(0x7ce68a0d0bc554131e4,16,56),(0x10c4ffac433ab6fa662,16,58),(0x36bfe1f7d3fe13490ba,17,58),(0x23ae099838c0c0ea5a6,18,45),(0x38f6bd9c948301fd514,18,58),(0x135205ca05ad3bb3998,19,58),(0xc1e784332c861684b0,21,57),(0x32cf7a3c00d75298728,22,47),(0x4adc76d104861150d74,22,57),(0x1709b5a50696a0a9e8,23,23),(0x26b91d944947fae15e2,23,55),(0x5ca27f84e2fef52a50,24,40),(0x234cdc17bfad9d34cd8,24,55),(0x458184870840b48bdb0,25,25),(0xe618642451bd1e71e6c,26,36),(0xf3b36bd7c28ecf92ab6,26,49),(0x6e7008745c08302408c,26,56),(0x2276446380fa9274e2a,27,56),(0x967caaf6fbc86ceaafc,28,36),(0x51a6347e4b8de428114,28,57),(0x16c86ddcf17bb180b72,29,45),(0xb5eb7a14520cfa1cc26,29,53),(0x66b1bfc16cf7bbf997a,30,57),(0x147714a999961f16600,30,58),(0x275e400b0b67cd73f8,31,31),(0x309acd31a540bb3b4,31,40),(0x195c2983eef2e9991e,31,43),(0x4dc631f44da5b843e78,31,55),(0x90020e533f4dbe5de82,31,56),(0x181c0485364f5f1e394c,32,36),(0x2c6aa98264da6b13cbe,32,57),(0x1559fe011920abbda44,33,36),(0x66438bfe04bbdce0aee,33,56),(0x482e35fcad3f860ff52,33,57),(0x12fb8446c540fc8b034,35,43),(0x29445ebfcbc28c8b92e,36,38),(0x28485260ff15072f406,36,41),(0x43e0da66eafe3ae3812,36,42),(0x1d38e807ce95b541b4,36,43),(0x199d1c8f87acabe5e,38,40),(0x6cd26a47abf6519819,38,57),(0x42f23da955f47683e,40,45),(0x12404482f2a1fdd6541,40,47),(0xaed5d46a18d2f72b06,40,52),(0x26ae2c041c27d59cdb,40,54),(0x1cdd3cd134909c3af2,40,55),(0x12bd31b8dc7fcc8d79c,40,56),(0x1359384b82e3d702fb6,41,49),(0xc6587ffd097827fa6f,41,55),(0x156a8501d00f31dbe0e,41,56),(0x8997aa43419d14edf1,41,57),(0x57d7f87ba3d80aaa94,42,47),(0x744bad87c85f5fa74f,42,52),(0xd7173b24c079db58e3,42,56),(0x115179fdc23c0670b0a,42,57),(0x237bc0331226cfb65,43,43),(0x1141b0ef2c2a04d10d1,43,49),(0xd2fdf8a47cd03b6288,43,50),(0x4d172742eb241d7b2f,43,51),(0x1010a9d4bf487f859f0,43,53),(0x3a7f339a89e6939caf,43,56),(0x1f1ce9911df7652400f,48,58)]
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
theorem conclusion : AffineWireTree.Solves t4736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4736

namespace W113Vega13.C08.N4738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33873b6,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0x4c76016,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0xcec1c58,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x7252a,0x1110201010001,[.raw 2 0x15fddfd 12 0x1340224020c060139020104]⟩,⟨2,0x77cc4f5,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013a020604]⟩,⟨2,0xdee307,0x200101111100,[.raw 2 0x3fdd55f 8 0x130020604013a02]⟩,⟨2,0xc5c8dca,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x3245441,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x26506b5,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xb6db41,0x12110101100,[.raw 2 0x3dd775f 29 0x1c83919374b3419337d2f012b0528322701262820461402f717013202]⟩,⟨2,0x4d879eb,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x15d4d4,0x1012110101100,[.raw 2 0x1dd775f 23 0x1937193419333231022b0128012628140a0e7d13013502]⟩,⟨2,0x163282a,0x1010111102100,[.raw 2 0x1dd57df 10 0x1370201380135013106]⟩,⟨2,0x46dea68,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xefe764,0x1010111100102,[.raw 2 0x1dd57df 15 0x1937012b012a190701380135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4738.length) := [(0x33ea9,0,0),(0x67f6b,0,1),(0x67fda,0,2),(0x680ba,0,3),(0x67a22,0,4),(0x67f21,0,5),(0x680ce,0,6),(0x6816a,0,7),(0x680e6,0,8),(0x68116,0,9),(0x6810c,0,10),(0x680b3,0,11),(0x680c9,0,12),(0x33f79,1,1),(0x67f2b,1,2),(0x67f79,1,3),(0x67f0f,1,4),(0x67e82,1,5),(0x67ee5,1,6),(0x67fb1,1,7),(0x67fe0,1,8),(0x67fac,1,9),(0x67fa5,1,10),(0x67edc,1,11),(0x67f26,1,12),(0x24e353c3,1,56),(0x33dee,2,2),(0x67f1c,2,3),(0x67d88,2,4),(0x67b91,2,5),(0x67e84,2,6),(0x681f0,2,7),(0x6823c,2,8),(0x68216,2,9),(0x681d6,2,10),(0x67d77,2,11),(0x67efb,2,12),(0x33f35,3,3),(0x68064,3,4),(0x67eb5,3,5),(0x67e90,3,6),(0x67eaa,3,7),(0x67e9d,3,8),(0x67ebb,3,9),(0x67e76,3,10),(0x67ea3,3,11),(0x67e9d,3,12),(0x1b1b005c,3,25),(0x8e85a118,3,35),(0x4b09218,3,38),(0x33ea4,4,4),(0x681f9,4,5),(0x680a8,4,6),(0x67ffa,4,7),(0x68052,4,8),(0x680a6,4,9),(0x680aa,4,10),(0x68089,4,11),(0x680a7,4,12),(0x111ade7e8,4,36),(0xbe12a65a,4,57),(0x34059,5,5),(0x67ec7,5,6),(0x67d2d,5,7),(0x67fb8,5,8),(0x67f8a,5,9),(0x67fb5,5,10),(0x67d64,5,11),(0x67eac,5,12),(0x33f78,6,6),(0x67ec6,6,7),(0x67ec9,6,8),(0x67ecb,6,9),(0x67efa,6,10),(0x67ee9,6,11),(0x67edb,6,12),(0x277f723,6,40),(0x3401d,7,7),(0x67d78,7,8),(0x67d78,7,9),(0x67d94,7,10),(0x68037,7,11),(0x67ea7,7,12),(0x33e93,8,8),(0x67d1c,8,9),(0x67d35,8,10),(0x67f6f,8,11),(0x67ea4,8,12),(0x33e88,9,9),(0x67d3d,9,10),(0x67f73,9,11),(0x67ea2,9,12),(0x33ea9,10,10),(0x67f99,10,11),(0x67eb9,10,12),(0x33f6e,11,11),(0x67eca,11,12),(0x33f63,12,12),(0x169f7180,15,54),(0x62364e2,16,56),(0x59bc17e8,17,36),(0x1cd1bc7d,17,50),(0xcb874f5,17,53),(0x1dd1f796,17,56),(0x92dd218,17,57),(0x10960b,19,36),(0x25b4a0f3,20,49),(0xff4aaf5,20,50),(0xab7014f,20,54),(0x9ace575,20,56),(0x1b81b379,20,57),(0x11159cb7,21,55),(0x3f4a72b,22,49),(0x161a4ef,23,54),(0xf76141e,23,56),(0x230d21ca,24,35),(0x388b031e,24,36),(0x527ff7,24,40),(0x7aef040,24,50),(0x165f2d8b,24,51),(0x29329e9,24,56),(0xb9126e,24,57),(0xa8b5009,25,25),(0xe5fd3,25,40),(0x144c9be4,25,49),(0x12236a5a,25,51),(0x26da769f,25,57),(0x26d066d,25,58),(0xddf7f89,28,36),(0x1cbc8a3f,28,53),(0x4a337be,28,54),(0x145c5335,28,55),(0x1979559,28,57),(0xbd6a66e,29,36),(0x18f8741,30,54),(0x16f11088,30,55),(0x1cc6f01,31,55),(0x17ba8c57,31,56),(0x1f107a32,32,36),(0xfc971b0,32,49),(0x20de27f2,32,57),(0xe4f1b9d3,34,36),(0x2c341862,34,57),(0x78dc0dd,35,43),(0x103b200,35,47),(0x6d8d10a6,35,59),(0x1962dc6,36,43),(0x6a1226e,38,49),(0x23384c0,38,50),(0x8e5664,38,57),(0x2f6604,40,43),(0x70ba2,40,47),(0x281ca5d,40,59),(0x1dac42e,41,54),(0x98769,41,57),(0x2fd2618,42,55),(0x18ea7,43,43),(0x623e8511,47,51),(0x17f96ef4,47,58),(0x1ad387e7,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a777d,![1,2,0,0,-2,2,0,-4,1,1,1,-2,0]),(63823,![4,-4,-40,0,-8,-20,0,15,24,24,24,-13,0]),(0x247a470,![4,-2,2,0,-1,-2,0,0,0,0,0,-1,0]),(0xcdc4e3,![3,3,3,0,-4,1,0,-3,0,0,0,-1,0]),(0x7af5f,![21,-3,-7,0,-20,-40,0,25,17,17,17,-2,0]),(0x129940,![39,10,6,0,-40,-24,0,-3,16,16,16,-14,0]),(0x151859,![14,4,19,0,-16,-39,0,40,-2,-2,-2,16,0])]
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
theorem conclusion : AffineWireTree.Solves t4738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4738

namespace W113Vega13.C08.N4739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1948decdd8f5f601de83a,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0xf47de8140798183417f6,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0xe563b9c02e8fd0856310,0x1101001010012,[.raw 2 0x177ddf7 35 0x13202643b323a01af3901e137029333322f172b032a05287d27461f1e161414048d1b]⟩,⟨2,0x2f839234be1bb455ffde,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13502013a0137013006]⟩,⟨2,0x893c5bc5287bc430fe36,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0xb53c0e0a863ab020c30a,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,0x402d8b970c220e7e9e160,0x1211010000011,[.raw 2 0x1d77ff5 8 0x13a020130020604]⟩,⟨2,0x305b681b3538c3db8908c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013a020604]⟩,⟨2,0x2b8698495effc16608eb6,0x110100001112,[.raw 2 0x35dff57 19 0x1330132012f022402030a193b012b01261907]⟩,⟨2,0x5efd591a7b27e6f77976,0x101000210011,[.raw 2 0x377fdf5 8 0x135022204013702]⟩,⟨2,0x104800de5b69420be2a4c,0x1001011210001,[.raw 2 0x1f75dfd 13 0x193b012b012619070133020104]⟩,⟨2,0x441a1a8aff6e0f904fbb2,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0xfdad608e6d91c9c77a,0x1110201010001,[.raw 2 0x15fddfd 12 0x1340224020c060139020104]⟩,⟨2,0x3bdc276e33aefeec587c,0x1110100011002,[.raw 2 0x15dfd7f 20 0x138013401310224020c0a013b0130012f020608]⟩,⟨2,0x1fd5042c18f4dd218c254,0x1001010111002,[.raw 2 0x1f7757f 23 0x193b19381931012b0126190b01330132012f022402060a]⟩,⟨2,0x9ef43593cfacff137512,0x101000010211,[.raw 2 0x377fdf5 10 0x1320130012f06013702]⟩,⟨2,0x16f68d94f6cf7e0c27d82,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x818389c9078131a69c1e,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x22642cbc0ceaa54905dc,0x110101000112,[.raw 2 0x35ddfd7 23 0x1330132012f022402060a193b19381931012b0126190b]⟩,⟨2,0x701acb518ba33ad5a19a,0x1210101110,[.raw 2 0x3f77757 12 0x13902010401340224020c06]⟩,⟨2,0xd24bb66b78557f096388,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x357f84628979fce212c4,0x11010000112,[.raw 2 0x3d77fd7 23 0x12f02193b1937193332321930012b0128322432033213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4739.length) := [(0x2a9245f251908c2f566fc,12,15),(0x1d9fe69178b78628d7c6,13,40),(0x61ee520e6e58c3215b20,13,45),(0x1f1c68deac876e29dedde,13,49),(0x2378efb08c209d1ee085e,13,50),(0x60b9e149002b8fbb9d6c8,13,58),(0x209c6686c8bf5602873f4,14,14),(0xb3975af6b2c88dc18acc,14,20),(0x782cedb4ec584a9b8350,14,29),(0xceb47d22411f09d9702e,14,47),(0x69a147b3bb78a43407996,15,56),(0x1f5d15e0ccb6b19a089de,16,50),(0xb140c99e933a7b8307dd8,17,36),(0x2f84a34404f75573f135a,18,53),(0x78963b6cfb537d9a987ba,19,53),(0xb28dba789c5b574753dfe,20,49),(0x3b61ebc13b89ecb1ff11a,20,59),(0x3fd09ac869941ecc8708,21,47),(0x3b3bb0a13bb369f874ab2,21,57),(0xb0fff6d062c4d0a158dba,23,56),(0x1a14ec6abe75c31f3020,24,40),(0xbd10a3934428a476350b6,25,51),(0x11952214f96a64ad9ed312,25,59),(0x6b81ae99a2348d155790,26,50),(0x2a4466e335526035fb7f4,26,56),(0x23adf15a72d2b13f8f1b2,29,45),(0x106a5aa63e9e85b7d3b9a,29,47),(0x14d1e5232f0dce4724900,29,57),(0x14349075933ab3923d36c,29,59),(0x31fdfbb7ea78d868c11e2,30,51),(0x6e79a409577d8e6ffc6e4,30,56),(0x1f4a9a8ee851921a0ce94,31,31),(0x1f3823fed0ece62e37720,31,45),(0x176568a587b336a531190,31,52),(0xcd7696f76766170b6be0,31,54),(0x280be1f6fc9c0f6f62d76,31,56),(0x366381923a3be1d6b43f8,32,32),(0x4318f12bf1ef5a16fddd4,32,51),(0x8f46549cce7a8ef8bf1c,35,43),(0x1a0d8e4db6993ea145eec,36,38),(0x97cdaff935c42af5e906,36,40),(0x39c1c7df9684c54830d38,36,42),(0xf52c49a4ac6f702d1f58,36,43),(0x10b3dd5944ee797000e11,38,45),(0xa1ce311f7524bfd96952,38,49),(0x3e20f014428024fba9d3,38,55),(0x9fe1c5970e45a3983a6b,38,56),(0x93127f51e61e9de9a57a,38,57),(0x301d050a745e1f2d6eca0,38,59),(0x7a32842ad4915005a0908,39,51),(0xda5904f4fcf7e591c78,40,43),(0x7979a92e27bb4bbf2f4,40,47),(0xf3b9d942768fc45a04d,40,54),(0x8705ca81f46b65f5f8fe,40,55),(0x380b039644b98125fe6b,40,56),(0x60fe1977c44971f40eb0,41,49),(0x8383429a65ac38b4779b,41,57),(0x21278576edaced2e1bcb,41,59),(0x134f99430d0bd29d6aa2d,42,47),(0x13aeafad3bfded74cb37b,42,54),(0x2dd698a6fa789fe08cbe,42,55),(0x721ebfc7b9e7a128a24,43,43),(0x10b50b0f5b092131e9584,43,50),(0xd367d0397a711292ae44,43,51),(0xd421f43d0605b0ae024d,43,52),(0x638fbdb9032ba59d6ff,43,54),(0x3e0279a6d38e045eab8e,43,55),(0x126b2849894339ca0b639,43,59),(0xe2860173befafaf6eeb9,47,52),(0xe182f3e8fadf351de6b6d,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4739

namespace W113Vega13.C08.N4741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x80563fc1727e8938b405c,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x4f01ff7d2e6411cb9f1ea,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x23ff6fc3f26e20b78e7f8,0x110101010002,[.raw 2 0x35dddff 18 0x134022404013601320231012f022402230c]⟩,⟨2,0x42a3044806798399689e2,0x1101001210001,[.raw 2 0x177ddfd 17 0x193819333232012b01283223320d012702]⟩,⟨2,0xad17ff64ffcfc148f0ac,0x101002010011,[.raw 2 0x377fdf5 6 0x13502013702]⟩,⟨2,0xbf9be0deaf988d89950e,0x101001020011,[.raw 2 0x377dff5 13 0x13502012b19270126320c1909]⟩,⟨2,0x20b95a1285a61d14078ca,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x9b97a7821f9abc027204e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x135020133020c020706]⟩,⟨2,0x21be4cec8147f9f3392e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x373f5aac0316bbe8a7cf2,0x1110210000111,[.raw 2 0x15f7fd5 23 0x5310f2f0f2d012b2824021d10100a0e1e0c2813013902]⟩,⟨2,0x13bbce82d38130a095f2e,0x100101111002,[.raw 2 0x37dd57f 16 0x1360131012d022402230a012f020c04]⟩,⟨2,0x527b1f3c2df6d1887a9a2,0x110210000111,[.raw 2 0x35f7fd5 27 0xf350f33282f192d012b4624021e1210080e1e073c150139020c04]⟩,⟨2,0x26a258b7a516e6bbba6bc,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x19b6bc4adb42b414c5aa4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x399349a8c47c9742be9ae,0x1112010000111,[.raw 2 0x15f7fd5 21 0x19333232322f012b01280a181410140e4b11013902]⟩,⟨2,0x19f4b4d396414db62662,0x10110101102,[.raw 2 0x3dd775f 38 0x193901c8374b3604bf3302ac3102c52f132b0928322702ac246e1f018c191e16058a1b013202]⟩,⟨2,0xace48a16c9736034dc2e,0x1001010101112,[.raw 2 0x1f77757 18 0x13601320231012f022402230c0134022404]⟩,⟨2,0x4de154b201e1f8b4bd01c,0x2101111000,[.raw 2 0x3fdd57f 21 0x1390219333232322f012b01280a181410140e4b11]⟩,⟨2,0x267818a78710224da89e8,0x1101211000,[.raw 2 0x3f5dd7f 29 0x139021936442b252a01280cf22314201e1a05b21002d40e0a0d0dbd15]⟩,⟨2,0x1fda6e7127a5dfb473830,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x19d32af8ec8c644b45ea0,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x1e8d5f286777ec60badba,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2180d95a787c6b87f2cde,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6bc950a3489dfed88066,0x1010101112,[.raw 2 0x3f77757 20 0x13601350231012f022402230c01340224020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4741.length) := [(0xfb9b4af86688b317488c0,13,14),(0x3cf75539d0eebca8914f0,13,31),(0x16669deb12185897eba6c,13,43),(0x69bd837935165201e20a0,13,48),(0x61108f8b0a35143bdfe88,14,14),(0xf9d4625258ea65377eb4,14,31),(0x6e001c6f3e4940043d02,14,43),(0xe6464b5f5ceee1a53244c,16,16),(0x332859dfc42b782f3ffbc,16,22),(0x62d9081c447957dbae7a8,16,31),(0x3611d3085a4aa2ad26404,16,43),(0xad51c8f2d6ec134baccec,16,54),(0x3d9bcda81bf0e85afab2e,17,50),(0x17d782e4e771e5a963fee,17,57),(0x21002d33d80ad9e0cfe94,18,25),(0x337499c21d80f3f4f0bec,18,54),(0x1dc7669f82333f696ace,18,57),(0x24f07d9567b6be281db50,20,22),(0x5f9e3b97cffec1aa9707a,20,55),(0x2a99114f53e99243f071c,21,49),(0x3831395cd5a5a87237c04,22,25),(0xa21cb3c76f6588ad64b0,22,39),(0xe8be2f2c006e12909a5ba,22,47),(0xea67b545d4401b77badc,24,32),(0xb62609f9408c3969b730,24,38),(0x2760f6fb0230d4e4da32,24,43),(0x5138d3e11a0d3d17a665c,24,54),(0xef90d714fa86bc94a6a7e,24,55),(0x1eff7d14f6cfbe2dd5d952,25,49),(0xe0d124aa27412f3c459c,25,51),(0x9446d9e76a8b57dc933c,26,43),(0x22efdf10e8b5c6700f7c6,26,54),(0x7340b4d8595ab395a6c28,27,53),(0x70fe77d0baef0ac87696e,27,54),(0x95582c1a4e36979293bf6,29,53),(0x207dc21ee56eb8f7128f8,29,56),(0x100619ac9d791c4699c776,29,57),(0x4d4a624fd6962bd98dae8,30,31),(0x9d91d8bd3169c1af881b8,30,47),(0x27b6fedac114c302e4f40,30,51),(0x32e361825178c4de90d14,31,33),(0x44bf9271bddeb887a7fa,31,43),(0x1144f5cf7d14a7a3184546,33,48),(0x360b3689753305ee98f7e,36,38),(0x5358e42ade93f3b482a66,36,40),(0x5818f5ea8540e82b24006,36,42),(0x5265e5eb4f46c824b95,38,38),(0x177ab238e3b2cf4214ad0,38,48),(0x153b356eb917dc53bd4a8,38,51),(0x36a95d90fbe29f9ebb74,40,43),(0x289a32bced13a32979c50,40,47),(0x34e7e8c00cce675061505,40,54),(0xb3a84e2375d77f356e1c,40,55),(0x253eb77bb5eed900f9505,40,57),(0x2086731af28bfc4ce203,41,49),(0x2bd4b3bef80366059a31,41,51),(0x114655a0cafadc980ae,41,55),(0x10a9ad1123c11b1fe40bf,41,56),(0x2e72df42f62b0e882f631,42,47),(0xc50fe3cba48a3af0a7b,42,53),(0x1d628571b81f4c5788404,42,54),(0x917103fdb8e43ce767e6,42,55),(0x188eddf848d3c30440d6,43,43),(0x1f48638a2dc4cd49548a4,43,48),(0x882533eb440155c197fd,43,50),(0x14d3a494740205f820dd3,43,53),(0xd2c631700b4cc89bdd3,43,54),(0xd742407d23bf7cc9560d5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4741

namespace W113Vega13.C08.N4742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2211f,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,13306,0x102001010011,[.raw 2 0x37fddf5 23 0x135021937193419333231022b0128012628140a0e7d13]⟩,⟨2,0x1c81a,0x101001020011,[.raw 2 0x377dff5 13 0x13502012b19270126320c1909]⟩,⟨2,0x1f4f9,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x291fb,0x110201010001,[.raw 2 0x35fddfd 12 0x13402240401320131012706]⟩,⟨2,18445,0x1101001210001,[.raw 2 0x177ddfd 17 0x193819333232012b01283223320d012702]⟩,⟨2,1042,0x1012110101100,[.raw 2 0x1dd775f 23 0x1937193419333231022b0128012628140a0e7d13013502]⟩,⟨2,0x272fb,0x100100111200,[.raw 2 0x37df57f 10 0x1300201370132012f06]⟩,⟨2,0x35096,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,14628,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013902]⟩,⟨2,21829,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4742.length) := [(12024,0,0),(24602,0,1),(25641,0,2),(25028,0,3),(23773,0,4),(24455,0,5),(25155,0,6),(24331,0,7),(25938,0,8),(25953,0,9),(26114,0,10),(25305,0,11),(24747,0,12),(71866,0,36),(11871,1,1),(25431,1,2),(25194,1,3),(24375,1,4),(24413,1,5),(24997,1,6),(23623,1,7),(25900,1,8),(25927,1,9),(25702,1,10),(25721,1,11),(23803,1,12),(12525,2,2),(24615,2,3),(26332,2,4),(24746,2,5),(24828,2,6),(26596,2,7),(23459,2,8),(23400,2,9),(23701,2,10),(24840,2,11),(25868,2,12),(12537,3,3),(25063,3,4),(25447,3,5),(24899,3,6),(24949,3,7),(24866,3,8),(24829,3,9),(24702,3,10),(24733,3,11),(24963,3,12),(12691,4,4),(24684,4,5),(24998,4,6),(25380,4,7),(24450,4,8),(24485,4,9),(24479,4,10),(26030,4,11),(24518,4,12),(12829,5,5),(24940,5,6),(23752,5,7),(25634,5,8),(25639,5,9),(25085,5,10),(25232,5,11),(23892,5,12),(12453,6,6),(24926,6,7),(24922,6,8),(24941,6,9),(24889,6,10),(24904,6,11),(24924,6,12),(0x1c377f,6,44),(0x1db67b,6,52),(12689,7,7),(24503,7,8),(24504,7,9),(24483,7,10),(26584,7,11),(24324,7,12),(0x34c128,7,36),(0x820c3,7,50),(12767,8,8),(25479,8,9),(25571,8,10),(23525,8,11),(25524,8,12),(12762,9,9),(25548,9,10),(23520,9,11),(25525,9,12),(12870,10,10),(23653,10,11),(25489,10,12),(0x453674,10,53),(12373,11,11),(25946,11,12),(0x5a38b5,11,36),(12028,12,12),(0xa8a1e,12,25),(0x37df9,12,49),(9076,13,43),(0xa55ff,13,49),(0x30b48,13,57),(40068,14,25),(47820,16,54),(0x6f6b0,17,53),(0x4df1e,17,54),(4540,19,54),(0xc3215,20,49),(0x34abe,20,55),(0x1c9d7,20,56),(77645,23,55),(0x70fed,24,49),(0x1f845,24,50),(0xe3b06,24,51),(0x6bc0a,24,53),(0x5f79c,24,56),(19053,25,43),(0x9117d,25,45),(0x52e4d,25,47),(0x75875,25,49),(0x4746f,25,50),(0x365df,25,51),(7458,25,52),(0x4de47,25,55),(0x95adf,26,36),(0x53967,26,54),(0x75eb1,27,54),(0x2f16a,27,55),(0x2df10,28,54),(42341,28,55),(0x22039,29,49),(0xc1e2f,29,53),(58856,29,55),(0x3656d,29,56),(0x946b5,30,52),(7920,30,54),(0x9600b,30,55),(0x2bfc5,31,36),(35420,31,47),(0xfc713,32,49),(0x2c2bb,32,53),(0x14d5df,34,54),(0x13857e,34,55),(0x1a6ec1,35,47),(75452,36,43),(0x4d955f,36,51),(0x2f721,36,57),(11528,37,43),(0x55dd5,37,55),(4052,38,43),(562,38,53),(0x97b46,39,45),(0xb9cde,39,52),(0x473cf,39,55),(3188,40,43),(47046,40,47),(28856,40,54),(43,40,55),(19394,43,49),(67817,43,53),(44612,44,52),(0xe260b,47,49),(0x3bd8f,47,51),(0x2c86c,48,54),(0x10d414,49,50),(0x237544,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(650,![20,13,-39,1,-28,15,0,-40,37,37,36,-35,-2]),(4199,![11,-40,-12,3,35,-2,0,-15,1,1,-3,-10,23]),(3627,![21,-1,10,-16,-11,-40,0,15,3,3,19,-2,20]),(624,![19,40,-29,-6,11,21,0,29,-20,-20,-14,-33,36])]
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
theorem conclusion : AffineWireTree.Solves t4742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4742

namespace W113Vega13.C08.N4744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1fa0d61b07bc620,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,0xba8bed0647cf18,0x1101001210001,[.raw 2 0x177ddfd 19 0x193619333232012b012832233206320f012702]⟩,⟨2,0x1023a23307bd1860,0x2100111000,[.raw 2 0x3fdf57f 24 0x13702012a02260a210a1f0a1a0a160a13380e0a0d01a513]⟩,⟨2,0x5797a90e6eb1520,0x1002100111000,[.raw 2 0x1fdf57f 23 0x137020c040534192f192c012b0c1e021b021a160e3c11]⟩,⟨2,0xd3823645e96fa20,0x1200111000,[.raw 2 0x3f7f57f 27 0x13702032a02fc2428210a190a18141714100a0f600e0a0d028915]⟩,⟨2,0x117e71104d15140,0x2101111000,[.raw 2 0x3fdd57f 31 0x13702060403db3719351930152b0128141d1418141601dc1003ae0e04bf15]⟩,⟨2,0xd155e746aea3d28,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8128a36c1885620,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x42eb091906462c0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x6159b5593210d00,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x269e4f67e49cee0,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013502]⟩,⟨2,0x209dad4bf1bf60,0x1012110101100,[.raw 2 0x1dd775f 33 0x3237323319314b2f0128042632240a1f0a170a160a15141401c80c01af1b013502]⟩,⟨2,0x68fcaeafcec9f80,0x1112010000111,[.raw 2 0x15f7fd5 31 0x3db3719351930152b0128141d1418141601dc1003ae0e04bf150137020604]⟩,⟨2,0x4215f31240887a0,0x1110211000111,[.raw 2 0x15f5fd5 27 0x32a02fc2428210a190a18141714100a0f600e0a0d028915013702]⟩,⟨2,0x28562d679d5b6c0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x4056b43519b8300,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x30541792f5faa40,0x1001010210011,[.raw 2 0x1f77df5 28 0x4b374b364b35062b01290a1a3c191e163c101e0d01fa150133020604]⟩,⟨2,0x180a69a1efa5c40,0x1110100201100,[.raw 2 0x15dff5f 33 0x133020c041937193501fa2f01e12c0b2b0126781e0a1c0a1b0a1a01e61904bf17]⟩,⟨2,0x60f2d40b07be700,0x201011010011,[.raw 2 0x3f75df5 10 0x1350207040133020c04]⟩,⟨2,0x15a24d162b785140,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x394327d1a7656e0,0x1110210000111,[.raw 2 0x15f7fd5 27 0x5360f2f0f2d012b1e24021f021d1010080e280c28150137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4744.length) := [(0x26f40e6870167040,2,32),(0x4cffeb1ccc66c80,3,3),(0x1c798ea989e9f500,3,13),(0x18203e758909dc40,3,16),(0x290de82aec2c0c0,3,24),(0x2e7efb5b488d2100,3,31),(0x37e7634f8da5fd70,3,39),(0x509e0b7cefee1b80,6,20),(0x41b8cfe50b97e180,6,28),(0x7b8fa8241a01940,6,29),(0x9e7f64b60c2e17c0,6,32),(0x680df32be397c20,6,38),(0x2c028887ae09c80,6,41),(0x2bca0b3e292028680,6,55),(0x1fde5cb80fb67fc0,12,20),(0x6e1467af7f34f1c0,12,24),(0x443b2222afd9df00,12,26),(0xac04ad318a7e940,12,38),(0x576d004d48aeb00,12,41),(0xba5e1912a4781c0,13,14),(0xe2bd4238137a200,13,35),(0x9868bab763b2760,13,49),(0x2c734ec056e4d7c0,13,55),(0xfa1f1ecd4071340,14,35),(0x11ea4b071c0700c,14,43),(0x5620cc2e54c3ee0,14,47),(0x11279cc036d950a0,14,53),(0x1dbc5b9a9b173d4,15,43),(0x1241645cdfe262,16,43),(0x165d417c970355e,17,43),(0x1fc0330ba1ad9340,17,50),(0xf9efe0ecd51134,18,43),(0x681786d4aa9da0,19,50),(0x13bc151980791fa,20,43),(0x37083009910a4ce0,21,50),(0x9af27ed47da2e00,22,25),(0xf666238f5ae280,22,36),(0xf44127e7749a26,22,43),(0x3cf6b11627e0fc0,24,24),(0x2814844a5c5ed640,24,35),(0xc89016cef1e170,24,43),(0x13a9b18e366ee00,24,47),(0x245e20d498d542a0,24,55),(0x182bb990db04fd80,25,25),(0x21a999dd6c99cb00,25,31),(0x4de22f6a17a520e0,25,47),(0x39712d3b8bc1c200,25,49),(0x33a8bdbce934ae0,25,55),(0x10ce4f842974a66,29,43),(0x185541abe5639530,31,39),(0x37419ec7e7340,32,32),(0x2c8eaf70facf1680,32,35),(0x1217189d8d5bce0,32,50),(0x3a876a5320f14740,32,51),(0x171cebbb19ca29e0,32,53),(0x13df585f97045500,32,54),(0x1e72fadb3f62600,33,43),(0x803ffc31e42eb350,36,39),(0xa7ad79a9aa43530,38,47),(0x39b6a5f4c6ceda0,39,49),(0x10b850019374446c0,39,51),(0x648a1a29cc8704,40,43),(0x223c7b1bf41f650,42,53),(0x6ac388ec36cebbf,43,50),(0x521ab3b265fe0b9,43,51),(0x5cb7ddb081cb275c,47,47),(0x11226f0f22a5a1d0,47,54),(0x557160b6f5c2d70,50,50),(0x3117b9c0b9c3f2e0,51,53),(0x379022706c9e0db0,52,53),(0xf158ac0be81b78a4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4744

namespace W113Vega13.C08.N4748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x102a8b59acaea9b0bc050,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x1c7b3b5e1c9024cd498c,0x110201011001,[.raw 2 0x35fdd7d 12 0x13402240203060136020104]⟩,⟨2,0x194250583fb242574bd4,0x110101010002,[.raw 2 0x35dddff 31 0x134022404193a193850351e326e31012b6e243c23021f021a221664037319]⟩,⟨2,0xf0c1030cd6efc84a078,0x1010110100102,[.raw 2 0x1dd77df 36 0x643a01c83601c8334b2f0d2b082804d824281628150a14320e01960c0390190135020304]⟩,⟨2,0x7953eb6cb92e60b97464,0x1010112100100,[.raw 2 0x1dd77df 14 0x13a013401310224080135020304]⟩,⟨2,0x21112c908402154f5b20,0x110102010001,[.raw 2 0x35dfdfd 14 0x134022404013a01350131020308]⟩,⟨2,0x1566d54e6d7b6c6e9f5c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x7dbdda0504531b9fccb0,0x201001010011,[.raw 2 0x3f7ddf5 21 0x13502053919371e331e3101280c100a0f0a0c5511]⟩,⟨2,0x2e0ef5a42c689b959258,0x102001010011,[.raw 2 0x37fddf5 25 0x13502193a323419334b31022b012801260a1f2814320c7d15]⟩,⟨2,0x24d19e0a2be1c58c8dd8,0x102001011011,[.raw 2 0x37fdd75 38 0x13502030402933a06a03604f1340196330c2b0628012603f4240a1d02c014320f3c0e08b319]⟩,⟨2,0x5ce1ffca2dd84f3e1a8,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x132020a391e3823330a31052c012805270a1e0a1802104615]⟩,⟨2,0x2e5569de6b40159c464,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xd92ba540c6c1ab15ef4,0x101002010011,[.raw 2 0x377fdf5 14 0x13502013a01340131022402030a]⟩,⟨2,0x18451281ca2495d9d3f0,0x1101001010012,[.raw 2 0x177ddf7 29 0x132020a3a0a3932330a31192f012b05271e24061f02190e1706163719]⟩,⟨2,0xfd66550a289eb2a26d8,0x1101001210001,[.raw 2 0x177ddfd 36 0x1963a01963902ac3601963401963303db32072b012a0126058a2301be1206a017012702]⟩,⟨2,0x58c057486f610b5098dc,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x4d1778843b2c8c6dd184,0x1001011210001,[.raw 2 0x1f75dfd 33 0x7d3a7d3919367d3401e131062b012632236e19141732120a0e03c2190133020104]⟩,⟨2,0x1ea088f01dfdf8d45714,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x295c18d6b5ac569bbc98,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020138020c04]⟩,⟨2,0x20df278e6b32417b72b4,0x1001010100112,[.raw 2 0x1f777d7 35 0x193a1938233632351e331e322d31012b3224021f021a0c191616551b01340224020306]⟩,⟨2,0x4b932433fe1e172b8184,0x1001010101112,[.raw 2 0x1f77757 31 0x193a193850351e326e31012b6e243c23021f021a2216640373190134022404]⟩,⟨2,0xb94f6d9119a69c8eddfc,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x35f0a328161beb61b84,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x3c6f06ec8bbb6bdd33ac,0x110100000112,[.raw 2 0x35dffd7 39 0x1330132012f0224087d3a7d397d347d3201fa31062b012602ac233c1978170a0e06d20304bf19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4748.length) := [(0x513d0cb30abb92ea5aa0,3,38),(0x3cab1d8460dcf73a86f8,3,40),(0x2d12a14b2cad5f4d3874,3,41),(0x5307abd4fb185d7cc094,12,43),(0x3f171b9bfcdacfbfb5f8,13,14),(0x19d35476cf55ae6223e4,13,54),(0x15ef7692a4d8cf8631f9c,14,57),(0x2b76440a9940748535a70,15,36),(0x11c5a770ac8453c3d2564,15,50),(0x3fc427629a13454933d0,16,31),(0xdd7448a51fbd22aa5d7c,16,55),(0x2fc8b60d406a8920e9b0,16,56),(0xd91c094963779ae9484c,16,57),(0xd17fc28d0445fcb31b8,17,32),(0x172f0cee35c342acf8b14,17,50),(0x9c0f66cb4c4d46fc054,18,43),(0x3be0a8d1a1bf4e8d3844,18,58),(0x4e3b0fda2dcabbe870c,20,47),(0x7b8aa5e968e986e170d0,20,49),(0x19d38e288b9329f535214,20,54),(0x9c16d42c238f5bdfcac,22,54),(0x3233ed9362bcc7ce140,23,40),(0x1ff4f57d4289631e9fb6c,23,52),(0x257de1fed08fdc57ddd84,24,48),(0x7b74983d5812e40702dc,24,56),(0x2e3e6b540f50dbc8ef47c,24,58),(0x611670f9d8cbb0692198,25,25),(0x18dfc53d834d0758c0,25,40),(0xc37dc1b0dbf1e02995a,25,43),(0x4ba18b2fb19e85fd479c,27,47),(0xe6a462b83a1991dc1140,27,58),(0x7fdc08e8d7d0d1a62d3c,28,58),(0x3be9e776ba3d27b1e7fdc,29,45),(0x83700e9e5a297a6abadc,29,52),(0xbbf52bdd99f4d4c0dc8,30,36),(0x47a17821f787af8264e4,30,54),(0x46cfd08b56aaee966164,31,39),(0xab95617d3937043adc7c,31,57),(0x89272ec5306f7e786c94,33,51),(0x76b7ac8e53bd4f6645e4,36,38),(0x446efc29f59e65ab1a58,36,42),(0x57809a1e69f9f2dba844,36,43),(0xb292098acb36719d639e,38,49),(0x4d1778843b2c8c6dd184,38,51),(0x734f737314bb795961d4,38,53),(0x108cf7cf04eaebf8659e,38,56),(0x5e3c8ea1606002607290,38,58),(0xc718530ed59e30e8a4,40,40),(0x113a2a2af840cc29d52,40,43),(0x10bc201f6810ca2ebec8,40,47),(0x18a14b9dde7588832082,40,52),(0x1d0de268e1e162c213b6,40,58),(0x45e4a977193110505974,41,49),(0x3011bd5dd175f35524a8,41,51),(0x125497b148b9ff6478b2,41,53),(0xfb0049be73151107222,42,53),(0x654c15022efc75af5e88,42,58),(0x1c115e5529cf710ce185,43,44),(0xfe6310c16639f68d9d,43,48),(0xa2e1baf9f21e16d517bc,43,49),(0x5c29ce58c218a97af941,43,50),(0x55565699a64acfa04ec3,43,51),(0x227a56e5b1641565625c,43,54),(0xa661b80b4ece2f72c02d,43,57),(0x3d28771c9f4009744965,43,58),(0xceaa35929e686fbdf67a,47,47),(0xed63593a37a975f960c4,48,48),(0x1cbdc55940bc79a193ba0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4748

namespace W113Vega13.C08.N4750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x168488679fa5c0e3f9b54,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x5f01406d8c94dc8b9b5e,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0xbbe37e91f4f6b8e48cd0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x15d4f62db8e3e7d705112,0x201001010011,[.raw 2 0x3f7ddf5 21 0x13502053919371e331e3101280c100a0f0a0c5511]⟩,⟨2,0xb2cfef867e36b1164f90,0x101001010012,[.raw 2 0x377ddf7 31 0x13502053b193932331931142f012b6424021f0c17141604155a0c1406501b]⟩,⟨2,0xe6fa4b4d838bd225f88,0x110101011002,[.raw 2 0x35ddd7f 18 0x134022402030601320131012f022402230a]⟩,⟨2,0x73901757bfd9f4271f40,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x33e26efb114a7e211236,0x1012110100100,[.raw 2 0x1dd77df 10 0x136020a040135020304]⟩,⟨2,0x320661a709697f981754,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013502]⟩,⟨2,0x4e96a69ba3a756be992,0x1012110101100,[.raw 2 0x1dd775f 23 0x193b1939193419334b31012b01280a1528147d13013502]⟩,⟨2,0x41c1377f1c474f1d990,0x1100101110200,[.raw 2 0x17dd5ff 16 0x13b01360135022402230a012f020304]⟩,⟨2,0xf1e9fc0043e26d45f65c,0x1001011210001,[.raw 2 0x1f75dfd 31 0x1e39193619341931012b322316190c1702150211320c28066e190133020104]⟩,⟨2,0x26b5b6f245ba765f2eee,0x1110101011200,[.raw 2 0x15ddd7f 14 0x13b0201350131012f022402230a]⟩,⟨2,0x1207340f1770beba1ccde,0x110100001112,[.raw 2 0x35dff57 37 0x1330132012f022402030a1e39193619341931012b322316190c1702150211320c28066e19]⟩,⟨2,0x4aa54ddfdd754bedcfa4,0x201001011011,[.raw 2 0x3f7dd75 27 0x135020304053905380f360f330a24022002190210040d140c1415]⟩,⟨2,0x18eaf7723cf63fbec848,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xc4f842794897232c07dc,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x1667932205e18a0ff402,0x110100000112,[.raw 2 0x35dffd7 36 0x1330132012f022408053b193919343231012b3c2316190e17020e280c280601a0036e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4750.length) := [(0x4c6ca4e317948228b894c,3,13),(0x2b4ae066b111f52eb7cc0,3,14),(0x3135c0f6e9cec7c0fed44,3,15),(0x1e4f08ecf2efaf59d76d8,3,31),(0x2b2bb6034207c9ac11ba,3,40),(0x14d9f3aa37bbd07ee9ce,3,42),(0x6883b6d1451e14e6a3c,3,43),(0x1c712f15bb01595fcdacc,6,21),(0x424366d3878112f1481a8,6,25),(0xe9062639272491c9971f8,6,29),(0x312085efc3861939ac068,12,13),(0x24563b84416be514a42f0,12,22),(0x15bdeff00fb4c808fc60,12,41),(0x6b6df5c2f1d2af9d053e,12,42),(0xcd0669216b7f1cd8120a,12,43),(0x1a4edd9efd46a9c6ad158,13,36),(0x913677c04deff172e1ae,13,50),(0x3e21e4789e60c461a41be,13,51),(0x18d2f5097852fb1f13216,14,47),(0x3e1d0fc13611d08ad89e0,15,36),(0xcf2d57b3882eb5f5bada,16,50),(0x228507f2013b5981bbb76,17,53),(0x2c966135e2ac2104bd610,17,59),(0x9d50c9e832c614a91b6,18,43),(0x27e7aa72730e18d37780,20,52),(0x101011de211da1bdf46d4,21,52),(0x5b9f2b7b67a4f5ec34da6,23,52),(0xa0e8b03ab1c14fbf04c8,24,35),(0xab56e079bb3dd3f68898,24,53),(0x35edf5da46b1f7a4936ec,25,35),(0xd30ee20eff7b747ebc2,25,43),(0x27b79f3e81436dfd87cde,25,54),(0x113aa43a22ecf7db5b772,25,57),(0x47c43421605fe8647ed1a,29,47),(0x118047e4cb6d62539865a,29,50),(0x2cb1de54a4129539df426,29,51),(0x4370c92d33eabf80dc6,29,52),(0x15d666dfaa23f73c3b0a4,29,53),(0x120f0f9d8ddfcb2d5e838,31,36),(0x2c0f82ea2588066498b0,31,50),(0x12a536c5fb8e4d82542c8,31,57),(0x13fe126c20838aa654bfe,31,59),(0xb51398d132367b78fc6e,32,51),(0x1cd9a887ec5f49dd3886c,33,36),(0x2a1eac77b568943419fc,33,50),(0x261e96d0b11ff765f522e,35,57),(0x3c9ee4b0f310fa2f7dc0,36,38),(0x2cda6d7cb3a26487cb10,36,40),(0x3f8fc5b8f22d5237f996,36,41),(0x1f94300e5cba8677f670,36,42),(0x1c6733e0f4111e8c92b6,36,43),(0x1290eec11ca75407cfc2,38,51),(0x39256f18e66ae0f12c74,38,53),(0x10cb0fa6814d1df1432bdb,39,49),(0xd3a9395171284c4190b94,39,51),(0x1ced11f45451f2a868d,40,43),(0x7e67daa777da8804f27,42,59),(0xa2fec570c5b921f1b1,43,43),(0x47d8793d020d141bcd9f,43,44),(0x5979013952feb06a925d,43,51),(0x5362c2bd679df85a4c9d,43,57),(0x24ea7d4da14719fdbd5e,43,58),(0x3bc4415c1cc4e4411a14,46,49),(0x11f27f00a59bc33107418,48,48),(0xef42b774da92039a2aa3,48,53),(0x4df8bf52d05f176e8962b,48,59),(0xeded4e1d4d13fcbb7c73,49,57),(0x7ea0080dcb01f3edd8409,49,59),(0x776ed51091b952cc42c30,51,59),(0x12dc8f289e1b49314357d,53,58),(0xabc5d3c66d8a52f5cb42,55,55),(0x6df50e644aedbe1a67543,55,57),(0x34aa927bfc4a1ac845fd5,56,56),(0xab1337da7b137ad380fe,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4750

namespace W113Vega13.C08.N4751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2f6fd0b535f4a9ad8,0x201001010011,[.raw 2 0x3f7ddf5 21 0x13502053919371e331e3101280c100a0f0a0c5511]⟩,⟨2,0xc32143e901dcec38,0x101001010012,[.raw 2 0x377ddf7 31 0x13502193932331931192f012b64240220021f0c17141602156e0c1e06501b]⟩,⟨2,0xbeaaba309cfa66c8,0x102001010011,[.raw 2 0x37fddf5 23 0x135020539053405330a31052f022002170614140c1413]⟩,⟨2,0x1b3f9887e8449a918,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,0x4a24ddc2814a99aa4,0x110201010001,[.raw 2 0x35fddfd 10 0x1340224040131020104]⟩,⟨2,0x4edfd23bc81a29dc,0x1110201010001,[.raw 2 0x15fddfd 14 0x1340224020c0601350131012706]⟩,⟨2,0x1c7c3ef2032fea6d8,0x1010110002,[.raw 2 0x3f775ff 23 0x193b012b0126190701330132012f0224020c020602030e]⟩,⟨2,0x135a3c5c881b73238,0x1001010110002,[.raw 2 0x1f775ff 23 0x193b012b0126320c190901330132012f0224020602030c]⟩,⟨2,0x31ba7ad3e12ed1b4,0x1110201011001,[.raw 2 0x15fdd7d 16 0x1340224020c02030801360135012706]⟩,⟨2,0x876ffc296ad11b9e,0x1010210001,[.raw 2 0x3f77dfd 17 0x193b012b012619070133020c0206020108]⟩,⟨2,0x13941da33894641d8,0x1011210001,[.raw 2 0x3f75dfd 17 0x193b012b0126320619090133020c020106]⟩,⟨2,0xd53f2a3a36b55c8,0x1001010210001,[.raw 2 0x1f77dfd 17 0x193b012b0126320c190901330206020106]⟩,⟨2,0x15bbb7aee530a0fee,0x100101211100,[.raw 2 0x37ddd5f 12 0x130020604013b020c020a06]⟩,⟨2,0x52b9ab5af63420f0,0x1100101211100,[.raw 2 0x17ddd5f 12 0x130020c020606013b020a04]⟩,⟨2,0xb1556f172c4ff722,0x1001010111002,[.raw 2 0x1f7757f 42 0x3a93b0196397d3419320c2b072802ac2301b4180a1608cc0c08fe0305ee1701330132012f022402060a]⟩,⟨2,0xbbe146e39fe9dd16,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x7415a2c0928f3b10,0x12110100100,[.raw 2 0x3dd77df 12 0x13601340127060132020304]⟩,⟨2,0xa1e06105b0f0c070,0x110101001112,[.raw 2 0x35ddf57 23 0x1330132012f0224020602030c193b012b0126320c1909]⟩,⟨2,0x367cd37a2c36f8d2,0x1110101001112,[.raw 2 0x15ddf57 23 0x1330132012f0224020c020602030e193b012b01261907]⟩,⟨2,0x4bbbc0cf32409bf6,0x1201001011011,[.raw 2 0x1f7dd75 23 0x132020304053b0a3905380f3605330420021d04101411]⟩,⟨2,0x172e031c3d06c462a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x2f4538fba0ff0736,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4751.length) := [(0xa3e51974aa3ebb620,3,13),(0x2e7385e0d79137ffc,3,22),(0x9840e578732768804,3,31),(0x29c8716e7e55eb28,3,33),(0xc56b9a15027d0d24,3,38),(0x86c5bc8974602888,3,40),(0x790e2331a9f9ff34,3,43),(0x1a5f21d714d379c868,6,13),(0x5d4ead5cb5e6d74a4,6,21),(0x3a628865b8dc41e18,6,25),(0x1d5a91850c964d1aa8,6,29),(0x8cc5c2c3a57bfbc1c,6,33),(0x7609bcb1b1f94ad70,6,38),(0x14d3a2b7c4673b86,6,41),(0x222d00e0eac4dcb4c,6,43),(0xa463ba4f4185781e4,12,15),(0x2e68a89df0aeb522c,12,38),(0x5e8d59a9bc72cc4da,12,43),(0x92afbd8dd6d3ac002,13,49),(0xe2a2151a47c9b4652,13,51),(0x888abcb036221b534,13,59),(0x4bcbd3fab97746afc,14,36),(0x906cf0a22eab6649e,16,50),(0xd2227aa4d90f02b5a,17,53),(0x136c7827cb113ffce,20,47),(0x19e78c1cc1318589e,20,49),(0x14bbed8f004e7ca10,20,50),(0x840eb3c420ae114b6,20,52),(0x35daa6f11f29f3552,20,54),(0x2bb59c96c07bdeb34,24,35),(0x8e948eca4139ad68c,24,51),(0xcae3fc9e1e5f565a,24,53),(0x3dd6348e3d12c2a58,24,54),(0x19db6d0c1ac8719c,25,43),(0x2b99177bfa3327ef4,25,52),(0xe55ed2a9000eda204,25,59),(0x3c7dc2191b583bcf0,29,36),(0x29eca1b7a8382d94c,29,47),(0x85ccdcdb98a61fbfe,29,52),(0x7326ca46006d77cc8,31,36),(0x4bd35a4b0f37146ee,31,47),(0x3da89c76cffb40ba4,31,57),(0x25cacf5b10c8aa660,32,36),(0x555fd5ed03f218740,32,48),(0xfba97fb0e52974dda,32,49),(0x93752707926e28892,32,51),(0x869fe523479f9ad92,32,59),(0x5a0e459ebaf90e0c8,33,36),(0x8073102585a0b0a82,33,50),(0x7a4f6b7b070345b4,36,42),(0xbe3a979dfe20a7b5,38,50),(0xa90884f27856d714,38,59),(0x19b19d74182ef0ded0,39,49),(0x1e6d04a2530248c16e,39,51),(0x68a17d5763b6c48,43,43),(0x156c9e77cd815e524,43,44),(0xf1793fd39ada42f6,43,49),(0x25e30a30f4dd35177,43,52),(0x14a14bb6e1efd0f19,43,57),(0x4f4be2088e109160,43,59),(0x8e8f24c1a664befcd,47,47),(0x2c65fd7fed7c4a32f,47,49),(0x2cd9ee00d6967864c,47,50),(0x129dfa1c7c317f700,47,58),(0x371def4538cb03fa1,48,48),(0x427514e3dd5697098,48,53),(0xb17e40eb36080bf73,48,57),(0x1c90d8bf2245a5fb11,51,57),(0x19456c7b5995848c19,55,57),(0x9abf41736d7aae6bd,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4751

namespace W113Vega13.C08.N4753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,63541,0x102001010011,[.raw 2 0x37fddf5 8 0x135020131020a04]⟩,⟨2,32530,0x1102001010011,[.raw 2 0x17fddf5 10 0x1320201340131012706]⟩,⟨2,68544,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,20869,0x1021011010011,[.raw 2 0x1f75df5 8 0x13a020604013302]⟩,⟨2,85941,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,17190,0x120100101100,[.raw 2 0x37df75f 8 0x13302013a020604]⟩,⟨2,84103,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,54381,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,13765,0x110101011002,[.raw 2 0x35ddd7f 32 0x134022402030602ac3902ac3802ac310c2b072a02ac230a1a78193c0e04f113]⟩,⟨2,0x32174,0x110201010001,[.raw 2 0x35fddfd 23 0x134022404053905350531021f02190218021402100f11]⟩,⟨2,12224,0x110201011001,[.raw 2 0x35fdd7d 12 0x13402240203060136020104]⟩,⟨2,15306,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013502]⟩,⟨2,7715,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,18015,0x120101101100,[.raw 2 0x37dd75f 8 0x133020604013a02]⟩,⟨2,44123,0x1012110101100,[.raw 2 0x1dd775f 8 0x131020a04013502]⟩,⟨2,3487,0x1012110100100,[.raw 2 0x1dd77df 10 0x136020a040135020304]⟩,⟨2,59190,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1939012b012619070138020604]⟩,⟨2,6044,0x1001101111200,[.raw 2 0x1f5d57f 13 0x1939012b012632061909013802]⟩,⟨2,41807,0x110010000211,[.raw 2 0x35f7ff5 13 0x138021939012b012632061909]⟩,⟨2,39087,0x110011000112,[.raw 2 0x35f5fd7 13 0x1380206041939012b01281907]⟩,⟨2,44007,0x110010001112,[.raw 2 0x35f7f57 36 0x1380203046e39373601a5342833022b01e62404202a19161704150412640c500601aa1b]⟩,⟨2,29394,0x1011010020011,[.raw 2 0x1d77ff5 8 0x13a020130020604]⟩,⟨2,5748,0x1001010100112,[.raw 2 0x1f777d7 32 0x2ac3902ac3802ac310c2b072a02ac230a1a78193c0e04f11301340224020306]⟩,⟨2,27817,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4753.length) := [(3497,0,0),(7209,0,1),(8074,0,2),(7961,0,3),(8461,0,4),(7693,0,5),(8075,0,6),(8000,0,7),(7801,0,8),(7953,0,9),(7475,0,10),(8303,0,11),(8187,0,12),(3957,1,1),(8325,1,2),(7915,1,3),(7520,1,4),(8078,1,5),(7885,1,6),(8015,1,7),(7821,1,8),(7767,1,9),(7478,1,10),(7906,1,11),(7910,1,12),(3697,2,2),(7818,2,3),(6815,2,4),(8482,2,5),(7756,2,6),(7910,2,7),(8114,2,8),(8051,2,9),(8415,2,10),(7075,2,11),(7673,2,12),(3907,3,3),(7758,3,4),(7784,3,5),(7729,3,6),(7797,3,7),(7819,3,8),(7754,3,9),(7820,3,10),(7770,3,11),(7750,3,12),(0xeb01d,3,15),(25045,3,16),(0x49878,3,22),(0x93da9,3,26),(0x77df3,3,32),(0x17c358,3,46),(0x224d7,3,50),(0x7cefc,3,55),(41603,3,58),(4049,4,4),(7509,4,5),(7957,4,6),(7607,4,7),(7941,4,8),(8112,4,9),(8710,4,10),(7778,4,11),(7874,4,12),(3657,5,5),(7718,5,6),(7614,5,7),(7711,5,8),(7662,5,9),(7864,5,10),(8450,5,11),(7693,5,12),(3858,6,6),(7668,6,7),(7769,6,8),(7742,6,9),(7732,6,10),(7719,6,11),(7697,6,12),(0x21e01,6,21),(3179,6,28),(0xe098c,6,30),(0x19d66,6,32),(0x10db94,6,37),(0x25cbc1,6,52),(0x159fe7,6,58),(3772,7,7),(7863,7,8),(7828,7,9),(8041,7,10),(7951,7,11),(7649,7,12),(3818,8,8),(7613,8,9),(7518,8,10),(7974,8,11),(7805,8,12),(3785,9,9),(7472,9,10),(7938,9,11),(7758,9,12),(3321,10,10),(7842,10,11),(7854,10,12),(3398,11,11),(7754,11,12),(3851,12,12),(0xb7354,12,48),(0x3122f,12,51),(40072,12,55),(0x1869ea,12,56),(18042,13,36),(4517,13,43),(88835,15,36),(44225,18,36),(0x44e95,21,36),(0x4a25c,22,36),(75957,24,35),(625,25,43),(0x5aaf5,25,57),(0xbf81e,32,36),(0x102e37,32,49),(0x5db0c,32,51),(0x9535a,32,53),(0x6aa6b,33,36),(0x1a4c89,35,36),(61684,35,43),(0x177e24,35,47),(0xf1ff3,35,52),(4012,36,40),(0x2a4e1,36,43),(0x16a104,36,46),(0x9072f,36,51),(0x3ea9a,36,52),(2261,38,43),(48521,38,57),(0x6423d,39,54),(1507,40,43),(8687,40,47),(664,40,57),(6359,43,50),(29663,43,52),(69917,43,53),(5549,43,55),(0xd1bc9,47,56),(0x1cceba,49,58),(0x117b80,50,50),(36717,50,53),(0x82316,51,58),(0x6f739,52,52),(0x7467b,52,58),(0x75df0,53,57),(0x2ebdc,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41,![25,13,-40,0,-30,13,0,-6,15,15,40,-25,-4]),(606,![36,-9,14,0,-12,7,0,35,-40,-40,20,1,0]),(1625,![2,11,15,0,-19,-36,0,-20,0,0,28,40,-5]),(0x18fd5,![4,4,-2,0,-4,-3,0,1,1,1,4,-2,0]),(439,![29,-19,-37,0,40,-16,0,-10,-2,-2,1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t4753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4753

namespace W113Vega13.C08.N4754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x9d7b208b6917b125d518,0x102001010011,[.raw 2 0x37fddf5 8 0x135020131020a04]⟩,⟨2,0x2104cd9a9d7b4750d6e0,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,0xfa18a7e79bd250d11a8,0x201001010011,[.raw 2 0x3f7ddf5 30 0x13502193a32381937323332310328022632240a161e10140f640c01e119]⟩,⟨2,0x368a2e68513a5db21700,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x85983bacf770c6865f8,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xb6bf9c8443108276c38,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x50b3c9c642c480c7df0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x3006dd853aa066496fd0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x146f3a7403cb328a01c8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xf24a6f0439f509832280,0x110201011001,[.raw 2 0x35fdd7d 12 0x13402240203060136020104]⟩,⟨2,0x16765da08e476ccfa8d8,0x201011010011,[.raw 2 0x3f75df5 10 0x1350207040133020c04]⟩,⟨2,0xb3be06b40cb7d346c138,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x3989f1675f7d9ecd1918,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x8d919be41fec590d408,0x1002110100100,[.raw 2 0x1fd77df 8 0x13602012e020304]⟩,⟨2,0x3b36c1ee1a29a3d37c88,0x1001210100100,[.raw 2 0x1f777df 10 0x13602012e0224020306]⟩,⟨2,0x2a32b8a7359bf3c2f458,0x110011000211,[.raw 2 0x35f5ff5 13 0x1380206041939012b01261907]⟩,⟨2,0x22eb96c11233d19ce78,0x110010000211,[.raw 2 0x35f7ff5 13 0x138021939012b012632061909]⟩,⟨2,0x21277b78b8739b2f5810,0x110010000112,[.raw 2 0x35f7fd7 13 0x138021939012b012832061909]⟩,⟨2,0x579d8debc6b96671458,0x12110100100,[.raw 2 0x3dd77df 12 0x13601340127060132020304]⟩,⟨2,0x448f5b3b4bdfd22899d0,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1939012b012619070138020604]⟩,⟨2,0x2c38cf412afade1a4f90,0x1011210011,[.raw 2 0x3f75df5 32 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492190aad150133020c04]⟩,⟨2,0x3ea1e5e4a03e9b10778,0x1210100110,[.raw 2 0x3f777d7 16 0x136013501270601340224020c020308]⟩,⟨2,0x22f8f60e9424bb9aa08,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x137bcc2d4f23ce362eb8,0x100101201100,[.raw 2 0x37ddf5f 25 0x13a02192e0b2b062901fa230a190a166e140a0f320d02ac13]⟩,⟨2,0x7403a0ee88af0d087b8,0x1001010100112,[.raw 2 0x1f777d7 29 0x193a1939323832361932012b012a0a1a141914167d1501340224020306]⟩,⟨2,0x69a3a9cd3220956c90,0x1010101112,[.raw 2 0x3f77757 41 0x1963a7d3802ac353233029331642f062b012801af2732234619461603900303901b01340224020c06]⟩,⟨2,0xab1c20a1530b49cd650,0x1010100112,[.raw 2 0x3f777d7 44 0x9fb3a7d3904a63805d53506d2310da42f112b072a02ac270da422461a04b01912f91901340224020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4754.length) := [(0x2a796f8a58e7d04ea0df0,3,13),(0xc9ff5188a385a68adb30,3,26),(0x1f1e87e9ead60da49a20,3,40),(0x16abc470cb284cc2ac18,3,41),(0x200b78a0a036a75771470,6,21),(0x47a567c82fa7c5f7d1b80,6,29),(0x3a8b694753f203692020,6,41),(0x3330378bebbc0173ad50,6,42),(0xbb6c8c244d1d27bb1b00,12,38),(0x21fdc34f81223217f040,13,14),(0xa691fe3d92990a6ca9e,13,43),(0x1ffc9696a4d921dfe83c8,13,58),(0xcb43d5de44b31552a50,14,25),(0x3d9714e51ad77ba5490,14,43),(0x1e1b6206397468494cd0,14,55),(0x1a7729888220c5afa478,16,56),(0x20c17ef3aa5c851e0abc8,16,58),(0x23ccd10ebc1e9e909720,17,50),(0x33905d74715844f0dd10,17,53),(0x1093a17713bdbdb53ae6,18,43),(0x6d14a33666fcb6723a10,21,47),(0xbf6fa6a53a390d2b7810,22,36),(0x3710b648b85f6da0610,22,43),(0x47e7f943a9d5de931b40,23,25),(0x1a35ebbeb5617512620,23,32),(0x827497ab3407c0a0aab0,23,47),(0x1829aadb17375c881f18,23,53),(0x9d2801bd41c82555ae20,24,24),(0x5780c4a60b38cbc71530,24,25),(0x11af58f6342b7b671c000,24,53),(0x612f155fb27ec1ffb70,25,25),(0x127d4c3e1928d8cb7b20,25,31),(0x157567a427658e180e410,25,47),(0xbb09c595f1d7ee900528,25,54),(0x227c21bcf942d12eab640,25,58),(0x156edea0b324b30870710,29,36),(0xf1a2c46336435f819a30,29,52),(0x114adcec5346260edc328,30,58),(0x80b84d6b5f49dea11278,31,53),(0x81b8b6a2743e8dc4aee0,31,55),(0x98e61200aa10c9f00a08,31,56),(0xf9ced7586811ed3090,32,40),(0x253a9b8309a1219b06f0,32,43),(0x42b1921600822a776e30,32,45),(0x350dad5a7f6e608fcd7a8,32,49),(0x1d06413c9c9a5c1e4dd8,32,54),(0x3c250ce5ab58cb49f7e38,32,58),(0x12d5268c823f3e6b91e0,33,33),(0xf77dbe62042d20fd80,33,43),(0x20eff0620cf351f5cd0,36,41),(0x294747bf0dd9d1b9afc0,38,47),(0x2eaa08618389da7c851,40,43),(0x117ef78af179ffd0e1c,40,52),(0x1711c271e456765486c,43,43),(0x169bc25c5e3485a8d22d,43,50),(0x124e2542918951d50de8,43,53),(0x3c76f0a346d7132e9b54,43,55),(0x15b6df2e333d905cd818,43,56),(0x302ec9b17b5c4e7a443c,43,58),(0x6665628e2245a065597c,45,53),(0x4d091444e6a6e78eb5a9c,50,50),(0xad4ea1f8ecd9c394c69c,52,52),(0x25534250006b85bc18ef8,53,58),(0x1496620d798ec2a13b624,55,55),(0x4d92d998b218e56159b0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4754

namespace W113Vega13.C08.N4755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x96202f7453b9e23b2,0x100100111200,[.raw 2 0x37df57f 10 0x1300201380137012f06]⟩,⟨2,0x27949e3079946eda0,0x102001010011,[.raw 2 0x37fddf5 30 0x135024b3832374b334b31642f022b0328042632240a163214320c01fa19]⟩,⟨2,0xc804f73fc4b232e9e,0x101001010021,[.raw 2 0x377ddfd 8 0x135020127020c04]⟩,⟨2,0x7e942ed16e8a9347a,0x1101001210001,[.raw 2 0x177ddfd 23 0x19381937193619333232192d012b012864234b13012702]⟩,⟨2,0x10d7213796ef1aa38a,0x1100111200,[.raw 2 0x3f5f57f 10 0x1380130012f06013702]⟩,⟨2,0xd4ea1b9626500d3da,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x5bcc5d87795b6d38,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xcd629da1899e78fa4,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0xa18fc502bcc4f68e,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013502]⟩,⟨2,0xc2a108db48c946b90,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013802]⟩,⟨2,0x772283c0297630a66,0x110210000111,[.raw 2 0x35f7fd5 29 0x5370f360f350f331e2f0f2d012b2824061f021e0e10060d3219013802]⟩,⟨2,0x68740530dbc2de46c,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13802012f020b04]⟩,⟨2,0xd7cf39eade66205d8,0x1001201111000,[.raw 2 0x1f7d57f 29 0x1380205370f360f350f331e2f0f2d012b2824061f021e0e10060d3219]⟩,⟨2,0xa9bbdc4e91cec75d8,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x1052cc8373bc57bb0a,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x7462acab70ca140ae,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4755.length) := [(0x1877a746bb96d7e464,3,13),(0x5aa806c5aaa1f2e548,3,16),(0x76021151e4f400bc70,3,25),(0x1cb8fe67cc41cb3d8,3,26),(0xb07776bc323de0900,3,31),(0x5ab99bf3bb7d69aa,3,40),(0x16e7dee67079a1e0c,3,41),(0x436104c6de6cf60eb8,6,29),(0x462d79ccabe1d1e3e4,6,31),(0x815585b79feed01e50,6,52),(0x8d88c29ae3e01bdae0,12,16),(0x251bc7bc0524a69f44,12,22),(0x2ac4beee59ef9fa4a8,12,24),(0x24a1a8e7eb0be8900c,13,35),(0x184e5057ef0be641b0,13,47),(0x312f9f654adc80cb90,13,51),(0x3124a1977d65bff79a,13,56),(0x2bb95a23fc7f20ba,14,43),(0x940b03c340c25b392,14,50),(0x1e92effa60e204f2c,16,43),(0x150beb0a3a140b0f4,17,43),(0x131f0ebcb798042c0,20,43),(0x3cf1bd53eac879add6,21,53),(0x14c0f547b04231b82,22,43),(0x5731aba5771827948,22,50),(0x10ae46cbeba0f3fbd0,24,32),(0x4d29ebafb57d8f0db4,24,35),(0x2847a07ac84549e38,24,43),(0x1fd2639a7dd751198c,24,47),(0x330294ae5e480f9a0a,24,56),(0x215ea3c1ca809aea68,25,25),(0x91c55ea28e15fbda0,25,31),(0x85d0e09fb1a4105888,25,36),(0x84029e249e3ece28a6,25,47),(0x40f8311cf6dda786d0,25,49),(0x2ca9f6a872794fdcae,25,51),(0x11a623f48167d47746,29,47),(0xd29164b7f4d534b48,29,56),(0x3c767b8588cc38834a,31,39),(0xa64c676c8181266,31,43),(0x265ffe733b2b337ce2,31,55),(0x49a4fc2760c496ed8,32,32),(0xbb6571414e7f0d24,32,47),(0x508933d45ea34c7050,32,51),(0x178fe3c19deb994e6,32,52),(0x47edd30d9f74781764,32,53),(0x258e47cafb4759ae58,32,54),(0x3b6ffa1a473b8239c,33,43),(0x21e3b82cd02145606,33,47),(0x175907ad56d7037eb2,33,53),(0x3e9ac90fafa78a5b20,36,36),(0x4fa20f98f326b600e,36,39),(0x202595e8e21c0ca5,38,43),(0x7f4d6d2faf63e6c45,38,47),(0x47ef7b19629fc3a28,38,56),(0xf5b227771caeac7904,39,51),(0x195529bcde87080e89,39,54),(0x31160cdbecaa28ce9c,39,56),(0xbc267c27610937b8,40,43),(0x1f330ea50d393515,40,55),(0x3c32f356a31be590d,43,50),(0x5ac840084b38fb222,43,51),(0xa5251ce110dd6ccb2,43,53),(0x559156eec43f9717f3,45,53),(0x11569187c228605dc7,46,56),(0x6c242d69843f532d58,47,47),(0x9a8ce137df7f09d806,47,56),(0x5c44daa8d1900cbc1a,50,50),(0x1d6c93ce1c4608b5e4,50,51),(0x1c8671ca274fdcf73f,51,55),(0x43db96da0e705b635f,52,55),(0xe4d17dd26472fdfe7,53,53),(0x861b70dead6c6b7c3a,53,56),(0x116af13188f702a18bc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4755

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4755 : AffineWireTree.Solves t4755 goal := N4755.conclusion
theorem solve4754 : AffineWireTree.Solves t4754 goal := N4754.conclusion
theorem solve4753 : AffineWireTree.Solves t4753 goal := N4753.conclusion
theorem solve4752 : AffineWireTree.Solves t4752 goal := AffineWireTree.combine t4752 l4752 goal solve4753 solve4754
theorem solve4751 : AffineWireTree.Solves t4751 goal := N4751.conclusion
theorem solve4750 : AffineWireTree.Solves t4750 goal := N4750.conclusion
theorem solve4749 : AffineWireTree.Solves t4749 goal := AffineWireTree.combine t4749 l4749 goal solve4750 solve4751
theorem solve4748 : AffineWireTree.Solves t4748 goal := N4748.conclusion
theorem solve4747 : AffineWireTree.Solves t4747 goal := AffineWireTree.combine t4747 l4747 goal solve4748 solve4749
theorem solve4746 : AffineWireTree.Solves t4746 goal := AffineWireTree.combine t4746 l4746 goal solve4747 solve4752
theorem solve4745 : AffineWireTree.Solves t4745 goal := AffineWireTree.combine t4745 l4745 goal solve4746 solve4755
theorem solve4744 : AffineWireTree.Solves t4744 goal := N4744.conclusion
theorem solve4743 : AffineWireTree.Solves t4743 goal := AffineWireTree.combine t4743 l4743 goal solve4744 solve4745
theorem solve4742 : AffineWireTree.Solves t4742 goal := N4742.conclusion
theorem solve4741 : AffineWireTree.Solves t4741 goal := N4741.conclusion
theorem solve4740 : AffineWireTree.Solves t4740 goal := AffineWireTree.combine t4740 l4740 goal solve4741 solve4742
theorem solve4739 : AffineWireTree.Solves t4739 goal := N4739.conclusion
theorem solve4738 : AffineWireTree.Solves t4738 goal := N4738.conclusion
theorem solve4737 : AffineWireTree.Solves t4737 goal := AffineWireTree.combine t4737 l4737 goal solve4738 solve4739
theorem solve4736 : AffineWireTree.Solves t4736 goal := N4736.conclusion
theorem solve4735 : AffineWireTree.Solves t4735 goal := AffineWireTree.combine t4735 l4735 goal solve4736 solve4737
theorem solve4734 : AffineWireTree.Solves t4734 goal := N4734.conclusion
theorem solve4733 : AffineWireTree.Solves t4733 goal := N4733.conclusion
theorem solve4732 : AffineWireTree.Solves t4732 goal := N4732.conclusion
theorem solve4731 : AffineWireTree.Solves t4731 goal := AffineWireTree.combine t4731 l4731 goal solve4732 solve4733
theorem solve4730 : AffineWireTree.Solves t4730 goal := AffineWireTree.combine t4730 l4730 goal solve4731 solve4734
theorem solve4729 : AffineWireTree.Solves t4729 goal := N4729.conclusion
theorem solve4728 : AffineWireTree.Solves t4728 goal := AffineWireTree.combine t4728 l4728 goal solve4729 solve4730
theorem solve4727 : AffineWireTree.Solves t4727 goal := AffineWireTree.combine t4727 l4727 goal solve4728 solve4735
theorem solve4726 : AffineWireTree.Solves t4726 goal := AffineWireTree.combine t4726 l4726 goal solve4727 solve4740
theorem solve4725 : AffineWireTree.Solves t4725 goal := N4725.conclusion
theorem solve4724 : AffineWireTree.Solves t4724 goal := N4724.conclusion
theorem solve4723 : AffineWireTree.Solves t4723 goal := AffineWireTree.combine t4723 l4723 goal solve4724 solve4725
theorem solve4722 : AffineWireTree.Solves t4722 goal := AffineWireTree.combine t4722 l4722 goal solve4723 solve4726
theorem solve4721 : AffineWireTree.Solves t4721 goal := AffineWireTree.combine t4721 l4721 goal solve4722 solve4743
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    have v4721 : Valid t4721 x := by
      refine push_valid 38 t4720 ⟨l4720, false⟩ x v4720 ?_
      change 0 ≤ evalLinear l4720 x
      rw [e4720]
      exact hpos 2643 (by decide)
    exact solve4721 x (fun j => hw.nonneg _) (weights_mass w hw) v4721
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
