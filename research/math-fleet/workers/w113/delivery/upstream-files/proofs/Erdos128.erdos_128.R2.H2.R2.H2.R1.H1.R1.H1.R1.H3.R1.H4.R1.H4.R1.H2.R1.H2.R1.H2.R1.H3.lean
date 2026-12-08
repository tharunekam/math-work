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
def t4897 := AffineClosure.negative t4719 l4719
def l4897 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4898 := AffineClosure.positive t4897 l4897
def l4898 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t4899 := AffineClosure.positive t4898 l4898
def l4899 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4900 := AffineClosure.positive t4899 l4899
def l4900 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4901 := AffineClosure.positive t4900 l4900
def l4901 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4902 := AffineClosure.positive t4901 l4901
def t4903 := AffineClosure.negative t4901 l4901
def l4903 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4904 := AffineClosure.positive t4903 l4903
def t4905 := AffineClosure.negative t4903 l4903
def l4905 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4906 := AffineClosure.positive t4905 l4905
def t4907 := AffineClosure.negative t4905 l4905
def t4908 := AffineClosure.negative t4900 l4900
def l4908 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4909 := AffineClosure.positive t4908 l4908
def l4909 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4910 := AffineClosure.positive t4909 l4909
def l4910 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t4911 := AffineClosure.positive t4910 l4910
def t4912 := AffineClosure.negative t4910 l4910
def l4912 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,1,-1,1]
def t4913 := AffineClosure.positive t4912 l4912
def l4913 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4914 := AffineClosure.positive t4913 l4913
def t4915 := AffineClosure.negative t4913 l4913
def l4915 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4916 := AffineClosure.positive t4915 l4915
def t4917 := AffineClosure.negative t4915 l4915
def l4917 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4918 := AffineClosure.positive t4917 l4917
def t4919 := AffineClosure.negative t4917 l4917
def t4920 := AffineClosure.negative t4912 l4912
def l4920 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4921 := AffineClosure.positive t4920 l4920
def t4922 := AffineClosure.negative t4920 l4920
def l4922 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4923 := AffineClosure.positive t4922 l4922
def t4924 := AffineClosure.negative t4922 l4922
def t4925 := AffineClosure.negative t4909 l4909
def l4925 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t4926 := AffineClosure.positive t4925 l4925
def t4927 := AffineClosure.negative t4925 l4925
def l4927 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4928 := AffineClosure.positive t4927 l4927
def t4929 := AffineClosure.negative t4927 l4927
def l4929 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t4930 := AffineClosure.positive t4929 l4929
def l4930 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4931 := AffineClosure.positive t4930 l4930
def t4932 := AffineClosure.negative t4930 l4930
def t4933 := AffineClosure.negative t4929 l4929
def t4934 := AffineClosure.negative t4908 l4908
def t4935 := AffineClosure.negative t4899 l4899
def l4935 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t4936 := AffineClosure.positive t4935 l4935
def t4937 := AffineClosure.negative t4935 l4935
def t4938 := AffineClosure.negative t4898 l4898
def l4938 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t4939 := AffineClosure.positive t4938 l4938
def l4939 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4940 := AffineClosure.positive t4939 l4939
def l4940 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t4941 := AffineClosure.positive t4940 l4940
def l4941 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t4942 := AffineClosure.positive t4941 l4941
def t4943 := AffineClosure.negative t4941 l4941
def l4943 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t4944 := AffineClosure.positive t4943 l4943
def l4944 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4945 := AffineClosure.positive t4944 l4944
def t4946 := AffineClosure.negative t4944 l4944
def t4947 := AffineClosure.negative t4943 l4943
def t4948 := AffineClosure.negative t4940 l4940
def t4949 := AffineClosure.negative t4939 l4939
def l4949 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4950 := AffineClosure.positive t4949 l4949
def l4950 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4951 := AffineClosure.positive t4950 l4950
def l4951 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4952 := AffineClosure.positive t4951 l4951
def l4952 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t4953 := AffineClosure.positive t4952 l4952
def l4953 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4954 := AffineClosure.positive t4953 l4953
def t4955 := AffineClosure.negative t4953 l4953
def t4956 := AffineClosure.negative t4952 l4952
def t4957 := AffineClosure.negative t4951 l4951
def t4958 := AffineClosure.negative t4950 l4950
def l4958 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t4959 := AffineClosure.positive t4958 l4958
def l4959 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t4960 := AffineClosure.positive t4959 l4959
def t4961 := AffineClosure.negative t4959 l4959
def l4961 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4962 := AffineClosure.positive t4961 l4961
def l4962 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4963 := AffineClosure.positive t4962 l4962
def t4964 := AffineClosure.negative t4962 l4962
def t4965 := AffineClosure.negative t4961 l4961
def t4966 := AffineClosure.negative t4958 l4958
def t4967 := AffineClosure.negative t4949 l4949
def l4967 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4968 := AffineClosure.positive t4967 l4967
def l4968 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t4969 := AffineClosure.positive t4968 l4968
def t4970 := AffineClosure.negative t4968 l4968
def l4970 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t4971 := AffineClosure.positive t4970 l4970
def l4971 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t4972 := AffineClosure.positive t4971 l4971
def t4973 := AffineClosure.negative t4971 l4971
def l4973 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,-1]
def t4974 := AffineClosure.positive t4973 l4973
def t4975 := AffineClosure.negative t4973 l4973
def l4975 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4976 := AffineClosure.positive t4975 l4975
def t4977 := AffineClosure.negative t4975 l4975
def t4978 := AffineClosure.negative t4970 l4970
def t4979 := AffineClosure.negative t4967 l4967
def l4979 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4980 := AffineClosure.positive t4979 l4979
def t4981 := AffineClosure.negative t4979 l4979
def t4982 := AffineClosure.negative t4938 l4938
def l4982 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4983 := AffineClosure.positive t4982 l4982
def l4983 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,-1]
def t4984 := AffineClosure.positive t4983 l4983
def t4985 := AffineClosure.negative t4983 l4983
def l4985 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t4986 := AffineClosure.positive t4985 l4985
def t4987 := AffineClosure.negative t4985 l4985
def l4987 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t4988 := AffineClosure.positive t4987 l4987
def l4988 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4989 := AffineClosure.positive t4988 l4988
def l4989 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t4990 := AffineClosure.positive t4989 l4989
def t4991 := AffineClosure.negative t4989 l4989
def t4992 := AffineClosure.negative t4988 l4988
def t4993 := AffineClosure.negative t4987 l4987
def t4994 := AffineClosure.negative t4982 l4982
def l4994 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t4995 := AffineClosure.positive t4994 l4994
def t4996 := AffineClosure.negative t4994 l4994
def l4996 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t4997 := AffineClosure.positive t4996 l4996
def l4997 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4998 := AffineClosure.positive t4997 l4997
def t4999 := AffineClosure.negative t4997 l4997
def t5000 := AffineClosure.negative t4996 l4996
end W113Vega13.C08

namespace W113Vega13.C08.N4902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf04763ac842dcbbc,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x4fccec0d45a31758,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x2fd3576e18ce03e8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x77edece9fa213180,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x5cacd34d30a4c04a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x522e71062a3fbe44,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x58fe283c56515196,0x1012110100100,[.raw 2 0x1dd77df 34 0x1d23628332d3101cd2f052802267d25021f021d04153214100e3c0602d41b013702]⟩,⟨2,0xd660b6764af9f3a4,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x8be109904618e654,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x5349d6651b006aec,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x615ec9fcf5346bca,0x1100101110002,[.raw 2 0x17dd5ff 14 0x12d02240223020c08012f020304]⟩,⟨2,0x98355e1de625b40,0x1100101111002,[.raw 2 0x17dd57f 17 0x193419331932012b01283206190d012f02]⟩,⟨2,0x5a5e52a91a1dfbfe,0x101201010001,[.raw 2 0x377ddfd 31 0x12d0202ac38193619340c2b0129012803f4240a210a1f01f0147810078417]⟩,⟨2,0x45d85a6f2df7f156,0x1111011020011,[.raw 2 0x1575ff5 24 0x12a012801260f21051e0f1a05140513470d01a513013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4902.length) := [(0x3f672e7fd307f0918,3,13),(0x9f04cec2f3955924,3,29),(0x19befc2130de12c,3,38),(0xd79c4de9e86ea2be,3,40),(0x112b986ba303d1d45e,3,50),(0x9a8e0f5bdf3f33498,3,53),(0x33372d320edaea51c,6,29),(0x930921defc3b8f46,7,40),(0x92ddb536247d32c,16,40),(0x2bbf2f8e77df729ac,16,57),(0x137d2c22e5183fdcc,17,36),(0x423c7cd7ee70c017a,18,57),(0x58dca088880edfa8,20,29),(0x2d70ac131879e724,20,36),(0x2a0eeee684af14072,21,49),(0x313b12bd7539b661c,22,36),(0x1e753a0970f0352a4,23,25),(0x16dc7317f84a5bac,23,29),(0x39d7fa668e6983be8,23,47),(0x32768dc5ad2499746,23,51),(0x375b8fa3fb1e99770,24,57),(0x5afaf675fe0e9413c,25,36),(0xaff477460711b444,25,47),(0xde26d16cedcd88be,25,49),(0x1bc7175918e899580,28,36),(0x69489b89880a5f28,29,29),(0x1212014a0a32bfd0,29,36),(0x165c2cfabaa9a5156,29,45),(0x68d9965253cb5c90,29,51),(0x5e36edae8660b14,29,57),(0xb23e98ecda5aeb18,30,49),(0x221c36bf3cb4ceb06,30,52),(0x1cd0152ce9361060a,30,56),(0x36eaf0d6d62683cda,30,57),(0xa70577d2f73b01e8,31,31),(0x3c31e4aaed52a3e52,31,51),(0xb593a34fbbc151cc,31,52),(0x294ab41f3fd82224,31,56),(0x21d615e6888f05fe4,32,36),(0x8c63e485f9cfde02,32,57),(0x9591bb7818309cec,33,57),(0x1fd2e582630b0866a,35,52),(0x84f8e92c1f45efcc,36,38),(0x9759a549a1e8e21c,36,41),(0x22b80f3ff38b37e8,36,43),(0x7b16212951ed1c0,36,54),(0x4988b409139e3c3,38,40),(0x20ea583495d2f19f,38,56),(0x6720cbc60d895b8,39,40),(0x1f0ed5bed93992b6f,39,51),(0x42a064b5fec07091,40,51),(0x3cdb577d6730c80d,40,52),(0x44b6401a4119b17b,40,55),(0x204e89ff3a681eb,40,56),(0x195bc0f0e1d26141,40,57),(0x1787ca9a20eb17ec,41,51),(0x4c48c9a78c778b1f,41,57),(0x37f53b024eea6ba,42,49),(0x10266b56ebe0524,43,43),(0xa4f6b744df5e8f4a,44,45),(0x839832a5eb816d63,44,56),(0x3460986d23e0c18f1,44,57),(0xbd7bb570b90db18a2,45,45),(0x6ce94a4c375e7f184,45,51),(0x3817bc9ed6368b8eb,45,55),(0xab72d5e84424bcbd9,45,56),(0x4e087b7b9c009e5f9,47,49),(0x927641338de8e2ccc,47,51),(0x4d6bcce53a4d93727,47,56),(0x2040b219852043793,49,51),(0x2a5782c4241cd5387,49,55),(0x33099de8b946a1b77,51,52),(0x5cc2aa9be6bc6bb35,52,55),(0x7a79a3105eb0ba6c4,53,53),(0xad3eaff36fde7773,55,55),(0x1dddfd678b20f21dc,55,56),(0x7657a4f222818ef4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4902

namespace W113Vega13.C08.N4904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5b8747863d02b6738a5024,0x201001010011,[.raw 2 0x3f7ddf5 15 0x13a02193919341933012b0126190b]⟩,⟨2,0x15b0befef9cbd53f60adca,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x1205fd80796f88b125320e,0x102001010011,[.raw 2 0x37fddf5 37 0x13a0201963802de3501af3301c83102de2f01962d162808260a210a1501dc14460e079d19]⟩,⟨2,0x1c814489bb3494252cf366,0x101001010021,[.raw 2 0x377ddfd 24 0x13a020196381935062b012901fa240a1f78143c1003c211]⟩,⟨2,0xd9d5f9781fc3fb4bd8b8e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x8a7bfbd1d724b3aa133e8,0x1012110101100,[.raw 2 0x1dd775f 37 0x1963802de3501af3301c83102de2f01962d162808260a210a1501dc14460e079d19013a02]⟩,⟨2,0xe49bb2bec03f092d6c458,0x1010110101120,[.raw 2 0x1dd775f 24 0x196381935062b012901fa240a1f78143c1003c211013a02]⟩,⟨2,0x409f3f7d74737726b4ce50,0x1210110101100,[.raw 2 0x1dd775f 15 0x193919341933012b0126190b013a02]⟩,⟨2,0xcaa1e2b90dab3678cb17c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x124c58d86cf3697e63bbcc,0x1210110100100,[.raw 2 0x1dd77df 12 0x13901360133020708013702]⟩,⟨2,0x1a0bbdb1aa2b7ff5318a50,0x1000200110100,[.raw 2 0x1fff5df 12 0x136020139012d0127020308]⟩,⟨2,0x42dabc48aa80ba4b352ce6,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x1b61f0d9b30f77182a2d1e,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x210e26f78e7130351d407c,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013902]⟩,⟨2,0x40b95612f41188b1772408,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x1dfa7a98a0b4e82dd51fba,0x100101111200,[.raw 2 0x37dd57f 12 0x1380130012d06012f020c04]⟩,⟨2,0x15b23ce3503e3c04e23f9a,0x201001011011,[.raw 2 0x3f7dd75 12 0x13702013901360133020708]⟩,⟨2,0xe85c6138c89dc91c7756c,0x110100200110,[.raw 2 0x35dffd7 23 0x13a01390136013301270a193a19381931012b0128190b]⟩,⟨2,0x9b135a8719a783a5accea0,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193a19381931012b0128190b]⟩,⟨2,0x1ebccc81e9766fa7825a,0x110201010011,[.raw 2 0x35fddf5 23 0xf3a143814330532012b5024021e121d080d4113013102]⟩,⟨2,0xeefc46b4c70515f9be4c,0x111010001211,[.raw 2 0x3577f75 31 0x643732331931642f012b012814100a0f140e320732037d1701380136012d06]⟩,⟨2,0x406edcadeddd45478fad4,0x1011010001211,[.raw 2 0x1d77f75 20 0x12f020c020306013a013801360133012d02070c]⟩,⟨2,0x15162626bec116bc4664da,0x1100100110002,[.raw 2 0x17df5ff 25 0x193a1939193619341933012b0128190f0138012f012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4904.length) := [(0xe4f0e43e91e12844be932,3,41),(0x345b0a0d480351bdac97b0,7,40),(0x621364d21e8021a773fc76,13,56),(0x5e749ef9941ec4a536eee8,14,14),(0x431caa154f42ef3b054fd4,14,31),(0x6dd6607a55f5088b9e1bac,15,36),(0x40c65933f2c889bdaa58c,16,43),(0x18dc7ee052cb88dc8747f4,16,51),(0x46dc94ba06e9aeea503920,16,57),(0xbe4fa602817e65d1a8de80,17,54),(0xb1c460c434df362b5d9f6a,18,55),(0x3da9a2de6ee671cff24f46,19,56),(0x50538052e324c439696bcc,20,47),(0xde3ccfd2f54078f0c4fb28,20,51),(0x9c2ab7b2967aee214f0ca2,20,56),(0x5c4fa927e217c94af19d0e,21,49),(0x10d25e0c0abbee31c0fb10,22,53),(0x2583342c02bc568b46018c,22,56),(0x2835a0f4ed8f572dfe5d4,23,25),(0x521bc34ce4426384732d0a,23,44),(0xf7290008de4a4bb4e92cd8,23,47),(0x2977fe5b26c7605d2e4496,23,56),(0x59153152881e13b70e7b90,23,58),(0x215dd7bf7ae98972715f004,24,51),(0x9c70124e312b9c2f10b4a,25,40),(0x341b19974103844a9b7fcc,26,36),(0x1a6730370bd49ad47c4f92,26,56),(0x9572ecee90e052a6d85a38,27,56),(0x2616507f2a77aa6e7bd894,28,54),(0xe6d31e4efe2af4d0184a0,28,56),(0xaf6ab20d2e6c06ea86050,29,29),(0x3942e64c6480a1b00148940,29,45),(0x222c1381385adb2fff8a66c,29,47),(0x4479d54e5fb2a7aaef99e4,29,53),(0x48360e4666e5ba4fe6bfbc,29,56),(0x2604b6fe8e78ada2c7a2018,30,36),(0x1d08b91bdbec89c330902,30,45),(0x63befdd1446fb27fa0988,31,31),(0x3a8498411d0621ad944780,31,47),(0x1b3b61b79322684cb4e7890,31,51),(0x23cc94d6118ea9f4c268bc6,33,51),(0x14ee9eb1ff3d2a80fc90fa,35,40),(0x5a524eed17f7b125fb7f42,36,38),(0x153d2f713445a56febe066,36,42),(0x279a34a6a546eb563746f8,36,43),(0x109296040ce0624ea2523,38,40),(0xecc6fd866f6cbee267934,38,54),(0x6e64b06570fc24ce3ee15,38,58),(0x19a72ca6aa29b5384fb4a6f,39,45),(0xd98fe1a186ec402b761c,40,40),(0x1c17119d6bc9287f6bb19,40,43),(0xca772fc7188a1ea6d5e21,40,56),(0xaea73fd3808001baf5ebc,40,58),(0x26e7deac648e900b5d61f5,41,51),(0x132f3ac449fe6fb9c2dfe6,41,56),(0x9ed3244677116a8293f9c,42,47),(0x3562f2cbf7dc0f1d82319a,42,51),(0x35ce13227cc5116003caa4,42,52),(0x1949caaa45578a957c828a,42,54),(0x1ca20bff6d04efd4d0b803,42,58),(0xf456620221184b1bd070,43,43),(0x1815b42cbcfd2d3af90594,43,51),(0x3463b5e5c9b54aa4324212,43,52),(0x2e6810043c3f331c47b9ed,43,54),(0x341da5db889313b51cded9,43,57),(0xc639654d6cce3f4067a256,47,49),(0x5df958f1c93a77278ecd41,50,50),(0x327821eb918885482aa34c,50,55),(0xd97ae30a6d470e7cb7fa58,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4904

namespace W113Vega13.C08.N4906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x846e5897f18d0bfa5ccca,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013202]⟩,⟨2,0xcad55465bcf013ea74986,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02012e02]⟩,⟨2,0xbb05653fdf2daf0a299b0,0x1010210101100,[.raw 2 0x1df775f 21 0x13a0205370a34053205300a2d061d021b02191911]⟩,⟨2,0x524af45910d2c72b0a724,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x1a03c3b8949099730dccbe,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1de2e1ac13f6bb615e424,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x35037c1941e6cedc9161e8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x202d9c4765923786dfc0be,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5af772eae2998ae37374,0x201001011011,[.raw 2 0x3f7dd75 10 0x13702013b0136012506]⟩,⟨2,0xfb8b40b0108f869b06af6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013a02]⟩,⟨2,0x49b3c89ce37d40607277c,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x1d1881f6b34b50d76454e,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013902]⟩,⟨2,0x7f6d5364caf99e0826a06,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013902]⟩,⟨2,0x3638bd609d501cad2df7a,0x1000200110100,[.raw 2 0x1fff5df 12 0x136020139012d0127020308]⟩,⟨2,0x11854ece8a9bba58fc9b34,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0xee31a84513d3bf09bb1d0,0x1110010001211,[.raw 2 0x15f7f75 14 0x13b020c040136012f012c020608]⟩,⟨2,0x43cae1d32ddcd0e2cee60,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xa3118af3ec763cb351d48,0x1000210101110,[.raw 2 0x1ff7757 10 0x13402013a012e012d06]⟩,⟨2,0x1e62f0d482f422bbce15da,0x110011001211,[.raw 2 0x35f5f75 36 0x13b020604323702ac3619336432193101962f192d4b2c032802260a1528140a1102931b]⟩,⟨2,0x1b15be29d04fb0c61ff22,0x1110011000211,[.raw 2 0x15f5ff5 16 0x13b013901360206080135012f012c06]⟩,⟨2,0x2a23102bac40eed95f0bc,0x1110011001211,[.raw 2 0x15f5f75 14 0x13b020c0206060136012f012c06]⟩,⟨2,0x1a5b6759bd5458f0cb0aa2,0x210010001111,[.raw 2 0x3df7f55 13 0x13b0201360132012c01250209]⟩,⟨2,0x5bf907b3c715dc85cb06c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x54eeea25fc2722eaa28ee,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x913d79fbbe0d3aaf266e8,0x1010010101112,[.raw 2 0x1df7757 31 0x2933903a938029334029333202b022a141f01be1614123c1006d215012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4906.length) := [(0x316a7088c1d26e395952e2,3,38),(0xd9eff4a9f8c9d4b650e0e,3,40),(0x4a2d25642952acf98d162,6,41),(0x231cad5b9de8c9ca4f94e,7,43),(0x50d00954f163bca31ff48,14,55),(0x49a3c30bc7b64dda53dc4a,16,53),(0x42acb83ccff2f70662940a,19,54),(0x21e1e398f2dc39ab228d8a,20,45),(0x55812448bf1c4a897afa1a,20,47),(0x20c460d7bc32e2049bd35c,20,49),(0xa3cc50050c3fd201b6c9e,21,55),(0x724c4908c6dbec41cdde90,22,52),(0x2c088421531e0212a5fe74,23,25),(0xf34d9b71b449c82d33b16,23,39),(0xb9d0f3356d3684e8125a6,23,44),(0xb9ff1624fb4637da07f88,23,47),(0x19a10b951698a006ad5902,23,51),(0x4faf6e5c3619a91d7285a,23,55),(0x3658c8129612f6a7dfd490,24,54),(0x123f6e58457370d621583c,25,25),(0x177bfec4523086708df4bc,25,31),(0x155ac4e96f914f388317a,25,43),(0x179ff627a21feaaad93826,26,56),(0x52fec5d23e1ed8bc5878ee,27,56),(0x750d5ab6386820e2b8be4c,28,45),(0x945a4ac852a559f31a2c4,29,29),(0x620b9188fb13ea4d8ab582,29,45),(0x2931e4ebbd73cc4541c9d6,29,47),(0x15dbb22097ea8a1c8c1134,30,31),(0x110b2c41d3d66e7716f1b0,30,36),(0xc5fd3d5260b13357ae192,30,56),(0x6f9185b6a3f2fb4f08038,31,39),(0xb4e2f537c776babbd45c,31,40),(0x579822eeabe973ca20900c,31,51),(0x3603e60e0c1f9f13c01dc,31,56),(0x48b1c78ce1e05ece2a63a2,31,59),(0x2c25fb7eb386820f3012ee,32,44),(0x32cf8e6df41241083140ea,33,51),(0x321fdf991d589d0405c814,33,55),(0x1f6abff3aceac2cbbe3bb6,36,42),(0x9785103ad1bac760bef7a,36,43),(0x44f6ca145d922178698c,38,43),(0x83d3d13112c7997f2f0ab,38,47),(0x738ab7936d6b128d8d25e,38,51),(0xab776319b7c9b2ce7f385,38,53),(0x7d8895318dcab71944179,38,55),(0xa3fd4ea582886f3f1aac,40,43),(0xaf91440323272f1e0d465,40,47),(0x3b28aa3f1ad1f7aef1f47,40,51),(0xa95f04360459678b6ce6a,40,56),(0xe9b58988834659738552d,40,58),(0x43a61d1780ca94fa5d892,40,59),(0x8417fd890d69c1da4521e,41,45),(0xb0f5d9d0e0e896a87275e,41,51),(0x5f2912629726d8270e71c,41,55),(0xfdd0079d7c432e989f0ca,42,47),(0x827c28697766703e3c470,42,51),(0x4f5feacfc50dddada607d,42,52),(0xaab4095799be5a96646e1,42,55),(0xfa97e0e5918a170a411b3,42,56),(0xeddbcb69332ea35d9f1d,43,45),(0xcc490aa698f606ade3ba7,43,50),(0x6a44979b83d096f1a2ab7,43,52),(0x60ea7bbfa27a9addf263b,43,57),(0x1320b4bffe2fcbc5a15236,43,59),(0x3cad0767f56d3e0ceb6193,48,53),(0x4b0f0d70a543b9014f7704,48,54)]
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
theorem conclusion : AffineWireTree.Solves t4906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4906

namespace W113Vega13.C08.N4907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x59fa3863a28b01b465cba0,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x9cc4b7209b2e3265f644c,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x7c41ebb91aa9c145b98358,0x100100111200,[.raw 2 0x37df57f 23 0x13002283b1438232f012b081f0214120e1e0c28033c13]⟩,⟨2,0xb76f247a3d8a774b48b764,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013902]⟩,⟨2,0x2d31bcf7d0f6dc3873d8b4,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013902]⟩,⟨2,0xaba400f6a02603eeaf21d4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x215523e69d7fa4407b5624,0x110200101100,[.raw 2 0x35ff75f 29 0x13302283b0539053723340f2f0f2d012b0a1f021802140e0d14032819]⟩,⟨2,0x20fd896db08822d775b64,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8a1f4879046e9cd5a7335c,0x120100101100,[.raw 2 0x37df75f 23 0x13302283b1438232f012b1e24021f0214180d46033c13]⟩,⟨2,0x631a9b709f5f91a3a02cc0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013a02]⟩,⟨2,0x2acadf10dedb6c622e540,0x2100111100,[.raw 2 0x3fdf55f 10 0x135012f012c06013902]⟩,⟨2,0x1033c0a4f32fa8c1682c08,0x201001011011,[.raw 2 0x3f7dd75 12 0x13702013901360133020708]⟩,⟨2,0x19e073d10183f18081dd10,0x1101001210001,[.raw 2 0x177ddfd 25 0x19391936193332321931192d012b0128642332064b15012702]⟩,⟨2,0x42f7d59aad505aaf756a4,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x3a6d58c7212a1e869b99f4,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x283b143814370534283328320f2f012b1e24021d101908160215411b0133020704]⟩,⟨2,0x54fbc6bf047fb462467f14,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x13b020539053705330f2f0f2d012b0a1f021802140e1014032817]⟩,⟨2,0x25e7d2f6edc24fbe6291d0,0x10110201110,[.raw 2 0x3dd7f57 25 0x1270219391936193332321931192d012b0128642332064b15]⟩,⟨2,0x34fe3426081a9dc58b02c8,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x5083fc915f4713d6b6218,0x1012110100100,[.raw 2 0x1dd77df 34 0x4b3b4b3a03db364b334b3104a62f072a0d280a2601e1250182141e0e07b619013702]⟩,⟨2,0x105e46f5d09a07115d275c,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x13b020304012f02240223020b08]⟩,⟨2,0x1eab6af15409009a99375c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x1a947ce2b5d3acf3d8f58,0x110210001111,[.raw 2 0x35f7f55 27 0x539053705330f2f0f2d012b0a1f021802140e1014032817013b02]⟩,⟨2,0xc69b3af375da5ff467c8f4,0x110210000111,[.raw 2 0x35f7fd5 12 0x12f0224020b06013b020304]⟩,⟨2,0x251acc938ca92d248275e0,0x1000210101110,[.raw 2 0x1ff7757 31 0x13402193b193a19391933192f322d022b012801260a201e1d0a0e32037d1b]⟩,⟨2,0x5f7d3a60736f3213ca11c,0x110200000111,[.raw 2 0x35fffd5 16 0x1330132012f022408013b0207020306]⟩,⟨2,0x252cb734b908f4ee0caa0c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x9b04011768e389716514,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x455a9ca181efe790105ed8,0x112010000111,[.raw 2 0x35f7fd5 10 0x12f020b04013b020304]⟩,⟨2,0x14d5551c1e1e10f0eb01d4,0x1010011201110,[.raw 2 0x1df5f57 8 0x13802012d022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4907.length) := [(0x807f34cee6d196606e6f9c,3,40),(0x5595be21bdb6d8c45ca80,13,13),(0x17ce145e3a2554adcaf1638,13,14),(0x9191d752acaf6163f6d74,14,43),(0x4f099a6f9151bab9fbf068,14,55),(0x33646b51dc1f6b963fcb0c,15,51),(0xf1b9c8260a15ba064577c8,16,16),(0x5b049c723de74af46c930,16,31),(0x5b70793f902f03f98149a8,16,43),(0x9dbd56ee82e3b4a0085dd4,16,56),(0x13c990c8681387a88b509c,18,55),(0x20a2392d504948d8fa29688,21,47),(0x2d3edf04e2f70d29381750,22,22),(0x155959718a490df97d7eeb4,22,52),(0x4cad418a9f3f61685ad228,23,25),(0x3a356086f1894828d220e8,23,47),(0xb47f649537c05de374d134,24,59),(0x24dd5aa6f99e150d3c1320,25,25),(0x4c57d70afd3641316bb30,25,29),(0x43b1306f53daeb97ed6b6,25,42),(0xc158d693efe45b58699620,25,45),(0x355d09019d10371a7b0ca0,26,55),(0x1897f64f50846c4f312dde0,28,59),(0x4d37eee5c438b62413ebc0,29,59),(0x1318213f06acbc0528b2958,30,31),(0x716209677c3807712baf4,30,43),(0xb118931b2baded03c63e4,31,41),(0xa8974f655cb5be3914060,31,43),(0x1f8b99d150e3f2675e31134,31,47),(0x98a0074b74c4c98fd15ce0,31,51),(0x138ecf09db7b29657910f70,32,45),(0xbcdf71afe864537f57bb00,33,51),(0x1aa5c722dd916ed7736edfc,33,55),(0xaf171f112a4c7e3cd82fc,36,38),(0x3cb25752dad6a55d36d0d8,36,42),(0x12f181a74b1965143c1d2,38,40),(0x4c26b00a43ad5774e517a,38,47),(0x2fb77558d42d44efcc32e8,38,51),(0x24aa076b7a695504ab2574,38,52),(0x187b05ce62569b17e95020,38,59),(0x41dcee809685f6f312a74,40,43),(0x2a4ee997e41a0c294a729c,40,47),(0xef2531ee75a9c0d6e6e10,40,51),(0x8a45cca912915fe754dd6,40,55),(0x17febf84b8d30fa780c1f2,40,56),(0x26fde43898513825e64d6,41,43),(0x606ffa31d6f63414e6886,41,45),(0x16aee6e905e302beab124e,41,47),(0x205378e57c80638319aac2,41,51),(0x10202af28720fdb84f49ac,41,55),(0xcdd7e06d400309fabfcf8,41,59),(0x1b06c2f9a316b261a46a,42,43),(0x26fed3f1627a4fc264791b,42,47),(0x51952e1242abf8657f01a2,42,51),(0x4ba16e765f2255f17ede17,42,52),(0xe6abdf110b98afb2eb21,42,54),(0x3512d5cb93e448ccc32bd6,42,55),(0x1778a149ae5b19f1c902ef,42,56),(0x3856d3b149e450bb3c110,43,43),(0x400600951b75d6a5fb598a,43,45),(0x6ee04962ae4d389dba870,43,50),(0x18ee44696a7fc07b397ce2,43,55),(0x204e040865198228f0efc7e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4907

namespace W113Vega13.C08.N4911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1abecd5f98cb2df880fcba,0x100100120100,[.raw 2 0x37df7df 14 0x13a01360133020708013b020a04]⟩,⟨2,0x265e79ab6d97d4b50729aa,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x29b6304f196fec4ffb9798,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x492b22d6ca4b4e992ace50,0x1210110101100,[.raw 2 0x1dd775f 10 0x133020c020706013a02]⟩,⟨2,0xf301eb832687c14159e42,0x10111121100,[.raw 2 0x3dd575f 13 0x12b1927012632061909013902]⟩,⟨2,0xd1078a8d5554f14d4a626,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x2acf29672c2e4704a821ec,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x21827a80b1bf7caaef6dc0,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x1390201330207020606]⟩,⟨2,0x33af0b949eea9d11653e88,0x101001010021,[.raw 2 0x377ddfd 8 0x13a020127020c04]⟩,⟨2,0x7ec5fb7a52170e966073e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13a020133020c020706]⟩,⟨2,0x13be939a23724114dd899e,0x102001010011,[.raw 2 0x37fddf5 34 0x13a0202de3501af3301c83102de2f162808260a210a1501dc14460e02ac06079d17]⟩,⟨2,0x1a5046930d587c537b8314,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013a02]⟩,⟨2,0x495eabe638e903ee7451a,0x1012110101100,[.raw 2 0x1dd775f 34 0x2de3501af3301c83102de2f162808260a210a1501dc14460e02ac06079d17013a02]⟩,⟨2,0x520a3fa5e7e40e59a3f4c4,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x25a99fe74a7511c259cba,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x3168bf2b919dfbe83c9c84,0x1001011111002,[.raw 2 0x1f7557f 23 0x193b1931012b012832233206320d01330132012f022408]⟩,⟨2,0x1699edafa0e64421573c3c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1853f62da22aa084457a0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x281899d406229e5d052788,0x110101201100,[.raw 2 0x35ddf5f 35 0x13302060402ac3901962f062b0529062801962702ac22321a01f0193c183c1006eb17]⟩,⟨2,0x28fc0cd7e002418dfb7506,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x877f1dea9b4dbd66daf586,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f022408193b1931012b012832233206320d]⟩,⟨2,0x53a44e4e243b001c16750,0x111010001211,[.raw 2 0x3577f75 29 0x643732331931642f012b012814100a0f140e320732037d170136020604]⟩,⟨2,0x32c85a599e081902d00a78,0x1000200110100,[.raw 2 0x1fff5df 14 0x136020137012f0125022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4911.length) := [(0x6138d7a5f4d0c8ff6550cc,3,41),(0x29602bb21226508db156534,6,29),(0x6f7f43cdc88a8681a35a6,6,42),(0xb303daf08a8dcf8b3f34a,13,56),(0x2cd52956738adab3c42440,14,14),(0x374321287ae1df0885ec94,14,31),(0xe768cb5b606a4d57860b1e,14,57),(0x6b57a1e74ad329fb6bb3a6,16,57),(0xc9d955865da0a585406796,17,54),(0xe9789b962a2cb4d97cc6c,20,20),(0xa0c63d852c582067d93cae,20,47),(0xb2dbbe8ccf99914e723da,20,49),(0x13836ecd983c56b33d256c2,20,51),(0x14e9fca0e147e84b2fb6da,20,53),(0x683729d5dbdc42c4dcc9a,21,47),(0x3315380f72bea85c081d56,21,49),(0x74029b340b7216eb133f1a,22,52),(0x127c8a0b44ad106c814fba0,22,59),(0x4197b16a4c193cf466081a,23,39),(0xb4a0f1cef9f12d8a2888c2,23,47),(0x21dd9e412ed994ce6b67358,24,51),(0x18aead0cf4ed6a34324130,25,25),(0x3ace587cc2df9ba47e70a,25,40),(0xe6c5510282d355ac9844b6,25,52),(0xbceb59b35d0721f528f9ac,26,51),(0x6ecc244905290b338e922e,26,53),(0x52f14cb049138559bdd004,27,36),(0x495f2f9e2caf382999eea,27,54),(0xfe3305a7813e0f057265c,28,59),(0x2679cb94a9f6bc904b7600,29,29),(0x20b030bd82a78651c31fc14,29,45),(0x11c9ebbf525eb48b50df346,29,47),(0xc3ffb6473d5a991f150312,29,54),(0x1be84482a897ae9ad6af91c,30,36),(0x860d1dd9d13b076972400e,30,58),(0x50dc2d776825a2561111a8,31,31),(0x1e639e2f2c7e44b631336,31,47),(0x1ad6fc62437906f5a6ea8ee,31,51),(0x27167805490219d8ba7168,31,57),(0x64241c5797c58cf3d5d85e,32,58),(0x2209936ebdc088ec53ad34e,33,51),(0x1f57faa06668ab498d009c,33,54),(0x4cfb98c14add469c6d4216,35,40),(0x603500fc6b136d9434a50e,36,38),(0x2e3ecc9bdcb07e8afec872,36,43),(0x499b1d1f54e2eb19ceb6c2,36,48),(0x10786d0faf6a98c7bf1aa,38,40),(0x456d299ada941c7b4659b,38,51),(0x7b3b82168150beadfef2d,38,53),(0x25e9d687d77282885b79e,38,55),(0xd49f20b7fbc98abca7473,39,40),(0x281f1b043fc9b8b11b75d1,39,45),(0x72a0090d68d51affb2d5,40,40),(0x1bdce19c607e567eb6c62,40,43),(0xf1bf9d3c162c4c4c6750,40,47),(0x10d1fb5d91b14f9f57ca3e,40,59),(0x1389fd2dd5c3d06c65b20d,41,51),(0x23b72847b0f819b4ab2b35,42,47),(0x290aded61ac2d359ea3709,42,51),(0x17790b48ccfbe7028b1023,42,52),(0x195c1b0eba2e18e47cba26,42,54),(0x1b02e3a8685e80fa000a55,43,52),(0xeaa4d55e2c0ea10c94eca,43,54),(0x2a87d4e826d9484b61bcb1,43,57),(0x2093c65821d0e6f3f7ce2e2,44,59),(0x18ad71384bbdce2bef732f,47,47),(0x22af5066253bd5a0a7699e,52,52),(0x253c7974ec46975ac895e29,53,57),(0x1a69ece5335dbc0bac7588b,57,59)]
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
theorem conclusion : AffineWireTree.Solves t4911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4911

namespace W113Vega13.C08.N4914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa4bbd710ffee879e750,0x210110100100,[.raw 2 0x3dd77df 10 0x13b0207040132020304]⟩,⟨2,0x54ade58bf647ed6104366,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x632ffa4a40f30ddcba20c,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013a02]⟩,⟨2,0x41f09945663c2a894559e,0x1010110100120,[.raw 2 0x1dd77df 10 0x13c0139012706013702]⟩,⟨2,0x7c0056befb6653d4da7c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x5186ad1c1e212881b509c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1219ec8696591bb669658,0x1012110100100,[.raw 2 0x1dd77df 30 0x193c193b193864361931642f0328022632250a1528140a0e01e119013702]⟩,⟨2,0x20afa785618558a26b182,0x100100110200,[.raw 2 0x37df5ff 21 0x13b013a013601300207020b013c0132012f040308]⟩,⟨2,0x1a4e617c5479d71c68d8c,0x100101110200,[.raw 2 0x37dd5ff 14 0x13c013a013006012f020c020306]⟩,⟨2,0x11ebe5305ad2227699b28,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0137013006012f020c04]⟩,⟨2,0xd0794b3b21e80731441c,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304013c0139012706]⟩,⟨2,0x10271fa06a738f4cdd2b0,0x100111200,[.raw 2 0x3fdf57f 22 0x13d02022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0xcea19d6710da63892de86,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x1e0b8e6f6dc86ecc8cbc0,0x210100100100,[.raw 2 0x3ddf7df 10 0x13b0201320207020306]⟩,⟨2,0x4cf4bc5d2abdebfbb8ac6,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0x40d0d57baf19bd46e3db2,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x251380223fb7e96d46202,0x100101111002,[.raw 2 0x37dd57f 25 0x193c323719341933192d012b0128322432233213012f020c04]⟩,⟨2,0x17722bc3346a1df2009e8,0x1100100110002,[.raw 2 0x17df5ff 21 0x193b19341932012b0128190b013c0137012f020308]⟩,⟨2,0x2cbc4df98b852fdd2844e,0x1100100111002,[.raw 2 0x17df57f 19 0x193419331932012b0128190b013c0137012f06]⟩,⟨2,0x383553e7d3f7efd740380,0x1100101110002,[.raw 2 0x17dd5ff 25 0x193c193419333232192d012b0128322432233213012f020304]⟩,⟨2,0x2445d894bf4364d935170,0x1111010000211,[.raw 2 0x1577ff5 25 0xa390538052f021b04160210040f080e1e11013d013c013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4914.length) := [(0x78c1e2b2d7d69fa7c4ac,3,38),(0x284036688634a26fddb84,7,40),(0x383fb2b99d9d4068d65c,13,40),(0x7972e75140f6ff0fac13c,14,14),(0x227d8ad1357c8f7f384ca,14,55),(0x1e0bdedd6a09aa7845404e,16,61),(0x4abac5e65d9976d33b810,18,52),(0x2a7eedec0ac32722ce9ba,18,55),(0x47d8f77f081d093be8642,19,52),(0x26b23287fed15883f5aef8,19,61),(0x16069b6f996922580abca8,20,51),(0x50504ab959d3241f9d4da,20,59),(0x18bf8315ac809fceb75c8,20,61),(0x6f3eb0fde40bd093869ba,21,47),(0xc87bfbfa4e07b9d525538,21,49),(0xa8fa9c1a271ee321be984,21,56),(0x11454c039c2a8b19278c90,22,36),(0x162f160a19afaab4ef3e80,22,49),(0xc0e5a8094217dc4d9dfd6,22,52),(0xa7765f6aa70ce3c3c8a58,23,25),(0x1584747e8e6f2a6270910,23,47),(0x233dbd4e4027ffb3f5474,23,51),(0x9551e838c96ad883a4e1e,23,55),(0x113b5555ec54c9330159c,24,51),(0x1d265e570c5c9eed051a34,24,61),(0xc9da399c7f1ee076ce4e,25,49),(0x1c63ebfb72b3b7934ba89c,25,52),(0x15f6abfa58f494a184228c,25,60),(0x25881bb0e03d115a482f58,26,36),(0x2fc18965eb1b6d5b4390a4,28,36),(0x13f553f98aedd223c2c76a,28,49),(0xf247593c7287876c554ca,28,60),(0x75161430e25b387fbada4,29,29),(0xc48c179481e9b19478cc2,29,45),(0x2495fe362171781697440,29,60),(0x1efb63571028bf13613e44,30,36),(0xc8828ef5dd9db60129b64,30,52),(0x1863f2526fe135ccaafb04,30,56),(0x2078ecb1d596162ac1632e,30,60),(0x2f41064621059cc3c69d8,31,31),(0x2ea57da76d1e9b1955edce,31,51),(0x2985a2d73c87df5d33d18,32,36),(0x87d4445184645ba653214,32,56),(0x1a9aaf16df1d56b5e875c8,32,61),(0x492dc6c9b090b313c8442,36,38),(0x20539d259b9102c2f0b68,36,41),(0xab79f95b3479ce05e46,38,38),(0x5389b704aa9eb7872a00,38,61),(0xe62b6dc8e5c92b29bf2,40,40),(0x192068163eb2d880ae7,40,43),(0x1b0a5880293a43bfd5d36,40,47),(0x2424921b8e370448a39fa,40,51),(0x22894eb4375a4f72afd3c,40,57),(0x39d8de7e7f3d6a2fac137,40,61),(0x14e9aa2182562e0f59936,41,59),(0x25b9817b3aa1a9d7197b0,41,61),(0x9080e1bc798d4c159b10,42,56),(0x1438d1d52276ddda9639e,42,61),(0x523a94375b297d3701d,43,43),(0x8ea020a127bc6329ff71,43,51),(0x9d45ad7e551b463b0fb3,43,53),(0x153ba8e6cf0e84d2760c4,43,54),(0x11599baa02a9946e70792,43,57),(0xbcc60cece818dfd21e8e,43,60),(0x5528aba18e907055eafb5,47,47),(0xf3eb5e27b353a323dc1a3,51,52),(0xa37e66377bb9c4f51225,51,56),(0x1fad5f494a87d821fab1e9,54,54),(0x158f4d43592ebfe82124,54,61),(0xa8180ad65da45f2487ce0,56,59),(0xb333d9e95591369ec1ebf,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4914

namespace W113Vega13.C08.N4916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x105bb652e1107beeadeaf9b0,0x1201000010011,[.raw 2 0x1f7fdf5 23 0x13902323e193c193b1931192f022b01280126321e6413]⟩,⟨2,0xe895f68c6f3285c41c47860,0x102001010011,[.raw 2 0x37fddf5 36 0x13a0202c53e02c53c02c53303a93102c52f112b042a112815262821281603d6140cc019]⟩,⟨2,0x327c16f306dc68c050b9339e,0x101001010021,[.raw 2 0x377ddfd 8 0x13a020127020c04]⟩,⟨2,0x1191932466a0ed93dd77964,0x1101000010021,[.raw 2 0x177fdfd 10 0x13902013c0137012706]⟩,⟨2,0x13d6069326a929fb59bd8964,0x1101001021001,[.raw 2 0x177df7d 27 0x13e02283a4b36192f022b0129732702260e1e041d041a140d6417]⟩,⟨2,0xf1b81c3703744c741322508,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x3d11cb7de7339204c1e5812e,0x210100101100,[.raw 2 0x3ddf75f 31 0x13302233e3c3a1e3805363c3401260a1f021e16190a0f0c0e1a0d14077d1b]⟩,⟨2,0x16425f94da3bf455a4c0c780,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0x1910183d21ca18a33de919da,0x1001010210011,[.raw 2 0x1f77df5 37 0x2ac3901962f062b0529062801962702ac22321a01f0193c183c1006eb17013c0137013306]⟩,⟨2,0x3f9e004bb618667ca1e86bc,0x1001010211011,[.raw 2 0x1f77d75 29 0x19391937012b0128192714190a180a160a1032034b15013c013b013706]⟩,⟨2,0x643c08dbe30a3742b34378e,0x1001011211001,[.raw 2 0x1f75d7d 31 0x323e193c192f012b0126642314191e173207019603019615013b0134012e06]⟩,⟨2,0x113763127167a241c9888968,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1bcc177a92ed2586ab8fbb40,0x110100200110,[.raw 2 0x35dffd7 31 0x13b0134012e06323e193c192f012b0126642314191e173207019603019615]⟩,⟨2,0x13773258a0d1ec1305a8b0e2,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x19678021ec329b70c4d1f94a,0x1001011111002,[.raw 2 0x1f7557f 33 0x323e193c192f012b0126642314191e17320701960301961501330132012f022408]⟩,⟨2,0x34ac42f76d51071b19cac14,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013a02]⟩,⟨2,0xddc0174c124b4307d193a,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1782536d248477cb93f771e4,0x2000100110100,[.raw 2 0x3fdf5df 8 0x13602013d020304]⟩,⟨2,0x1763550916374af3d049f00e,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013d012d0127020308]⟩,⟨2,0x196146120cd1c4dd585b457c,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0137012f020c08]⟩,⟨2,0x14398d4eb4c75f19ff6480de,0x10110120110,[.raw 2 0x3dd77d7 27 0x283a4b36192f022b0129732702260e1e041d041a140d6417013e02]⟩,⟨2,0x2d16b9278e948231f4e5d86,0x1001010111210,[.raw 2 0x1f77577 41 0x143937370a36283532342d2f192703263223041a081902140c0d501b013e013c013b0137012f02240c]⟩,⟨2,0x6e1222c918f1eb93fa0fd5c,0x1000100210100,[.raw 2 0x1fdfddf 23 0x13602053d0a3b053a1437052f01280a1e041908161e13]⟩,⟨2,0xb347384aee868b6515014ca,0x100101010012,[.raw 2 0x37dddf7 41 0x13a02240406a03e04a63c06873306873104a62f332b1f281e2604a623641f07a2165a15640e16a21b]⟩,⟨2,0x556e995088fe08bedbcc7d6,0x1000211100110,[.raw 2 0x1ff57d7 14 0x13c013a0134060138020a020306]⟩,⟨2,0x1f6df2ac2627319625cbf49c,0x1100101011002,[.raw 2 0x17ddd7f 28 0x13e02240401873b01d72f0129201e201c2a1a2c1916160a1502a713]⟩,⟨2,0x195ad90023818b9342dfaaa4,0x1011010000211,[.raw 2 0x1d77ff5 25 0x12f020c04053e053a0536053105300420021f021e02190f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4916.length) := [(0x17b091bbabf97794672774ae,6,42),(0x144029ed97d44484ec869fec,13,31),(0x3f4afe7d53026538770ba868,14,62),(0x1283a82aa25a79c4d378f2cc,15,51),(0x4026a00b6f1266345f88d78a,15,62),(0x2238d34fcf433f9f626d4ecc,16,16),(0x14b91dbd39975553f349d584,16,52),(0x78bbcffd441c26562ded02e,17,54),(0x434b33b93b9c5d9be54e3d60,19,54),(0x35f0306250f2d8f485250d9c,20,47),(0x6cdc46b8cd6eed06e35df942,21,47),(0xb02287a4c42df53dd49d758,21,60),(0x4d00f295313081cb1252d28,22,43),(0xb121bbcd8f2ca8aaa6fa96c,22,52),(0x6ba72ae9af3a3de22c0d61de,22,53),(0x3977737526811bb80cd9e894,23,24),(0x31f1f52b0dd1d570f9e61d20,23,25),(0x27f416393d70f49f7c9dde68,23,32),(0x1d0be575972b5825a35ceec,23,38),(0x7a585aacf2474815b4a4259c,23,44),(0x219d5b215646c81be6fd2878,25,25),(0x3d12d8df1048513aef30580,25,40),(0x2a5f139996424f74ef749998,25,59),(0xcf349193d7df9a956352822,27,58),(0x105fa8de7975b44e906742dc,28,54),(0x4f6777aadbd6b52496d30b70,28,60),(0x301327672d945528d8b7dad8,29,29),(0x3e601c21d8bafcf6609888e8,30,30),(0xa7e84441f87e6820c68967aa,30,59),(0x1fde5b822112f125918fca20,31,31),(0x7f72c3add183e75433edca6,31,43),(0x16c6988a6a1bca116f64dd06,31,55),(0xa98207da4153558b192c816,31,57),(0x86616217cb334a07408d7bc8,32,45),(0x53d61246ac6bff9db5af2c5e,32,54),(0x384c548329f7e8a8607a0bd8,33,56),(0x1604eb4a611acadeb317dd28,33,59),(0x2aac103d86dcbaa0ed56845e,36,38),(0x30386449ba429f34bc6d9432,36,41),(0xd050378207fdb6dd938fc25,38,47),(0x5eecb4cebaee993904d6d95,38,51),(0x166390ae31a3859324db2494,38,59),(0x880336b62717eed85bbf453,38,62),(0x804f172117d72f38c9938c8,39,40),(0x6a03e161e408d20e3e49dc,40,43),(0x7833264b29bc4451602a5e6,40,47),(0x38e1cfaaeca15285f2f18ea,40,52),(0xdd04693a5e1bb63fc5c151,40,55),(0x1e6b73721e8ea595b86de619,41,47),(0x97d129fe587e7515eac1975,41,58),(0x1b8c1de6c55c3d110adc3ac2,41,59),(0x2726d06c4cb5d4a60a3e9e93,41,62),(0x1a05958a37d8c5496ce476,42,43),(0x260f14dc4c5d1d24a63af25c,42,47),(0x1e9dc1429d0c6a40a61be616,42,52),(0x5c1947b6bcafa30cc7cc513,42,53),(0x6749eb907e8ed09014da435,42,58),(0x48dccea8a3d933b50dddd32,42,60),(0x5bfab391e5d78bac15b4d24,42,62),(0x238e7ac7fbbd3403c88b57,43,43),(0x12feac198386d35e9ab63cf5,43,52),(0x6004be555003766290d83d0,43,56),(0x31e09467e626bbd24066f55,43,57),(0x13048c955bb1e7424365f8e8,43,59),(0xe558c41229fa0858d3ccb56,43,62)]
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
theorem conclusion : AffineWireTree.Solves t4916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4916

namespace W113Vega13.C08.N4918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x91eda95fc8ed7d894415e2,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x11e872218232e30685384bc,0x100100110200,[.raw 2 0x37df5ff 23 0x13b013a013601300207020b013c0137012f020c02030a]⟩,⟨2,0xdb68e8820dd3ade3cd7b6c,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0137012f020c08]⟩,⟨2,0xec5b00f6e8cd067cd67cc,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x51603dcbdc2fb69d57e69c,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013d02]⟩,⟨2,0x1baf270599664fe5befec14,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013d02]⟩,⟨2,0x6286b853662bedeea14e66,0x1101000010021,[.raw 2 0x177fdfd 10 0x13902013c0137012706]⟩,⟨2,0x14f7fb4a573a2d33d6a04cc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x34ff4946b6fdcdafba1ecc,0x1201000010011,[.raw 2 0x1f7fdf5 12 0x13902013c01370133020708]⟩,⟨2,0x5f21ed04b786f92a0e13fa,0x1101000021011,[.raw 2 0x177ff75 17 0x139020304193e193c1937012b0126190b]⟩,⟨2,0x50c16c29de84dfab4ad814,0x201001010011,[.raw 2 0x3f7ddf5 15 0x13a02193d19341933012b0126190b]⟩,⟨2,0x146b841c6e2ee79acde3fa0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x9362241866bd654d06e394,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0x11bec82ef1881c4269f9d4,0x1002101111000,[.raw 2 0x1fdd57f 23 0x13f0203040a3805370f2f0a23021e0210020f040e1411]⟩,⟨2,0x16377f4b462088fd824b884,0x1001201110000,[.raw 2 0x1f7d5ff 28 0x13f0237381937192f022b381f021d021a0c160a1420100c0f01a517]⟩,⟨2,0x267e4ee6b90dac777b270c,0x1001001211011,[.raw 2 0x1f7dd75 18 0x13f0132012f0224022304030c013b020704]⟩,⟨2,0x805c9db698a3b5d0150ace,0x1001101211000,[.raw 2 0x1f5dd7f 31 0x13f0203044b3b7d387d2f0c2b022a03f4231e1f461e1e196410320e02f717]⟩,⟨2,0x1569794298fd9af7e63878,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x52cec309ff19cb5b276734,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020a04]⟩,⟨2,0x4846e6875904fdd047216e,0x1001010211011,[.raw 2 0x1f77d75 29 0x19391937012b0128192714190a180a160a1032034b15013c013b013706]⟩,⟨2,0x100d7c0c8d0b35c195e51e4,0x1001011211011,[.raw 2 0x1f75d75 21 0x19371934012801260a2118190a1614033c11013b02]⟩,⟨2,0x70fc704a6573d64a46a150,0x10110200110,[.raw 2 0x3dd7fd7 23 0x13e02193c3237193319321931012b01283223320c3213]⟩,⟨2,0xb81dac9961eb55bc581ea4,0x112010000111,[.raw 2 0x35f7fd5 23 0xa3805370f2f0a23021e0210020f040e1411013f020304]⟩,⟨2,0x3912b327d5027a45ad436,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x8ec720593fa217a53fc46a,0x101200010001,[.raw 2 0x377fdfd 12 0x13802013c01370134020a08]⟩,⟨2,0x3316727d558c030464b7ee,0x1000210101110,[.raw 2 0x1ff7757 29 0x13402323f193d3233192f192d032b012802260a1f1e1d0a0e32037d19]⟩,⟨2,0x15c9deca992b68c93c133a6,0x110210000111,[.raw 2 0x35f7fd5 21 0x143e1438012b081f021b0a10080e2d0f013f020304]⟩,⟨2,0x3d01d50a6e3aba4cbbd30c,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c04013c0137013006]⟩,⟨2,0x3efbd1f302e8956445544,0x10210100110,[.raw 2 0x3df77d7 10 0x13e02012d020c020306]⟩,⟨2,0x2f07128d85f1fe7712b632,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4918.length) := [(0x56f725259adbbe4c22afe6,3,40),(0x294274384f7cb141b81c428,13,14),(0x1435e0aa7b48f4d24b4a78,13,40),(0x23b88fe10af2b54a91a9b06,13,57),(0x216b1bc0e18ec5fb20ee4c,14,14),(0x35dac890b52dff7a4aa19a8,15,51),(0x2e43db1094b99df314be248,16,16),(0xdfbe1b8c0fc0a23c546f10,16,43),(0x53caae0081c4709d184b12,17,63),(0x14e62253884ef9e5d5620a,18,43),(0x1da4a480da35d93f486142e,19,54),(0x1b3ebb6c90634ab76e89ebe,19,63),(0x906c20da6627eb2844ea0,20,22),(0x983baa567d22562fc7f1d8,20,25),(0x3dcdd27f0edc58afec6dc8,20,39),(0x5e949b68e73c50086b3e92,20,63),(0x1e08f79d2cc709a0529f438,21,47),(0x2c946090f47a95c04d0f4be,22,52),(0x1789bdccec9877535f24ee8,23,25),(0x9c88431e9a63294f08fac8,23,63),(0x215eb1a20ad9f0a76db618,24,60),(0x12212a904fa24bef23c79fa,24,63),(0x1b402da4a6489a571082596,25,56),(0x7773203f2c82d64bff4d9c,25,63),(0xfb36371cfc6af1a4d3fb2,26,43),(0x55c3de2c3b0ff9135d6698,27,43),(0xe30133ebc4fa53d96ea50a,28,60),(0x3056a006b213ca4d1f91eea,28,63),(0x2d2423d8b9b8f5ab9ef80c,29,32),(0x4286cb09107848dc8e2b50,29,55),(0x6104f87fb5813972146e26,29,58),(0x4519b15346d1d1fb3d29e4c,30,31),(0x151104d675e22e539bce10,31,40),(0x12b1fb85d7ddf10dd730abc,31,58),(0x91eaedc4948afd6984386,32,40),(0x39e3a7697cc2250e757cafe,32,56),(0x1b402da4a6489a571082596,33,56),(0x16b8ef07c020e3f9f926754,33,58),(0x2d0a4d96e242053aadf280,33,59),(0x2769ac1e92fb0cf7d5c8,35,42),(0x62f8523c2f5155578f2764,36,38),(0x1c7ebfaee8e494e31c600c,36,41),(0xafaf8ed6768b6c1fac577c,38,51),(0xd28f7eed9a9665381cee7,38,53),(0x17414c6c618dd57654de5d,38,60),(0x6e88247c07396e7bffab56,38,63),(0x233a2d555772f1c2ec0c94,39,42),(0xb112b11efc60729919188,40,43),(0x8689382d55db8aba8a6e11,40,47),(0x2b23d9a27ceffbd9d58646,40,53),(0x138c637f0249dc72bc18c,41,43),(0x4bdb49cf44ff8ca144832b,41,51),(0x11d08cf39cb9ba443ee1564,42,47),(0x60042e14d0e403e33e4eda,42,51),(0x8a9e25040ad8a23ea4a513,42,52),(0x7ec2bd28d296f8333bb688,42,55),(0x1c745b0b6656492d2d64a3,42,58),(0x923036bcfa936c3c2a3dd,43,43),(0x96f3761e44569492913a3,43,48),(0x97b77575cbe48ff9171b95,43,55),(0x1f1594c8d77d86db4e94b5,43,56),(0x2c18ac457b10151a6dabff0,63,63)]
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
theorem conclusion : AffineWireTree.Solves t4918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4918

namespace W113Vega13.C08.N4919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x15a4bd9443f93ffc4b8a7c,0x1101000010021,[.raw 2 0x177fdfd 10 0x13902013c0137012706]⟩,⟨2,0x3f892a83378b078226314,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2daaa5ed4a0c4070b8412,0x1101001011021,[.raw 2 0x177dd7d 8 0x137020c04013e02]⟩,⟨2,0x3351b1353f55c26850a0c,0x1012110100100,[.raw 2 0x1dd77df 30 0x193c193b193864361931642f0328022632250a1528140a0e01e119013702]⟩,⟨2,0x3b0d591a6cc93a3d3b6f0,0x1010110100120,[.raw 2 0x1dd77df 15 0x13e013d01360134020a020b013702]⟩,⟨2,0x2ba352f6c440b78ce5234,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013a02]⟩,⟨2,0x18c8c29c2cf9a12f8ab60,0x1210110101100,[.raw 2 0x1dd775f 28 0x323f193c19361935193319311930042801262810140e01af17013a02]⟩,⟨2,0x3149d0805d8c1d435fdd2,0x2010111100100,[.raw 2 0x3dd57df 8 0x13c020139020304]⟩,⟨2,0xe07c81f878a3d1a0ff63e,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0137012f020c08]⟩,⟨2,0x5b60569921d27cc6c129a,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0137013006012f020c04]⟩,⟨2,0x5a62b18d2db8ca913edb2,0x1000110120100,[.raw 2 0x1fd77df 10 0x136020704012e020304]⟩,⟨2,0x612a77afbe45c388d932,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x9813887ffb802b92b408,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x109ccbe47a3d40ee9de664,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x20a65e6143143458cb236,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013d012d0127020308]⟩,⟨2,0x3bbb52a0bc84a154bbb22,0x1000200111100,[.raw 2 0x1fff55f 10 0x13502013d012d012706]⟩,⟨2,0x12315f04ff3a401c9dce6,0x2000100110100,[.raw 2 0x3fdf5df 8 0x13602013d020304]⟩,⟨2,0x6b89d9a02822e8584de9a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x43470e24938efe258cf0c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x486e3255b95845c24675a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x141f7d00a72e0813e7c7ae,0x110010001211,[.raw 2 0x35f7f75 35 0x13f0201af3c193b193a02933701e13619321931322f322d022803261415281401c81b]⟩,⟨2,0x1d1465abbccafb2ef340a,0x1110010000211,[.raw 2 0x15f7ff5 18 0x13f013d013606013c01370135012f012c0a]⟩,⟨2,0x3bc92bee2241dbec1ca7a,0x1010210100110,[.raw 2 0x1df77d7 17 0x13e013d01360134020a020b012d020304]⟩,⟨2,0x41ca4aeb1fc0d73d16fe4,0x210010001111,[.raw 2 0x3df7f55 13 0x13f0201360132012c01250209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4919.length) := [(0xfafd1349740990c776310,3,38),(0xcd892c3ea5ab0c9d25866,3,40),(0x7f0246b82e7758b1ba9de,3,42),(0x2aa265e17c50fe3217c48,6,42),(0x15ed55ebb093c557c15c0,10,40),(0x1edeb623e99fb4d38f73a,14,61),(0x195eccfae0f647e9f9c6b0,16,53),(0x256e33d6b8d3b026c65646,17,53),(0x2b92af70875134fe7ea10a,20,47),(0x525b8a6d80f1c2728eee8,20,56),(0x68a09ecfc69fcfb5f2ab8,20,59),(0x95d989ccdca178f3b2ce,21,47),(0xff753e48f9e5b21bf4494,21,52),(0x2cf3e88249e964948a5432,22,52),(0x4a1d540b6174ed493ed90,23,25),(0x10b14c7bcd26234e17aff4,23,39),(0xc4e36b5b898c110eba2f8,23,47),(0x1099bfe2828257456026fe,24,51),(0xff609837977db3330fdb2,24,53),(0x117b8dd3395e3aa1bbed40,25,25),(0x29c61231a5690da462455a,25,45),(0x1f09345d18f85830cb522a,25,49),(0xb99ca358159039e101e4c,25,52),(0x88b9a4e7ee44a771ad15e,25,60),(0xb87ad653fced57df90ce8,26,36),(0x1372a3c6b8c6aba1d1b3ea,26,54),(0x4d94fd2724e3bf2ccf3be,27,51),(0xd7a79f6525c63bee9729e,27,60),(0x546891bc78761ef81e166,28,60),(0x7ef761e9e7da21029d2a4,29,29),(0xcc31b06e38b74e74ed83a,29,44),(0x5ecec74c5a722c0988cf0,29,45),(0x2b093fd9a80fa44ec9476,29,49),(0x750ff929983dcb5ada1a8,29,56),(0x70ff67996d89357817e9fc,30,36),(0xee2738507170a776e8726,30,59),(0x1d3f8cffb5802ecfa5c284,31,35),(0x1632f7f2d7496ec9bfbb02,31,51),(0x1268e57762d93a8b0b657e,31,55),(0xe280b4d32005c8d562e8,32,40),(0x2b43570c14775275bcabae,32,56),(0x18aac9e82dda68f98cd2b6,33,51),(0x8454dd5d1f0446a7eb9fe,33,58),(0xb17481b5047b02595b44a,33,59),(0xc2527d409f7be6560642a,36,42),(0x87e42dd280b7a05fe1a42,36,43),(0x43954b9c5ae0df9b98dfb,38,53),(0x45fa6073b0e08ded14f2,38,60),(0x28e7a9b5de16853f63b45a,39,45),(0xd5e736cded3b336c8c6,40,40),(0x588d504f5a5d8fff1d0b,40,43),(0x6b9b988792a5be66303d4,40,47),(0xe42d4b1de2af844c9082,40,60),(0x3f745a4727377b085a122,41,51),(0x4049c0aea529a05bd3a36,41,53),(0x98c06002149ec29d4ca8,41,54),(0x20e6495db650a423b5852,41,55),(0x87132ae3b62ccdeca424a,42,47),(0x1f5035ae6a46269862ab7,42,51),(0x19f46cdf3fde76b910d3f,42,60),(0x25092eff185756f55573b,43,52),(0xbf86933ebc5121a693e7,43,54),(0x503fb5d27168ffe67c3c,43,56),(0x9667d615d4a43afe4f98d,43,57),(0x63deb1371674dbd10593e,43,63),(0x718a7fca68e43494e03b5,46,56),(0x15fa1e3b0a5a2a34ce1a59,57,57),(0x409ad45060dfa30154674b,63,63)]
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
theorem conclusion : AffineWireTree.Solves t4919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4919

namespace W113Vega13.C08.N4921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13d93ab31237d977012,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x159d970c65b75970482,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4e1937c0d13c8e5554,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5d8c86d4d5ec7cfef4,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x91ffd11c74d87901d6,0x100100110200,[.raw 2 0x37df5ff 21 0x13b013a013601300207020b012f020c0206020308]⟩,⟨2,0x56396e0ac1ee368900,0x1012110100100,[.raw 2 0x1dd77df 34 0x283b01aa36283101a52f052d052802265525021f04153414100e3c0602ac1b013702]⟩,⟨2,0x20e135e72444067b006,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013a02]⟩,⟨2,0x2133e9d7ffa679d38c,0x100111200,[.raw 2 0x3fdf57f 22 0x13d02022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x2ec390e0d955a62fbe6,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x22f333f44f00f3acc2,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x171ebed87f8b1ca8306,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2f0fb36605f69abee8,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0x9832b9cc1ed4de9466,0x1100101111002,[.raw 2 0x17dd57f 17 0x193419331932012b01283206190d012f02]⟩,⟨2,0x4d81bd53a71a8bafe6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x9b8a90c662cf3f041c,0x100101111002,[.raw 2 0x37dd57f 25 0x193719341933192d012b01283224322332063213012f020c04]⟩,⟨2,0x1098dc73c3e0997cda8,0x1100100110002,[.raw 2 0x17df5ff 19 0x193b19341932012b0128190b012f0206020306]⟩,⟨2,0xd6c099b1374a78514a,0x1111010000211,[.raw 2 0x1577ff5 23 0xa390538052f021b04160210040f080e1e11013d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4921.length) := [(0x326813fc61acd1b3fd0,3,18),(0x35e541dfd460a0117e4,3,26),(0xb630261610c7bd2540,3,40),(0xce5e1abb84fb9b65e4,6,20),(0x462359aac79de75f40,6,38),(0x1d47abfb008bc9391a,7,40),(0x1990e2f796e5d1c6732,12,43),(0x95991999a395f97584,14,14),(0x2168d1030065a6d376,16,40),(0x48120819a739600cc08,16,61),(0x470d7e12e6e281a0228,19,61),(0x772ab1d8c43df24170,20,20),(0xe9dc612bf5441fcec0,20,23),(0x2dc5c3b5decf08c094,20,25),(0x7bb6f971611a3434948,20,51),(0x784f9812320a37a6910,21,49),(0xbf64d450b994fd501a,22,49),(0x25f6844a56afa9a4ed0,22,52),(0x612a15f2c287d3231c,23,23),(0x2bcae74ef59d031fbb8,23,25),(0x71e4a8b0833a6f9218,23,47),(0x490a90e674cccb00334,23,51),(0x16edee894e8d76c9b2,24,51),(0x2be7cfd65cfeaf12e8e,24,61),(0x662e98284b1287d748,25,25),(0x876b1a27416b56fa0dc,25,36),(0x60dbc90ae0b0287d04,25,49),(0x37541372db374f63b0,25,52),(0x156c5467f95a361d67e,25,54),(0x617fcd4769abeba43ac,26,36),(0xee5677a5effb9bfea58,28,36),(0x20792323a51d4b76578,28,49),(0xffc3694fded5398ccc,29,29),(0x378671ffc1067c8b5b0,29,45),(0x87f1c26de2d4aea63dc,30,36),(0x1cca0f3054a1ba93ba8,30,49),(0x60d0ae77c450b58cb0a,30,61),(0x11bab8f644574c06924,31,31),(0xa19b50eca9b9d657d6e,31,51),(0x3a4223198a90c74d788,32,36),(0x3025e215cea30c01eb6,32,61),(0xc498109650668d95658,35,36),(0x494d23e0813b0568c2,35,40),(0x65d726071423e2bfac,35,54),(0xd7f4411d2c8180ac36,36,38),(0xbb1dc46a6978535dec,36,41),(0x364fc191cb55d05d7b2,36,44),(0xca6c7d3e4f6ed216,38,38),(0x6b86fcb2e34baf6c1,38,40),(0x83fb00fcb147d8c06e,38,61),(0x9145234a1236d9585,39,40),(0x1e38dd168cafd007899,39,59),(0x14a5529ab07129ce3,40,40),(0x5be987bee18b3ec305,40,47),(0x41d24e1dc94e8de360,40,51),(0x35935bc510c6f0c399,40,52),(0x5733363b269df71812,40,60),(0xa356d4208d2b847e23,40,61),(0xf28abdb259ea507c0b,41,61),(0x239636c6a439a9a82d,42,61),(0x37091f20df729d47d,43,43),(0x511d14eb58e0e3d724,43,49),(0x662456fe7c57ff6fa,43,51),(0x2d311a0e90bd52801c,43,59),(0x11920a20c22adf272a5,47,47),(0x669e6e11939b9ad301,48,61),(0x7830bd1007138509da6,49,55),(0x1decb8c7f46921d3793,51,52),(0x74c9cbc3553639d46bf,51,56),(0x6f08e071faf6467b75d,52,52),(0xb447ab83d0fa6120bd6,53,53),(0xe1c5383fcac0a640023,53,60),(0xf1479cd8e69b891c556,54,61),(0x33e265ef8af08d24df,56,60),(0xcd8ede31941edf1843,56,61)]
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
theorem conclusion : AffineWireTree.Solves t4921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4921

namespace W113Vega13.C08.N4923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xd15d89ed1355e8b09116,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5ed90c5c7ce515f1bea,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x45b806fc7106fc0bb132,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13e021936012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x4e0076ce4dcc3281fc88,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13e021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x2a8e1feeaf0cfde04e78,0x1002101111000,[.raw 2 0x1fdd57f 40 0x13e020604048d3c02de3b02ac3806b92f022b072801c81e321a461914180a10780f02d40e0aad1b]⟩,⟨2,0x9d0b8d8434ae73e6a4ae,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013d02]⟩,⟨2,0x8c7cd53df12c0426029e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013d02]⟩,⟨2,0x6cbbcdc284c1cb2bbd38,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xa6780916d8bcb88636e8,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0xbcfea51b793630119f7a,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x5f49d120e2329b6bf95e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1d301471587032950e0c,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x1390201330207020606]⟩,⟨2,0x1d48d3d3896659fa857e,0x1000201110100,[.raw 2 0x1ffd5df 29 0x1360206040f3e1e3d193c19380a2f012819270c1f021e061402103717]⟩,⟨2,0x2ff5a12c8ceb708c8fa8,0x201000011011,[.raw 2 0x3f7fd75 28 0x13c02323b193619340228032601962432230a1e0a19280e32067d17]⟩,⟨2,0x359d25b9c824cc854e20,0x2100111100,[.raw 2 0x3fdf55f 10 0x135012f012c06013d02]⟩,⟨2,0x115e7dc6ebc5d8bb47f64,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x1a097da427fbdc1215de,0x1101000010012,[.raw 2 0x177fdf7 17 0x1390219341933192f012b01286406190d]⟩,⟨2,0x391dcf3e9fa93000cdea,0x1101200010001,[.raw 2 0x177fdfd 10 0x138020c040127020604]⟩,⟨2,0xcfdd1eace90bdb41b588,0x1001010210011,[.raw 2 0x1f77df5 28 0x323c193b1939192f032b032946191e1814161e1001e1150133020604]⟩,⟨2,0x257c7f47677bb7ed53ac,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x3993a275acbf6259ade0,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193b32321931012b012832233206320f]⟩,⟨2,0x6d101c68abbb8527abc,0x10111201110,[.raw 2 0x3dd5f57 21 0x127020604193b193919321931012b01283223320f]⟩,⟨2,0xe00841ba2f0ba19de52,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x4faad2e2785ada264f8c,0x110011020111,[.raw 2 0x35f5fd5 23 0x19373236192f012b01263223141f0a1e140d3213013e02]⟩,⟨2,0x482ea3e2e7f9076d4e4,0x1011010200011,[.raw 2 0x1d77ff5 16 0x13e013d012f022402230a0130020604]⟩,⟨2,0x2163910d01be11cbed20,0x1101000110002,[.raw 2 0x177f5ff 25 0x193b193919321931012b01283223320f012f02240206020308]⟩,⟨2,0x124f4e3057caa77bec8e,0x101000111002,[.raw 2 0x377f57f 25 0x323c19331931192d012b012864234b0f012f0224020c020608]⟩,⟨2,0x56fa25b39f101da84f52,0x110210000111,[.raw 2 0x35f7fd5 25 0x143b0a3814340a2f012b081f061b0610080d2d13013e020604]⟩,⟨2,0x29bb7756b0398dfcb05a,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013e02]⟩,⟨2,0x35619259eb9e3fb7d31e,0x110211000111,[.raw 2 0x35f5fd5 19 0x1936012b012a141f0a1e0a1b0a0d4b0f013e02]⟩,⟨2,0x1601876e6eb0353367c2,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4923.length) := [(0xfdcda159ebe71447f866,6,40),(0x240b90d518973e3de838,6,42),(0xa6e416e805157eeca04,13,13),(0x1f30cc7723ebb9437eed8,13,14),(0x1a8dcee176c2977edd98,13,40),(0xcb4d09360dba31eddf54,14,14),(0x254022f4530f20fed18,14,16),(0x1c0f663affdd9845e704,14,22),(0x167d96d5abc2f24ab9cc,15,43),(0xbcc784319707f1f61650,16,16),(0xd01c83c91236c565ae80,16,31),(0x48ffdd16ec8875aafbf0,16,43),(0xf3f3d1f16ea52407a74,18,43),(0x2232e94a50fcb3dfe5e48,18,53),(0x67cceb01f1762ba1fafe,18,54),(0x659e92306c89f88d13a4,19,32),(0x18b0e9cea5e7d6376424,20,22),(0x6dc8df577eefe0ba768,20,25),(0x88c5799236340800bb4,21,23),(0x1ce56c1eaa49c5c5bf0c,21,24),(0x711e3326260d800e96dc,22,22),(0x4333695cbc88eb4f278,22,43),(0x1e96c642b1b9881b362e6,22,52),(0xe037387edb7d1f15e89c,23,25),(0x76714e5a48f85f7568b4,24,25),(0x9b874ab72fc0d7ee380,25,29),(0x69f8b3362675054d4724,25,62),(0xa27216e7df243136a18,26,43),(0x33abd45875da568fbdfa,27,43),(0x55ba817b89fae843ce0a,28,54),(0xd34241f98252e116d8e,29,43),(0x22645f969ea9f4f9e7f28,30,31),(0xf7de918e9441efeadff0,30,56),(0x4602948a2eb3a281579a,30,59),(0x57ce4ca27c88fc2ff28,31,40),(0x5532c0902c7c1b14f112,31,59),(0x89b3b22eba604ff5a9a,33,43),(0x6e07a52829710a0106ca,33,60),(0x2155fdc2453163ada3d4,35,42),(0x6f55dd8ac1907328710,36,38),(0x6c67f85983c4802ed896,36,40),(0xd6df4ed0312beca1562a,38,51),(0x107129417e98b75c8ecd,38,59),(0x48d7b580c4b3b845face,38,62),(0x81b1952cbb0106b6ae9c,39,42),(0x577cdcda86e0c4406ad,40,43),(0x4c100540fbe0b104ebda,40,47),(0x1f5b6706f30f8b00cffa,40,53),(0x180d28436f35102f846b,40,62),(0x3ab80bea950525eebb1b,41,51),(0x30495703046ed2917855,41,55),(0x829dde093b3014c247f,41,59),(0xdf002e10152e391b40a,41,62),(0xb7c91341c2c18d9427,42,43),(0x5de06b6bc26a156fed78,42,47),(0x14f03a8f850328644018,42,52),(0x25aa925235b676d67650,42,54),(0x5d0463c32ba408b1d64e,42,58),(0x1d754a8caf10315dfd8,43,43),(0x1019bf8b707bf02be8cc,43,57),(0x5a1a925bca71133385e5,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4923

namespace W113Vega13.C08.N4924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x49a3a1fbc797793a1d4,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013a02]⟩,⟨2,0x901278ce0fc46638bc,0x1210110101100,[.raw 2 0x1dd775f 25 0x323e1939193532343233192f032802260a10320c6415013a02]⟩,⟨2,0x3a047155ce735571ad8,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x7a926b2d61871668f84,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2e7d304d1a3dbc8bf6e,0x102001010011,[.raw 2 0x37fddf5 34 0x13a0202de3501af3301c83102de2f162808260a210a1501dc14460e02ac06079d17]⟩,⟨2,0x1aed0ddc60696f08c02,0x102001011011,[.raw 2 0x37fdd75 34 0x13702283b01aa362d3101a52f052802265525021f021d04153214100e3c0602ac1b]⟩,⟨2,0xaa806f45cd20c50b70,0x100100110200,[.raw 2 0x37df5ff 21 0x13b013a013601300207020b012f020c0206020308]⟩,⟨2,0xcbc97d1191f5a6ef7c,0x100101110200,[.raw 2 0x37dd5ff 14 0x13e0136012c06012f020c020306]⟩,⟨2,0x822b3b149a0b342cbd8,0x100101111200,[.raw 2 0x37dd57f 12 0x13e0135012c06012f020c04]⟩,⟨2,0x2e70396bc02da5e3554,0x1010110100120,[.raw 2 0x1dd77df 10 0x13d0136012706013702]⟩,⟨2,0xd8381548ffee8771cc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x252a3a5a30ae01bef64,0x1012110100100,[.raw 2 0x1dd77df 34 0x283b01aa362d3101a52f052802265525021f021d04153214100e3c0602ac1b013702]⟩,⟨2,0x16291c1a622a8435030,0x1000110120100,[.raw 2 0x1fd77df 10 0x136020704012e020304]⟩,⟨2,0x5855657bf3eb5d1f5d8,0x1000100121100,[.raw 2 0x1fdf75f 35 0x1350202c53c7d3a03c22f162b0528162602b61e5a1d281c281b01821902de0d0aad19]⟩,⟨2,0xd2b67d6bda3bbf8410,0x2000100110100,[.raw 2 0x3fdf5df 8 0x13602013d020304]⟩,⟨2,0x73fa9817e8268b1cd28,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0xd7d86ff67e104b14,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1a83f2fd4ae1217eb7c,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013d012d0127020308]⟩,⟨2,0xecbd4d9ad748510128,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x1bbadb805cf18f5f7c,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0x67b6efb9ce7937eefec,0x110011000211,[.raw 2 0x35f5ff5 33 0x13e02193c193b323a323701e13519324b31322f02280326141d1415141401c81b]⟩,⟨2,0x2daf6b0a27da3271da0,0x110011001211,[.raw 2 0x35f5f75 35 0x13e020304193c193b193a4b3701e13619324b31322f02280326141d1415141401c81b]⟩,⟨2,0xc4c1b71f9f87336e5c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xd9efb2856e1f41348c,0x1100100110002,[.raw 2 0x17df5ff 19 0x193b19341932012b0128190b012f0206020306]⟩,⟨2,0x2bb3c31ba3a8d5d390c,0x210011000111,[.raw 2 0x3df5fd5 10 0x13e02013c0135012506]⟩,⟨2,0x9ecaa1a80fb49cc404,0x1010210100110,[.raw 2 0x1df77d7 12 0x13d0136012706012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4924.length) := [(0x62cd1c3f3046071d23c,3,40),(0x22a0ef5689da8746fa88,6,29),(0x1745745ef2f147ac778,6,30),(0x2b7c2816256dc491784,6,42),(0x260db94beee9e12e5d4,10,40),(0x23b99a7b8d66194a9ee4,10,56),(0x95e776bcf4a6d27d5f4,13,60),(0x47157b334a9a1dc8390,14,60),(0x2053bad48b17cd77358,15,51),(0x9acaaebc8545fd5b6a0,15,53),(0x17a7ba47853fda5b454,16,51),(0x7c3e3b7395ba1fe1518,17,53),(0x295c0944b9a69c0ece8,18,53),(0x12e1ee7709fc5a4e240,19,36),(0x21d3f1d6f3be6a4e4c8,19,53),(0x33e69f76330fa8e1ac9c,20,47),(0x13545ba8f4ff45a10658,20,51),(0xeddc4a435428ecdd074,20,59),(0x9d55a82a47769795bbc,21,47),(0x28f5c613c6f977872f0,21,52),(0x4add8fe950a6e8d191c,21,59),(0x168a6281516895849378,22,36),(0x2759a82a7a5fdf5627c,22,47),(0x2b5f327b24005a8837d4,22,52),(0xef9dcf8fe8d62575dd8,23,25),(0xe787f33cbd9cf9f514c,23,39),(0x10ba71c60915c1fe526c,24,51),(0x26d5f0f48e491a074058,24,53),(0x852e7b7cc646421f4,25,52),(0x1ca1f03615cc57da03b8,28,36),(0xd72b49acbe6feabac4,28,54),(0x1172caa0f720c1b84c0,29,29),(0x4c2264e5bc2fafa5d80,29,44),(0xc32eff4e2f3da4965cc,29,45),(0x280cbf076d859680924,29,49),(0x4577c6ab1dd98d3413f0,30,36),(0x439186a6cffa8a538fc,30,59),(0x3a7ae5d60dcadcbe7f0,31,35),(0x6b953ae73bec80eb50c,31,51),(0xd2a419ad29e07dc2a4,32,40),(0x81bb75bda3c54f49830,32,45),(0xe84754f6e722a84f8c,32,56),(0x1637b2410c2cedfe0d3c,33,51),(0x2de01560461d076cf78,36,42),(0x3904a22af052f02ac,38,40),(0x41044806e43ce622f6,38,54),(0x10b369ff8d5d2cdf90,38,60),(0x383b27d0196310ba5c46,39,45),(0xac8a7ab53e6fc3572,40,40),(0x12480eadc7126eb65a,40,43),(0x581349cd36d38127ade,40,47),(0xd779e42701083071c,41,51),(0x15379d84c58178a8380,41,53),(0x19967ba95abf49f5a18,41,54),(0xfc91e9195cba956548,42,47),(0x92b4adeedf76bc2755,42,51),(0xd57a2a8a669e17e9ef,42,59),(0x830a0812a92b833296,43,49),(0x1a6ce24c5b61b353252,43,51),(0xa0da52da70beb183e8,43,52),(0x1f45e3ca4342697a254,43,53),(0x237fb62e2d13ae4dc08,43,56),(0x2159d23064cd2fbd554,43,57),(0x274e80e1b4b6c543914,43,61),(0x431dabc083c42153c74,43,62),(0x22410ac7285e10db9626,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4924

namespace W113Vega13.C08.N4926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x235a7ddd5cab2753037a4dc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013202]⟩,⟨2,0x4ed22e3138f337b2770e700,0x1010210101100,[.raw 2 0x1df775f 21 0x13a0205370a34053205300a2d061d021b02191911]⟩,⟨2,0x759ca428e44c3423e0b6902,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x8490f1129875195f699c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013a02]⟩,⟨2,0x1e7b8380375b98c764dbbec,0x1101000020011,[.raw 2 0x177fff5 13 0x13902012b1927012632061909]⟩,⟨2,0x9a47577a6082b8dd0b6bfc,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x2885c5684d4a154407cc0e6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x396e3e7eab3a1d799ea58dc,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x1390201330207020606]⟩,⟨2,0x282b818f8db4e69c7ee5080,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x132bc2bc22599233a45a1ec,0x1010110100102,[.raw 2 0x1dd77df 11 0x193a012b012a1907013702]⟩,⟨2,0x5e1cd6398b028f065a5b150,0x1001010111002,[.raw 2 0x1f7757f 20 0x13b013a013802230801330132012f022402060a]⟩,⟨2,0x1062f56cb3ceac9a37ff0b6,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x2c1f7e3baf791fd0a4eadb8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x70301d76bbe49a231f3aa0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x4baee7160d16048b2528e4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4eb66bbe903b45713a71ef8,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f022408193b1931012b012832233206320d]⟩,⟨2,0x5b09db5f638506173b450c,0x1000200111100,[.raw 2 0x1fff55f 12 0x135020137012f0125022408]⟩,⟨2,0x28316ca0d17dd22a31d83ea,0x1000100210100,[.raw 2 0x1fdfddf 21 0x1360205370f33052f0525021f0619020d14030a11]⟩,⟨2,0xa009ce095622d32238fdac,0x111010001211,[.raw 2 0x3577f75 29 0x643732331931642f012b012814100a0f140e320732037d170136020604]⟩,⟨2,0xaa2c0f1c4bf76099e88b56,0x1100100110002,[.raw 2 0x17df5ff 16 0x13802240223020c08012f0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4926.length) := [(0x1a137ed7e65e5a9c0017d9e,3,38),(0x3a355641bd7dc364df14a74,6,27),(0x1b3a02e387120d5e53dd0d4,6,42),(0x24be98c8131aaa2e9f00a2a,7,40),(0x2b13a0e4cbb314563ac1a06,13,59),(0x32a18c0411382e816ebd800,14,14),(0x12a73a5ab7544c5f5c6c0b8,14,31),(0x2a4e1751f058adee188fcf8,14,57),(0x1b6572411097f478317cad6,15,57),(0x4b40514d882eed5bc57a964,16,55),(0x57dce87a5838c2d65e443ac,17,53),(0x14f0cd79a1594531a6f32fa,18,59),(0x18daa7c921e761545c718c0,20,20),(0x5bbc0897079e1fbc1a2fd8e,20,47),(0x204b3666e110cf862020c7c,20,49),(0x12c6a7a8c22ae0e93cb4bfa,20,53),(0x5b4b2d2c48e2df22c36e24e,21,49),(0x24be1bd42060ec67e9ac044,21,56),(0xd948666d7b3a61f208caafa,22,59),(0x1d55069d87352cbcc6a0b4,23,44),(0x27b3a0b17abd20cd111272e4,24,51),(0x4be77a3f344dcaed9185af8,25,25),(0x2e90edc3006215f0464d70,25,40),(0x12fbf394c3e59ee9cf9aaca2,25,44),(0x3f529574245e5c02dea14f4,25,49),(0x56d061c2c8cc6663417e734,25,52),(0x12a71254f160a4ddf6037e60,26,53),(0x96b57fd07c04db46105cb80,26,55),(0x5a608f1d73c90610ea30fc,28,54),(0x2b496aa5675600ac8a5d2b8,29,29),(0x1e518c3c417575a7e184704a,29,45),(0xc18394258399c34b6ec5212,29,47),(0x618ef3d001da62347c46a2a,29,51),(0x2b4f9c221469e5f1921531c,29,53),(0xbde372f37cde8cd44554308,29,54),(0xff6adaf6779d5cf5a2d1d8,30,31),(0x65c6258a16b89b30c9330c8,30,36),(0x35d365a2ffa887ced8c405c,30,55),(0x2f1e28ab9e754ae5c7df944,31,31),(0x1617955b88396429c57a0ffc,31,51),(0x753aa95a27ee2a8f89de88e,32,56),(0x122676ba2fc3bec43a982cda,33,51),(0x221a1b634d6de3a704482f6,33,55),(0x31a61b6d5ef91e0ae1f8152,35,40),(0x423715e6a3860abe01102c0,36,38),(0xaeaf763f7bfb877189efac,36,42),(0x18f9a69ca41fb2deb7e5562,36,43),(0xd33526738402b4ace91f8,38,40),(0x62b159a634c9227fd038,38,43),(0xb13466a24f0b2434cf123b,38,51),(0xc837d74c4319eba2b3efbb,38,53),(0x267fe95ae1c11651d1bbb4,38,55),(0x1b80ac54e6282f9ee8c415,38,56),(0x7ea127605f86952c508e5e,39,40),(0x12e2aac46d712fe623e496,40,43),(0x1301264cd3dc0e504c0ca9e,40,47),(0x9a8b0032f7c5d06e8d342,40,58),(0x137e27b5a9f99dd19509413,40,59),(0x5a91345f7a035e839ccb022,41,51),(0x34c6c51935e6da2f194722,41,55),(0x2dbbcc3f9dfcaaede51e3ee,41,59),(0x335ea681653f7093ffab03d,42,47),(0x20d121b6dcec1c103129d79,42,52),(0x1dc50ef04edf0d4387c3923,42,54),(0x88c5286e4eeddeaa7016b,43,51),(0x19714b167d1999b590ff606,43,52),(0x4d88b73d2425df203b1bea,43,54),(0xd14d524fba1e1e8100c321,43,57),(0x3a30a0723d75976a15eb9a,43,58),(0x551e2771aa4ed24f2987d84,53,57),(0x9519bcbeb05c4aebf0698d5,57,57),(0x6202fd57a476d0bd3f47d90,57,59)]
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
theorem conclusion : AffineWireTree.Solves t4926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4926

namespace W113Vega13.C08.N4928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x14b612f8acebf945d574b2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013202]⟩,⟨2,0x2970d8e007019fcd52493c,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x39a986597a8deed1c8d102,0x1010210101100,[.raw 2 0x1df775f 21 0x13a0205370a34053205300a2d061d021b02191911]⟩,⟨2,0x19c8114e4cb59d79d8ea78,0x1012110100100,[.raw 2 0x1dd77df 30 0x193b193a7d3632317d2f032802264b250a1d0a151e140a0e01fa19013702]⟩,⟨2,0xf55066c0c15213480fc4e,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x1ac506b16bd87e0c90d970,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x10d8d3eab24a2963d5030,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x129c26e70a9baada8eb010,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xd9c05b103c4bca2f36100,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x26ae4e16e2aa39b6084c72,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1556847a0cfb5f857b3214,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0x15d8549b9499f3355e1142,0x1100101111002,[.raw 2 0x17dd57f 17 0x193419331932012b01283206190d012f02]⟩,⟨2,0x4561402a5bd08530b313a,0x100101111002,[.raw 2 0x37dd57f 25 0x193719341933192d012b01283224322332063213012f020c04]⟩,⟨2,0x27bbdf78d258a0661c3230,0x110100200100,[.raw 2 0x35dffdf 21 0x13b0219371934012801260a2118190a1614033c11]⟩,⟨2,0x186afc926d2307d52e8158,0x110101200100,[.raw 2 0x35ddfdf 27 0x13b02060419391937012b0128192714190a180a160a1032034b15]⟩,⟨2,0x60fe6a4538b3984935188a,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x6eba9ac8a1d13f8b4140e,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x212477fd962e776044d2a0,0x1100100110002,[.raw 2 0x17df5ff 19 0x193b19341932012b0128190b012f0206020306]⟩,⟨2,0xc8ec568a2660219044d26,0x100121100,[.raw 2 0x3fdf75f 22 0x13c02012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,0x31ef2335795d4570eaec4,0x101101010002,[.raw 2 0x375ddff 14 0x12d02012f02240223020c02030a]⟩,⟨2,0xdbab567448c08cb0ec2aa,0x1111010000211,[.raw 2 0x1577ff5 23 0xa390538052f021b04160210040f080e1e11013c020604]⟩,⟨2,0x7045eeb3d2bfb8a7164a4,0x1111010020011,[.raw 2 0x1577ff5 33 0x1fa39643701e12f042b042905281927281428105a0f018c0d04bf17013c020604]⟩,⟨2,0x7bd9f267434394c4e37ee,0x1010010101112,[.raw 2 0x1df7757 14 0x12f02240223020c02030a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4928.length) := [(0x2a607b519ec92025cf4e,6,41),(0x64119d2e6f902ce3ff50e,6,42),(0x2e33c78a04891b6cfe54c,13,40),(0x36f2ef873dfae040c15bc0,14,14),(0x19af38d44754c1f5bb912,14,40),(0x688fb0fe28cdde0ef50e30,15,58),(0x68db0b1d2429333ef250f0,15,60),(0x184aa318345bf1345125d8,18,52),(0xb0ff8ed7f668d59975a2de,18,55),(0x523d85a63602f4e76702f2,19,52),(0x203026496e8df903584c4e4,19,60),(0x1220b9b05ddfcae4fcaab0,20,20),(0x78980c05643c44e19e6a36,20,51),(0x5481a337b1f8ed52ed71a0,21,45),(0x106907c8d0e200cba750544,22,49),(0x1518be0d5e854f71c36e30,22,52),(0x8b5d5903dbde389175c94c,23,25),(0x6edc6a71c6118569c33dc0,23,51),(0x1b2a585e4282da81c5eeec,23,55),(0x9d48a6ed562729a91d8600,24,51),(0x16c4baeeabdcb0205f88e4,24,60),(0x8dfda965f252fb98aca124,25,52),(0x2de603e8b68dbc038953d8,25,54),(0xe134d0d1b663e920f9c2e8,26,36),(0x619004260947ffe74eb598,26,52),(0x16d6832b6b4ba4e5806658c,28,36),(0x547348b6c688741e154b1a,28,52),(0x9b409a4758a905d1bf35a6,28,56),(0x2d8024578dea391794adf8,29,29),(0x8d6a8deee18db4cd67ce0e,29,45),(0xb4848b60c6ee51361e9ee,29,51),(0x3567b92ac4b6c5e43d95fe,29,59),(0x1222e735cc599b1ddbd834,30,31),(0x17a28e1916e721539ee6204,30,36),(0x8f02cf38fb49d7d85a29b0,30,56),(0x9b58e8a50d66fd7d5a14c,30,58),(0x2a9be00d2b51d4adaf5e1c,30,60),(0x8c602738a6a7c55b61e20,31,31),(0x19af0c891644544a67f7bc,31,35),(0x27167a43ea806a1f6edc6,31,40),(0x2d46faaf1915562646867e,31,47),(0x12f936d77ce960ede7ee23a,31,51),(0x4320a3dd80915c8773e51c,32,36),(0x2152981ff58b6846e41f5a,32,45),(0x76c1e8aa4f47375795754,32,56),(0x237ac249dc21bfff53e302,36,38),(0x6348132a1ca0d8178855a,36,42),(0x60194bb45616d4c1ed6d,38,38),(0xab7eafd84870d861ca06,38,40),(0xabc748b9f9fd1b9cd16d,38,58),(0x231c1568abc700061aa86b,38,60),(0x79cb60a3a4f34957f2e90,40,47),(0x1c8859020e70f8f1b2eee,40,57),(0xf95e61ddded4ce3b1f5e,40,60),(0xb34a429e648c7cef86b,41,58),(0x433b64bd590a688faecbc,41,59),(0xb6bbb8dd7fe2cecb96f36,41,60),(0x11efe8d441d60c9eb7daf,42,45),(0x3341c6b2bb7a166c2f994,42,47),(0x6dec55274facde1e49f73,42,59),(0x2aef342c406dc02d1383,43,43),(0x2902260fab4a45a59d823,43,49),(0x2ddfa90e61f10ef756afe,43,53),(0xecdf2872caa7d80d446f,43,56),(0x1d7d4b35809ad0e32f92df,43,57),(0x27445bd30d0eb3bf4c6219,43,58),(0x11f4036c258f844ae54c1b,43,60),(0x653582659fa8caf0e40341,47,47),(0x876bed729aec98a39ffc65,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4928

namespace W113Vega13.C08.N4931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x12900351c83942cc37ce6,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x1360205a33702932f052b082a1b2601962301dc1f321e01a016500e07b615]⟩,⟨2,0x12355216b682fb7b069a72,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x1c44d375f2f605a29ed866,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x70433d556bf9f7d08af42,0x1000100120100,[.raw 2 0x1fdf7df 29 0x1360201fa37322f052b04287d270626141f1e1e14160a14500d02ac17]⟩,⟨2,0xd0c695b78d8297ade97e8,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013c02]⟩,⟨2,0x5737c529bb2b750c2fb94,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013c02]⟩,⟨2,0xf44fecf1096524e85992c,0x1001011211001,[.raw 2 0x1f75d7d 39 0x7d3e02933d04bf3a03c2377d2f062b012604a6233c1978170a1501fa0605d519013b0134012e06]⟩,⟨2,0x91c8d2df7bbac541dac1a,0x1001011111002,[.raw 2 0x1f7557f 41 0x7d3e02933d04bf3a03c2377d2f062b012604a6233c1978170a1501fa0605d51901330132012f022408]⟩,⟨2,0xe0e65e335c0ba0eeba02c,0x1000200110100,[.raw 2 0x1fff5df 30 0x13602373e5a3c46385537232f04282827361f141e061d0619201401cd19]⟩,⟨2,0x1451132d793122ac937096,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xb57c82b8b74ba972c6ca,0x1201000010011,[.raw 2 0x1f7fdf5 21 0x139020a3d053a0a33052f0220061e02170a061411]⟩,⟨2,0x923a98cc833acb9e13402,0x1101000020011,[.raw 2 0x177fff5 13 0x13902012b1927012632061909]⟩,⟨2,0x5bce2fb9bcb2b5843dace,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013a02]⟩,⟨2,0x71aa47689daf5a5ebd958,0x210100101100,[.raw 2 0x3ddf75f 21 0x13302053d05390532021f021e02190218020d0f11]⟩,⟨2,0x1bdf152ff09c4e86c02d66,0x110100200100,[.raw 2 0x35dffdf 21 0x13b020a3a23371934012801260a2118190a163c11]⟩,⟨2,0x71e21fc16766591768358,0x1012110100100,[.raw 2 0x1dd77df 34 0x4b3e4b3b4b3a03db364b3104a62f072a0d280a2601e1250182141e0e07b619013702]⟩,⟨2,0x715184b8f6678e612a000,0x1002101111000,[.raw 2 0x1fdd57f 25 0x13e02053d053b1939053719303c2f01280a1e02100a0e3c15]⟩,⟨2,0x20f452b9281e581aeb83c,0x1101000010012,[.raw 2 0x177fdf7 25 0x13902193a3233192f012b02200c1f0a190c1702155a063715]⟩,⟨2,0x55f2d202fe2b0f3439b2c,0x1001000210011,[.raw 2 0x1f7fdf5 29 0x13e0139012f022402230a0a3d053a0a33052f0220061e02170a061411]⟩,⟨2,0x1e374a6f07e64dd6b44ee,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13e0132012f022402230a0133020704]⟩,⟨2,0x3fdd50456654d90b47a84,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4a5bc3dbbef4e670b9dc,0x1001001211011,[.raw 2 0x1f7dd75 18 0x13e0137012f02240223020c0c013b020704]⟩,⟨2,0x31a5dd4a74f100a5f4258,0x1001210100100,[.raw 2 0x1f777df 20 0x13e013d013b0134012f0a013a0137012e022408]⟩,⟨2,0x3b611bdf880b69c1079bc,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x5131b06e5de3fde3a5662,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013a0134012e06]⟩,⟨2,0x67419212b2c63a06733be,0x1001000111012,[.raw 2 0x1f7f577 41 0x13e013a01390137012f022402230e643d643b323a19364b2f192d012b01283224321f01c80601af17]⟩,⟨2,0x49d96eb1d99c3e7625fc6,0x1000210101110,[.raw 2 0x1ff7757 29 0x13402193e193c193a1933192f322d022b012801260a201e1d0a0e7d19]⟩,⟨2,0x1b14514f1edc4e3e72284,0x110100200110,[.raw 2 0x35dffd7 39 0x13b0134012e067d3e02933d04bf3a03c2377d2f062b012604a6233c1978170a1501fa0605d519]⟩,⟨2,0x257f50e0b78e3eef99fa8,0x112010000111,[.raw 2 0x35f7fd5 25 0x53d053b1939053719303c2f01280a1e02100a0e3c15013e02]⟩,⟨2,0x146200163b0f290cee316,0x10110201110,[.raw 2 0x3dd7f57 34 0x1270201fa3e04a63d04bf3b04d8320c2b022808fe230a19781501e61214110bc317]⟩,⟨2,0xda5e0d33b977f86485c2,0x1001211010011,[.raw 2 0x1f75df5 30 0x643e1e3669344b2f4b2d012b2824161f021d0a190217340d018219013302]⟩,⟨2,0x25d78202fe1c54cd7188a6,0x110210000111,[.raw 2 0x35f7fd5 23 0x143b0a3814340a2f012b081f061b0610080d2d13013e02]⟩,⟨2,0x6739b527abce20a5b0172,0x1011010000211,[.raw 2 0x1d77ff5 27 0x12f020c04053d053b0a370536053505310420021f021e02190f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4931.length) := [(0xe7b88a2407c57d0b65b54,13,14),(0x222c6e0d906d38fce02b6,13,40),(0xbf81d4484708556a48e,13,43),(0x280548cde4a1e90e2ac440,13,57),(0x14ebd50b22554536b1c6cc,14,14),(0x6285535d38dee46cef28,14,43),(0x193da858535bed83faacf4,15,57),(0x2e960d01fe7a0cbbe3e3ec,16,16),(0x77e90eb4ba41f72d877c2,16,43),(0xbdd16b2041332e1c9f860,16,57),(0x2343a1a0ff357e903a68fc,17,62),(0x124f5604a945ecb5483666,18,54),(0x2515bc57160ced0ab275d8,19,54),(0x129d605094cf159d6cf26a,20,47),(0x5c83f3fbcd17f33b2bb4,22,43),(0x563a151b4a366b195ae1b2,22,52),(0x1757e9a2cdf5a30dee0dbc,22,58),(0x260522a3fdeaa115a3678c,23,25),(0xdcbf9f82f0669e623ffe0,24,25),(0x1d71d695839a1d58a3c58,25,56),(0x1aee99d92831d9bea1680,26,43),(0x6ee8ad47e0c958f7f563a,26,58),(0x102aacc7fa6a6c2e3ed768,27,31),(0x5001377ba3f7f405cc44,27,43),(0x1eb6d5a3d24b6897e3b2ac,27,47),(0x5f2bd65dfb561f400f30,28,43),(0x4c347f4ae4a0b5b4ec4944,28,62),(0x18c65e243c68942636e0,29,29),(0x307b289f1e6763a1f3467c,30,31),(0x166c4d8950c52080fcb98e,30,56),(0x2dc5c7cab331b1bcabb8e,31,40),(0xc91a92f50c697139b7d4,31,41),(0x20ee54ed6632b7799a568,31,43),(0x192dad792dfcab4fd999e,32,45),(0x16ca8d557f1aa71691d46,33,43),(0x2701bd15ba20ddb625f7dc,33,56),(0x1b11eeee101b5bc4493c52,33,57),(0x3ce4a9e77cec3bc0314b34,33,59),(0xcde1dfffa060a81f89456,36,38),(0x6793455f8f5d30d1ca704,36,41),(0xdf052b276b96bd460f4,36,42),(0xa0ec9f91f1fc7a627c5e4,38,51),(0x9431e3a66aa539f78ecec,38,58),(0xb329ecf3e217825b7d597,38,59),(0xd9c8c86a9bfb7f239bb67,38,62),(0xee9632c0d9478370593c,40,43),(0xaa1739d75588cea11253b,40,47),(0x1460152f8fbb3cb1943a3,40,58),(0x516659280423d02e567,41,43),(0x657b16f885001caf384e1,41,47),(0x270f48b23ea6e0a7203ca,41,51),(0x9d4cdbbe03d2e0568a769,41,55),(0xe8eda290e2f922e2e96b0,41,59),(0x593112cffb5a2c7620949,41,62),(0x107be8a2e654c441a1d733,42,47),(0x460bd99301d63793d9678,42,52),(0x61cbd5bf09d4aec28e5f,42,55),(0xadf2fe96ed496802f3a,43,43),(0x3c37f7e832ae9f3000384,43,57)]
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
theorem conclusion : AffineWireTree.Solves t4931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4931

namespace W113Vega13.C08.N4932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3dc07b01266e52aafa80,0x110100200100,[.raw 2 0x35dffdf 21 0x13b020a3a23371934012801260a2118190a163c11]⟩,⟨2,0x548262908d3e998c17b4,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xef16fdb5b5dd9e22dc42,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0x21e8cb79bc6187083b68,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02012e02]⟩,⟨2,0x1b0a569831f99d4dbeb2,0x1010210101100,[.raw 2 0x1df775f 21 0x13a0205370a34053205300a2d061d021b02191911]⟩,⟨2,0x29fcf1964aaa712674e6,0x1010110100120,[.raw 2 0x1dd77df 10 0x13c0136012706013702]⟩,⟨2,0x2a8c76a846cc6cd80db0,0x1012110100100,[.raw 2 0x1dd77df 30 0x193b193a7d3632317d2f032802264b250a1d0a151e140a0e01fa19013702]⟩,⟨2,0x68c9e4f16de5f1410b7e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x38d1c9dd20195b889a82,0x100101110200,[.raw 2 0x37dd5ff 35 0x193d193b1e37323605310a2f0a2d0820021f0e1e061914063719013a0137012f020c08]⟩,⟨2,0x2a580dd24fc6662838ac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1e964fa29b9ba1da5d20,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x2a6aaf4569cf47bc39c8,0x1000110120100,[.raw 2 0x1fd77df 12 0x136020704013a0137012e06]⟩,⟨2,0x18f7990aa3f41892280e,0x1010210100110,[.raw 2 0x1df77d7 14 0x13c0136012706013a0137012d06]⟩,⟨2,0x3c4fca759b5918c05354,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602013c013a013706]⟩,⟨2,0x246b62f67516b71e789c,0x1000200110100,[.raw 2 0x1fff5df 14 0x13602013c013a0137012d01270a]⟩,⟨2,0x1d6efb70370700a01a,0x1000200111100,[.raw 2 0x1fff55f 10 0x13502013c012d012706]⟩,⟨2,0x10115aec10aeb83ee0f6,0x1000100120100,[.raw 2 0x1fdf7df 29 0x1360201fa37322f052b04287d270626141f1e1e14160a14500d02ac17]⟩,⟨2,0x236bdfbc6ace23f03ca,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x9c9012f9f19cf6853e3c,0x110010000211,[.raw 2 0x35f7ff5 34 0x13e02193b7d37323601af3519324b31322f02280326141d1415141402de0601c81b]⟩,⟨2,0x25372921894e876fd6e,0x110011000211,[.raw 2 0x35f5ff5 33 0x13e020604193b19397d37323601af354b31322f02280326141d1415141401c819]⟩,⟨2,0xbee3aa6d9161d8b0122,0x1110011000211,[.raw 2 0x15f5ff5 14 0x13e020c0206060135012f012c06]⟩,⟨2,0xb18e7371189fad3bfa8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x276713e99c9b3580a694,0x210010000111,[.raw 2 0x3df7fd5 8 0x13e02012c020c04]⟩,⟨2,0x800b36f81bc148a431e,0x210010001111,[.raw 2 0x3df7f55 17 0x13e013a01370601360132012c01250209]⟩,⟨2,0x6a1463acbfea5b24d6c,0x1001011010211,[.raw 2 0x1f75df5 25 0x53705360535052f021f02190218020e020d0a060a15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4932.length) := [(0x380f8b03c4fcba1ee144,3,40),(0x8f4d10261934dc117a0,6,40),(0x745eb4e93243c8e37fd8,6,42),(0x3eb5408370e1b9174f8a,13,61),(0x3e88c5cf97ddbe0fa9fc,14,60),(0x35d2280d7b1d2af1656,16,43),(0x904f3fd877fbf8a3b6b4,16,54),(0x197f023f4c532757d3ec6,17,53),(0x18b9089be506231249c96,20,47),(0x63782abb8956416f9784,20,56),(0x4b10898707a0248281b4,20,59),(0x62755938f7436f7a7a4c,21,52),(0x1c1986af8331954b44df8,22,52),(0x85149b83dcd91480d8dc,23,25),(0x1e70210981def68db944,23,29),(0x6c5fe1f4f1821da299bc,23,39),(0x6f7c46840fc4308d1a2a,23,47),(0x5778b1799e931749c4ee,24,53),(0xacfe2dfc386be6a6245c,24,54),(0x47b0875df89b7d52c490,24,59),(0x681baea5a888f8b841cc,25,25),(0x1496c658810ceb1e89f38,25,45),(0x82c86b6fa06dba8ceeea,25,49),(0x25454ea0387bef059ea0,25,52),(0x309b1cc8e5a3b09dea50,26,36),(0x4ee34e767fd1435367aa,27,51),(0x486057b00b277759e2f0,29,29),(0xe4546a076447bd9f22c0,29,56),(0x38d17d0e2823e7b169f80,30,36),(0x3bc27cc2557e40b81c20,30,51),(0x1ab7c20630a246ea05b6,30,59),(0x14cc759c779a63d8b874,31,31),(0x16fcfabf84ce24532b758,31,35),(0x100d740b56be1c69ecd1a,31,51),(0x8dc1376330c7a9a098e0,31,55),(0x39afd1a671093102f12,32,40),(0x16f7ea2122f43c04cc4e,32,45),(0x1d4f552f27027c0758cda,32,56),(0xf3779d763a941736c436,33,51),(0x36bc5deac92ad7f526a0,33,55),(0x5ad654f04d0c2a232ab8,36,42),(0x3db24deb241396ecf53a,36,43),(0x842eb81bbca6e28a9d6,38,51),(0x5e9f23e24fae4e4497b,38,53),(0x14dd2d0f331d3837370d,38,58),(0xd061224f7ca286b7e195,39,45),(0x273a1992179c81dfd85,40,43),(0x1e54500722eacea7805,40,46),(0x341b2c73beb70ccd6bbe,40,47),(0x14a4ec0bc6b24c908a1e,40,58),(0x23cbd6ff3e6fdff0d0f9,41,51),(0x3e59306553cc4c3ba7a6,41,53),(0x1da2910532c75f39f648,41,55),(0xe68d2ee203c546854a5,41,59),(0x40dbadf9c5435c34aeda,42,47),(0x21c34ca48accc2e14e3,42,51),(0x195d301997df9c7563a8,42,58),(0x3bc01164de415f42d24,42,59),(0x27ff0050441129e0ed9,43,51),(0x10f474eb17a12b6eea49,43,52),(0xa20456b2a6ce3fac6a2,43,56),(0x4941c6ef04923ce9e2f6,43,57),(0x17a4738909cce41889bd,43,58),(0xada8ddb9735e834531a,43,61),(0x350e37cdb9c922879aea,43,62),(0x92b11678eaca504175d9,52,52),(0x1acb5eff8ba3bcd4044b6,62,62)]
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
theorem conclusion : AffineWireTree.Solves t4932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4932

namespace W113Vega13.C08.N4933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x346d3,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,29742,0x1000100120100,[.raw 2 0x1fdf7df 29 0x1360201fa37322f052b04287d270626141f1e1e14160a14500d02ac17]⟩,⟨2,80740,0x210110100100,[.raw 2 0x3dd77df 12 0x13b020704013a0137013206]⟩,⟨2,0x1e0d0,0x110100200100,[.raw 2 0x35dffdf 21 0x13b020a3a23371934012801260a2118190a163c11]⟩,⟨2,80178,0x110101200100,[.raw 2 0x35ddfdf 27 0x13b020604193a19393237012b0128192714190a180a160a104b15]⟩,⟨2,0x1ec34,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,17159,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,42622,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13a0137013206013b020704]⟩,⟨2,0x25343,0x100100110200,[.raw 2 0x37df5ff 20 0x13b01370136020708023a01370132012f02060a]⟩,⟨2,41252,0x100100111200,[.raw 2 0x37df57f 12 0x13002013a0132012f020608]⟩,⟨2,92088,0x100101111200,[.raw 2 0x37dd57f 12 0x130020604013a0132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4933.length) := [(305,0,0),(776,0,1),(1129,0,2),(909,0,3),(718,0,4),(992,0,5),(835,0,6),(1050,0,7),(832,0,8),(782,0,9),(531,0,10),(1262,0,11),(577,0,12),(400,1,1),(975,1,2),(917,1,3),(882,1,4),(898,1,5),(849,1,6),(858,1,7),(914,1,8),(840,1,9),(661,1,10),(1006,1,11),(783,1,12),(534,2,2),(878,2,3),(815,2,4),(493,2,5),(886,2,6),(687,2,7),(991,2,8),(985,2,9),(912,2,10),(667,2,11),(1198,2,12),(421,3,3),(855,3,4),(821,3,5),(884,3,6),(857,3,7),(843,3,8),(861,3,9),(846,3,10),(839,3,11),(824,3,12),(0x74b90,3,59),(423,4,4),(1052,4,5),(849,4,6),(994,4,7),(754,4,8),(784,4,9),(905,4,10),(906,4,11),(737,4,12),(554,5,5),(0xf704f,5,6),(976,5,7),(854,5,8),(862,5,9),(929,5,10),(542,5,11),(749,5,12),(455,6,6),(879,6,7),(847,6,8),(903,6,9),(918,6,10),(893,6,11),(880,6,12),(0x46cdf2,6,37),(0x29c7e4,6,59),(501,7,7),(932,7,8),(952,7,9),(843,7,10),(492,7,11),(841,7,12),(416,8,8),(848,8,9),(711,8,10),(1028,8,11),(785,8,12),(448,9,9),(693,9,10),(1058,9,11),(783,9,12),(501,10,10),(1423,10,11),(726,10,12),(146,11,11),(1397,11,12),(394,12,12),(97005,13,49),(0x19ab7,13,52),(0x8eb3d,13,56),(0x2c555,13,58),(11853,14,49),(0x1982a,14,52),(0x6d44f,14,61),(0x34286,15,36),(0x2248a,15,45),(0x584f6,15,56),(54770,15,58),(0x6d566,16,58),(69607,16,61),(0x3aaec,17,56),(0x5d352,17,58),(0x5282e,17,61),(90939,18,53),(24838,18,58),(0x19218,22,61),(0x21732,23,55),(0x79742,24,51),(0x1fb5e,24,54),(17312,24,56),(44396,25,36),(0xb8ac6,25,47),(0x72785,25,53),(35387,25,54),(0x3d64d,26,54),(0x4b170,27,55),(53335,28,45),(59123,28,55),(76352,28,58),(0x5e825,29,56),(0x1ae31,29,61),(0x1d1ac,31,49),(0x619b9,31,52),(0x16e2fa,32,36),(0x46521,32,45),(14931,32,61),(0x219b2,33,56),(53382,33,61),(0x71792,34,53),(50816,34,58),(0x29b05c,35,45),(0x2d26a9,35,53),(0x1b2f09,35,58),(96190,36,40),(0x2a153,36,44),(0xb28a7,36,46),(0x14a938,36,48),(0x31e902,36,59),(18142,38,56),(6005,38,61),(0x1c803,40,47),(17854,40,53),(41485,43,52),(42136,44,45),(0x15b02c,44,53),(0x2e96b,45,48),(0x74a9d,47,49),(0x1d7ec8,47,51),(0x14b6eb,47,52),(0x269346,47,59),(0xc2723,49,53),(0x5ff7e,51,61),(0x82253,52,54),(9647,53,57),(0x45dd7,54,57),(0x568f1,57,61),(0x545dd,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(345,![25,3,-16,0,11,9,0,9,3,3,2,-40,-6]),(246,![4,6,-40,0,14,24,0,9,6,6,6,-28,-3]),(766,![37,9,14,0,-3,-29,0,-12,9,9,9,-40,21]),(2611,![20,3,40,0,-15,-37,0,-13,3,3,-2,-4,16]),(29998,![2,2,-1,0,-1,1,0,2,2,2,-3,-4,0]),(3451,![18,20,-9,0,-9,8,0,21,20,20,-30,-40,-1])]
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
theorem conclusion : AffineWireTree.Solves t4933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4933

namespace W113Vega13.C08.N4934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,84378,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,81988,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,42078,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,78898,0x1010110120100,[.raw 2 0x1dd77df 21 0x32394b36192f012b01290a14140f140d6411013702]⟩,⟨2,0x264a6,0x1012110100100,[.raw 2 0x1dd77df 33 0x193902ac3632334b3102932f0728032601af250a1d0a1546141e0e03f419013702]⟩,⟨2,0x3ba24,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x28c28,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,25329,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021937322f192c022b01290126141e1e0d6411]⟩,⟨2,0x1d1f0,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021937192f012b012632230a1e141b140e6411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4934.length) := [(37537,0,0),(75479,0,1),(76226,0,2),(76098,0,3),(75483,0,4),(76389,0,5),(76777,0,6),(75480,0,7),(75906,0,8),(77567,0,9),(74874,0,10),(76315,0,11),(75876,0,12),(38321,1,1),(75975,1,2),(76047,1,3),(75260,1,4),(76232,1,5),(76120,1,6),(75491,1,7),(76323,1,8),(76364,1,9),(76223,1,10),(75568,1,11),(75929,1,12),(38418,2,2),(75942,2,3),(75385,2,4),(75755,2,5),(75925,2,6),(76206,2,7),(75740,2,8),(75469,2,9),(75758,2,10),(76091,2,11),(75946,2,12),(37885,3,3),(76103,3,4),(75871,3,5),(75849,3,6),(75828,3,7),(75838,3,8),(75899,3,9),(75810,3,10),(75877,3,11),(75912,3,12),(0x1900d,3,40),(0x12d9b9,3,48),(0x11d243,3,51),(0x8a3be,3,55),(38142,4,4),(76004,4,5),(76090,4,6),(76341,4,7),(75919,4,8),(76254,4,9),(75803,4,10),(76506,4,11),(76093,4,12),(0x46964,4,56),(37970,5,5),(75748,5,6),(75667,5,7),(76129,5,8),(75716,5,9),(76305,5,10),(75482,5,11),(75887,5,12),(0x580a1,5,57),(37796,6,6),(75873,6,7),(75943,6,8),(75236,6,9),(76335,6,10),(75544,6,11),(75891,6,12),(0xfdcd9,6,51),(38379,7,7),(75456,7,8),(75615,7,9),(75552,7,10),(76679,7,11),(76006,7,12),(38072,8,8),(76249,8,9),(76130,8,10),(75497,8,11),(75822,8,12),(37332,9,9),(77083,9,10),(74926,9,11),(75877,9,12),(37822,10,10),(75917,10,11),(75862,10,12),(38156,11,11),(75981,11,12),(37949,12,12),(0x9b97da,12,47),(0x5590f,12,51),(0x52851,12,52),(0x5e7d2,14,36),(21021,17,53),(42746,17,54),(99376,18,52),(0x61993,18,53),(0x2431f,19,54),(10330,20,43),(59590,20,54),(37406,21,52),(0x1f7e2,21,56),(0x10b76c,22,52),(0x7286a,22,56),(49849,23,47),(44963,23,52),(0x3c5e8,23,54),(0x46ce4,24,51),(0x1c13b,24,54),(0x1fdf5,24,57),(20695,25,43),(0x3d37f,25,47),(0x4add1,25,49),(0x50e01,25,52),(0x67520,25,55),(0x53700,25,56),(0x82bf3,25,57),(21598,26,56),(57096,27,54),(0x4118f,27,57),(0x3d91d,29,52),(0x19667,29,54),(0xbec1f,29,56),(0x51a3f,29,57),(0x4aed8,30,57),(0x8bf12,31,36),(13590,31,40),(97841,31,51),(75329,31,54),(0x28eb7,32,53),(0x49b1e,32,57),(0x3088c,33,56),(0x32eed5,35,53),(0x135188,35,56),(0x233d4,36,38),(0x5788ce,36,51),(0x210614,36,52),(0x69726a,36,54),(0x5f607c,36,55),(2163,38,40),(0x1b88b,38,53),(0x22b6f,39,55),(0x2f442,39,56),(0x43ca7,39,57),(959,40,43),(3447,41,54),(59726,41,57),(27512,42,57),(10283,43,49),(7378,43,51),(0x56994,44,53),(0xae5e7,44,55),(0xc8dd8,47,47),(0xeae0c,47,49),(0x3d47ba,47,51),(0x79433,47,56),(0x200fa1,47,57),(0x12ff8b,49,51),(0x24414,50,51),(0x37b43,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(811,![8,27,-17,0,-14,16,4,-40,23,24,19,-36,-4]),(240,![34,-3,40,0,-22,-4,8,-15,-11,1,-23,-7,-8]),(48696,![1,-1,-2,0,0,4,-1,1,-2,0,-1,0,-1]),(1224,![38,2,-7,0,10,-10,-19,5,3,-40,26,-14,1])]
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
theorem conclusion : AffineWireTree.Solves t4934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4934

namespace W113Vega13.C08.N4936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x20a5204fd9748fd655f48,0x1000100110200,[.raw 2 0x1fdf5ff 26 0x136020532322f142e2d2c012632231c1f081a1a0e018c037315]⟩,⟨2,0x3d52f06304ab8b4cc7504,0x1000100120100,[.raw 2 0x1fdf7df 35 0x1360203a92f322e03c22c112b012819270126141f01aa1e141a02e80d0dd603079d19]⟩,⟨2,0x6c8f7434a313354f9b804,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x3a49b0e47cc8d1c3bbed8,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x224e4e7c96f81e44840e4,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xd7074555498bfeda6338,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x515413f550e01a80d5154,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x95e90256f2e4dd9a64dc,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013702]⟩,⟨2,0xb69d8b44f64714ca157c,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013702]⟩,⟨2,0x3ca30e712809c23e2b34,0x1101001011012,[.raw 2 0x177dd77 30 0x13202030401af3701e1337d2f322d062b012a281f0a1e3c191e1701fa15]⟩,⟨2,0xfe76f5b7a05b1351bda0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xee32f3ebb568d788989c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x167d1f7e58f589e5de08c,0x10110201110,[.raw 2 0x3dd7f57 23 0x12702193719334b321931192d012b0128642332064b13]⟩,⟨2,0x15b37d372fdb39cfe1758,0x1002101111000,[.raw 2 0x1fdd57f 10 0x138020304012f020b04]⟩,⟨2,0x27b77f8c78d3b96c7779c,0x1001201110000,[.raw 2 0x1f7d5ff 35 0x138021933193202932f01fa2d0b2b012801821f0a1d0a1a0a1801dc1003f40304bf19]⟩,⟨2,0x40b3ae83f7d55a84b16fc,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x4dbc7001581aa4d842e8,0x12110100100,[.raw 2 0x3dd77df 12 0x137012f012c060132020304]⟩,⟨2,0xc7c35ed75e12c1923670,0x12110101100,[.raw 2 0x3dd775f 12 0x137012f012c020308013202]⟩,⟨2,0x436235959d0ace6b62d5c,0x110210000111,[.raw 2 0x35f7fd5 12 0x12f0224020b060138020304]⟩,⟨2,0x740a6db8325333029b8c,0x110210001111,[.raw 2 0x35f7f55 35 0x1933193202932f01fa2d0b2b012801821f0a1d0a1a0a1801dc1003f40304bf19013802]⟩,⟨2,0xa2978d1af35f49681b58,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1830201522399d3c9260,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x786d391093368df6391c,0x1010210100110,[.raw 2 0x1df77d7 10 0x137020104012d020304]⟩,⟨2,0xe3140c469ff14ff0a73c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x2d16d0c6dae5cffe7a0c,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0x1a1146666f3d3e48b67dc,0x112010000111,[.raw 2 0x35f7fd5 10 0x12f020b040138020304]⟩,⟨2,0x1b233ebc9e3f9430a0b0,0x111010001211,[.raw 2 0x3577f75 12 0x12f020b0203060136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4936.length) := [(0x87d32450b5c3160dfeae4,3,40),(0x177317406ee43558dee14,3,41),(0x1df915faeee098098c968,13,13),(0x141e64227dff105ffbb80,13,14),(0x469676e5c38ebedc9354,13,40),(0x9d085ae45c3141a584694,13,50),(0x92d6848838bb22552760,14,50),(0x168511385087ee243dbd8,15,51),(0x2a448f4766f0f4e114ca8,16,16),(0x1526515ee3eaa2439a728,16,43),(0x3cb13ab321d0c5ff2448,19,43),(0x2f2a6e5c0bc0e2bf20e30,20,47),(0x2886f607eed082d6f3eec,21,45),(0x13a203633c65ec79ddb674,21,47),(0x158f277ffd35c9538421a0,22,52),(0x37760e87afe9a51aeba40,23,25),(0x35740764522b085516630,23,47),(0x346c380a0048ef1693770,25,25),(0x160c993ab4b047791ad8,25,29),(0x315037ea9a73098f5dee0,25,31),(0x93f4db4521bee3a9c7864,25,45),(0x42fcdd65f95463938fa08,25,56),(0x27d19fe077d15ca2a5df4,26,52),(0x838d62185329101315d94,26,53),(0x27d053cd4ef43076933c,28,52),(0xad8d4af7f7631f2235650,28,56),(0x2fdeb2f6863f0e1bdf3d0,29,31),(0xf23d6c377c2f24a99fe,29,43),(0xa0dcb903ed69a3bd3b608,30,31),(0x381f6abfa1b8ba9b9574,30,52),(0x34d42e571a317c47650c,31,41),(0xa90c7df39ef72624fac,31,42),(0x8550a8a569a9b6e86aa0,31,43),(0x5ead46c27275637f82304,31,44),(0x172857f7dcc64257bc89c,31,46),(0x7f2053674c13a9706a760,31,47),(0x4ce6ad0678f2f8b7fcb4,32,43),(0x509231c94dbbb5c6308dc,32,45),(0x7e55616d4ef80278f0cf8,32,49),(0x5b9444f45cf293332dd68,32,52),(0x7e522f2d998935b6afc8,32,54),(0x28350c931e3b53bc80ab4,33,44),(0x407b09876e969093f3b7c,33,45),(0x29fb5466961d4589c3e44,33,47),(0xa048c7eb984eef715460c,33,51),(0x28cc99d7a04eb307fd3ee,38,51),(0x183cb875c56b64e7dff98,38,53),(0x3d9e3d83f0801d836bb8,38,54),(0x20ccde7902badfc94f8,40,40),(0x135519ccdb6662460055,40,43),(0x2b6b57bad166cb9c9d1ae,40,47),(0xaf5d01036b366d86f1b2,40,55),(0x6af1c04752f057a9a7f,41,43),(0x7d197a5389a28178e6e8,41,47),(0x22da4788cf0becf6c5630,41,51),(0x2a6d90d1c250edbc66d,42,43),(0x1179e8816d0ff4aaa74ac,42,47),(0x1ef8d7c468e1bd4d02b44,42,52),(0xf688892d723f9e67672,43,43),(0x4cef5f7d996882e41027,43,45),(0x107ab7dcd778f6af9c147,43,48),(0x12083d3316e95e4de0d54,43,50),(0x2b27e5ec0b99490776a1,43,51),(0x1bfbd0ebb93f2079d87d52,44,56),(0x191393d6ede410b6068058,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4936

namespace W113Vega13.C08.N4937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8931d031c6a6fd7d0d2,0x1000100110200,[.raw 2 0x1fdf5ff 32 0x1360237386e2f192e01872c012616202a1f0a1a16190a164c0e02ca03028e19]⟩,⟨2,0x70a7baca0cf6a68e9770,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1350204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x4ece55c673e30bc3c692,0x2010110101100,[.raw 2 0x3dd775f 8 0x137020304013202]⟩,⟨2,0x1df71968a899317b7b96,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020304012e02]⟩,⟨2,0x260c709a7ec936b8f04c,0x1000110120100,[.raw 2 0x1fd77df 10 0x136020704012e020304]⟩,⟨2,0xaa2d06360122fc255756,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1a8922c1e287491877e8,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020304]⟩,⟨2,0x6481a6348ae27da523d8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x95ab7f32819cdc8ab50,0x1101001210001,[.raw 2 0x177ddfd 23 0x193719334b321931192d012b0128642332064b13012702]⟩,⟨2,0x8bafa5a0af7a038bc882,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3797833b6c07fe12928,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x39a22f618792a0c8cf7e,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x4249249d8c6a49b4c968,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xf1ce702508b8b3752b8,0x1110010000211,[.raw 2 0x15f7ff5 16 0x13801370132060135012f012c020608]⟩,⟨2,0x49429fdb27ba3ebca86a,0x110011001211,[.raw 2 0x35f5f75 37 0x13802060402ac3632351933019632323101c82f7d2c022803260a1d0a151e140a1202c51b]⟩,⟨2,0x562ed1bfe2d3c9d6d95c,0x210010001111,[.raw 2 0x3df7f55 13 0x1380201360132012c01250209]⟩,⟨2,0x3b007e31eccdc2729a46,0x110010001211,[.raw 2 0x35f7f75 36 0x138020293364b3519330196324b3101af2f7d2c02280326141d1415141404d80602c51b]⟩,⟨2,0x3cc9adc131b473cf13e6,0x1010210100110,[.raw 2 0x1df77d7 10 0x137020104012d020304]⟩,⟨2,0x8bc3701b639a78ba42,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1beb756e2fa0f8733e36,0x1001010010211,[.raw 2 0x1f77df5 25 0x538053605350a320a2f021f02190418020d0f130133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4937.length) := [(0x3fd4cb01e719e82ce988,3,27),(0x9295fd45934e72412004,3,38),(0xb8979b34b5ebbcb8542e,3,40),(0x676e7f3ef7702c070ffe,3,41),(0x180ac467700f6043a3ec,3,42),(0x54a9e52c9839da9e4848,6,25),(0xb1cc2208c6c1f1aca65c,6,27),(0x9d9ba6743903d85ce3ec,6,29),(0x2ca0bbd231ff0a0767ab4,6,30),(0xed6c23646c85c8e1cade,6,44),(0x2babb3a0166f30ef740,13,43),(0x140e2418478856a0835c,13,55),(0xf948585486e41f33059e,16,54),(0x1c17303fb62a03a214d56,20,47),(0x2144fc86b74ff044af1c,20,51),(0x13452085b5a2f98abfec,20,54),(0x16095fd0022c6873a6870,21,52),(0x29df9bdc19ccbd9b24ac,22,36),(0x18922783a8493fd76933a,22,52),(0x9b1eeb3b553b588aa2fe,22,54),(0x5e1e9f2ed3515ad8c508,23,25),(0x6885e381fb140c0c08e0,23,39),(0xd87f0765d2337c7c4128,23,47),(0x7c513edc1937058fed76,23,51),(0x852f9f17dedc46d019b2,24,53),(0x90cb3d5d1259b5ebc4a0,25,25),(0x50300afc6a1292cff3e4,25,31),(0x2ad9c15b06d8e01ba6562,25,45),(0x4bc419b17ce8c338c44,25,52),(0x4a81ccdd7c5a1f5de2bc,26,53),(0x51c4b937f5e00bc6dacc,29,29),(0x5091f114730605fe68a0,29,44),(0x129233c7ade9b19640248,29,45),(0x1f4a7435159694a81f9cc,29,51),(0x8bd67cac48645610bd1c,29,52),(0x2566fe1ab57025e85bfe4,30,36),(0xe142f1c0964a177e242,30,51),(0x11638a75a02fba5ee9d8,31,31),(0x27795d141a2e561fc8bd4,31,51),(0x78e7c8a065f651353c8a,31,56),(0xa8971a10ea52b9d37e,32,40),(0x15e67c48486b5f643f0ba,32,45),(0x2d63c23d2ae2ce6761c,35,43),(0x15fcec1a25d10b806e3a2,35,55),(0x229b2938ec4eb980ddda,36,42),(0x5221ed922d602723584c,36,43),(0x19729b754942d01fc59f,37,47),(0xe690a55bcb9dd228531,38,51),(0x22d70fecdfa3b9ecc8bc,38,53),(0xaece6f8a923ca6ffcaf7,39,45),(0x1bc0e6e9367419951c1,40,43),(0x341822a4e29e8ad40280,40,47),(0xd34fbb6881e97409754,40,51),(0x1599ce26d39b448f96c8,40,55),(0xad98439d5425a4ac8a4,41,51),(0x919390d671c4764c3aa,41,53),(0x1f2870dc59ec4089d4ba,42,47),(0x734f9ea4e960e8e616,42,51),(0x8691ecea22351f9b6ba,42,53),(0x26c88d04c3c2caff0ad3,43,50),(0x28094a890f54ca24981,43,52),(0x1a5b92102020361c5843,43,56),(0x83be8c054eaaad2cccf,44,44),(0x2ab6d88769fb7843f843c,44,53),(0x43577ffa2836a7e71fb5,47,52),(0x447d00e3ed71748e3775a,48,53),(0x257c2d43a1be1ebce47e9,50,53),(0x15bd18161faffaa515aa2,50,56),(0x3f07571ac4f5578b50a0,51,55),(0x14ec1c6a49dc48c0dcf26,52,52),(0x90f42865e49a0a354c5a,55,55),(0x1c9d4b29cb6c94028e54c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4937

namespace W113Vega13.C08.N4942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12e4582648ad3c93a09ac,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x1e1c3f60d8aca28bc0ef8,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x808a2b3f5d91c72950a8c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x58dc830dc7a6ed9bc33d0,0x1210110101100,[.raw 2 0x1dd775f 10 0x133020c020706013802]⟩,⟨2,0x6aeb7198e357d0b1538d6,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xa5fa3f928df91123f0ff4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x138020133020c020706]⟩,⟨2,0x15bbc6391eeddb3200a42,0x102001010011,[.raw 2 0x37fddf5 34 0x1380202de3501af3301c83102de2f162808260a210a1501dc14460e02ac06079d17]⟩,⟨2,0x475408411165e5e131f74,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x1bfa7b05c3964f7bf9900,0x101001010021,[.raw 2 0x377ddfd 8 0x138020127020c04]⟩,⟨2,0x59b5501a990985216f226,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x748171ec7b1ea48dd4fd8,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013802]⟩,⟨2,0x148ce63be24ccbbaefa56,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8ede60d1c55de528ae04e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13502193819361930192f012b01260a1e0a1b0a15140e6415]⟩,⟨2,0xc8d67a3740d8773ba902a,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x135024b3801af364b337d2f322c022b072a0729032802de23321e1e1903a919]⟩,⟨2,0x507cd16af1a279f0a5462,0x100101110200,[.raw 2 0x37dd5ff 18 0x1380137013302070801360135012f020c08]⟩,⟨2,0x3fec3e60125269a306f4,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x899e9769b7f512e58048e,0x1001011111002,[.raw 2 0x1f7557f 23 0x193a1931012b012832233206320d01330132012f022408]⟩,⟨2,0x6b76d6c9e7b024710e0,0x111010001211,[.raw 2 0x3577f75 32 0x6e3901c3366e33553001c32f0126161f0a1b201a0c18160f220e02e819013702]⟩,⟨2,0x10170cae4aaf40e83fa7c8,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f022408193a1931012b012832233206320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4942.length) := [(0xc2710ce8280e80e661ce4,3,41),(0x5f5c9ff69fc43901a8d04,12,43),(0x11fc7f6323043ff1eeb436,13,57),(0x7ed5eeec5781b307883b0,14,14),(0x64c713526fb716bf4395c,14,31),(0xfe1ab3f72014dc365c894,14,57),(0x36ee5d1d57e2f39971c8e0,15,36),(0x48dcdb3506161cdccb890,16,36),(0x1ce26465bdfa78ab5bf7c,16,53),(0x890b8b19148ba96ef032,17,53),(0x3c9316c729604a3bab308,20,20),(0x13ff6ab24fc2ba5548bf0,20,47),(0x21ebd471944da382b01c64,20,51),(0x1b9b76afd3b2793be5ee68,20,54),(0x112a9d8c3d8a96d520b70c,20,55),(0x545d5f20d0ad3901f6ff6,20,58),(0x3552287d0341e1c33f5e0,21,47),(0x13cde0ef7206195c9f19ca,21,49),(0x9dc29626db2dc6a54037a,21,52),(0x281cc6b351040f8083bd2,22,52),(0x23aa8cfa867b1c7319f4ba,22,58),(0x4d5a06ff06d909ead0a8,23,25),(0x128b7965adbfbbe17812b6,23,39),(0x464e37e91d5e30e924883a,24,51),(0x8f628a1ef55a45f323b1c,25,25),(0x26be29fc69348df5e67e,25,40),(0xb20b7f051fdb01df397c4,25,49),(0x9ae4954b1e41597da9e34,25,52),(0xa7be78eac14610d1376a,25,58),(0xcd51c21cc5c71236e5ffa,26,51),(0x1a7688afe0cab42f596138,26,53),(0xc5afc1cc942d4e557b728,27,51),(0xbab2142459bb9e91c2840,28,58),(0x2cf3ddbffb29ef79e6b6c,29,29),(0x487d5c7d45645a1174988e,29,45),(0x3e016e29d07ce6021080e4,29,47),(0x7ab85880efce899256b62,29,54),(0x375199f3aa1be281a39216,29,55),(0x10c93fc4ea6f3b73c28d00,30,51),(0xbc12c6fa8ccd4d419a622,30,54),(0x89d940027f9899c300eb8,31,31),(0x9888f4b21605d9977107a,31,51),(0x34674b897b37ab1ef9514,31,52),(0xdcf66c71d270612a6b03c,31,56),(0x58aa9e01a5ee8377842434,33,51),(0x7e1cbec76bbc17fed401c,35,40),(0x63362b64d47c71ff560e0,36,38),(0xc876424809b518e6d2dc,36,42),(0x34bdbe9300cc20d330c8,38,40),(0x2bc105eb01e077f9f614,38,51),(0x113b4a83c85120c21a425,38,53),(0x1084b07b84fed2d2fc94c,38,56),(0x1b32ee9ac136aa6cf8a4e,39,40),(0xe10d61def726cfa662b24,39,45),(0x4f0dcff51a3e066038c6,40,43),(0x16a466687ea269288512e,40,56),(0x4ff63e414da4278193156,41,51),(0x13ef226663af597a53cb0,41,54),(0x50ef13caeb03a8affcdfe,42,47),(0x3556e931a0e4336f7ced8,42,51),(0x2f95702944073525c31aa,42,52),(0x4835db4d17b893eb168a,42,53),(0x1e9f64cd9d11926be3859,42,55),(0x3e847a6fa96b6fa2755fc,43,52),(0xbc3f9788ec365380583a,43,54),(0xa6efd13189373595c8a8,43,57),(0x156a45463236c8dc5c36c2,44,55),(0x5489bc74913795ae7fb9b9,44,58),(0x1e3c879d5b55d6872da54e,46,58),(0x2eb581a9940f3cc8588a6,55,55),(0x5fa0f557bf6ec8e0f02ea2,55,56),(0x16926fa4b8a5cffbf719e9,57,57),(0x17f23cdfcef67b8f3f02e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4942

namespace W113Vega13.C08.N4945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1c2916dd624090e892b3a0,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13502193819361930192f012b01260a1e0a1b0a15140e6415]⟩,⟨2,0x5904d27e16eb1d08fc42090,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x338409b50f829ef1992ba98,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x1350201f53a3238038b36322f022b072a0729022601fa23321e1e1c1e1a621904ba1b]⟩,⟨2,0x2898320c67e5ea990ee04f0,0x1002100110100,[.raw 2 0x1fdf5df 30 0x413c018c3a4637018c32412f032b021d3a1802151e14021101d717013602]⟩,⟨2,0x5a61d3c11049ecd2cc6eeb0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x1a3fbd5b1ad316dde2d6d80,0x102001010011,[.raw 2 0x37fddf5 33 0x138021e3c23375f354133463101822f0828042602210c1f0e1650141a0e02ed1b]⟩,⟨2,0x2fcf252eaa9b4ff1d18ad8,0x201001010011,[.raw 2 0x3f7ddf5 10 0x138020133020c020706]⟩,⟨2,0x427337513545d74b755c7dc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x35cb119c18212552cb6380,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x1bd62fa17a70f39fe60a0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x488d1fe5a64890d5fd9d34,0x110101200100,[.raw 2 0x35ddfdf 33 0x13a02060402de3919361934022b0c2802c5273223641a018c1914180a1605a317]⟩,⟨2,0x169d0a6ac617d686068dc84,0x1001200110001,[.raw 2 0x1f7f5fd 40 0x4bf3c04a63a02f73901c83103a92f322d132b062a0129072804d824018c1902de0c05bc1b013b02]⟩,⟨2,0x158814c9052b7e41ad0ec4,0x1001101211000,[.raw 2 0x1f5dd7f 29 0x13c02553a32360f340f300f2f042b1e230e1e081a14191410140e6419]⟩,⟨2,0x139b51a8f7e398478f341cc,0x1002101111000,[.raw 2 0x1fdd57f 25 0x13c02193a3238193619304b2f012b01280a181410140e6415]⟩,⟨2,0xd8ee79ed3f386212b9466c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x11ca9a33b388eaf0056b244,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x61dad11486fa87206138f48,0x110210000111,[.raw 2 0x35f7fd5 23 0x143a1434142f142d012b081f021b0a10080d2d13013c02]⟩,⟨2,0x5d18b7ef5825c63b2d5c84,0x112010000111,[.raw 2 0x35f7fd5 25 0x193a3238193619304b2f012b01280a181410140e6415013c02]⟩,⟨2,0x207be2ea0b4b0eef1ba6440,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x76e03d0695e2b02d9283d0,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0xdef9b2f7192fb56186abb8,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939192f012b012932221e190a180a1064110133020604]⟩,⟨2,0x13650090c983b64d2c4188,0x1001211010011,[.raw 2 0x1f75df5 29 0x463c0f375a343c2f3c2d012b28240a1f021d04190217280d6419013302]⟩,⟨2,0xd8619b1c58cefbda6d2e10,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193a32321931012b012832233206320f]⟩,⟨2,0x33545f1d8d167dbe19d924,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f022408013c020704]⟩,⟨2,0x1220cba678e444fe2377d7c,0x1001000110201,[.raw 2 0x1f7f5fd 29 0x2d3c373a233914382d372331192f042b462308180c16160e6419013b02]⟩,⟨2,0x13943829511b229e2f601c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1cef58f331de81f0f7794,0x1010110101102,[.raw 2 0x1dd775f 19 0x19341933192f012b0128320c3206190f013802]⟩,⟨2,0xc2dfe14ff74d0b30a78b64,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1b53f95fa9cd932ff336fc4,0x1200110001,[.raw 2 0x3f7f5fd 21 0x193c193a19381934192f012b0128190f013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4945.length) := [(0x1ab93f5efd268de7c54db4,10,40),(0x24ad1c55911255ae9e38c0,13,13),(0x67d2e1f2559efbc390689e0,13,14),(0x732f036a1b0fafbf8b91598,13,31),(0x716b2c6884abf55dc27f78,13,40),(0x74cf4a67ce68f28906047a4,13,57),(0x5a63e23c07053cc75f0c48,14,16),(0x2e530f9e84ba102c9eea7b0,14,57),(0x412c54707786fdf155b93c8,16,16),(0x6efd5d4191b3503f5f488c,16,43),(0x1572d234d18490bc188e450,17,53),(0x42b7311e4c85b8495eee90,17,57),(0x31e23cd409d249d0be8e024,17,60),(0x472830752b6d9e19268a738,18,53),(0x998375e3e046af5cd587bc,18,60),(0x1a3d212ae3d7aeb99adb90,19,43),(0xd22869d0c516779b08adf8,19,56),(0x1d69506868989502f3c6900,20,22),(0x636fbb075681d15d94254,20,40),(0x4d14ca2f5e090bfab6c7cc,21,47),(0x2f99348fd71e8f33b83f25c,21,49),(0x1bac8eb45bb7ba862505cd8,22,22),(0x830b51a44745e74982888,23,25),(0x71ade8f7d3132dedb7e6744,23,47),(0x3775709db869417daab37e,24,43),(0x1bac8eb45bb7ba862505cd8,25,29),(0x2d389b5f19908a4f525c0e,26,43),(0x295eba34c678e05d1ac464,26,53),(0x61b041bca51f40fced56cc,27,43),(0xe8fdc3444ccf28fdc2d818c,28,60),(0x4d9aca663d2f84c01656eec,29,56),(0x926550609fcc5a439a74e08,30,31),(0x21361a7aaead78efa22da84,30,58),(0x187b11f0b48d0c947f9be4,31,41),(0x8786d218a0695b2be5536a,31,43),(0xdfc8a80b8601f622b91c64,31,47),(0x20154cf57fce8d9f77d22ac,31,54),(0x73d5453b46993b1575959b0,32,45),(0x43774b36fb1e6954b409c4,33,56),(0x5bd0ac8bf5035f53dad88ac,33,57),(0xda638148c7abcb26191c120,33,58),(0x358d22577266909fff9e8,36,41),(0x10b5bd3a4b2ce1f3e605298,38,53),(0x65ef7cba491a2d3a9b1908,38,57),(0x1a752f465356c5145907c9c,38,58),(0x1e82300dba3d427df5ebf88,38,60),(0x48ea4211aa829c192df0,40,40),(0x16f5ab281fc39df20b52dc,40,43),(0x136c4907abd21c0d192c674,40,47),(0x10174fc944aeaa2f472ba1,41,43),(0x12087fa2f50f135d845a1aa,41,51),(0x3336cd949965c0a4329f8,41,58),(0xb4b891b2c803c846c6c73a,41,60),(0xca423a34877a3cf4982c5,42,43),(0x2b8907ba29134976fe5cd3e,42,47),(0x1ba0620d51b3be35101b4ca,42,52),(0x147e7c4f0d6b0692107f150,42,56),(0x9abd8101b15ecfcbd24ba6,42,58),(0xd5c8b5ea23261c02b56fc0,42,60),(0x9d9f665bcc16db59e260e,43,43),(0x95adf42ad494bbc1c4ac81,43,48),(0x2198dfbaa4ee8176657ef55,43,57),(0x55121de068489024810c930,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4945

namespace W113Vega13.C08.N4946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x14dd2026943ef87e3061,0x110100200100,[.raw 2 0x35dffdf 21 0x13a02193901260a210a1e20190a170a163c035011]⟩,⟨2,0xed7f70f3be5c99a7a7c,0x110101201100,[.raw 2 0x35ddf5f 23 0x133020604193c1939012b012932221e190a180a146411]⟩,⟨2,0xad715c006ff2700c500,0x1210110100100,[.raw 2 0x1dd77df 28 0x323c7d3a193719356434042801260a18140e1e0d0196150138020304]⟩,⟨2,0x15b28c5af9368989b58a,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013802]⟩,⟨2,0x3bc075a2506263ac722,0x1012110100100,[.raw 2 0x1dd77df 12 0x135012f0125060138020304]⟩,⟨2,0xda35d4864caa1b0d200,0x102001010011,[.raw 2 0x37fddf5 36 0x13802193702c53501af3301c83102de2f162808260a210a1601dc14460e02ac06079d19]⟩,⟨2,0x33eb6227d36af66b2ae6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x5423febc3e0f54c6ac3,0x110101200100,[.raw 2 0x35ddfdf 33 0x13a02060402de3919361934022b0c2802c5273223641a018c1914180a1605a317]⟩,⟨2,0x2fd023910ad38dfd60ae,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5921e2c11fd20be1714,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x1edbcf489135eca731c,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x16b2ef4636151ef19ec,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x686064bf9b071a52d7e,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x135024b3c018c3a323801be36192c032a0329022632231e1e1e1c56191e1602d41b]⟩,⟨2,0x254342318156e15cc14c,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380235012f012508013602]⟩,⟨2,0x573d2d1fea788f238e7,0x1000100111200,[.raw 2 0x1fdf57f 27 0x13502193c19381936192f012b01260a1e0a1b0a150a110a0e6417]⟩,⟨2,0x2e3f782c62dcd11833a,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x54342eef70cd32b37d8,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x252ff326697cf924010,0x110010000211,[.raw 2 0x35f7ff5 12 0x13c0201350131012e020608]⟩,⟨2,0x144e3a76687c3ca164ac,0x110010001211,[.raw 2 0x35f7f75 12 0x13c02030401370131012e06]⟩,⟨2,0x316b8aca59b4268d777,0x1000101111200,[.raw 2 0x1fdd57f 36 0x13502060407e83c4b3a03f4394b3806d22f03a92c0e2a032917265a1b1e1a3c160ca719]⟩,⟨2,0x1fad1449a7b207dc34e,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x64bae1de5b8d42a4564,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x118eae79da9f2fc646e0,0x110011000211,[.raw 2 0x35f5ff5 12 0x13c02060401350131012e06]⟩,⟨2,0x1263430cee47c8e88e2e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x1ad0c510c45b3161532,0x1100100110002,[.raw 2 0x17df5ff 19 0x193a19341932012b0128190b012f0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4946.length) := [(0x1fe4089a50d7b018fa4,3,38),(0x248d57612ac9f0a31340,3,40),(0x690276b48d5817148f0,12,43),(0x20bb1712d21c1c36a8ca,14,54),(0x661d7e315db1bbb07c2,14,60),(0x1fdbae1c52e719e2a11c,16,53),(0x230121efbef17ed66a14,19,36),(0x60497c4e6c0d7993e038,19,53),(0x278a65755ed89530ddc,20,20),(0xe04dd556ff4a5880b40,20,29),(0x776973d170d8aa7d51c6,20,47),(0xa743e9ac870ef2d03d2e,20,51),(0x2310f589f50adbf4ed02,21,47),(0x3605cc44fb5a8e7a65c6,21,52),(0x38377d22f3cefd4d0a42,21,54),(0x960e05c9fec61a96944a,22,52),(0x39d6094efbaf31273fdc,23,25),(0x6392ed1fd8e36a7b0d20,23,39),(0x502a123429fcd15d6106,23,47),(0x2d684add62a4d3633d1c,23,51),(0xef2484594bd7e36a6adc,24,53),(0x1bf7b14b54185b9a6dc,25,25),(0x9350c3fdc72b2e6f18c,25,45),(0xede4f3cdf9c6b5f3d4e,25,47),(0x2fc9157e98b9bcfa40ce,25,49),(0x8a0566ab16f7138ce610,26,36),(0x99f29854e72d5e03dd0,27,51),(0x1158cdffb9dd24394070,27,55),(0x45779f0006bfb796b0ac,28,55),(0x6bd16001f13182a3b1c,29,29),(0x4caf9cae6eeadddc110c,29,44),(0x390054e1551ab1f3afa8,29,45),(0x11d1b68291c93bfda70fc,30,36),(0x8efe682163a0f69d08c,30,55),(0x72ddda704e8166c56634,31,51),(0x50f23ed76c47f79dd64,31,54),(0x20f0a95d0ebfcc6c0f04,32,36),(0x2a994672f56e391e0b8,32,40),(0x270793933922a49095de,32,45),(0x3cb9d654cad968531f0,32,58),(0x550e4c69168ed6c435f8,33,51),(0xcdcbaca8a752f0a4cb6,36,42),(0x15c30da4b116b4cfa3ee,36,43),(0x7e6cc8ab038447bf50d,38,51),(0x9d564b042f539fccc67,38,53),(0xc0ba6e8837a22f438098,39,45),(0x4e3200ce3f660cced2,40,40),(0x82b199f5c225a9d6a3,40,43),(0xee57c27887374b0f3c1,40,47),(0x4bdf4d8f903795e1c25,40,54),(0x22c6a4e62b9a1ad3127,40,55),(0x4ef0b55dc2857413b73,41,53),(0xbe377f0aafcf9ec0fb5,42,47),(0x7e6cc8ab038447bf50d,42,51),(0x72c704a3b49822198b,42,53),(0x9f4b8bf7763b1ff5eee,42,55),(0x2ada36bfb112ff11288,43,45),(0x216f61915165914d258,43,50),(0x58542d3770c4b9e9c5,43,54),(0xdcb0a070aa503254553,43,57),(0x9fb3786f47a15da7d47,43,58),(0x12e8eb28ed596a2b375,43,59),(0x7f90c1fc02d9b389a5e,43,60),(0x31f723f1cb8f5257490,48,55),(0x1046fb75795273153851,55,58),(0x83ec1719a8e87dfc72e,57,57),(0x33ae024db3605a1d3e87,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4946

namespace W113Vega13.C08.N4947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x31dea9d519d43f3c949c080,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xfa81302b527fddeef6754a,0x201001010011,[.raw 2 0x3f7ddf5 10 0x138020133020c020706]⟩,⟨2,0x773858fb652f5de3f3096,0x101001010021,[.raw 2 0x377ddfd 8 0x138020127020c04]⟩,⟨2,0x101b6807a529e6d3ba5d67c,0x102001010011,[.raw 2 0x37fddf5 37 0x1380201af3701af3501af3301c83102de2f162808260a210a1601dc14460e02ac03079d19]⟩,⟨2,0x13a0e5a0f002cf7d447da00,0x1000200111100,[.raw 2 0x1fff55f 25 0x13502053823361e34232f1e2d0129232514240a1f0c1d5f15]⟩,⟨2,0x3f9caaa7f61bb80a3afdf6,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x1350201f53a3238038b36322f022b072a0729022601fa23321e1e1c1e1a621904ba1b]⟩,⟨2,0x1e5a2419ea5631ce311ac84,0x1002100110100,[.raw 2 0x1fdf5df 25 0xa3b0f3a053914370a320a2f041d0a18041402112815013602]⟩,⟨2,0x1f1d9d54946f89eb72e0e6a,0x200100110100,[.raw 2 0x3fdf5df 17 0x193a19381934012b0126190b0136020c04]⟩,⟨2,0x8ceb40b729606a24ba87ee,0x1001010111002,[.raw 2 0x1f7757f 23 0x193b19361934012b0126190b01330132012f022402060a]⟩,⟨2,0xdbab67f76892d20da0ab1a,0x1210110100100,[.raw 2 0x1dd77df 12 0x13a020c0207060138020304]⟩,⟨2,0x485d03ec663d2ebc957bb6,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xd841fad5b1898762507a70,0x110100200100,[.raw 2 0x35dffdf 21 0x13a02193901260a210a1e20190a170a163c035011]⟩,⟨2,0x49037d984aa1f3f1111528,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013802]⟩,⟨2,0x9a1f01468fa32728f0ae78,0x100100110200,[.raw 2 0x37df5ff 21 0x193a19381934012b0126190b012f020c0206020308]⟩,⟨2,0x66b826e412945805d2421c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x13acb205b62dd439f0c69ee,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0xd235931317797c1ca36ff6,0x1001000111002,[.raw 2 0x1f7f57f 27 0x13b020304143a19371434022b012a1c1f0a1e141b0210120d7815]⟩,⟨2,0x1c31d55654109b1837344ea,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x14ab1bfcbe4995153e67dea,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13b02060419363230192f012b0129141e0a1414106411]⟩,⟨2,0x7fead912a9224c9db89e88,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x1aa05f1509e2e3ff47f24e0,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1446c78b68a425bb4a3ae4,0x110110200110,[.raw 2 0x35d7fd7 29 0x323a19381934192f012b0129141e0a180a100a0d4b15013b0206020306]⟩,⟨2,0x9d06f559c352acbf97c870,0x111011200011,[.raw 2 0x3575ff5 35 0x1f53a3238038b36322f022b072a0729022601fa23321e1e1c1e1a621904ba1b013502]⟩,⟨2,0xf756ccc0280236be79741c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x40de8d18443734e9d8fc3a,0x1000101210100,[.raw 2 0x1fddddf 8 0x137020136022204]⟩,⟨2,0x1e4490aa8ee0d2ffa46e58,0x111010200011,[.raw 2 0x3577ff5 29 0x193b4b3a19386436192f012b0129322214190a18141064170137020304]⟩,⟨2,0x1f70c7f8a11b052ec0f0676,0x110110001112,[.raw 2 0x35d7f57 30 0x32391933282f0f2d032b012819272e1f0e1b0a18241001a517013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4947.length) := [(0x1d860444af468196e30fb30,3,40),(0x45460b9e98e82e73ff241a,10,40),(0x2874c8670717852ae852624,12,43),(0x21f13ebbead71690c1757a0,13,14),(0x4da06795de72f819f8fcfc,13,40),(0x19502201037f6c98c72d8e4,14,14),(0x5c731921d1057b5761cb560,15,53),(0x1c9fc3214ae26463a703c54,16,16),(0x94d9629e37e6a7e2d0d2d0,16,32),(0x3049cce782cbca0224f7a36,16,57),(0x8b2d1fae5d3fc31f7023ca,18,53),(0x2036d00f4a53cda774bacf8,20,20),(0x8f9be68142fb47e11cd43c,20,23),(0xb90f1934a03b7239a4d3d0,20,49),(0x1628b7b4020d1e9e6ed0d6,21,49),(0x6ea3293f20bfe697f9bb80,23,24),(0x2fe7a33767832404bd158c,23,44),(0x49414ff31e5eca43cba68b4,23,47),(0x163a9c9f2abd2faccacfca4,23,49),(0x7a92f27e1b23ab82264536,23,59),(0x336beef7815df72431241d8,24,55),(0x3fce6616af922038e46a392,24,59),(0x30855f9a826ecd2c4d09014,25,25),(0x4e13622da93a7afde3cfb8,25,40),(0x1a4a94c310d70f3095f4b5e,25,44),(0xd436add36548eab61a44f2,25,59),(0x1333f09337130fe4a4a0f2a,26,55),(0x115727493bfd7f96ec5194,27,29),(0x1552c2ee7e70af3130acf80,27,47),(0x163d796d03793e4e56929a2,28,45),(0x3dd00c3435f482d7107d4a0,28,55),(0xc9b34828476423b940f198,29,29),(0x19527696c5aa8d8c1d570ec,29,31),(0x56952c7886846d6765e26,29,42),(0x4116192975cbc1f3c484b52,29,45),(0x144c46f489bb30a56cdd4a,30,38),(0x460715de4723403da1351fe,30,58),(0x1b3f8fb15183c0d2df81f7c,31,31),(0x7c0783ef93a809e69e37c32,32,45),(0x860ec725fd19c12e4506fe,33,51),(0x113d7ade82c1fe8b8d240a,36,38),(0xb1e435dfe3c3b7605c793c,36,43),(0xd508a1532eb263c96c753,38,40),(0x2a5b503108b38d1cf201e,38,51),(0x104ea42715fda497bda88c7,38,52),(0x2fe0d665484ed9f1df8a55,38,54),(0x6b33f330de7db21b9f52a3,39,40),(0xa1e3e7de86f2c9d2f6c97,40,43),(0xb2fb54ff6ed42ee8cbc2cd,40,47),(0x9ba309f22a0eec2cd70546,40,53),(0x3b23cb68bc55bf131ee840,41,51),(0x17ccd6baa5fb3a5f5c89d20,41,54),(0xec9647447f7551acd09d2b,41,55),(0xe4f4215921a53657ee3286,41,56),(0x15206a22f3affa2384eb778,41,58),(0xa6b4410cf8d44fd8085225,41,59),(0x1624152cddaac3a6aec9181,42,47),(0x4c15667574a1d24762452c,42,52),(0x212a7ec31f3645609259090,42,53),(0x52de4791e48bc99e7ad883,42,55),(0x9f3e4642d9f95f85c895,42,56),(0x183ac5e760e85a7dbea93f,43,53),(0xfd1b091c3d0e962055fcd6,43,57),(0x69e34600c95e3500b4d8a9,43,58),(0x556774652e42b1d1facfa69,48,55)]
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
theorem conclusion : AffineWireTree.Solves t4947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4947

namespace W113Vega13.C08.N4948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,94573,0x1210110101100,[.raw 2 0x1dd775f 10 0x133020c020706013802]⟩,⟨2,0x1d694,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013802]⟩,⟨2,0x35f65,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x487d2,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,44019,0x1000200111100,[.raw 2 0x1fff55f 25 0x13502053823361e34232f1e2d0129232514240a1f0c1d5f15]⟩,⟨2,0x24c1b,0x1012110100100,[.raw 2 0x1dd77df 14 0x135012f01250601380136013506]⟩,⟨2,66943,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1935012b012a1907013602]⟩,⟨2,5499,0x1010110100102,[.raw 2 0x1dd77df 25 0x193919341933192f022b012a0128640c321101380136013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4948.length) := [(18552,0,0),(36025,0,1),(35726,0,2),(36855,0,3),(36985,0,4),(36890,0,5),(36736,0,6),(36373,0,7),(37051,0,8),(36956,0,9),(36889,0,10),(36427,0,11),(36682,0,12),(18889,1,1),(36661,1,2),(36818,1,3),(35432,1,4),(37067,1,5),(36675,1,6),(36048,1,7),(37450,1,8),(37295,1,9),(37214,1,10),(35932,1,11),(36685,1,12),(18854,2,2),(36767,2,3),(36145,2,4),(36416,2,5),(36856,2,6),(37635,2,7),(36083,2,8),(36122,2,9),(36233,2,10),(37685,2,11),(36894,2,12),(18225,3,3),(36808,3,4),(36504,3,5),(36552,3,6),(36566,3,7),(36482,3,8),(36567,3,9),(36586,3,10),(36538,3,11),(36519,3,12),(0x417f6b,3,34),(0x10f298,3,39),(0x2cb68,3,52),(18643,4,4),(36589,4,5),(36877,4,6),(37218,4,7),(36414,4,8),(36423,4,9),(36494,4,10),(37338,4,11),(36769,4,12),(18426,5,5),(36468,5,6),(36051,5,7),(37020,5,8),(36953,5,9),(36879,5,10),(35947,5,11),(36558,5,12),(0x77085,5,57),(18270,6,6),(36673,6,7),(36419,6,8),(36456,6,9),(36485,6,10),(36671,6,11),(36584,6,12),(18869,7,7),(35525,7,8),(35700,7,9),(35862,7,10),(37830,7,11),(36715,7,12),(18699,8,8),(37314,8,9),(37170,8,10),(35406,8,11),(36448,8,12),(0x3a46d0,8,53),(18621,9,9),(37123,9,10),(35595,9,11),(36495,9,12),(18513,10,10),(35774,10,11),(36503,10,12),(18991,11,11),(36707,11,12),(18310,12,12),(0x3c238b,12,47),(18045,13,43),(0x5f1f1,13,51),(0x27db2,14,56),(73795,15,53),(20005,17,43),(0x2577d,17,57),(0x1de07,18,52),(3264,19,43),(10498,19,53),(267,20,43),(91420,20,45),(0x7da5f,20,49),(0x1e496,20,57),(12678,21,43),(0x7c49b,21,49),(0xa9a24,21,52),(0x4d238,21,57),(0x1aa71,22,49),(0x1ea24,22,54),(83493,23,51),(61631,23,54),(0x6ec94,24,51),(26881,25,43),(0x3a1da,25,49),(0x2f4e0,27,54),(0x34e7b,27,57),(0x30de7,28,57),(0x54fdd,29,45),(52310,29,49),(0x4618b,29,51),(0x3a0af,29,56),(0x66a11,29,57),(92159,30,54),(35743,31,40),(0x69973,31,51),(0x43f0a,31,52),(52328,31,54),(79060,31,56),(0x31a24,32,52),(8509,33,36),(0x8ea52,34,53),(0x1c4af8,35,36),(0x19f64f,35,49),(0x285fc,36,39),(0x4a89c1,36,47),(0x17f097,36,48),(0x3a3dba,36,51),(0x1dcc70,36,52),(0x66174,36,53),(9495,37,43),(78524,37,57),(1789,38,40),(0x4a944,39,45),(1432,40,43),(7183,40,49),(8846,40,52),(0x18d4c,40,53),(16792,40,56),(4280,40,57),(823,41,43),(2768,41,54),(42124,42,53),(28614,42,57),(0x87aca,45,46),(0x7ac1c,45,47),(0xbf476,45,53),(0x68a7f,45,56),(0x2606c,46,49),(0xe7873,47,47),(0x2735da,47,51),(0x1e6ae8,48,53),(0x12e9fe,50,52),(12731,51,52),(0xf2ded,51,55),(0xe58fc,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(820,![10,23,-26,0,-14,16,-4,-36,31,27,22,-40,-4]),(0x2415a,![2,0,4,0,-2,-1,1,-2,-1,0,0,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t4948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4948

namespace W113Vega13.C08.N4954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x875f543804121ac83c9990,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x5540ce6bec3289cbb55952,0x12110101100,[.raw 2 0x3dd775f 10 0x138012f012c06013202]⟩,⟨2,0x43813de307a3ea648afccd2,0x1010210101100,[.raw 2 0x1df775f 27 0x13802053c0a3b0f3905370f34142d021e0a1d041b021902133217]⟩,⟨2,0x11d398be12a2e2b20eedcda,0x1101000020011,[.raw 2 0x177fff5 36 0x13b0203c23c03f43a7d3701fa2f092b0828642710267820461f01961d1419461706d21b]⟩,⟨2,0x2af4ac21fa49bd185a83016,0x1201000010011,[.raw 2 0x1f7fdf5 12 0x13b02013701360133020708]⟩,⟨2,0x358e8b8095e7ebd3eff3a32,0x1101000010021,[.raw 2 0x177fdfd 10 0x13b0201370136012706]⟩,⟨2,0x34eeb94e5c9a7635ea28434,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x33a89dc3f49a5f4c7a12eb0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x6fe7b70b7bebfef30e742c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x14bb50cbb35b640fd582f34,0x1012110100100,[.raw 2 0x1dd77df 10 0x135012f012506013902]⟩,⟨2,0x974d7cb5205738535fd78b0,0x100100111200,[.raw 2 0x37df57f 14 0x130020138013701360132012f0a]⟩,⟨2,0xcba58e8d35358290c86d00,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2167139fdb012ccd570b98c,0x1010110100102,[.raw 2 0x1dd77df 11 0x1938012b012a1907013902]⟩,⟨2,0x524333797ab5cf1b152bc6a,0x1001010111002,[.raw 2 0x1f7757f 20 0x13d01390138060137013601330132012f02240c]⟩,⟨2,0x3aac55a79a1359bed3af35c,0x110101001112,[.raw 2 0x35ddf57 20 0x13901380137013601330132012f022410013d02]⟩,⟨2,0xd89e641dafafb159e5cac8,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0xb49ce63258228ad2418f2e,0x1000200111100,[.raw 2 0x1fff55f 29 0x13502053b2d3623342d2f282d01292d251e240c1f021e101d02197819]⟩,⟨2,0x73ab0c900ff620cc0423110,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x1350201fa364b337d2f4b2d322c022b072a0a2903f423321e1e1903f417]⟩,⟨2,0x651a5ad98056e5ece2d3a,0x1000102110100,[.raw 2 0x1fdf5df 6 0x13702013602]⟩,⟨2,0x3007d6469f3a013871106fc,0x1002100110100,[.raw 2 0x1fdf5df 17 0x13b01370235022f012c0125020d013602]⟩,⟨2,0x1b7323eb3262b27aa34f08,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13b01370133020708013602]⟩,⟨2,0x49a375554e5d5bf289dcb0,0x100101111200,[.raw 2 0x37dd57f 37 0x193c01963901af37193432337d30322d01280426019623281f141e02c51901380132012f06]⟩,⟨2,0x1255d08fda86a944a456c50,0x110101000112,[.raw 2 0x35ddfd7 20 0x137013601330132012f02240c013d0139013806]⟩,⟨2,0x5697bf8f0f73dd8bbe342a,0x1001011210001,[.raw 2 0x1f75dfd 35 0x13d0137013606373b143a14390a370f345f332d2702210a1e0a1d0415021402136e1b]⟩,⟨2,0x2ddfe62eb6f1e742631321a,0x110100201110,[.raw 2 0x35dff57 35 0x373b143a14390a370f345f332d2702210a1e0a1d0415021402136e1b013d0137013606]⟩,⟨2,0x2f4d4d5c39d5e256d49d3ee,0x110100000112,[.raw 2 0x35dffd7 27 0x1330132012f022408193d193a1939193719361931012b01283211]⟩,⟨2,0x218d34dbeaef9a9e18b2bb6,0x111010001211,[.raw 2 0x3577f75 25 0x53b05390a360a330a2f021f021a0218020f020e1415013702]⟩,⟨2,0x58218fed9ddefc74e2baa,0x2111010001011,[.raw 2 0x3577f75 10 0x13b0138013606013702]⟩,⟨2,0xb88c40f588228450941d80,0x1012010101110,[.raw 2 0x1df7757 14 0x13b013a0138012f012c0a012d02]⟩,⟨2,0x8611758bcee32c97dfb38,0x102101010001,[.raw 2 0x37dddfd 14 0x12d02013b013a0138012f012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4954.length) := [(0x44edc71be82a790ba35529e,13,54),(0x46f3d0d934a75a41a6730c,13,58),(0x19cf0c89af8a4af7ff6324,14,14),(0x1d69fb30b95caf200a57844,14,31),(0x9accbeda95f6aa13eb76c96,14,54),(0x10958dcabaa9375225acbf46,14,58),(0x11262bf4080a3ce904349994,14,59),(0x1b618ec27e8ad4e1a5a0d74,15,57),(0xfeeefd9ead5c9d64ec2e102,15,59),(0xde6a9bea25772c5fe7cfb4,16,57),(0xfaf808ee664c765cb6107da,16,58),(0x4224548bb93b8911316ca8c,17,53),(0x60af60ce7d36b4968206c0a,20,47),(0x4802d7d3565d32af67bbbd2,20,49),(0x5de79f4632f7440077dba2c,21,47),(0x163f3da7cf2f30a3ec0f2cf2,21,49),(0x237f590293d9ed7cebafc8c,23,44),(0x73caec873f8ee92a247c02,24,40),(0x297fe0c66d13d51a195fde6a,24,51),(0x65ad0bf57507922bded99cc,25,25),(0x8373fdcdc739d4426182e6,25,40),(0x7c0c30d3f48282103a1db48,25,44),(0x386a1fe86fc4d02cfd178c,25,60),(0x7c465a4878a687fbe5f1bec,26,53),(0x7cc8ab3951964296d7ef7e6,26,57),(0x4ea77edbb1e493e4a682cac,29,29),(0x160b3f8861c749c54d0062c0,29,45),(0xd9bcd8d3921e8bff7db5b6a,29,47),(0x14f98a1eadb3fdb87566e06,29,51),(0x67e3bb1cb0c255353045b72,29,55),(0xb5bf1eca74d40900196bd90,30,36),(0x5cc81c650467fdde4dfe880,31,31),(0x20d3333e23554b5522ade53a,31,51),(0x1052b7eee6037c9d87e662e,31,59),(0x2a9bf27e6e4f0ff66f8b834,32,36),(0x112b4863f17ca90cb4b2500,32,45),(0x1e5bb837194df13750a8d916,33,51),(0x1743576a80a32717466317c,33,59),(0x846b5bb6e4438680a16248a,36,38),(0x6d90071bc9a83016a2f958a,36,42),(0x65693439a1125ecdc2de448,36,43),(0xb75a5cad20af704d5e3a9,38,40),(0x532deda62fa24d403bbb0,38,43),(0x153424a56368d97e9888b33,38,45),(0xee94e8d537d3f1beeff0a3,38,51),(0x1ecd475258a9bb98130177,40,43),(0x112fc533aa88c7666552b5c,40,47),(0x1e267faf8dadf2b68ac0953,40,54),(0x31d29e03a94be01e556525e,40,58),(0xf0208e74021891dc243a5f,40,60),(0x1b9b9967b08021255f06250,40,61),(0x4b0d5289ba6fa114cc92dcf,41,51),(0x4608701605ff71b81fd03e,41,55),(0x2ef42ae8d5943cb910b7b0a,41,57),(0x4958d53ee498c050fcdbca4,42,47),(0x161ace7579df8c134fed604,42,52),(0x290e34c157b5e5e7e46dece,42,55),(0xf958d5fcb5101b34b815ac,43,52),(0x84a81175cb989c637f32e5,43,54),(0x9c84a12831920ed11bec8c,43,58),(0x24fb7c605daab2a6f83c4ef,43,59),(0x1b4379360b4699061f6545,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4954

namespace W113Vega13.C08.N4955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xf502cf6ae6944cc81ef8a8,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x9ac0e952f7e12200841a50,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x44ac04373d3e06618893c0,0x110101001120,[.raw 2 0x35ddf5f 30 0x13d0201963c01af3b192f012b0529012832225a1932160a140a1002f717]⟩,⟨2,0xb1762a8bc961a33339b54,0x110201001110,[.raw 2 0x35fdf57 11 0x13d021931012b01291907]⟩,⟨2,0x7805c88a2b0019b9b3fa78,0x110101001210,[.raw 2 0x35ddf77 21 0x13d020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xa72bb24ece31d3361f1020,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x1350201fa364b337d2f4b2d322c022b072a0a2903f423321e1e1903f417]⟩,⟨2,0x27efcbabae64d0370967cc,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021939192f012b012632230a1e141b140e6411]⟩,⟨2,0xcf1b7dfa7c96a36d2877ec,0x1110100001120,[.raw 2 0x15dff5f 34 0x13d013b01380604f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492190aad15]⟩,⟨2,0xad57a04dc3b22464d05b50,0x100100111200,[.raw 2 0x37df57f 14 0x130020138013701360132012f0a]⟩,⟨2,0x926a78dd5a9fdba48d5464,0x1002100110100,[.raw 2 0x1fdf5df 17 0x13b01370235022f012c0125020d013602]⟩,⟨2,0x833d4b10dafbbc502fa094,0x1001010110021,[.raw 2 0x1f775fd 30 0x1963c01af3b192f012b0529012832225a1932160a140a1002f717013d02]⟩,⟨2,0xbf2f7b279b68b067c282d0,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013d02]⟩,⟨2,0x5472c68aaeaf437c81160,0x1102000010011,[.raw 2 0x17ffdf5 27 0x13b020f3d053c0a3a0f37053605330a311e2f0f2c012802191917]⟩,⟨2,0x1cc24f171df1c77035ef8,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020138012f012c06]⟩,⟨2,0x2016566da397cad4114ebc,0x101201010011,[.raw 2 0x377ddf5 27 0x53c0a3b0f3905370f34142d021e0a1d041b021902133217013802]⟩,⟨2,0x1201df7c6b1171f1607ef7c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x17445d1f850807935303b8,0x110121100,[.raw 2 0x3fd775f 25 0x13c02053d193b143a05370f35052f142e0128061d060e2815]⟩,⟨2,0x23f957ca4093a80879b030,0x110101011002,[.raw 2 0x35ddd7f 36 0x193d012b012819070f3b0a390537193405331931142f012b012a282304190215040e371b]⟩,⟨2,0x3da9525d6bdc84149b7c34,0x110201011001,[.raw 2 0x35fdd7d 22 0x193d012b01281907013b01370234022f012c0125020d]⟩,⟨2,0x1e60caeaddabb8d7ca0190,0x111010000211,[.raw 2 0x3577ff5 45 0x193c4b3b053619332330782f0a2d02280a23181e1c0e020d018719193d193a1939323719351931012b01284b11]⟩,⟨2,0x5b250f3343a0de7bd99c74,0x1110100001210,[.raw 2 0x15dff77 46 0x13d013b0138060af83c02ac3905ee3704f13601fa3103f42f08cc2d1b2b11260eba23321902e81501dc0e0def1b]⟩,⟨2,0x392294d2b55436fd8dee78,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1380132012f06012c02]⟩,⟨2,0x3ad1b28b9bdc5b4fb3994,0x110101021001,[.raw 2 0x35ddf7d 36 0x193d012b012819070f3d3c3c7d3b143a2d370534462f03263223101e181902180e14731b]⟩,⟨2,0xb110ac9455735e436eefc,0x111011200011,[.raw 2 0x3575ff5 30 0x1fa364b337d2f4b2d322c022b072a0a2903f423321e1e1903f417013502]⟩,⟨2,0x7b1cc7ee8aa6410d2e5a18,0x110200101100,[.raw 2 0x35ff75f 25 0x133020a3d053b0538052f052d0a24041902180217020d0a15]⟩,⟨2,0x5c6cea3009ddc528f9fcf0,0x1011010000112,[.raw 2 0x1d77fd7 29 0x1380132012f0619391937193619341933192d012b0128322432233215]⟩,⟨2,0x30a8966b607dadb208e454,0x1001010120110,[.raw 2 0x1f777d7 36 0xf3d3c3c7d3b143a2d370534462f03263223101e181902180e14731b193d012b01281907]⟩,⟨2,0xeefab667178fffbfb151c,0x101102010001,[.raw 2 0x375fdfd 6 0x12d02013a02]⟩,⟨2,0x2759655496579cff27f85c,0x110001010211,[.raw 2 0x35fddf5 29 0x193d233b0f3a1437142f0f2e032b0a230e200e1e0e0e020d4b19013102]⟩,⟨2,0x20ec34f540986fb676c54c,0x11010000112,[.raw 2 0x3d77fd7 19 0x12f0219371936193419331932012b0128190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4955.length) := [(0x13581d2a5efc244010834a0,13,14),(0x97a1079f33b5a9cfe0604,13,40),(0x2cb2da91c70e6b107b2e78,14,22),(0x12c2cd4d4d7d9e2ae1ab80,14,31),(0xe4f0715ab97089f814c0,15,40),(0x10c82b632a5b6a4159cd54,15,43),(0x25661e64f571b571b90b30,16,16),(0x24f1a38f82df2ffd245aee,17,43),(0xbe2d9f469166e1ca01d120,18,24),(0x432136262e8f0599adfbfc,18,53),(0x1d09373392711db0adc980,20,40),(0xe2e55a6a52212859f8f16,20,43),(0x3dc474cde6891880e18898,21,47),(0x67b6d0d414d2858b8bba30,22,22),(0x12207d4e9ab09f83989f290,22,24),(0x139bd75b89c0006e1732d0,24,24),(0x15d0d3bd36b62284c41430,24,25),(0x889f37e21daca003fbe4b0,24,26),(0xd2ca1a4f56b404f93c1ee,24,43),(0x1cf2dd9422d8ccc8e1508e0,25,25),(0x1cb104bc879794edb0da08,25,42),(0xe480b1c83ae3903396c64,26,43),(0x2354b243a5d184aa6775e9c,26,59),(0x355c51cb04c7bde905fe2,27,43),(0x74bacd9f100acace4182,29,43),(0xdad45abe20b54cbef9f584,29,45),(0xe78f7bb75b53784f166068,31,31),(0x309d2c6b83d1f6e34ac64,31,40),(0x309b1ad21fa655467de2594,31,51),(0x54c2c07025cb969d440bd4,31,54),(0x26674da431f83231c0ae63c,31,59),(0xc4660c6bc682f68a1c70c4,35,41),(0x26b13d1f75a5c8bfd38e6,38,40),(0x28392d201ee09af447173,38,43),(0x441ead36d7ca01c6abbe8a,38,44),(0x2a4c04788c655975ff3aa8,38,45),(0x30994735bb460aaffd307a,38,49),(0x3b98dade20f03e9d880c1e,38,51),(0x8bf383b6f35d6ce7cd2a26,38,52),(0x49489c2ad5ea743e00584,38,59),(0x2234a2c74f98232ed0e36,39,40),(0x30044f03551356d758de,40,40),(0xa08f06c0bd1b31589fc0d,40,43),(0x17c81f78dd88c0c212c85a,40,47),(0x61c9e68c98207185159782,40,54),(0x9f1f00df8f5405be61a80,40,56),(0x5d064c90d4a33415eb8b4a,40,61),(0xb9afd8405fd126440f154a,41,45),(0x24b54b2995be11eb7f9514,41,49),(0x3fc13dd854f0414bdb8e70,41,51),(0xbfa2aed800387780fd286,41,55),(0x5064be20780f2aa4a13fa,42,43),(0x79e49bd90bfcb7ecb30f1c,42,47),(0x7692209ad1daed2b8e699c,42,49),(0xd27012c1add08789da1d2,42,53),(0x6efac739a102a04cf6608,42,56),(0x4a117dd157bd3a812c5922,42,58),(0x603ac3b0b20c0817add472,42,60),(0x8e91dfbde4c0c375e30c78,42,61),(0x3c89deea095413e0f06be,43,43),(0x31b59359b25aa1054ece6a,43,59)]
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
theorem conclusion : AffineWireTree.Solves t4955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4955

namespace W113Vega13.C08.N4956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19141ab68d2da5c950,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x13b0201330207020606]⟩,⟨2,0x246e8a8685242c3ec,0x1101000010021,[.raw 2 0x177fdfd 8 0x13b020127020604]⟩,⟨2,0x32b15f7057f3e824a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x282f512ba6473e5dc,0x1201010010011,[.raw 2 0x1f77df5 10 0x13b0207040133020604]⟩,⟨2,0x187311de1174e736e0,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x1350201fa364b337d2f4b2d322c022b072a0a2903f423321e1e1903f417]⟩,⟨2,0x7c7a6979c9d9f44d4,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021939192f012b012632230a1e141b140e6411]⟩,⟨2,0x7a549673829f9e8b8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021939322f192c022b01290126141e1e0d6411]⟩,⟨2,0xef946b46063b22624,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x60aad1e19f8155ca0,0x110101201100,[.raw 2 0x35ddf5f 35 0x13302060402ac3b01962f062b0529062801962702ac22321a01f0193c183c1006eb17]⟩,⟨2,0x638b3c64ab99ab034,0x110110201100,[.raw 2 0x35d7f5f 23 0x133020704053c0539053705350533021d061902160f11]⟩,⟨2,0xa0bb99093dd32cbf4,0x1002100110100,[.raw 2 0x1fdf5df 21 0x53c053b0a370a33052f021d021906180f11013602]⟩,⟨2,0x8da52914096be8578,0x1001010210011,[.raw 2 0x1f77df5 35 0x2ac3b01962f062b0529062801962702ac22321a01f0193c183c1006eb170133020604]⟩,⟨2,0x3d82ac12bb8bd74b8,0x100100111200,[.raw 2 0x37df57f 36 0x1300202a23c01a03a193901b93702c02f022b012602213e1f4a182c17220e200d03c71b]⟩,⟨2,0x1c875b80f2ec21c640,0x1012010000111,[.raw 2 0x1df7fd5 25 0x283c1438143514343c2f012b081802140a0e080d5515012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4956.length) := [(0x45ae0224531028780,13,49),(0x3008c71215a804b210,13,57),(0x72453c5cec845178e,14,43),(0xf8c691d4fb163fe20,14,57),(0x20ed1b8cb85d23389c,14,58),(0x19e9d7ce62439642e,15,43),(0xfdf30c4e84cbc75f0,15,56),(0x1bb8f02b21cdb34618,16,54),(0x17491956c88f3bdf44,18,57),(0x3adae2540a7550638,18,58),(0x6e0ab0a8da08e2516,20,43),(0x332d1f2c26b4e95f30,20,47),(0x304c120e1b4f57428c,20,49),(0xb5681498a949562bc,20,52),(0x2ec01230769970b214,20,53),(0x1057ac5a5b5fa12d0bc,20,60),(0x45fd5a70785cd5fb78,21,47),(0x8cb01e3d5171fe7bc,22,52),(0x1dee4b697a302ab8c,22,58),(0x658734c4e2d6c5f40,23,24),(0x2438f837d8b7f78da8,23,25),(0x78a8c7257e19c577e0,23,39),(0x10700c89aaaf6a9724,23,44),(0x27f0b263abd32a2cb0,23,47),(0x6e9d46a7493e11e974,23,57),(0x58306d6d7ef61f3fc8,24,49),(0x9ef5b3b0b5d7656a4,24,53),(0xc20beed547232ef20,24,55),(0x6430a9207a8de124c,24,60),(0x4f4664110f5aa2ca0,25,25),(0x10a87a52bdeb830a34,25,44),(0x27aaa16c331f41b1bc,25,45),(0x18f566f5088355ff3c,25,51),(0x1bfddf2c17e3c1dd40,25,55),(0x6d56d88ea85a748a0,26,36),(0x492d2e76f50c5a559c,26,52),(0x1adc6a610a4a644080,26,53),(0x231aa1185d58cf6c80,26,56),(0x37430e0f84702f0d64,26,60),(0x39bb896da477d08448,28,36),(0x1cd373d76658e93af0,29,45),(0xbe41045a563f5d75c,29,47),(0x4c0e1c40e34890ab2c,29,49),(0x58e9ea468366cb62b0,30,36),(0xaed798043e6406afc,30,45),(0x6c6ae41839da0ad8f8,30,51),(0x4cc3d0c0ed52993810,30,54),(0x211b1cd710956caef0,30,56),(0x2e8b88ddb9a2d118e4,31,47),(0x2ca192d8cbb1c8de38,31,51),(0x71f4fdd21f3e654d4,31,52),(0xaa4d358b6053b42a0,31,54),(0x4a269a9bc89aaf78a0,32,45),(0x28336bf76d331f888,33,43),(0x12237646a3c4feb938,36,42),(0x2c76b7e00a6f91ef,38,43),(0x25327ec08c6cc88cc,38,54),(0xf8063723fdd7d5a78,38,56),(0x83a04b5d96c41ea0a,38,60),(0x49d50b176e0125ef3a,39,51),(0x126a66844fc8d9c13,40,43),(0x19808a55a04894630,40,57),(0xcb37920c62b69000,40,58),(0x30f2619a898c91f66,41,45),(0x3179178f6f88494f0,41,49),(0x51a2b6a58d4b70e58,41,54),(0x13af515372cbd03e,42,43),(0x135a3f116d7a0fe10,42,47),(0x32b109564c17e5d0c,42,52),(0x4bb3604e564140e4e,42,58),(0x10727a481a9914d8,43,43),(0x17e671c9fe66a50b6,43,51),(0xa90189eb8ce117f9b,43,53),(0x1c0064fcad2e366ec,43,56),(0xa5ecd875faa0f9fd9,43,59),(0xb21bac1db0ec35130,43,60),(0x1567228083b8059c8a,47,60),(0x287dcd56611650e7a4,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4956

namespace W113Vega13.C08.N4957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x29818,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x1ec0b,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,33492,0x1010210101100,[.raw 2 0x1df775f 21 0x1380205390a34053205300a2d061d021b02191911]⟩,⟨2,0x37a48,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x486c6,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1bc4c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x135021939322f192c022b01290126141e1e0d6411]⟩,⟨2,7525,0x1012110100100,[.raw 2 0x1dd77df 10 0x135012f012506013902]⟩,⟨2,24714,0x1010110100102,[.raw 2 0x1dd77df 11 0x1938012b012a1907013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4957.length) := [(16357,0,0),(32780,0,1),(31320,0,2),(33174,0,3),(33745,0,4),(33344,0,5),(32755,0,6),(33405,0,7),(33512,0,8),(33079,0,9),(33322,0,10),(33039,0,11),(32687,0,12),(16194,1,1),(32428,1,2),(33298,1,3),(32895,1,4),(33434,1,5),(33339,1,6),(32733,1,7),(33704,1,8),(33651,1,9),(33640,1,10),(32749,1,11),(33253,1,12),(16151,2,2),(33180,2,3),(34167,2,4),(32986,2,5),(32519,2,6),(34613,2,7),(33111,2,8),(32410,2,9),(32928,2,10),(33857,2,11),(32473,2,12),(16430,3,3),(32891,3,4),(32856,3,5),(32885,3,6),(32861,3,7),(32857,3,8),(32912,3,9),(32880,3,10),(32853,3,11),(32915,3,12),(0xeee11,3,39),(0x1a1347,3,48),(16286,4,4),(32723,4,5),(33340,4,6),(32532,4,7),(32376,4,8),(32817,4,9),(32599,4,10),(33170,4,11),(33352,4,12),(16516,5,5),(32921,5,6),(32473,5,7),(33122,5,8),(33203,5,9),(33106,5,10),(32477,5,11),(32959,5,12),(16335,6,6),(33282,6,7),(33010,6,8),(32803,6,9),(32943,6,10),(32994,6,11),(32632,6,12),(0x1c8cc8,6,47),(16596,7,7),(32026,7,8),(32491,7,9),(32281,7,10),(33644,7,11),(33374,7,12),(16637,8,8),(33449,8,9),(33251,8,10),(32138,8,11),(33064,8,12),(16667,9,9),(33338,9,10),(32307,9,11),(32799,9,12),(16590,10,10),(32315,10,11),(32953,10,12),(16887,11,11),(33020,11,12),(16328,12,12),(29918,13,43),(0x58554,13,51),(11128,13,57),(0x679e3,14,52),(1996,15,43),(0x5418b,15,53),(0x608b7,15,57),(803,17,43),(14360,18,43),(0x1b548,18,52),(0x5d1a1,18,53),(17020,19,43),(0x5df75,19,52),(0x81207,19,59),(3271,20,43),(0x258c3,20,45),(40773,20,49),(0x43177,21,49),(0x79a13,21,52),(0x4d567,21,59),(0x1962f,22,49),(0x42831,22,54),(1870,23,43),(98731,23,51),(0x7db8d,24,51),(23684,24,57),(24615,25,43),(0x8c995,25,49),(70,26,43),(0x23b3a,26,57),(0x8d48f,27,57),(0x21217,27,59),(0x25a24,28,49),(0x2c50b,28,53),(0x2cd8e,28,57),(76024,28,59),(0x7955f,29,45),(0x4f1d5,29,49),(0x47afb,29,51),(16539,29,52),(0x30e2a,29,57),(0x32b8b,29,59),(0x34c8e,30,59),(26767,31,40),(0x5cbc7,31,51),(0x2739b,31,53),(0x18e3e,31,57),(0x29d3b,32,36),(2573,32,43),(0x1a4cf,32,45),(2953,33,36),(94407,33,52),(61705,33,59),(0x13c797,35,45),(0x4153e,35,49),(0x3ca8a,36,39),(0x19f704,36,47),(0x123527,36,48),(0x36e3c7,36,51),(2860,38,40),(46034,39,45),(10044,40,53),(12794,43,58),(0x1c1da7,45,47),(0x293ec,45,51),(0x27126,45,55),(0xd5e40,47,47),(0x17f300,47,50),(0x281e5b,47,51),(0x3929b4,47,56),(0xfbf3d,48,53),(0x14f8f1,49,53),(0x87d84,49,58),(0xe130e,51,55),(0x85ebe,51,56),(6947,52,55),(0x54415,54,58),(0x1150a5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(815,![9,24,-27,0,-13,16,-2,-37,30,27,24,-40,-3]),(830,![26,-3,40,-2,-26,-5,16,-24,-12,6,-5,-4,17])]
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
theorem conclusion : AffineWireTree.Solves t4957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4957

namespace W113Vega13.C08.N4960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3962599ae97da4223ba2a,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x1f48eb7b6d2962a6a5910,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x2f48fa80d125d92521370,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x48b32f7e79908cef17f90,0x1010210101100,[.raw 2 0x1df775f 29 0x13802053c053b053a0a390f340f320f2d021e0a1d041b021902133219]⟩,⟨2,0x40812d98a655c6fcca908,0x1010110102100,[.raw 2 0x1dd77df 6 0x13802013902]⟩,⟨2,0x4310b137a1d2644ab342a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x37baa81ba747e803ee6d4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2dfb7d3d230d075acd1ac,0x100101111200,[.raw 2 0x37dd57f 34 0x193c7d39019637193419337d30322d01280426019623281f141e02ac19012f020c04]⟩,⟨2,0x78c2567e383a0956218f4,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x8be742d4c93145a50a80,0x110101201100,[.raw 2 0x35ddf5f 19 0x133020604053c053a041902160210020d0a0d]⟩,⟨2,0xaf5c2d4a2ebc53d9283de,0x200111100,[.raw 2 0x3fff55f 29 0x13c020f3a19360534193201280f256e24081d041902171014160e5019]⟩,⟨2,0x67c9843d8af1f4ab325ae,0x100121100,[.raw 2 0x3fdf75f 22 0x13c02012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,0x161fc07e9dd0882617368,0x1100101110002,[.raw 2 0x17dd5ff 16 0x12d02240223020c0801390138012f06]⟩,⟨2,0x1023478c9b3d9c4b9b470,0x1012110100100,[.raw 2 0x1dd77df 10 0x135012f012506013902]⟩,⟨2,0xb52c5d9015b6c3df8d92,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020138020104]⟩,⟨2,0x70843c454c293718acff4,0x1100100110002,[.raw 2 0x17df5ff 18 0x13a02240223020c0801390138012f020608]⟩,⟨2,0xdab4f30741b75dc791ac,0x12110100100,[.raw 2 0x3dd77df 12 0x13c012f0125060139020c04]⟩,⟨2,0xf1249f7e80ab1c1ccde4,0x111010001211,[.raw 2 0x3577f75 31 0x53a283923362333282f012b021f021a0c1802160c10040f0e0e501b013702]⟩,⟨2,0x239459bf860adc9fa0536,0x111011001012,[.raw 2 0x3575f77 11 0x136021935012b012a1907]⟩,⟨2,0x1197e86840c8257e0b1b6,0x1111010000211,[.raw 2 0x1577ff5 21 0x53a0532052f02160210020f040e0f0f013c020604]⟩,⟨2,0x60a701ef9d3dc3278908,0x1111010020011,[.raw 2 0x1577ff5 17 0x53c053a02160210060d0a0b013c020604]⟩,⟨2,0x26a5c3d5986a21f8c8c6c,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801390138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4960.length) := [(0x35882846ff1b83f9ab986,3,38),(0x170740fcfde8667deaa3a,13,40),(0x112d16a9c33cf586eab8e6,13,54),(0xc41a698e44b930ac8dfc,14,14),(0x33f7f21dcb633de1e37f4,14,25),(0xe457a66b292ff62d300,14,43),(0x4b4dbc132fdb95632d6a6,15,56),(0x98a82203009f63180d54e,17,55),(0x3866bfebff0e2bbb141d8,17,57),(0xe788ed15fc74744f239a8,17,60),(0x30e5034757f16729dcade,18,52),(0xbab0ab14f0824051643fe,18,57),(0xfeb04a448ee0eb6127470,18,60),(0xb4ee08f4cd82c0cff56a,19,45),(0x177b74c613f665307c2cd0,19,52),(0x71a9de41ea5d40a48851e,19,58),(0x1755c79d43b8962b1bf78,20,51),(0xaa27daf8a8fd4098deec,21,23),(0x1047b9e1e127e739a81db8,21,45),(0x6f69888c3188bdc211134,21,47),(0x76df8872b0aa308fb65be,21,49),(0x50f64112b93ff94c28698,22,31),(0x161d4c0a5fe24596eac1a6,22,49),(0x8e2739a1ebde56903b24e,22,52),(0x567776da28bc252412802,22,56),(0xb65b998f0251758e75ebc,23,25),(0xc346365f94e14abcd2a42,23,51),(0xe09ac95311796e9368978,24,51),(0x7ea2ab7db8b9b3c62d1f4,25,25),(0x4f0543d9a18e1d0adac,25,42),(0x584c213b21ddb23ac42d8,25,49),(0x151c391e5d7f8799dd4c90,26,36),(0x6dadefa08b10e22983a38,26,52),(0x1225bffb89fe394cb771d0,27,51),(0x86439e038ed4d1931cd84,27,54),(0x1271566e81ae71b73f45c,28,36),(0xd66a4457b9c240e7600be,28,52),(0xed8c8657c69a9f1c6395a,28,58),(0x7c8a31902fd4d460c92c8,29,29),(0xc511b4490248f522556c2,29,45),(0xa5f32d84f0e8312f40102,30,52),(0x29a0d0ac7a069541d3632,30,60),(0x12b7d3130511eee31d06ac,31,51),(0x38cd2bbe16e6d22cedfff8,32,36),(0xd6a6cedbdab0afce609aa,32,60),(0x193e2bbcf1c019b02619dc,33,54),(0x58452f51694ac71e36a08,33,57),(0x2f66c19067eb2462dbdb4,36,38),(0x34ce61dc337dcf3c9617e,36,41),(0x1c5e04a8300d067d50d42,36,42),(0xa68f3f85cc32102645e,38,40),(0x35e8b1925e18092defe3e,38,54),(0x55f3d5a913f29ef116b7,38,56),(0x30917da279384e865155a,38,60),(0x4168056725533527a565,40,50),(0xb75e29442900df2ce83b,40,51),(0x6acf4081c4a3e91dc074,41,51),(0xc70a9bec91edc181fbe6,41,54),(0x39d5e896ca8a9d486b48,41,58),(0x65a8c8867414bde513fbd,41,60),(0x1675e0eeb4f28b0ebda8c,42,51),(0x233a4dc564f2adc64d8f0,42,55),(0xf2b1f38732c868608ea,43,43),(0x80954d20ca7dae770fe5,43,50),(0x1e784df2c5d34e31474ec,43,51),(0x24c98331dc108a455433f,43,52),(0x236989ab51cadeedc88f7,43,53),(0x29b4137ab9addccd518c9,43,54),(0x92906890581ff5c54c28,43,56),(0x4baadb66500c3c6a534e,43,58)]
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
theorem conclusion : AffineWireTree.Solves t4960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4960

namespace W113Vega13.C08.N4963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x1b608e55d9ffc8f4ecbe2240,0x1101000010021,[.raw 2 0x177fdfd 10 0x13d0201370136012706]⟩,⟨2,0xedf1cd9f2e4bf3f09574de2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x28e120a84f5fc7a1600a32a,0x2101000010011,[.raw 2 0x377fdf5 10 0x13d0201380137013606]⟩,⟨2,0x96c71e8e3907955c9fba978,0x1201000010011,[.raw 2 0x1f7fdf5 14 0x13d02013c013b0137013601330a]⟩,⟨2,0x4e64be3cb2a8edba2d31ed2a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013c02]⟩,⟨2,0x251060625100f73c135627c4,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013c02]⟩,⟨2,0xe64e22392a7cd986e01b274,0x1101000010012,[.raw 2 0x177fdf7 25 0x13d02053e0538053705360533052f0220041f021902170a15]⟩,⟨2,0x13f34a15c1d21227ff78d00a,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13d013c013b013701330a013602]⟩,⟨2,0x159ed7c58709544e4e7ac448,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x2ebfb862a96a539cb6c63b8,0x12110101100,[.raw 2 0x3dd775f 10 0x138012f012c06013202]⟩,⟨2,0xef8776a0680b72c51a2cb24,0x110121100,[.raw 2 0x3fd775f 8 0x13b02012e020c04]⟩,⟨2,0xdd713cf181b2e299bd8ac,0x1010210101100,[.raw 2 0x1df775f 29 0x13802053b0a3a0f3905370f340a320a2d021e0a1d041b021902133219]⟩,⟨2,0x19f7af43f59a9b0dac91705a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x1b64364de998d7dbb9c309e,0x1001010210001,[.raw 2 0x1f77dfd 18 0x13e013c013b060137013601340133012e0a]⟩,⟨2,0x1096cd8043154b36da769c2,0x1001011210001,[.raw 2 0x1f75dfd 18 0x13e013c013b013701360a01340133012e06]⟩,⟨2,0x34fc488299899b3bb71fe02,0x101001021011,[.raw 2 0x377df75 25 0x13902053e053b053a0a380f370533052f0a27020f080d1415]⟩,⟨2,0x95723a974169f244074459e,0x101001011012,[.raw 2 0x377dd77 11 0x139021938012b012a1907]⟩,⟨2,0x94032020607eb6b1f5427ce,0x1201010010011,[.raw 2 0x1f77df5 14 0x13d013c013b0601370136013306]⟩,⟨2,0xc3b81445a71e18af0af33d2,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x16750d77792cda95d64fa7d4,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370136012f020c08]⟩,⟨2,0x9e90c7cb7c930a394716fa,0x101000010211,[.raw 2 0x377fdf5 14 0x1320130012f0601380137013606]⟩,⟨2,0x4c4792ff926dbb2c83bd394,0x10111201110,[.raw 2 0x3dd5f57 37 0x137013601270601fa3e02c53d01963a4b374b344b3301af30022a0d2804a623500e058a17]⟩,⟨2,0x328a5d55ed00202d88df0ae2,0x1001000111002,[.raw 2 0x1f7f57f 30 0x13e0136013506193a3237192f022b022a281f141e0a1b0a10140d019615]⟩,⟨2,0x277bae0057b368167f34e0c2,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13e02022901260a210a1f421e0a1a0a160a1101a511]⟩,⟨2,0x1f5fa3cef216a86669e2cc38,0x1001000211001,[.raw 2 0x1f7fd7d 29 0x13e0136013506143a2d370f30232f012a012914232e1e04100e0d6915]⟩,⟨2,0x114e68a443e69df2b3b09188,0x1011211001,[.raw 2 0x3f75d7d 20 0x13e013b0137023608013d013c0137013301270a]⟩,⟨2,0x21b04a8d694a886d73a6cd6,0x1010111002,[.raw 2 0x3f7757f 22 0x13e013b0136060137013601330132012f0224020c0e]⟩,⟨2,0x7715cbe3993ce2c5749eb68,0x111010001211,[.raw 2 0x3577f75 25 0x53d05390a360a330a2f021f021a0218020f020e1415013702]⟩,⟨2,0x101944ff89ab0f4b0a40f9be,0x110111200110,[.raw 2 0x35d5fd7 29 0x143a2d370f30232f012a012914232e1e04100e0d6915013e0136013506]⟩,⟨2,0xb3f4857a52f4435da6acf12,0x111011200011,[.raw 2 0x3575ff5 32 0x7d3a01fa364b337d2f642e0a2a0629042804a623641e0a1c501904f119013502]⟩,⟨2,0x547369b8a920f26b40016d8,0x111010200011,[.raw 2 0x3577ff5 23 0x53a05360f33052f06190210020d0a0f01370136013506]⟩,⟨2,0x31d6b47ab6eea4391dfa1e0,0x1000210101110,[.raw 2 0x1ff7757 23 0x13402193e32381936322d012b01260a201e1d0a0e6413]⟩,⟨2,0x13b9223675eaf54befc3414e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x70b966c2d905ecf3ef78a2,0x110110000112,[.raw 2 0x35d7fd7 37 0x1963a193701962f062b012a01c824141f321e4610280e0a0d02ac17013e01370236013508]⟩,⟨2,0x1d35fedb2fd4d7507f35a880,0x110110001112,[.raw 2 0x35d7f57 34 0x3c3a1936192f022b0a21301f041a06180a1604142810040f01aa19013e0137013606]⟩,⟨2,0x169238b301cdd24d64bc3bf2,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4963.length) := [(0x2144f0412d7b034899172b48,3,40),(0x268d1ad1ddce0176113291b2,3,43),(0x23e7ac5003a125bb6ec20aa,13,40),(0x54fa2ee6a949255ac69e8d7c,13,54),(0xa680b9ae0390f02b7369a19c,13,60),(0x2801879b38e8e628f70de4e4,14,14),(0x3287d801966d13120300efb4,16,16),(0x139d7e828251726d61f06524,16,32),(0x1bdeacfb203a39c5828a9a48,17,52),(0xddb9010b5b704d528774573e,18,53),(0x1a4b85058c631b3cc79aae1c,20,20),(0x843cd7fe10901f28f54dad8,20,47),(0x45abcc23bfd380a7399edfce,20,49),(0x16c7f84a747f5309320b49d0,21,58),(0x607a6fcfff5ee83b38eb490,23,24),(0x426753b9988f3a5082a7e54,23,29),(0x5e39f4958319e8666facb2,23,38),(0x76c960ddd61f17d31273370c,23,47),(0x66a898d9c3f1fdbc7648d920,24,62),(0x2cef22e321d0eb948cbe40d0,25,25),(0x3fff29ecbca9e842e5442c4,25,40),(0x81226c3f417d21a172525966,25,62),(0x16a2e31238c4890b027601b4,26,62),(0x253327eed0ae07ddafe95d18,27,29),(0xacf646c06b6c6b07beb91e6,28,55),(0x2052d74b9c94f658aee91a3c,29,29),(0x6885cf59b3c1a458e8329854,29,45),(0x914a671b4d2c2cd4f557304,30,32),(0xd09bdfcd69f8de371b4c678,30,58),(0x1dfdad663a5084ea66b7a68,31,33),(0x1842de3b2a7e8eb500b5de0,32,40),(0x2d4dd932abb146912b8eaef4,32,58),(0x1c16414132b9c45882506d0c,36,38),(0xd5d3f48af9381a11348a94d,38,39),(0x61e19424003cf1b0809dfd,38,40),(0x9e5455adebb2d783e2b9d11,38,44),(0x3cb0e0f609b63232f5225f9,38,52),(0x20f6025f52946eb31099d90,38,54),(0xbe50e4103478f4b0ec0e96e,38,62),(0x8910ef71bc4164bf2011d0,40,43),(0x4213e1a722b1d6f6fef76f0,40,47),(0x61b46982ebef1fd02da677,40,53),(0x8f215101d297b9ebd3936e8,40,55),(0x12c7267282827a8d1c786342,41,51),(0xf78429ac05622bb314534ab,41,55),(0x149252e9aa80bc25889a9da9,41,57),(0xc8a63cee24a5fd304cb1763,41,62),(0x216a7a3feadf7a3fa1724852,42,47),(0x39066487166cb0a385c8fa0,42,52),(0x138ee4aec4151bf74ee193f6,42,53),(0x87b68186d5580503f73f083,42,55),(0xecb647cd4b0ca3300127e72,43,54),(0x286ae0cef542d22f727f147d,43,56),(0x15b6ac26ccccc3028a00b161,43,58),(0x1e875b6c74f9fc37731e3088,43,61),(0x471e57c00be294e203014f1,43,62)]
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
theorem conclusion : AffineWireTree.Solves t4963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4963

namespace W113Vega13.C08.N4964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,67000,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x381b3,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,1477,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202013c013b013306]⟩,⟨2,76986,0x1010110102100,[.raw 2 0x1dd77df 6 0x13802013902]⟩,⟨2,0x1f826,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370136012f020c08]⟩,⟨2,17942,0x210100101100,[.raw 2 0x3ddf75f 10 0x13302013c013b013206]⟩,⟨2,44916,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,22695,0x1010110120100,[.raw 2 0x1dd77df 29 0x193d193b193a4b384b373233192f012b322701260a19280d6419013902]⟩,⟨2,0x1bdf1,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013c02]⟩,⟨2,71749,0x100101110200,[.raw 2 0x37dd5ff 18 0x13e013a013702230801360135012f020c08]⟩,⟨2,51705,0x100101111200,[.raw 2 0x37dd57f 35 0x193b01963901af37193432337d30322d01280426019623281f141e02c519012f020c04]⟩,⟨2,0x29958,0x210111001110,[.raw 2 0x3dd5f57 23 0x13e02323d193c193a193719331931012b012864234b13]⟩,⟨2,1481,0x1010110100102,[.raw 2 0x1dd77df 11 0x1938012b012a1907013902]⟩,⟨2,686,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4964.length) := [(4541,0,0),(8263,0,1),(7655,0,2),(7929,0,3),(6338,0,4),(9026,0,5),(7787,0,6),(6598,0,7),(8286,0,8),(8334,0,9),(7350,0,10),(6792,0,11),(7978,0,12),(4029,1,1),(7516,1,2),(7732,1,3),(7065,1,4),(8289,1,5),(7858,1,6),(7063,1,7),(8229,1,8),(8413,1,9),(7867,1,10),(7119,1,11),(7803,1,12),(3926,2,2),(7738,2,3),(7941,2,4),(7519,2,5),(7806,2,6),(8071,2,7),(7399,2,8),(7529,2,9),(7571,2,10),(8169,2,11),(7729,2,12),(3838,3,3),(7861,3,4),(7651,3,5),(7716,3,6),(7727,3,7),(7671,3,8),(7723,3,9),(7753,3,10),(7727,3,11),(7647,3,12),(0x9be48,3,26),(17031,3,38),(90844,3,40),(0x256da0,3,58),(4673,4,4),(6592,4,5),(7593,4,6),(8874,4,7),(7166,4,8),(6834,4,9),(7962,4,10),(8588,4,11),(7518,4,12),(4373,5,5),(7769,5,6),(6700,5,7),(8243,5,8),(8411,5,9),(7546,5,10),(6872,5,11),(7920,5,12),(3844,6,6),(7751,6,7),(7751,6,8),(7763,6,9),(7739,6,10),(7697,6,11),(7773,6,12),(0x2e1b4f,6,39),(0x3f26b,6,44),(0x14c4f8,6,45),(4495,7,7),(7004,7,8),(6910,7,9),(7650,7,10),(8862,7,11),(7602,7,12),(4156,8,8),(8373,8,9),(7996,8,10),(7030,8,11),(7824,8,12),(4174,9,9),(7872,9,10),(6988,9,11),(7888,9,12),(4069,10,10),(7648,10,11),(7672,10,12),(0x1772bb,10,58),(4393,11,11),(7616,11,12),(0x226d82,11,57),(3902,12,12),(0x4687b,13,54),(2352,14,43),(0x3c7bf,14,53),(11885,15,43),(10011,16,43),(0x33470,16,53),(0x31db1,16,56),(0x1e6fa,17,57),(1851,18,43),(0x5f119,18,47),(0xe7b7b,18,53),(0x6c056,20,51),(0x27921,20,56),(0x5854e,22,47),(0x27c00,22,56),(11037,23,51),(0x27766,23,57),(0x77dbf,24,51),(0x3acbd,24,53),(0x1b1f4,25,25),(0x231aa,25,44),(0x2f0c7,25,47),(69335,25,51),(0xab8f6,25,53),(0x274d4,25,55),(96477,25,57),(34429,26,53),(3296,27,43),(81434,27,51),(65888,28,55),(20171,29,43),(35094,29,45),(0x286bf,29,49),(0x2afc9,29,51),(0x5d24e,29,55),(9167,31,43),(0x559da,31,51),(1273,33,43),(0x57a8c,33,51),(0x188dc,33,54),(0x5ebd0,34,53),(0x2194e5,35,36),(55829,36,38),(0x668c8,36,45),(0x1829ab,36,49),(0x12655c,36,51),(0x94148,36,55),(9644,38,53),(0x6cb0c,39,45),(15451,40,53),(7050,40,59),(40335,41,54),(24850,41,55),(31178,41,57),(6054,42,57),(18002,43,58),(0xcffac,46,58),(0x11b235,47,49),(0x58b63,47,51),(0x127b12,47,52),(0xe125e,47,60),(0x4970f,47,61),(0x26351,51,55),(0xb994f,53,61),(0x9c955,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(383,![21,23,-18,0,-24,24,1,-40,32,32,16,-39,1]),(543,![40,10,3,0,-40,32,1,-22,5,11,-18,-15,8]),(1405,![5,38,9,0,-6,-10,-16,4,-7,-40,-10,12,8])]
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
theorem conclusion : AffineWireTree.Solves t4964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4964

namespace W113Vega13.C08.N4965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe979563bc8de727236,0x210110101100,[.raw 2 0x3dd775f 10 0x13c013b013306013202]⟩,⟨2,0xa157c90f41aec672f4a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x17c555f0109458233b84,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x899480734183e57d874,0x100101111200,[.raw 2 0x37dd57f 38 0x193d01963901af371934193301af30322d01280426019623281f141e02de1901380132012f06]⟩,⟨2,0xe1ecc9d616552ac7092,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x11a4f10c9dde4a4c9010,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x3608acb00a7d15dbdca,0x1000200111100,[.raw 2 0x1fff55f 21 0x13502053a05360534052f0a25041f041d02191411]⟩,⟨2,0x11499c8f44017ef2dc52,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x13502193a46360f33192f022a02296e2308200c1e021c10197d17]⟩,⟨2,0x885798260c69752161e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13502013c02]⟩,⟨2,0x14312a0b0809dc6f022,0x200100111100,[.raw 2 0x3fdf55f 6 0x13002013c02]⟩,⟨2,0x7ce5516439f0091195e,0x210100101100,[.raw 2 0x3ddf75f 10 0x13302013c013b013206]⟩,⟨2,0xd10ccf642f8141d79e8,0x1100101111002,[.raw 2 0x17dd57f 19 0x193c1939193719341933012b0128190f012f02]⟩,⟨2,0x17796562eea66309908,0x100101111002,[.raw 2 0x37dd57f 29 0x19391937193619341933192d012b012832243223321501380132012f06]⟩,⟨2,0x9fcf2e81048fd243d44,0x111011002011,[.raw 2 0x3575ff5 6 0x13602013502]⟩,⟨2,0x25556413f0dd29d11dc,0x111011200011,[.raw 2 0x3575ff5 27 0x193a46360f33192f022a02296e2308200c1e021c10197d17013502]⟩,⟨2,0x9a0ec8e32292da40dec,0x1010110100102,[.raw 2 0x1dd77df 11 0x1938012b012a1907013902]⟩,⟨2,0x7b46f7b39acc1dad3c0,0x100101110002,[.raw 2 0x37dd5ff 16 0x12d0224022306013902380132012f08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4965.length) := [(0x101dbe39e0f255582168,3,38),(0x77349c4183a7a377e720,13,54),(0x125b8597104878a65dbc,14,14),(0x28007c2c81be64c8b3e,14,43),(0x17bf0ecd4a3a5e7f10c6,15,56),(0x173dc612cdb8cdf9ed82,18,47),(0x316977675e1343ca96de,18,51),(0x183d4123aa8334921c76,18,52),(0x1eb9cfbf6bec841deaae,19,52),(0x37c8c7da878228a97246,19,58),(0x1602ad12e461e73fb3ca,19,61),(0x3435669285dc36d5f638,20,51),(0xbafbe1a7ffde4c29700,20,54),(0x47277f5d898d41106e9c,20,61),(0x1660be4b67d4e955d7b8,21,47),(0x13144d7ef4a7e689c670,21,58),(0x729e2b224bc5a2bfa254,22,52),(0xcf9e27f1421afee22c4,22,58),(0x12cb90896539acbc2550,23,25),(0x11ca878a98cdac2da284,23,51),(0x58602285aea0f5e2c534,23,57),(0x1dc6277c91bab8b51c60,24,51),(0xea8a20f83b335cce588,25,25),(0x2a53103de14e171299ce,25,52),(0x27b47ec0adc6272200a4,25,55),(0x2da6530bd9d44408c72e,25,58),(0x296730725eee64f06d12,25,61),(0x187a84946e933a9fa942,26,53),(0x14ceeab18f78cdf6c98,26,61),(0x12990915e6d47ef9ed14,27,57),(0x3595fb08ec919999593a,27,61),(0x9ecefc898981d36ab8a,28,52),(0x971de5157cedcc332fc,28,58),(0x2ac0d73f87a907b25fae,28,61),(0x9426c716b0357343fc4,29,29),(0x1f6a8bf02c512a57643c,29,47),(0x3da9dd89dc64aeaa4ea0,29,58),(0x33b7731838336d9207e4,29,61),(0x7130a5b03defc1bc3374,30,36),(0x1bcada04d749ce146f90,30,57),(0x226b049e52a6cc21a408,30,58),(0x71cdd1fca2002db4072,30,61),(0x2bc0fec24e8f34ac7b7c,31,35),(0x52f993e1dd19215c20,31,43),(0x479ab7e7d9957b4a6d90,31,51),(0xb2c673f2dac9e2b5c6bc,32,36),(0x163421489a963b0f9e6e,32,58),(0x52c9822d137df334fce2,33,57),(0x55b0493acc1703ad4a6,35,40),(0x19edfe369517da6cca0,36,38),(0x353af31ae3de26b7983a,36,39),(0x3de1f7a5886e94880c0,36,41),(0xc3b87e98f003b19f1c,38,53),(0x9731dc08dcf5dfcc63,38,56),(0x31b81782ba0093f9b80,38,61),(0x1e1898434b29c39038,40,43),(0x2a6c1c8f300de1203,40,51),(0x831486001976bf3f3a2,40,53),(0x6ee7146f9f5a169a96d,41,53),(0x5a8cc3724f789afa7b0,41,57),(0xdc97c910589042d46b,41,58),(0xec6f305f9f91965fab,41,61),(0x1f06f5a0d603f2ccd3c,42,51),(0x30dc31474b94d762401,42,52),(0x3016abf15ee4daa1bab,42,53),(0x746a7681121e7961f,42,58),(0x88306e59907451d0727,42,61),(0x16691391400460ccf50,43,52),(0x4425e7043a7d4e0805a,43,54),(0xf57c311c9fe4b06aa0e,43,56),(0x4601979d4a7ebaad926,43,58),(0x35f960db6faf8761a424,45,47),(0x83d9e9660e60dc81487e,47,60),(0x87d387622b4bc90fff7,49,51),(0xeff3717e8075396eb10,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4965

namespace W113Vega13.C08.N4966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa76005e9d85e7b9fbb0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x15943d9527defa194ee8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x6ac51a63fdc32a82778,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0xe319e85a6dc2c858410,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x9f90e0933b76e330e46,0x1000100111200,[.raw 2 0x1fdf57f 21 0x135021939192f012b012632230a1e141b140e6411]⟩,⟨2,0x71c088dad89b481fdfe,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x135027d3a01fa364b337d2f642e0a2a0629042804a623641e0a1c501904f119]⟩,⟨2,0xc3607c2e329c0b6423c,0x1001010210011,[.raw 2 0x1f77df5 29 0x53b0f3a0539052f012b14231019041806140a10020d2d170133020604]⟩,⟨2,0x2fc61e3abbec00dad6c,0x100101111200,[.raw 2 0x37dd57f 27 0x130020604283b1438143514343c2f012b081802140a0e080d5515]⟩,⟨2,0xbd8659810505c4c0c4,0x1000101110200,[.raw 2 0x1fdd5ff 31 0x13702053a283923362333282f012b021f021a0c1802160c10040f0e0e501b]⟩,⟨2,0x87f9da446342d34aa8c,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1935012b012a1907013602]⟩,⟨2,0xe562d36594f506575dc,0x1012010000111,[.raw 2 0x1df7fd5 25 0x283b1438143514343c2f012b081802140a0e080d5515012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4966.length) := [(0x18c0dd2e4a429913910,13,43),(0x4969e6b8928503fb2f94,13,49),(0x166c392aad69d46b4a5a,13,57),(0x3691c9c6db90d8e66f98,13,59),(0x20d8c48176ebb8f094c,14,43),(0xd36d6935e704ad6bb2e,14,57),(0x2b07013a15a40c581e6,15,43),(0x1e341fec0cee84192764,15,56),(0x77fe1151d2bd61e720,16,43),(0x14cd5e66d1c1daf8fd3a,16,54),(0xe90d65d2b7f5548dd02,17,55),(0x2f3c43dcbc49e3a7bc8,18,57),(0x20419dd329f23e1ac02,20,43),(0x16c5e8aff963c1f38a5c,20,47),(0xccb54c990b53e31383a,20,49),(0x16a90663ef1d9e6e94,20,52),(0x223b67de75b6690f0cf6,20,53),(0x6e5a0194d199040a9f4c,20,59),(0x339df24e057cb55c249a,21,47),(0xd0be241f210e5b51286,22,55),(0x30a3fa811dd80746044,22,56),(0xbfdc5a2f8a667f4cb30,23,24),(0x15f3e069e52887305154,23,25),(0x49ba5d530b7c867a2930,23,39),(0x17fc5f7417872f17e35e,23,47),(0x40e10959bc073094519c,23,57),(0x11c1f6a95ab2a7c6b36c,23,58),(0x307fbb57c18416337ce,24,43),(0x3b8292f1afeb96621b9a,24,49),(0xc9386895b4e09ff87a2,24,53),(0x6eee977632cdd8e1cc8,24,55),(0x24b99569eef3d360f322,24,59),(0x3632410eecd13158348,25,25),(0x1c3ea7d104242eddb98e,25,45),(0xeb390fdd6e105215c06,25,49),(0x1d1423d21032a18b780a,25,55),(0x14efc42a44f6b356762e,25,59),(0x341313f9261856b49e82,26,52),(0x116a3ff9b688900f5f6c,26,53),(0x2b1d914265d26c015fde,26,59),(0x10f8cc2485b552f3a728,28,36),(0x1a15e29e6a49d2eb18ce,28,55),(0x78a61ce86cc523bc920,28,56),(0x13c6cda6af237f27f15a,29,45),(0x1f7db2c7c19c4b16c4a,29,47),(0x20946d7f83dd99a0f28e,29,49),(0xac541a4d1fa03ca8d4,29,55),(0x3d3068ae5d159367c3e,29,57),(0x1224f07973507eba9a18,30,51),(0x88e6445101ca49568e6,30,54),(0x249b45ab998399be449a,30,56),(0x1825c52f40c636c2eace,30,58),(0x1fc62cdc302d62d8dd72,31,47),(0x36ec69cd85b544346d2,31,54),(0x247bf1ad3bf7f096993a,32,45),(0x8b897494005c8bbfb2,33,47),(0x7e7196d10cc690c7158,33,57),(0xa434a483df447c6157a,33,59),(0x90f876a08653c6b2f66,36,42),(0xb3691f4847b474d6c0,38,54),(0x30e581915df139ece71,38,55),(0x5c222bc7243a8534936,38,56),(0x314e4a46882e2af1ec3,38,59),(0x20642f9c0a16eeb81f3c,39,51),(0x15bf78124ae70a081a47,39,58),(0x48fd270c32ccfd0f0c,40,43),(0x42aea2da8dee128082,40,51),(0x252d8b9cdeed43526b3,40,54),(0x36d313041c5ed1f91ec,40,57),(0x1a674d5c56ac8a102f,41,43),(0xa3942e7e556ada905e,41,54),(0xd17967b8c44bd04eb,42,47),(0x3e6f7e5354c4bcd6169,42,52),(0x30bd41d1235d107341,42,53),(0x16726622a4b5e9bb9bd,42,56),(0x372b36e115cad00716,43,43),(0x88660f3a9dedc5da717,43,53),(0x1c9afa6914c753ff574,43,58),(0xd7dcd99b136b257fb9d,43,59),(0xf0f6ea57951e9dd3f56,47,59),(0x138962478414e5b161b9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4966

namespace W113Vega13.C08.N4969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc1db977d5679e3c6ca08,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xcb52bae185962f1ef7e8,0x100100121100,[.raw 2 0x37df75f 10 0x13002013b0139012e06]⟩,⟨2,0x1fdf1e6e084720a612ca4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xf1f39f6150cf16067080,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x3056dfd92c5c682ecf7b0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xcc815576a7589799e3d0,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013902]⟩,⟨2,0x1c759956ea209a27445a4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x2ab463a3fd8c9d95daaf4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x4899251a4ff203d8ebafc,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1350201390136013206]⟩,⟨2,0x57d4e30f6e0d58d6340c,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x1350201fa364b337d2f4b2d322c022b072a0a2903f423321e1e1903f417]⟩,⟨2,0x1dbddd9e8933d5a60ea84,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,0x411cb28bb965bf6ea6fc,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13901350132012f012c0a013602]⟩,⟨2,0x152ff03c8481dd461cc00,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x25c7df2168ccff793fccc,0x1001011210001,[.raw 2 0x1f75dfd 14 0x13b0139012d0223080133020104]⟩,⟨2,0x504181aacb0aeace44a0,0x110100201110,[.raw 2 0x35dff57 14 0x133020104013b0139012d022308]⟩,⟨2,0x6f61654a5a333acdd8ac,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x5c0f16480839469671b0,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x5664f44008789cc265700,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f022408193b1931012b012832233206320d]⟩,⟨2,0xec6e3a8c995eecb8ba58,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4969.length) := [(0x198857f3105c2b25e63d0,3,41),(0x67c719b9543395fbbf48,7,43),(0x57d15f8acd87922aac88,11,43),(0x5eaaa4a08238cc19c0c30,13,59),(0x169f39317ef3edd0e2d0,14,43),(0x411583b83f859dc6980ec,16,50),(0x577b8ef43b3a048e6972c,16,51),(0x3c1b270575a28710c7d48,16,53),(0x361843ff0116c28c8dda4,17,52),(0x15906f1b87e1ced3552f8,19,53),(0x7985c8451b4019bf0fa14,20,47),(0x1073a447d3ab8c3ae05dd4,20,53),(0x1fb7dd63edd5b83df112c,21,47),(0x90220d894e63c78698f0,21,52),(0x17c34a11c3ba584b5a771c,24,51),(0x1b98badb39f0615c392c4,25,25),(0x28fbcab377d806c162f88,25,44),(0x3a4fc3fddd8fe431e708,25,45),(0x207bf14f1bd580f3044d8,25,49),(0x32a14363942459fe04804,25,52),(0x3e45949f392aad4b88784,25,54),(0x124312ed88f638b06196b8,27,51),(0x43e205a38105113b96aa4,27,54),(0x9a9e6096ec319df3e0198,28,59),(0x29695ea16219d9121acbc,29,29),(0xe832ad7dca8fe586c4254,29,45),(0x9b3ec0aca5c07d40bfda4,29,47),(0x21249e76d723b133605b0,29,49),(0x41a9af602d8fbe65b940c,29,53),(0x47c2b4c51b643af8dc668,29,55),(0x1bd6f8bbd1c90374b72c8,29,59),(0x478f0294f5c65049efd8,30,52),(0x43084ebef6533181a87b4,30,54),(0xc5debde80c5eda74b824,30,58),(0xa81500a7a1fb9cdffbac,31,31),(0xa8445c7bd2179fad16c14,31,47),(0x543f59491ba246cb0b2c4,31,50),(0x47145b19d3ee8864c32d8,31,52),(0x15d4c10db54ee21f41ea60,32,36),(0x1be787637fb5d65d28a8,32,52),(0x16eff1577321f31130c558,33,51),(0x17dff97661818b165d41c,35,40),(0x1291ef8cd30817e7cde9c,36,38),(0x2b91f5256f44ebac0313c0,36,48),(0x22738e11d4fed54da34e,38,51),(0x145ebd0706b85f53d4c08,38,54),(0x17cf7a33bb71db475456,40,43),(0x3c0b09d7c4cc0c680b44,40,57),(0x2f007aa6c7859a59bcd4,40,59),(0x1453cc54790ba26383a64,41,51),(0x3ee91d0c49af54f7779c,41,54),(0x105754dd7b1e70314b9cc,42,47),(0x863630e5eac5ce9fb15c,42,51),(0x134cfc920b3369855e620,42,52),(0xada9e28c5f6f50a6820,42,53),(0x853ee09ccb39d3a356b4,42,58),(0x1a0305fa04d1c2a5f11,43,43),(0x133cae73cb1e3801647a,43,49),(0xae57cb7be997f837c388,43,50),(0x147e3c877071b46b21586,43,52),(0x314a417aa33c61c3cf80,43,54),(0x2e5d8a1bb4a6570e54,43,59),(0xccf13684a0a6bbfaa3e2c,44,44),(0x74f83eaed5ea4cb3cd63e,44,55),(0xb965e794f942edbca96f,45,45),(0xb0ddbacb92dbcf58cacc8,45,47),(0x27673807d422a9f336b886,45,55),(0x1274486b4f4603e13be5d4,47,55),(0x8fe4933ea6ab9b57d1282,48,50),(0x115db07261614b5338381a,50,50),(0x98cea4884f24d1e1be0da,50,52),(0x8fc61d324e7394f85628f,55,55),(0xbf399b019ab48299043e3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4969

namespace W113Vega13.C08.N4972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35357e6,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x17e9783,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x640f76d,0x100100110200,[.raw 2 0x37df5ff 20 0x13c013b0132060138013701360132012f02030c]⟩,⟨2,0x586ac6c,0x100100111200,[.raw 2 0x37df57f 14 0x130020138013701360132012f0a]⟩,⟨2,0x5d0cd7a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xf42193,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x2b51cfa,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x73f3bbe,0x110101011002,[.raw 2 0x35ddd7f 21 0x13d022404193419321931192f012b012a3223320f]⟩,⟨2,0x3e8805d,0x110201011001,[.raw 2 0x35fdd7d 16 0x13d022404013901340132012f012c0a]⟩,⟨2,0x2163b32,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xc06a19b,0x1000100121100,[.raw 2 0x1fdf75f 34 0x135021936048d2f192e048d2c172b0129022601e61e0a1d0a1b141a03b80d08fe19]⟩,⟨2,0x53512b,0x1001210100110,[.raw 2 0x1f777d7 16 0x13901340132012f012c0a013d022404]⟩,⟨2,0x24e068,0x1001010100112,[.raw 2 0x1f777d7 21 0x193419321931192f012b012a3223320f013d022404]⟩,⟨2,0x7ca603d,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1380132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4972.length) := [(0x58f48,0,0),(0xb1b1b,0,1),(0xb1b13,0,2),(0xb1ae4,0,3),(0xb1f6e,0,4),(0xb1b42,0,5),(0xb1ab9,0,6),(0xb1b58,0,7),(0xb1ac9,0,8),(0xb1a8e,0,9),(0xb1a94,0,10),(0xb1b48,0,11),(0xb1afa,0,12),(0x58e8c,1,1),(0xb1b66,1,2),(0xb1c11,1,3),(0xb1ab9,1,4),(0xb1c67,1,5),(0xb1c80,1,6),(0xb1ad7,1,7),(0xb1d09,1,8),(0xb1d92,1,9),(0xb1d29,1,10),(0xb1a71,1,11),(0xb1bad,1,12),(0x58e30,2,2),(0xb1c33,2,3),(0xb1b85,2,4),(0xb1b8b,2,5),(0xb1c14,2,6),(0xb1d5b,2,7),(0xb1b1e,2,8),(0xb1b87,2,9),(0xb1bb1,2,10),(0xb1e29,2,11),(0xb1c81,2,12),(0x58e39,3,3),(0xb1aec,3,4),(0xb1c38,3,5),(0xb1c31,3,6),(0xb1c3c,3,7),(0xb1c4b,3,8),(0xb1c30,3,9),(0xb1c5a,3,10),(0xb1c56,3,11),(0xb1c2e,3,12),(0x17cbafe8,3,29),(0x10db98b9,3,39),(0x61400247,3,60),(0x58f92,4,4),(0xb1afe,4,5),(0xb1b0b,4,6),(0xb1b56,4,7),(0xb1abe,4,8),(0xb1a83,4,9),(0xb1a74,4,10),(0xb1b36,4,11),(0xb1b56,4,12),(0x58e3d,5,5),(0xb1c4f,5,6),(0xb1ba4,5,7),(0xb1cd7,5,8),(0xb1cbc,5,9),(0xb1cac,5,10),(0xb1b34,5,11),(0xb1c04,5,12),(0x58e06,6,6),(0xb1bf9,6,7),(0xb1c5a,6,8),(0xb1c29,6,9),(0xb1c2b,6,10),(0xb1bf3,6,11),(0xb1c09,6,12),(0x58efb,7,7),(0xb1aa8,7,8),(0xb1ad1,7,9),(0xb1afe,7,10),(0xb1e52,7,11),(0xb1d16,7,12),(0x58ed2,8,8),(0xb1d5b,8,9),(0xb1d63,8,10),(0xb1a45,8,11),(0xb1b7b,8,12),(0x58ea3,9,9),(0xb1d1a,9,10),(0xb1a12,9,11),(0xb1b8a,9,12),(0x58ea8,10,10),(0xb1a68,10,11),(0xb1b90,10,12),(0x55f00708,10,54),(0x58fc1,11,11),(0xb1d3a,11,12),(0x58e3f,12,12),(0x64d2a12,12,43),(0x5696090,12,47),(0x135f1bd7,12,57),(0x21ccf6d1,13,45),(0x3aa4cb23,13,52),(0x1534f0e,13,54),(0x96cbaf3,13,61),(0x28b8d70,14,57),(0x1755ac4e,15,36),(0x3be0a96,15,54),(0x5216a46,16,53),(0x2a90fdff,16,61),(0x77edb6,18,58),(0x2c3f548c,20,52),(0x6472560,20,58),(0x87d2257,21,58),(0x5dae835,22,58),(0x96219fb,24,51),(0x211304e,24,52),(0x731fc5f,24,53),(0xb8ff6e0,24,59),(0x1b69d78,25,25),(0x78e6ab,25,43),(0x4af9f1e,25,52),(0xfead33d,25,55),(0x21961be,25,58),(0x1954f723,25,60),(0xa6a9d21,26,52),(0xde0e900,28,36),(0x3391ebe,28,54),(0x2a2004f,29,45),(0xa71f434,29,61),(0x30409769,30,36),(0x148633ba,30,52),(0x12f89c2,31,61),(0x1008245,32,36),(0x11825af2,32,52),(0xb9d5154,33,36),(0x558b42c,33,52),(0xd7f41f,36,40),(0x16f2bf5,36,43),(0x270810a4,36,48),(0x15b81320,36,51),(0x8e1ebfc3,36,59),(0x6a162656,39,45),(0x237065d1,39,54),(0xa1ae8e,40,45),(0x14e470f,40,47),(0x176cb47,40,60),(0x1ad7ef0,40,61),(0x583ce5,41,54),(0xa15c5,41,61),(0x46290,43,43),(0x2b5dc8,43,50),(0x1ae76b7,43,54),(0x5c0fd46e,44,45),(0xd00a6cb,45,53),(0x1436e6cb,47,51),(0x1c34ef5b,47,57),(0x501e4750,47,59),(0x55d6172c,48,53),(0x2c5839b2,49,58),(0x5d7aab,50,52),(0x342b015,50,57),(0x70c4b00,50,58),(0x19645b44,51,60),(0x22b59c07,54,58),(0x15fb4290,55,59),(0xb13e97c,57,58),(0x4c9d7fc4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87974,![2,-20,16,0,8,-10,-4,28,-24,-24,-21,40,11]),(0x66e4389,![0,0,4,0,0,-4,0,0,-1,-1,-1,2,2]),(0xb051d,![39,-4,30,0,-31,-8,20,-26,13,13,14,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t4972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4972

namespace W113Vega13.C08.N4974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x27bf6b985a06065d67f8a0,0x10110120100,[.raw 2 0x3dd77df 40 0x1af3e323d01963c01af3b019639192f0b2b012932270526461d3c183c0d03901b01360135013206]⟩,⟨2,0x1728f95f7f3463d0624ac12,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x3465ca48c4ce450a1d4cb4c,0x10112101100,[.raw 2 0x3dd775f 10 0x13e0138012d06013202]⟩,⟨2,0x2da4316d5b9fd86db435e24,0x1020110100100,[.raw 2 0x1fd77df 10 0x1390201360135012e06]⟩,⟨2,0x7f26c0b9d0031e95cb892ce,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x53e9ae2a8c2aa266ca78460,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1360135013206013b020704]⟩,⟨2,0x1b1fd00917773413fd7390,0x1101001010012,[.raw 2 0x177ddf7 32 0x13202323e4b3b323919347d3319314b2f072b02281927321f3c171e1602931b]⟩,⟨2,0x146c4cef7af18dc016be5b8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x6b0223e7f76bebe1a7a239a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3a426b263c09af5cd03568,0x110100200100,[.raw 2 0x35dffdf 31 0x13b02643a01b436693532344b324b2c06283221461a7a191417141403c719]⟩,⟨2,0x372bb41ad896670b1b61bb0,0x100100110200,[.raw 2 0x37df5ff 18 0x13c013b013206013702360135012f020c0a]⟩,⟨2,0x196dc50c73cffec4b8fe05c,0x1010210100100,[.raw 2 0x1df77df 28 0x139027336553555343732192f3c2d372c012b0c21181d021a019117]⟩,⟨2,0x3c9af909bdb5323287ea6da,0x1000120110100,[.raw 2 0x1fdf5df 11 0x193d012b01261907013602]⟩,⟨2,0x2c7b0c05df6e7b5f2729d7a,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,0x66ec77798ff540826767fe,0x1000100121100,[.raw 2 0x1fdf75f 34 0x135021936048d2f192e048d2c172b0129022601e61e0a1d0a1b141a03b80d08fe19]⟩,⟨2,0x2c3fc302f7f41a9eef37264,0x1000200111100,[.raw 2 0x1fff55f 19 0x135021e3d05392336052d01280c1d0a1b3c0f]⟩,⟨2,0x52c36dbf0114948a0a5f1f0,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x1350201963b01c836192e012b032a022901263223141e0a1c141a3c1901fa19]⟩,⟨2,0x2783a6439afe33ed190a934,0x1001011211001,[.raw 2 0x1f75d7d 19 0x193e19321931012b0128190b013b0134012e06]⟩,⟨2,0x45f95be0e6c2bc782ac5e98,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1611761113d2546cec618ea,0x100101110200,[.raw 2 0x37dd5ff 44 0x2de3e01c83d01fa3b7d3702ac3202933002c52d072b02280a261e1f14190a0e04a61b01360135012f020c08]⟩,⟨2,0x1057374e0cb0f85d9c4d066,0x112011001011,[.raw 2 0x35f5f75 14 0x13602013901350132012f012c0a]⟩,⟨2,0x9c71be3e74baa9134497eb0,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193e19321931012b0128190b]⟩,⟨2,0x1a326d12570c4b07fa1ab0e,0x1001011111002,[.raw 2 0x1f7557f 21 0x193e19321931012b0128190b01330132012f022408]⟩,⟨2,0x28f7bc7acefc84aef747ec,0x111010001211,[.raw 2 0x3577f75 31 0x191362835373332322d305f2f022b0221021a16181410140e019619013702]⟩,⟨2,0x1ec7bf3dcb5debc79afd8fe,0x1111010000211,[.raw 2 0x1577ff5 25 0x19333232322f012b01280a181410140e4b11013e0135012d06]⟩,⟨2,0x15a274601acbab461aab148,0x1010010101112,[.raw 2 0x1df7757 30 0x7d3b01af3a4b367d3432320c2b0228141f5a16141001960c02de17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4974.length) := [(0xff28cff061802b37bd02388,14,50),(0x8b029c62913b997980c2c8,15,43),(0x8e3345045340f9ef80d8f82,16,50),(0xcff0a05a6dc9fb40568df88,16,51),(0x17846885c3bf18edc85807a6,18,61),(0x81e5b5e9d56f280fed863fa,19,52),(0x697db6a8248cdf738163058,19,62),(0x819221c6927ea998f8130b8,20,53),(0x95eb101b15c77ebe72aca6,21,45),(0x13c3f80642c505e29c3b9928,21,47),(0x50afdda42721e796f5bcad6,21,49),(0xc2f0cc83e029afb87703b40,22,56),(0x680ee0af8af5f881a40ef46,23,45),(0x3cdc90571d28c560cb35376,23,59),(0x93e8055df554a5f8226204,24,40),(0x2fc0cbcbfaa1695dd47a6d1c,24,51),(0x4e183393b934185d113380a,24,62),(0x1f3feff3d6018281bcb02e0,25,25),(0x47d2c416e8a98eed7bdf6fe,25,49),(0x11be03c2078bddedcc9afe0,26,36),(0x687e2ae5432802f918d546e,26,52),(0x17407cfa35081482a65834ca,27,62),(0x436acabfd0de2951cb711aa,28,53),(0x5674d98ecbf2615ca3d7944,29,29),(0x4407c208524c469c44128ce4,29,45),(0x152acfda35160e6227092b9a,29,47),(0x14a60bb4c4a1fe6a6b8c3858,29,53),(0xa7e2519374ee35cdebfe38c,30,59),(0x10ab1f53470683c617257786,30,61),(0xb0bea2195b095749be36e40,30,62),(0xb8f69df85244367e621880,31,31),(0x791f4a71469e4f3c307a22,31,43),(0x41d5586e3e58bd14c38a868,31,50),(0x6bfd6ebcf5964c8001f021e,31,51),(0x270aaee776f4933eeb0bfa40,31,54),(0x2c02f50e368bb77debe01a4a,31,59),(0x13cbb003aa36c64079830b3c,32,36),(0x1532df3279caddd1330c0794,32,45),(0x204b31467a74535f4ba3bb1c,33,51),(0x4c9ddac3ce8d8920a80f9ba,33,59),(0x90e22d133d864e9233c30a6,35,40),(0x65003e86c1608302c2ef60c,36,38),(0x23600db7924b8b4c98ff474,36,43),(0x380189df124119c638aae,38,40),(0x98d686d4edd00d71b032b,38,43),(0x29c4bea7172517bff0f2cd,40,43),(0x18aa205f49f56383dac9d4,40,49),(0x2bc134f93ecbec1c4634881,40,54),(0x18510eb2b47e328665d6571,41,51),(0x102ec96e2f15607820792a3,41,62),(0x271187cb8537cc8e72a0279,42,45),(0x3bf9db6086665e0d4795144,42,47),(0x14c2857aed15a7ffe9644a4,42,52),(0x394d1ade337569d8e27b550,42,53),(0xab199239ef7c33aa738374,42,59),(0x18440094876949a02062354,42,61),(0xb5b9cad5af2a2f9673c46,43,43),(0x3a5566f9ddd5a938acebc8,43,48),(0x2d9092c0640d6af899ad7ee,43,50),(0x2df6b7ece41c12785a2d47f,43,52),(0xf7ab92130fffe7584510d,43,58),(0x1c8dda499e85d47a8aa1e2,43,60),(0x2171a33ce37280c02f8800c,43,61),(0xcc68f898787c003ccf13e94,44,44),(0x227f37264b74925881300b85,51,61),(0x179041b952cb5c457bfd187,55,59)]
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
theorem conclusion : AffineWireTree.Solves t4974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4974

namespace W113Vega13.C08.N4976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,37150,0x210110100100,[.raw 2 0x3dd77df 12 0x13b02070401360135013206]⟩,⟨2,39220,0x2010110100100,[.raw 2 0x3dd77df 10 0x1390201360135013206]⟩,⟨2,74785,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x23fa9,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,10806,0x1020110100100,[.raw 2 0x1fd77df 10 0x1390201360135012e06]⟩,⟨2,40871,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,12413,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x211b7,0x210110001110,[.raw 2 0x3dd7f57 21 0x13f02193b1937193632321931012b012832233211]⟩,⟨2,90175,0x100100110200,[.raw 2 0x37df5ff 20 0x13c013b013206013a01360135012f012d020c0c]⟩,⟨2,56347,0x100100111200,[.raw 2 0x37df57f 12 0x13002013a012f012d020c08]⟩,⟨2,24240,0x100101110200,[.raw 2 0x37dd5ff 18 0x13f0137012d02230801360135012f020c08]⟩,⟨2,89174,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,36934,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1350201390136013206]⟩,⟨2,16513,0x1000120110100,[.raw 2 0x1fdf5df 11 0x193d012b01261907013602]⟩,⟨2,11705,0x1010210100100,[.raw 2 0x1df77df 28 0x139027336553555343732192f3c2d372c012b0c21181d021a019117]⟩,⟨2,55408,0x1201001110001,[.raw 2 0x1f7d5fd 21 0x193b1937193632321931012b012832233211013f02]⟩,⟨2,0x1d9c2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4976.length) := [(3833,0,0),(7519,0,1),(6458,0,2),(8225,0,3),(9945,0,4),(8187,0,5),(7616,0,6),(8954,0,7),(7987,0,8),(7820,0,9),(9489,0,10),(7682,0,11),(7430,0,12),(4569,1,1),(9019,1,2),(8230,1,3),(8036,1,4),(7842,1,5),(8553,1,6),(7255,1,7),(7772,1,8),(7893,1,9),(8114,1,10),(8427,1,11),(7925,1,12),(4375,2,2),(8253,2,3),(8235,2,4),(7801,2,5),(9077,2,6),(7738,2,7),(8409,2,8),(8290,2,9),(8185,2,10),(8230,2,11),(7398,2,12),(4027,3,3),(8240,3,4),(8066,3,5),(8050,3,6),(8045,3,7),(8066,3,8),(8059,3,9),(8018,3,10),(8073,3,11),(8033,3,12),(55532,3,40),(0x82ee4,3,57),(3951,4,4),(8140,4,5),(7803,4,6),(7165,4,7),(7336,4,8),(7857,4,9),(8128,4,10),(8793,4,11),(9031,4,12),(4177,5,5),(7687,5,6),(8721,5,7),(8202,5,8),(8085,5,9),(8312,5,10),(7879,5,11),(8163,5,12),(4696,6,6),(7530,6,7),(8721,6,8),(8621,6,9),(7094,6,10),(8303,6,11),(7846,6,12),(0x6f908,6,23),(0x5571d,6,25),(0x1b1f13,6,36),(0x2fde3,6,47),(0x1ea96,6,56),(4551,7,7),(8567,7,8),(8480,7,9),(7823,7,10),(8004,7,11),(8928,7,12),(4488,8,8),(8779,8,9),(7338,8,10),(8069,8,11),(8281,8,12),(4293,9,9),(7551,9,10),(8006,9,11),(7994,9,12),(4094,10,10),(8153,10,11),(8687,10,12),(3929,11,11),(7586,11,12),(3708,12,12),(0x24ed86,12,47),(29961,13,43),(49994,13,58),(0x515b2,15,53),(0xab3da,18,53),(379,20,43),(36294,20,58),(0x6f12b,21,47),(15056,23,25),(89902,23,45),(0x30bce,23,47),(0xaaabf,23,51),(0x4d447,23,53),(0x2a285,23,54),(95646,24,53),(0x4785e,25,25),(0x89239,25,45),(0x334c7,25,49),(0x3f313,25,51),(0xa41d1,25,53),(36681,26,53),(0x61de3,27,54),(0x45815,27,58),(74421,28,54),(26089,29,43),(0xb6bb1,29,45),(0x6f216,29,49),(21858,29,55),(0x828aa,29,59),(15674,30,54),(43732,31,58),(0x56702,35,36),(14304,36,38),(0x160cfb,36,47),(55755,36,49),(0x1883dd,36,51),(0x24afe,36,59),(0xccbca,36,60),(52,40,43),(33280,41,58),(45553,42,53),(5699,43,44),(5075,43,50),(22103,43,53),(48938,43,63),(0x2baaf,45,51),(42999,45,56),(0x82165,46,61),(0xa8ccd,47,49),(0x11eeb1,47,51),(0xd65f0,47,56),(0x24d71,47,57),(81750,50,50),(0xddce0,51,55),(0x41127,51,60),(0x4263a,53,62),(0x3164c,54,54),(0xb56b4,55,56),(0x3e94e,58,62),(0x7b5fe,58,63),(0x2af04,59,61),(0xc5105,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51046,![2,2,-2,0,-1,2,1,-4,2,2,3,-4,0]),(53053,![4,0,2,0,-4,1,0,-2,-1,0,-2,1,3]),(49,![40,-1,20,0,-36,5,-5,-17,-7,2,-20,15,31]),(158,![24,13,-6,0,27,-1,-35,-18,-40,-31,27,0,0]),(935,![13,-29,-29,0,-12,20,-29,40,7,3,13,-9,16])]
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
theorem conclusion : AffineWireTree.Solves t4976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4976

namespace W113Vega13.C08.N4977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x6aa35b0df9113cfb14e4386,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4805175876c5dc1c70921aa,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,0x51810acd533c16b45c8f1d6,0x1000200111100,[.raw 2 0x1fff55f 23 0x135021e3d1e36052f052d01280525021f0c1d081b3c13]⟩,⟨2,0x8fa65d104fe8e22582a33c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x228a599dc8df2bff2c3994c,0x1000120110100,[.raw 2 0x1fdf5df 11 0x193d012b01261907013602]⟩,⟨2,0x15857e6044d5f98342640c,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1390135012e06013602]⟩,⟨2,0x11b7d68cee4d8c37de07dea,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205390f382833142f012b081f021e06190a1702162d15]⟩,⟨2,0x35f212e3b5e2f046556fe8,0x12110101100,[.raw 2 0x3dd775f 10 0x138012f012c06013202]⟩,⟨2,0x647bf2e4d78ed929c6c94e,0x1020110100100,[.raw 2 0x1fd77df 10 0x1390201360135012e06]⟩,⟨2,0x539eccff799855c49378112,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201390136013206]⟩,⟨2,0x34585cbe6c0f8d6d985daa,0x10110120100,[.raw 2 0x3dd77df 14 0x13c0139012e0601360135013206]⟩,⟨2,0x683390c0dea97b9ce4d0d50,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x188b0c456f08688a6956bf8,0x10110101102,[.raw 2 0x3dd775f 25 0x5390f382833142f012b081f021e06190a1702162d15013202]⟩,⟨2,0x2af534020a72495df8ca8d8,0x110100200100,[.raw 2 0x35dffdf 31 0x13b02643a01b436693532344b324b2c06283221461a7a191417141403c719]⟩,⟨2,0x4430f3b2ceee23654cfaac,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x8c115a1a049ca236589a4,0x100100110200,[.raw 2 0x37df5ff 18 0x13c013b013206013702360135012f020c0a]⟩,⟨2,0xe37ee6bcd473e9593570b4,0x100101110200,[.raw 2 0x37dd5ff 20 0x13c013b013a0132012d0a01360135012f020c08]⟩,⟨2,0x2643265f5285240da465b3e,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1c27bc46bd18acd17d8030a,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13f0219363230192f012b0129141e0a1414106411]⟩,⟨2,0x51451564e1a8f591bbdf57e,0x1001001211001,[.raw 2 0x1f7dd7d 33 0x13f0136013506143d053c193b05361e301e2f01290c1e021d02190810080d4619]⟩,⟨2,0x17d8057686fefa65b9d8cba,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x166bcd2af94724acca25a84,0x1001001110002,[.raw 2 0x1f7d5ff 30 0x13f022d3e32362d30282f042b0221361f041b021802161214281001be19]⟩,⟨2,0x190a737885ce1c19ab06146,0x1001001111002,[.raw 2 0x1f7d57f 27 0x13f01360135060a3d0a3b142f142d012b081f021b0e10040d2d13]⟩,⟨2,0x19df39ee5dc30af07a7f6c2,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xd3ce60bc6b90da3ffd3394,0x111010000211,[.raw 2 0x3577ff5 27 0x53e053b0a360f30142f02190210040e020d191301370136013506]⟩,⟨2,0x5b8fcc6743d168e4fd34ba,0x111010001211,[.raw 2 0x3577f75 25 0x53e23360f3505321430192f02160210020f040e2315013702]⟩,⟨2,0x1e56ba42d749d68659b784c,0x1000210100110,[.raw 2 0x1ff77d7 26 0x13d02193f32380196367d351933322d022b0226281d0a0e7d15]⟩,⟨2,0x17af364b4b11c148b8f0e08,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c0401370136013006]⟩,⟨2,0x7fd05badeb4383f2adb6ec,0x1011111002,[.raw 2 0x3f7557f 18 0x13f013c01360601330132012f0224020c0a]⟩,⟨2,0x2645df4bda3970c130cb5d6,0x110110000112,[.raw 2 0x35d7fd7 27 0xa3d0a3b142f142d012b081f021b0e10040d2d13013f0136013506]⟩,⟨2,0x586c0a3d1057908cc7ded5c,0x110110001112,[.raw 2 0x35d7f57 30 0x2d3e32362d30282f042b0221361f041b021802161214281001be19013f02]⟩,⟨2,0x135568c9e0b49bc180dc132,0x1010010100112,[.raw 2 0x1df77d7 35 0x7d3d7d3b01963a6439643664320c2b012a01293c160a100a0e02ac1901360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4977.length) := [(0x31fe96925041af494810780,3,40),(0x1c67c3efc89beda1441e6bc,13,13),(0xfb59893c46f07ef75ddf2e8,13,50),(0x7c033b8bb2211d0f1bb840,14,14),(0x27011def09fc3052c1def74,14,58),(0x3856712ad0cef83898fd460,15,51),(0x81e246878ef6572b9aea50e,15,53),(0x42d5d26bf28bd9b916794b8,16,16),(0x29fa22ddbb8375d0b81574,16,43),(0x475b83608e0b0f2e2aa40f6,16,50),(0xd2cd77712333f48b7e209d4,16,51),(0x171864b64bb952d1620f73de,16,53),(0x1af17203f1bfac7b1d55c58,16,62),(0x6a3515f625b9f73d657b460,17,52),(0x92ac94fa8de25ab877ddbd4,17,61),(0x551b1485516c9c1343435c,20,20),(0x8b2322fe78ddb2e1d909b16,20,47),(0x220f0d5f4512279b855144,20,49),(0x2329e6d7c254126ec7531dc,21,54),(0x96472b772cc29fa2f3209ae,23,44),(0x16267bcd5a424fb5406cb2c4,23,47),(0x538887b0283720251b11584,23,63),(0x5f686345b422ab410ade9c0,25,25),(0xafb141a61924e3f4f64120c,25,44),(0x3a61a22dcbc6d9bca73968e,26,53),(0x1ab788247d2abb218a69112,27,55),(0xba128fd70809ebb5512aac,29,29),(0x2f4d38b0987d4ff1ad9b806,29,44),(0x1caa6e8bac31e5fa37eb54f4,29,45),(0x74f3c0c28a712583e2c766e,29,47),(0x16faba5300599616f961c28,30,30),(0x2879d88bb9fac30a84028ac,30,32),(0x78e7723fc3253f1c3bf78,30,44),(0x4d1071fa83a0284642c492,30,59),(0x7075ae6e12a1ef1fa07ab00,31,31),(0x76b90cbe052a19ca1cea0ea,31,47),(0x77fb85f3b386134660c3380,32,44),(0x1a8c0dba66f29ead3cc2e7d2,32,45),(0x12233888d29ae1ac2e2abadc,33,51),(0x1a2eb4f310f5044e1a147e0,36,38),(0x168dd4d44016a595acfcc07,38,54),(0xc9d7ae76347b7bea1131d1,38,56),(0xdb7c76db5b56371c1662d7,38,63),(0x225587c82e85c929f43178,40,43),(0x16f461d84ee78c9260e39ae,40,53),(0x5a4eaf97aa2842159ec176,40,58),(0x122e2de60c1cb47d05ddb59,40,60),(0x65584a2449f57da9041ed2,40,63),(0x1e05259b7f0618d7f410e43,41,51),(0x6ffa99ae239d0482242544,41,59),(0xd73ae4a772a4070ebc2f58,41,63),(0x3d0f14a7557b53e1df21668,42,47),(0x1f76c878846c5784d1521ff,42,53),(0x5858c7ba7609bb145639ac,42,58),(0x9eba689966fcfdc3e8477,43,43),(0x37a56b4bbac83a7ef304eb1,43,50),(0x19775e4e51984a9b2d1cd83,43,53),(0x319af35cd497fba12c1b443,43,58),(0x1ac417de4fbc48e98f4176f,43,62),(0xc4858cc2199bd4d39c22491,44,55)]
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
theorem conclusion : AffineWireTree.Solves t4977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4977

namespace W113Vega13.C08.N4978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x12a0c7f6036d27150,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0xa8f3076c94dc0c090,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1e72089874c17c58,0x1000100121100,[.raw 2 0x1fdf75f 34 0x135021936048d2f192e048d2c172b0129022601e61e0a1d0a1b141a03b80d08fe19]⟩,⟨2,0x3fe311b32af1b0a50,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x1350201963b01c836192e012b032a022901263223141e0a1c141a3c1901fa19]⟩,⟨2,0x2b380a86b2f5af6f8,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,0x10e1b81101a5e7808,0x1002100110100,[.raw 2 0x1fdf5df 25 0xa3c0f3b05370f3505320a2f041d04190a1802111e15013602]⟩,⟨2,0x1bfb670bb027cce78,0x1201001011011,[.raw 2 0x1f7dd75 10 0x132020304013b020704]⟩,⟨2,0x85b3e9d83d3c7470,0x1001011211011,[.raw 2 0x1f75d75 31 0x643a4b3632344b324b2c06283221461a7a191417141401d20303c719013b02]⟩,⟨2,0x19f99306767b731b0,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1390135012e06013602]⟩,⟨2,0x41d2ec6e33a970e80,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x17e35c78d3567ee88,0x100100111200,[.raw 2 0x37df57f 31 0x130027d3c4b3a4b37193201962f012b01261e1f1e1814170a0e0a0d01c819]⟩,⟨2,0x65dbc1b61f19405c8,0x1012010000111,[.raw 2 0x1df7fd5 25 0x283c1438143514343c2f012b081802140a0e080d5515012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4978.length) := [(0x1c3fd41c114bb0880,3,41),(0xae472e046713751a,13,43),(0x4e78f05822dc8f700,13,49),(0x7b6577b7d4afcb5e,14,43),(0x43e69b33e9fdb9ec0,14,58),(0x73d62c63592df9b4,15,43),(0xc625f20e610808b0,15,57),(0x243d515cfc0290ac,16,43),(0x117a0234a471f49c0,16,57),(0x388ab8a5f082866c0,17,58),(0x1eebc8b8424325510,18,25),(0x2c29efd5776839b48,18,58),(0x8d4d804b56ed95e8,19,58),(0x7e853778d4a1da208,20,47),(0x8714581f4398b420,20,52),(0x4d8a41e4a9259dc20,20,55),(0x1d619ee71fc4d59380,20,60),(0x11eda80cc0060c5470,21,47),(0xbe3bbd0a1327d240,22,36),(0xaeb58bf3044349130,22,52),(0x9e3f6cb37d1de1238,22,58),(0x13c594ea3be6eaa90,23,25),(0xdba11086820907e0,23,29),(0x7ec17f4aefecc6430,23,39),(0x180fe75262ac347900,23,44),(0x19ccbf5fab60a906a8,23,47),(0x94ce00a1e5d394e80,23,52),(0x434a3b77bd44b2920,23,53),(0x567ce8b94441e2b8,24,43),(0x50a39baa54c2f24a8,24,49),(0xfc81e59864216d358,24,53),(0x2af75f7670459ffd0,24,56),(0xabf6ac653226c8138,24,60),(0x23d3b634d6ea1de40,25,25),(0x841607f20a40d2288,25,44),(0xb41e059620e481e48,25,45),(0x1d759d2c5c0bbd60,25,53),(0x8f81612eda86843d0,25,55),(0x27fd478ad234bf510,25,60),(0x1c0ab24bfd5b0a5be0,26,36),(0x7869102615d86cee8,26,52),(0x280aa3c074cb0c770,26,60),(0x7e85d0ffed3446c20,28,36),(0x960f0df9e924810a,29,43),(0xa294c1a6c5eee7780,29,45),(0xdfec7ef12f28f6d58,29,49),(0xd752bbbb1e407800,29,51),(0x2e837f72702554798,29,55),(0x127fb43c63349c148,29,59),(0x8717b6e5d438d3188,29,60),(0x2c26726ce6567a8780,30,36),(0x112e31940c18183250,30,45),(0xe2e538fcd68be4600,30,54),(0x60d927ef519fc5c28,30,59),(0x8d806bc0611aeb130,31,47),(0x933beaf4834a059c0,31,59),(0x8087f8a7cf217e60,32,45),(0x5f0e2601ba4428f80,32,60),(0x5b71f033dff9fe108,33,54),(0x16cd878f890d34760,36,42),(0x24877fd8f37cd678,38,53),(0xfe986e063d4b9d28,38,56),(0x1652535282cae63984,39,59),(0x2a57c3d5f42c65b3,40,43),(0xa7125ce460b87a08,40,52),(0x24cb925536b77b28,40,53),(0x135c4a4f8b5a4d564,40,54),(0x8d430590a4526cc,42,43),(0x8f975e66cd3d720,42,52),(0x71d7e6dab9fc1484,42,53),(0xce488d6add86d868,42,58),(0x37ce665d55e76c8,43,43),(0x31c5dade527d09b7,43,45),(0x6aa0a8217ec45eb1,43,50),(0x3b5df9cbccbd5bfe8,43,53),(0x381ee8678040b30cb,43,60),(0x7604da3800ca62e64,47,47),(0x83b2fcaafe1e60e00,47,60),(0xd9844b6ba474ca70,57,59),(0xdcff919b1db27e41c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4978

namespace W113Vega13.C08.N4980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x102cc3ec8268a598c776326,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1350201390136013206]⟩,⟨2,0xd398a01eb6fd503b75867a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2c6bf4b1888c8072c632d4,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x135027d3a01fa364b337d2f642e0a2a0629042804a623641e0a1c501904f119]⟩,⟨2,0x7301b315403704323b55a2,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201390136013206]⟩,⟨2,0x2ca5a660c7a69e18451a66,0x1101001010012,[.raw 2 0x177ddf7 25 0x1320205390f382833142f012b081f021e06190a1702162d15]⟩,⟨2,0x50d0e334423fa4896ab8d0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x18a9b512fc74439b5dbfe,0x2010110100100,[.raw 2 0x3dd77df 8 0x139020132020304]⟩,⟨2,0x25cb5447c9477442e5ac82,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013902]⟩,⟨2,0x1f7bfa7a651f9242aae3b2,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x20fcb62ccd9ed29ab365da,0x110101201100,[.raw 2 0x35ddf5f 21 0x133020604053b053a0527021a04190210020d0f0f]⟩,⟨2,0x471b4f6cc57ff4cbb4be22,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x6b5424e7a92d91a9d8af4e,0x1020110100100,[.raw 2 0x1fd77df 8 0x13902012e020304]⟩,⟨2,0x44f982738e9d920e9d5b24,0x1001010110002,[.raw 2 0x1f775ff 18 0x13b02070401330132012f0224020602030c]⟩,⟨2,0x30264d7f709e34fb26e8ca,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013802]⟩,⟨2,0x6b19e429dfbf12f50bdb2,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13b02070206060133020104]⟩,⟨2,0x19ec07461175c9d0e35926,0x1001010210011,[.raw 2 0x1f77df5 21 0x53b053a0527021a04190210020d0f0f0133020604]⟩,⟨2,0x655baa89f662064de61210,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x12d92ff90947547cb7fee,0x12110100100,[.raw 2 0x3dd77df 12 0x139012f012c060132020304]⟩,⟨2,0x42b3773336cfa35fa6c1ca,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x21b64ad3a897eafb26efe,0x110111000112,[.raw 2 0x35d5fd7 34 0x323a32394b373234082b032a501f461e141d281b0a10280e1e0d03901b013b020304]⟩,⟨2,0xbefed74cdff810a0a56b88,0x1001000111002,[.raw 2 0x1f7f57f 34 0x13b020304323a32394b373234082b032a501f461e141d281b0a10280e1e0d03901b]⟩,⟨2,0x9a43e687ee1f78c5fb1b14,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x3e40be985dc7c876fc182e,0x1001000211001,[.raw 2 0x1f7fd7d 32 0x13b020304193a32394b3719324b304b2f192e032a0229781e0a191e0d029319]⟩,⟨2,0x6f4c6777d79b43c44d5c7c,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x13b020604143a4b360196305f2f03294b273e1e081d081c101a5410080f039019]⟩,⟨2,0x43a83406e25d3afef5a0f6,0x111011200011,[.raw 2 0x3575ff5 32 0x7d3a01fa364b337d2f642e0a2a0629042804a623641e0a1c501904f119013502]⟩,⟨2,0x704e50a5591c39e10c1170,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x11bc3df29f6e9b8ea906ba,0x1000210101110,[.raw 2 0x1ff7757 23 0x13402193b32381936322d012b01260a201e1d0a0e6413]⟩,⟨2,0x5a367b281c8acbe4129234,0x111010001211,[.raw 2 0x3577f75 30 0x6936373332322d305f2f022b0221021a16181410140e5003019619013702]⟩,⟨2,0xd1acc7d92e724e524c2f0,0x111210000011,[.raw 2 0x3577ff5 23 0xf3a0a390f360534052f041d0219041014110137020304]⟩,⟨2,0x354de34d29bcd21c8676fc,0x110110000112,[.raw 2 0x35d7fd7 31 0x143a053905340f2f012b1424021f081e021d0810080e2817013b0206020306]⟩,⟨2,0x28c5268e7f1595c3ea78fc,0x110110001112,[.raw 2 0x35d7f57 32 0x3c3a1936192f022b0a21301f041a06180a1604142810040f01aa19013b020604]⟩,⟨2,0x44131f92b6d1ea0d83f354,0x1010010100112,[.raw 2 0x1df77d7 14 0x12f02240223020c08012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4980.length) := [(0x12a9ad571d39fd94ce3217c,13,14),(0x20c66d4d524f893333660d4,13,54),(0x8c9c088801a549cdaa14ec,14,14),(0x1a0e4dcaf59dfe42199f01e,15,53),(0x8eaa47a31b12cd380c80e4,16,16),(0x725abd326d153e08bee008,16,50),(0x134b5bbe0d63724a3faf53e,17,52),(0x33472456fe12d8cb483f5a,19,53),(0x35c3b9760f6174a47b6558,20,20),(0x44283d5389bc413aceacca,20,47),(0x1e212eb9e475af3ad6df48e,20,49),(0x2abe2edba40cf9604dbc3e,21,49),(0x35275c4509c07f5c50e986,21,54),(0x5e2958b73a5e4fdc9465e,23,38),(0x227699216157102a505e6a,23,44),(0x29eba26e8fd3140fb6f3c38,23,47),(0x206467046aa827304b83086,24,59),(0x9c49b8c69a5ac134857adc,25,25),(0xb419b226553021eef9998,25,40),(0x1daea8c8e34b245b07b9634,25,44),(0x14db183fcf314dfab876b08,25,59),(0x1d00c70e44a9ccc3c2de88,26,59),(0x8d8712d3779e8662d6a944,29,29),(0xb962a54506f0fa3f9e0b14,29,31),(0x212fb579116ff92f4f011ee,29,45),(0x5b2bda526938cac2c9fbc,30,30),(0x486222798dc867f3ed333c,30,32),(0x27c1c45c4144dca9c2ec1c,30,44),(0x27b9678362535554d4eec,32,40),(0x1a65cf5ce797ba8617b58,32,44),(0x188a54c9c07719d876ea1f8,32,58),(0x13734a821ec95c82e6ab4e,33,58),(0x2d14694ac8a88be2f67488,35,40),(0x72694c4352881078dc0df6,36,38),(0x478b609b9cd9249ed23c,38,40),(0x4137ba4abea7f13af449ac,38,44),(0x11f79caa7947f030230be,38,52),(0x58ca707ab640f23d6195a1,38,54),(0x26300fffa282c228a0d1e5,38,55),(0x206c0ceb969e5bf9aa0785,38,56),(0xe35a83eca4247287e4144,38,59),(0x19c7b1dadb13e0f1f55d6,40,43),(0xf7aa924148933fa2dcfb7,40,47),(0x96a3355cfe098186ccafd4,40,53),(0x4eef510269b1763238fbfd,40,54),(0xc0cdf5b033e8aaf82b549,41,44),(0x16076fbad0f0afa903f8c4,41,51),(0xd296e690b18f18d5f4834,41,53),(0x275d780b23a18776b60b82,41,59),(0x77a6900973f0eaab8737c5,42,47),(0x47e887f96ce83c15b16d83,42,53),(0x24153fbbd54bdd2c622a9b,42,55),(0xcb31088ddf20635dcff3,43,43),(0xcf7e0cb74522259892681e,43,50),(0x2a711b79c96872b048df93,43,53),(0x5d26c4b8818c91f618d0c0,43,54),(0xafc26b9eb1daf41eb0934a,43,56),(0x3bf4ecb408a2ccdf55fa0e,43,58),(0x582884742788f2fe35de8,43,59),(0x2b1415c0d9298e6e7756315,44,55)]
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
theorem conclusion : AffineWireTree.Solves t4980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4980

namespace W113Vega13.C08.N4981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,55139,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,62535,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,25099,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x25af2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,42401,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,51288,0x1020110100100,[.raw 2 0x1fd77df 8 0x13902012e020304]⟩,⟨2,22794,0x1201001011011,[.raw 2 0x1f7dd75 14 0x132020304013b013a0139022308]⟩,⟨2,0x23301,0x210111001110,[.raw 2 0x3dd5f57 10 0x13b02013a0223020c06]⟩,⟨2,0x3dd0d,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,84760,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1350201390136013206]⟩,⟨2,3029,0x1000100121100,[.raw 2 0x1fdf75f 34 0x135021936048d2f192e048d2c172b0129022601e61e0a1d0a1b141a03b80d08fe19]⟩,⟨2,2275,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13502193603f42f192e03f42c152b012632230a2001d21e281b141a03ae0e08fe19]⟩,⟨2,27867,0x1201000110001,[.raw 2 0x1f7f5fd 10 0x13a0223020c06013b02]⟩,⟨2,29140,0x1010210101100,[.raw 2 0x1df775f 23 0x138020a340a320530052f0a2d052c021f061d02191913]⟩,⟨2,41994,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4981.length) := [(2592,0,0),(7736,0,1),(8237,0,2),(7877,0,3),(8787,0,4),(6305,0,5),(8428,0,6),(7916,0,7),(7792,0,8),(7789,0,9),(7945,0,10),(8760,0,11),(7407,0,12),(0x89aed,0,53),(4689,1,1),(7783,1,2),(7677,1,3),(6951,1,4),(7793,1,5),(7470,1,6),(7162,1,7),(7882,1,8),(6897,1,9),(7567,1,10),(7646,1,11),(7863,1,12),(4106,2,2),(7637,2,3),(7874,2,4),(6788,2,5),(6614,2,6),(8267,2,7),(5985,2,8),(5840,2,9),(7010,2,10),(9579,2,11),(8886,2,12),(3833,3,3),(7791,3,4),(7625,3,5),(7548,3,6),(7586,3,7),(7625,3,8),(7581,3,9),(7593,3,10),(7560,3,11),(7621,3,12),(0x17d8cd,3,15),(0x5baf4,3,23),(38297,3,41),(0x1d0611,3,58),(3220,4,4),(8758,4,5),(7863,4,6),(7861,4,7),(8288,4,8),(7871,4,9),(7688,4,10),(6977,4,11),(8020,4,12),(3867,5,5),(8441,5,6),(7637,5,7),(8935,5,8),(8708,5,9),(8348,5,10),(6211,5,11),(5974,5,12),(3014,6,6),(8018,6,7),(6485,6,8),(7099,6,9),(8086,6,10),(7889,6,11),(8161,6,12),(0xceb33,6,25),(3347,7,7),(6668,7,8),(9057,7,9),(6041,7,10),(8522,7,11),(7483,7,12),(3520,8,8),(8797,8,9),(8117,8,10),(7152,8,11),(7381,8,12),(3711,9,9),(9824,9,10),(5629,9,11),(7004,9,12),(3832,10,10),(6699,10,11),(7196,10,12),(4425,11,11),(8571,11,12),(4022,12,12),(0x305bc,12,47),(16601,13,43),(46147,13,51),(0x3c17b,14,36),(0x2c96e,15,53),(7264,16,43),(0x50c28,16,47),(22311,18,47),(0xc31df,18,53),(0x52ab6,22,47),(41734,23,51),(0x1a655,24,51),(0x19155,24,54),(0x1b519,25,25),(2497,25,40),(73236,25,45),(0x4e5fb,25,51),(0x28bc1,25,53),(0x3e830,25,55),(0x49ca4,28,54),(0x45cde,29,45),(0x27a1b,29,49),(0x7fa96,29,51),(0x36bb5,29,54),(0x4677b,29,55),(0x80971,30,54),(5377,32,43),(72295,32,53),(0x2a014,32,58),(0x3077ce,34,53),(0xd155a,34,54),(0x297127,35,36),(0x7612e,35,47),(13517,36,38),(0x64b77,36,59),(135,38,43),(19514,39,43),(0x65fa0,39,45),(0x2f7de,39,49),(0x16c3bf,39,55),(36836,40,47),(20701,40,53),(11128,42,47),(19801,42,53),(16073,43,44),(16160,43,46),(870,43,48),(27334,43,51),(7493,43,54),(58218,43,58),(34305,43,59),(0xc844d,46,58),(0x2da50,47,50),(47297,47,51),(0xecfac,47,52),(0x92a86,47,54),(96368,47,58),(0x85287,51,55),(0x11adb5,51,57),(0x206fbe,51,59),(26729,52,59),(0x2c3e6,55,57),(0xd4c2d,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(151,![13,22,-19,0,-17,21,4,-39,29,29,22,-40,-1]),(605,![40,4,-1,0,-40,33,3,-24,13,21,-7,-23,9]),(269,![0,40,6,0,-3,1,-4,-11,-2,-21,-20,9,-7]),(178,![13,-4,-24,0,4,22,-40,4,-34,-8,4,15,15]),(424,![7,10,36,0,-5,-40,-1,-3,-19,-33,-12,37,31]),(591,![36,-13,40,0,-35,-4,1,-17,-4,30,13,-38,17]),(543,![13,-8,-4,0,-14,3,-8,40,15,-39,26,-16,7])]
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
theorem conclusion : AffineWireTree.Solves t4981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4981

namespace W113Vega13.C08.N4984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x360d403c37c38f04ab70c84,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xcd52708706fd733bb88a088,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x7ff505062de78d4ab242a02,0x12110101100,[.raw 2 0x3dd775f 16 0x13901370235012f012d01250c013202]⟩,⟨2,0x1852bbfeee643feac0d00d0,0x10110101102,[.raw 2 0x3dd775f 33 0x6439643402c5337d3101c82f0e2b0928192701c824321f2817321503c219013202]⟩,⟨2,0x3bb31a676e1df1c06f6eef6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0xe3b99eacd556542b254f92,0x1101001010012,[.raw 2 0x177ddf7 33 0x132026439643402c5337d3101c82f0e2b0928192701c824321f2817321503c219]⟩,⟨2,0xa2ae99319d3f319d1b01396,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x13466a647e147d18a0855e12,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x28c1432c9b5a3c62e05ac0c,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1e59d0fff3828cbc561901a,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x16f1451b62fdd34dbc7db26,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x6fb298746ef8a40bc8412ee,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xbf0247cf6218d9d3627c7fa,0x1111010000211,[.raw 2 0x1577ff5 33 0x5370f33143205310f2f012b05250418021408100c0e020d281901390135012d06]⟩,⟨2,0xc6f9579b2a31dcf3198447e,0x1000200111100,[.raw 2 0x1fff55f 21 0x1350205370534052f052d0a25041f041d02191411]⟩,⟨2,0x1057d11d6ec3500712ef3836,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x1350219396437192d042a012932231e201e197d11]⟩,⟨2,0x12e33caaad84bc62007a71e,0x111011200011,[.raw 2 0x3575ff5 21 0x19396437192d042a012932231e201e197d11013502]⟩,⟨2,0x9a3b2d0e784a0b20c14b30,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x5d22d33658aa97ee5deb8d2,0x1001210101100,[.raw 2 0x1f7775f 23 0x131020f39053814331432012b5024021e121d080d4113]⟩,⟨2,0x165d8c72f0a3f7fbbe3016,0x102101010001,[.raw 2 0x37dddfd 16 0x12d020139013702350132012f01250c]⟩,⟨2,0x46df3839b2f41572d8a5c7c,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1252daeb08a6fb1dffdd232,0x1011010000112,[.raw 2 0x1d77fd7 21 0x12f020c041939193419331932192d012b0128190f]⟩,⟨2,0x8b8cbeeb62061dd6ca1c64e,0x1001011111002,[.raw 2 0x1f7557f 21 0x193919321931012b0128190b01330132012f022408]⟩,⟨2,0x15a7ada36b08c2cc8598e446,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193919321931012b0128190b]⟩,⟨2,0x24fa52b70b76a22960e7c08,0x1010010101112,[.raw 2 0x1df7757 34 0x5bc380293370293340293332b2b0d2a141f01be1614123c1004a60c08e517012d02]⟩,⟨2,0x4a37a6edf1c244afbc1c36,0x101100210001,[.raw 2 0x375fdfd 8 0x12d022204013802]⟩,⟨2,0x2e2a1daa43cbb2737ed3738,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4984.length) := [(0x192cdba8ea3fdabf5064b2be,13,50),(0x9ffefd6dc0ee68e7639a660,14,14),(0x6436370755b6db1d33de2a4,14,56),(0x3899d9e4fb7405b2a321ee20,15,53),(0x143816fde614a1d01622a7e8,15,55),(0x45ce9ef5b6d77b6bbfc6fa6,15,57),(0x17be4afb6be772e05145750e,18,52),(0x779f9b2c54f640652027426,19,53),(0x236275ec33d96f2236c7da3c,20,47),(0x154bcacc723182c5a44f0230,20,49),(0x13309b447026b40b41c8c854,21,49),(0xb868071a9e4dcd5dc605756,21,55),(0x582ab43a3490d13912fe116,22,49),(0x1ca2c738a6d732e85e0443b6,22,56),(0x1ec3d2c86411bff5131fb56,23,49),(0xee331b00390b73ec35aa02a,23,51),(0x51cd1d1730e2f4c28f292400,24,51),(0x305dfddfab1287f9445c5e60,24,57),(0x12c3c46411485d08f4557794,25,25),(0x4b412d494adfe625fee53de,25,40),(0x975a0f5b8d3b304390e98a8,25,49),(0x254c3a80956348051a11cf6a,26,52),(0x7f774a18e1f97b95bca8158,26,53),(0x279fa6080c670f2faa4c0424,26,55),(0x167a9802b089d9d0af197534,28,53),(0xba6a3e294f8ebab016c3f50,29,29),(0xcedab2d601ef5f2fa009d64,29,31),(0x76c2b2472c1d8d116c18e2,29,38),(0x132626c5a3ebbdce9684e72a,29,45),(0x429f184aec38b11101450dee,30,57),(0xa77cc18c930cb54de86380,31,31),(0x5b36cf763fd8d9f3ff61c2aa,31,51),(0x2c1bbf93c08387ee6ed89122,31,55),(0x19281d55b04ce7cfbf9217f6,31,57),(0x5d41f5a47420b4309c01eec,32,36),(0x5b5bbb1186dec099b949ce68,33,36),(0x2b2648b1adaab3fd3ea25a06,33,51),(0x152deaa2eb6a2383f83dc384,33,55),(0x1509cb25044de9f9ccb51a6a,36,38),(0x146be15deb858cb5b0f28d0c,36,42),(0xd23184cff3bac80bea20c68,36,43),(0x501c9eac9be8d8edc11713,38,40),(0x3c3927300666a4aa6d9cf18,38,45),(0x2ba6f853ccc0a5428b1679b,38,51),(0x51cf5d61411e9ab761d73b4,38,55),(0x14840c1f4f4bc99c052110f,38,57),(0x2d12b593c9d9cf6ebaf6f,40,40),(0x1f32fcbd017d195b6c3f1a,40,43),(0x3a094ede03f2a2f51d9957c,40,47),(0x6f9db72fee04669c73c740e,40,53),(0xab46aa92a58e19bfa88f1da,40,55),(0x40a87c8e0887e7a5818887d,40,57),(0xab4c51e1c4f8cf28724958b,41,45),(0x6b5c18df76c13dd0f18ca9e,41,51),(0xc69a5d18949f7eca14d6c5f,41,53),(0x8c9d0562f262b1ecf44a7b1,41,55),(0x8b3796d4b4f6fdd33ac8b2d,41,57),(0x14e80bbbcd63fc2484d0738,42,45),(0xab7ec3afb1dd5eae8395c5f,42,47),(0x16ce3bcf2ec957ecccf2af5,42,49),(0x3228ea0d7f80889ad11535a,42,51),(0xbc5aee0d48e8e770189d9e,43,50),(0x39b3873619dcaa9069b0fa,43,51),(0x6e193c5cf3827f98a9e8d66,43,55),(0x1b6d584290ddbbd5b51ce34,43,56),(0x1b59ceb38564d12774ddc45,43,57)]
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
theorem conclusion : AffineWireTree.Solves t4984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4984

namespace W113Vega13.C08.N4986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xb788edd043aee9627f226660,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x5b99418f823f706509f815b8,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xa4a9558819c5aa35cbd51ec8,0x100100111200,[.raw 2 0x37df57f 12 0x130020138012f012d020c08]⟩,⟨2,0x69d1594244cd51fc309f1a70,0x1101001010012,[.raw 2 0x177ddf7 37 0x1320206873a09973306872f402b112a202806a0270a2001aa1f0a1801a01701aa160fd019]⟩,⟨2,0x6aad6725a1cb68459e66257a,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x7bee7627b445e971377d00c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x13970fd9ea2f27d4515b431e2,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x1350232371936192f192d032a012901280196230a20141e0a1d1419019619]⟩,⟨2,0xea9789454a2e4c72d1f8896e,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x21b2be64dc73180e46aa5312,0x100101111200,[.raw 2 0x37dd57f 23 0xa3a0a320f30052f052c0620021f02191911012f020c04]⟩,⟨2,0x5251474fed9aba1d64b16544,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x4bc367ee02e9e8a06826b7c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0xcba166929613c71c76e73d7a,0x1001010111002,[.raw 2 0x1f7757f 43 0x643a193901e13701fa353232642f192d032b052803260196233c1901fa19013801330132012f012d02240c]⟩,⟨2,0x4f34c5007eaeea31e3815666,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x185a23ec8f26c0aba7b8ede4,0x1101001210001,[.raw 2 0x177ddfd 25 0x193a193519334b32192f192d012b0128192564234b15012702]⟩,⟨2,0x13fce24b4e5b2a69e0641408,0x111011200011,[.raw 2 0x3575ff5 31 0x32371936192f192d032a012901280196230a20141e0a1d1419019619013502]⟩,⟨2,0x39b7349cb340c08a816709da,0x110101000112,[.raw 2 0x35ddfd7 43 0x13801330132012f012d02240c643a193901e13701fa353232642f192d032b052803260196233c1901fa19]⟩,⟨2,0x6b4c267186eb75b1d49a82c,0x111001210001,[.raw 2 0x357ddfd 25 0x193819351933192f322e322d012b0128192564234b15013402]⟩,⟨2,0x89cfb38dfe9706266404760,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x391927ed1f982490cfe78d6e,0x1011010000211,[.raw 2 0x1d77ff5 23 0x12f020c040a3a0a320f30052f052c0620021f02191911]⟩,⟨2,0xee27404d890d7ef65b4c71a,0x111211000011,[.raw 2 0x3575ff5 29 0x193a193705340a2f0a2d01290525021f021e0c1d041b020e3719013502]⟩,⟨2,0x2dc4587bfc635f0387e588e,0x1011010000112,[.raw 2 0x1d77fd7 27 0x12f020c040a3a0a3614330a320a2c012b1424021e041902121915]⟩,⟨2,0x24ca47c0b3f90b82b1d9b410,0x2010011101110,[.raw 2 0x3df5757 6 0x13802013902]⟩,⟨2,0x9efe9fb4a0ba39802f76ecc,0x111010001012,[.raw 2 0x3577f77 31 0x13702048d3a048d3501fa32202b152a01290a216420641d6e150a1106a017]⟩,⟨2,0x45e40a13772616462dd5c0fa,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801360135012d06]⟩,⟨2,0x3fcd227ea7f6b061b07d07b2,0x1001010100102,[.raw 2 0x1f777df 42 0x13a0139012f02230801af3801af3701fa36029335019632192c062b012804d82414213220781d03db19]⟩,⟨2,0x8e6df15e4a63a9783add8fa,0x11010001112,[.raw 2 0x3d77f57 19 0x1360135012f06193a19331932012b0129190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4986.length) := [(0x3fa43b43ffa345408cb5666c,13,13),(0x86dadbdd36f0d8053c92e2a6,13,50),(0x72dcd2e43c0a75b7a4572fdc,14,31),(0x1e5a161e230545ca801876c,14,33),(0xbce1ed1d730e36d391cdc302,15,55),(0x5593ca2e1e5711518fbe52c8,16,16),(0xc458e460df45e11d7132116,16,43),(0xedae80820d37abdcc432d3dc,16,50),(0x5ee4e3379bcee9d99c6cd030,20,22),(0xd028e8b67eddcf443aa9c606,20,47),(0x16960298ab60848e8af3d2cbe,21,47),(0x1429206d04cb776993177979a,22,52),(0xa80e7820a1dd59fc29c3c280,23,25),(0xc94e5463e54aadd4f0b2913e,23,44),(0x82806e908bfce43c8af9e0d0,24,25),(0x3977c3192c573fb6a86c47b0,24,28),(0x13853eb8d24c11bd8aec8026,24,40),(0xd593cdb1747afb7be09ce480,25,25),(0xc657401a247a4c1cf1900616,25,44),(0x1be0dee7c9de9769493890d10,26,53),(0x12a0e55f2b401f8e393e354a2,26,55),(0x1901aae27f8912f1d4b81530,26,56),(0x16efb296b248cad505d93c662,26,58),(0xd6516217b253f4ca76daa47a,28,47),(0x27d317388cdae253f54ee820c,28,58),(0x1361e58ebfb42887f915542d8,29,29),(0x1934c364ae328c4358c16b90,29,38),(0x2dcd50433c61d7928acd1ec,29,43),(0x6c874f752d4240fd912f885a,29,45),(0x13e3612f46fa9ff34655e7d7c,30,51),(0x72456d4bd6d4fa79b02fee50,30,58),(0xd4f76b28b5a090a8df59b9a4,31,31),(0x9c8c855e4522873f1d9e8470,31,51),(0x5b03eb8c0ad69ffe319605a,32,41),(0xa864268701ca88a00b310fa,32,43),(0x4c1b68c79745fb71ccd56a52,32,45),(0x4ec87f3f7cb9fafee9b824ce,32,57),(0x101c22580e37d384b8d8360ee,33,55),(0x12d3d3323fe63895dbf54824,36,38),(0x3f2d5ea2d2fa2d7326484f,38,40),(0x97d5d10a7a01145c20c6726c,38,51),(0x2a7ba7330bd3a448a1b225e9,38,53),(0x38bdb15ba69326b6915b1d59,38,55),(0x7fc060d7d4189219ed219ed7,38,58),(0x4c0f75cd0dcb58d09ccfb13,40,43),(0x69acb2acceb64947eaece1f6,40,46),(0x3783173df60fd1e24ae4fe26,40,47),(0x3cac86ed47eaa8328b4e4f8,40,50),(0x625efababdf63a4472cdeedb,40,53),(0x6d755348d27a05f41be1e1e7,40,55),(0x478facfdf85e26e0e2aa08cb,40,56),(0x4e633863cbf5a1d5a1b344b7,41,45),(0x1da92a968ec33f160f8570f3,41,50),(0x66415b19d607edbea10dbc5c,41,51),(0x382570be93f8e30b720ec29b,41,55),(0x8dd690cbc4f690f9a82af224,41,58),(0x777120d1822c31729a46290f,42,47),(0x3b39afeebf5ecaa16d6e3c90,42,53),(0x2d666fa9e11e8e0ba4789e3,42,56),(0x1a0c69fb73851003f0572aaa,42,58),(0x1db73715e06438154d9e966,43,44),(0x4134865f83db368025f6a0a9,43,50),(0x5bf0767f08b09c8a17ea73f9,43,51),(0x17940e69d83d0f4f63bbb179,43,53),(0x81b1c2883e1097fd5fac98d,43,55),(0x12b08ce2f8b5ac05383fbf9f,43,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4986

namespace W113Vega13.C08.N4990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4d05da2ddeb5c063a07202,0x1000100111200,[.raw 2 0x1fdf57f 25 0x135020537322f322c022b0420141e041b021a02192c0e7315]⟩,⟨2,0xc0b842a08f47f7278edbfc,0x1101000010021,[.raw 2 0x177fdfd 10 0x13c020138012d012706]⟩,⟨2,0x1048a782d98f069763b1458,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2fa7a144c65f8e7471b480,0x1201000010011,[.raw 2 0x1f7fdf5 12 0x13c0201380133012d020708]⟩,⟨2,0x7707aacf1ca4a8513994f6,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x2172bcfe87ccc4262b0c6c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xade4c4891f1b8b7eaea860,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13502193b193a1936192e012b01260a1e0a1b0a19140d6415]⟩,⟨2,0x2b6ddf1d842e06d84ff5f2,0x1101000010012,[.raw 2 0x177fdf7 31 0x13c02053b643850331431322f4b2d022b012832240c1f08190e170415551b]⟩,⟨2,0x9b3b53e0f4342dd21083ce,0x1000200111100,[.raw 2 0x1fff55f 21 0x1350205370534052f052d0a25041f041d02191411]⟩,⟨2,0x600fedafb101dd5f4755e8,0x1201010010011,[.raw 2 0x1f77df5 12 0x13c02070401380133012d06]⟩,⟨2,0xe10b0f4e0e7d47e3ea409c,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x13502323732361933192f192d032a0229642314200a1e1e19019617]⟩,⟨2,0xaafd8b1616d872a7fcd782,0x1001010111002,[.raw 2 0x1f7757f 18 0x13d020704013801330132012f012d02240c]⟩,⟨2,0x50e261f3348e4d0ef02dc2,0x1001010210011,[.raw 2 0x1f77df5 36 0x4b3c4b3a4b37092b032a01290196220a1a01b4193c181e143c1004a61901380133012d06]⟩,⟨2,0x51a9a281b3a92fcc6b8e4c,0x111010000211,[.raw 2 0x3577ff5 32 0x193c193b193a32374b30642f012b012a19250a1e280e01af1701380135012d06]⟩,⟨2,0x15290c5d0154cb3de9ce9c4,0x100100111200,[.raw 2 0x37df57f 12 0x1300201390238012f012d08]⟩,⟨2,0x16bb9d78c2b9f065aa5180,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x12409991310ae59b8a9d250,0x1001000111002,[.raw 2 0x1f7f57f 29 0x13d0219340d2b012a0129012604a6240a210a1f781e781b780e04f117]⟩,⟨2,0xfd08d8e8c6bedfd777c7c,0x1101000210001,[.raw 2 0x177fdfd 12 0x1390223040138012d012706]⟩,⟨2,0x6f0e6d85dcd3f2fc9badbe,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201390138012d022308]⟩,⟨2,0x805508dedcae62b364d1e8,0x110110000112,[.raw 2 0x35d7fd7 33 0xf3c0a3b143905370a33232f012b05254624101e02100a0e3719013d0138012d06]⟩,⟨2,0x8318399b00d4bc32c0df4e,0x110111000112,[.raw 2 0x35d5fd7 29 0x19340d2b012a0129012604a6240a210a1f781e781b780e04f117013d02]⟩,⟨2,0xa44da38b13ed054f84d8fe,0x111011200011,[.raw 2 0x3575ff5 28 0x323732361933192f192d032a0229642314200a1e1e19019617013502]⟩,⟨2,0x590bf20b0a8855d3e8bc0,0x102101010001,[.raw 2 0x37dddfd 36 0x12d02323d01873c1e3a0298385037233301962f142c042601a0231a186814121103ea1b]⟩,⟨2,0x79f8a26e41dc86641b319a,0x101100210001,[.raw 2 0x375fdfd 8 0x12d022204013802]⟩,⟨2,0x3b83efbc728c2bcba3c936,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x211984226cacacd2b60c,0x1010010100112,[.raw 2 0x1df77d7 16 0x1390138012f022402230a012d020304]⟩,⟨2,0x21edb287aac41ca4da8508,0x1012010101110,[.raw 2 0x1df7757 36 0x323d01873c1e3a0298385037233301962f142c042601a0231a186814121103ea1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4990.length) := [(0x48d89f0c2f9aad0543a92e,3,41),(0x4e710a9ddc49f5cebd2124,13,13),(0x1afaae30151b39922df4bec,13,14),(0xcce286acf7c55c820e84fc,13,56),(0x26764ec3f1247f5cb60c2e,13,60),(0xff6d17b1e5bd394d99ef84,15,51),(0xe9359a466b748bf9a2d5ae,15,53),(0xef08c882b68420649c63e8,16,56),(0x1f413f67702d9f80ff875e0,16,60),(0x3637bb375ee739ab62533c,20,20),(0x2548902664b7db98958abca,20,47),(0xa01fea0b2d35472e2e3ec4,20,49),(0x771b782b7dde171b1d36d8,21,49),(0x19396b4e367daad502319ba,22,52),(0x36cd7a65f0eed39ea6de148,22,56),(0x44fbddb72222e1f9295b94,23,25),(0x2bda754ae1991c0c8d9fdfc,23,47),(0x109abbf5e6ddbdca0c707dc,24,51),(0x4cdb5a4cb31894d6baa2e2,24,61),(0x1b1da8d7df2b5abbcb069a0,25,44),(0x343fbf88963344d9544f054,25,61),(0x20dad45795968091e7300a,26,56),(0x3a2ee153420f33ad81b49dc,26,61),(0x1fb08286a30183c37af57aa,27,47),(0xa7b22efdd1fdb311314474,29,29),(0x1afd235b62b06a2f66fd78,29,40),(0x53887deda50486d1b58c2e,29,45),(0xb88b80378bfa36df2c0554,31,31),(0x20472aaf5766b5403b39f32,31,51),(0xd54791c03dd8bcb9c4f2a6,31,55),(0x9f1fc223b2c275df4d4c2,32,40),(0x26f8d6d0c40c0456ffae780,32,45),(0x1c3dbf2b6bd5095dd7c135e,33,51),(0x6f7a6cc1de60e869efb538,33,60),(0x1a6baf43b0f0b4b1d2f8d38,36,38),(0xde116aa80dd288124b337c,36,42),(0x10f52f4815d5cb7ceabedfc,36,43),(0x2ffe488c36d1e816e255f9,38,45),(0x1dbc61b07608b569587823,38,47),(0x2484a83c86258327526f73,38,51),(0x221bf535016160e493e576,38,53),(0xaf2be8eaeedb8f55fa4ead,38,61),(0x38bc8d55cdd7e8e7f9612,40,43),(0x3575ff7efb18a9427cb117,40,44),(0x12230204d35e847529bccb,40,47),(0x339b36b3084f40b4d10907,40,55),(0xa69bb8460071bde8ca683c,40,56),(0x38dffa2ea0085ba50c5658,40,58),(0x57ffcda5e9850ff958a631,40,59),(0x6ce87fb8baecb254d4df5f,40,61),(0x259404582f40e2c7df68b4,41,44),(0x4c8b25b1f05fc2131e77e,41,51),(0x1ef9f8bf59c3c08aed1d2f,41,54),(0x1909454c3ad42569de527d,41,56),(0x8835150d3d7837002208e,41,61),(0x8b06eb16c8b9e6627a0f7b,42,45),(0xb8ea5d67a6848e315aefad,42,47),(0x1039ede4a4325fb9ae48cf,42,52),(0x27a628484b6e9db0da9f3,42,56),(0xd4e6f9ad14cffa2b56f78,43,45),(0x256dbbbeddfc7f72bbe20f,43,51),(0x3327660dee3e3c7f9214bb,43,54),(0x54eb5a8f58f262c0af930b,43,55),(0x4876bcadd43d8e59fe7ef5,43,57),(0xc3913e24201c5906bb4aa1,43,60)]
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
theorem conclusion : AffineWireTree.Solves t4990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4990

namespace W113Vega13.C08.N4991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,33437,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,259,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x22888,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,43654,0x100100111200,[.raw 2 0x37df57f 12 0x1300201390238012f012d08]⟩,⟨2,0x1d79c,0x100101111200,[.raw 2 0x37dd57f 14 0x1380130012d0601390138012f06]⟩,⟨2,66213,0x210111000110,[.raw 2 0x3dd5fd7 21 0x13d02193c193319321931012b0128322332033211]⟩,⟨2,0x1d28d,0x210110001110,[.raw 2 0x3dd7f57 16 0x13d013701350601390138012d022308]⟩,⟨2,73960,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13502193b193a1936192e012b01260a1e0a1b0a19140d6415]⟩,⟨2,0x278c6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x135020537322f322c022b0420141e041b021a02192c0e7315]⟩,⟨2,0x1d02b,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1390138012f06012c02]⟩,⟨2,65641,0x1010210101110,[.raw 2 0x1df7757 24 0x196381935062b012901fa240a1f78143c1003c211012d02]⟩,⟨2,50867,0x1012010101110,[.raw 2 0x1df7757 33 0x1963c01e13832374b351933193101af2f4b2c0228032664233c1402c519012d02]⟩,⟨2,3535,0x1210010101110,[.raw 2 0x1df7757 12 0x13c01380133020708012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4991.length) := [(1893,0,0),(2099,0,1),(1588,0,2),(2316,0,3),(1718,0,4),(2918,0,5),(2441,0,6),(1253,0,7),(2673,0,8),(2591,0,9),(2384,0,10),(2244,0,11),(2676,0,12),(1355,1,1),(2610,1,2),(2328,1,3),(1305,1,4),(2593,1,5),(2288,1,6),(1966,1,7),(2475,1,8),(2398,1,9),(2356,1,10),(2264,1,11),(2591,1,12),(1333,2,2),(2405,2,3),(1530,2,4),(2406,2,5),(2343,2,6),(2365,2,7),(2346,2,8),(2359,2,9),(2398,2,10),(2356,2,11),(2446,2,12),(0xfb6c9,2,55),(1111,3,3),(2372,3,4),(2220,3,5),(2143,3,6),(2229,3,7),(2149,3,8),(2179,3,9),(2153,3,10),(2135,3,11),(2243,3,12),(0x2a0bf,3,40),(67171,3,49),(1777,4,4),(1702,4,5),(2435,4,6),(3269,4,7),(2173,4,8),(2111,4,9),(2522,4,10),(2612,4,11),(1775,4,12),(1325,5,5),(2201,5,6),(1579,5,7),(2344,5,8),(2398,5,9),(2104,5,10),(2038,5,11),(2575,5,12),(1070,6,6),(2186,6,7),(2152,6,8),(2168,6,9),(2097,6,10),(2125,6,11),(2203,6,12),(0x347fb,6,39),(0x1bda44,6,51),(1603,7,7),(1942,7,8),(1952,7,9),(2185,7,10),(2357,7,11),(1803,7,12),(1101,8,8),(2251,8,9),(2098,8,10),(2092,8,11),(2286,8,12),(1124,9,9),(2115,9,10),(2129,9,11),(2327,9,12),(1046,10,10),(2104,10,11),(2110,10,12),(19162,10,43),(1078,11,11),(2092,11,12),(1244,12,12),(0x1e051,12,14),(19601,12,43),(0x329767,12,47),(0x1265b8,12,53),(5486,13,43),(0x678ba,14,36),(0x2212e,14,55),(44066,14,57),(0x26954,14,60),(0x92099,15,53),(0x77a69,15,55),(0x728e9,15,56),(5539,16,43),(0x8db3b,17,53),(0x7f605,18,53),(29924,21,47),(21012,21,55),(91283,23,25),(0x7127e,23,47),(75430,23,51),(55438,23,56),(0x23407,24,53),(41206,24,56),(10202,25,40),(71323,25,53),(36699,26,53),(0x1e7bb,26,55),(0x2038e,26,56),(0x59706,27,56),(15225,29,43),(0x1ab49,29,45),(36124,29,49),(39445,30,45),(19379,30,56),(35052,31,54),(0x46a6f,31,56),(0x397ea,31,57),(2061,33,43),(0x293a9,34,55),(0x7335d,35,36),(0x248630,35,53),(75767,35,55),(73322,36,38),(64405,36,43),(0x154ba9,36,45),(0xca1d8,36,47),(0x4c6d1,36,49),(0x2adc1f,36,51),(0x1bdbcd,36,59),(348,40,43),(26624,40,44),(21778,40,45),(23514,40,51),(4959,40,59),(1564,43,51),(20234,43,53),(4422,43,55),(10753,43,57),(5775,43,58),(0x13e257,44,45),(0x47797,45,51),(0x9ffc6,47,47),(0x133665,47,49),(0x25153a,47,51),(0x7a4b8,49,51),(0x72acb,51,54),(0x447a0,51,57),(0x3d04b,51,61),(0x384da,52,56),(0x6e8c5,53,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![40,15,0,0,-36,25,0,-39,10,10,-2,-7,18]),(5291,![2,-1,3,0,-2,-2,0,1,-2,-2,-4,4,3])]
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
theorem conclusion : AffineWireTree.Solves t4991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4991

namespace W113Vega13.C08.N4992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,63460,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x1e5e0,0x12110101100,[.raw 2 0x3dd775f 10 0x13c013a013106013202]⟩,⟨2,0x30a62,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,5470,0x1101000010211,[.raw 2 0x177fdf5 23 0x53a05390f3519320f300f2f021a0210060e1e13013c02]⟩,⟨2,0x1985b,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1c2f3,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,69713,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x2ab09,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x13502193c6437192e192d042a0129642314200a1e1e19019615]⟩,⟨2,0x1e208,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,19469,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4992.length) := [(21265,0,0),(42123,0,1),(41036,0,2),(42161,0,3),(42595,0,4),(42482,0,5),(42238,0,6),(41623,0,7),(42520,0,8),(42332,0,9),(42451,0,10),(41549,0,11),(41899,0,12),(0xfe464,0,53),(21328,1,1),(42553,1,2),(42242,1,3),(40928,1,4),(42305,1,5),(42285,1,6),(41226,1,7),(42719,1,8),(42789,1,9),(42622,1,10),(41304,1,11),(42308,1,12),(21050,2,2),(42247,2,3),(41901,2,4),(42330,2,5),(42214,2,6),(42567,2,7),(42149,2,8),(41877,2,9),(42127,2,10),(42507,2,11),(41981,2,12),(21027,3,3),(42154,3,4),(42046,3,5),(42025,3,6),(42003,3,7),(42078,3,8),(42027,3,9),(42098,3,10),(41988,3,11),(42011,3,12),(38775,3,33),(21184,4,4),(41959,4,5),(42153,4,6),(42740,4,7),(41791,4,8),(42147,4,9),(41834,4,10),(42750,4,11),(42538,4,12),(20999,5,5),(42010,5,6),(41691,5,7),(42166,5,8),(42208,5,9),(42153,5,10),(41753,5,11),(42063,5,12),(0x1b6f02,5,60),(20989,6,6),(41981,6,7),(42021,6,8),(42035,6,9),(42067,6,10),(41997,6,11),(41989,6,12),(21762,7,7),(41215,7,8),(41309,7,9),(41312,7,10),(43482,7,11),(42234,7,12),(21235,8,8),(42404,8,9),(42452,8,10),(41268,8,11),(41918,8,12),(21162,9,9),(42410,9,10),(41346,9,11),(41810,9,12),(21187,10,10),(41372,10,11),(41992,10,12),(21715,11,11),(42188,11,12),(20930,12,12),(0x4804a3,12,47),(0x5d852,12,53),(0x23578,13,51),(76833,13,55),(0x438e1,13,56),(0x28c7e,14,56),(0x98f30,15,53),(0x9d87a,15,55),(23693,15,60),(0x33251,16,56),(8259,18,47),(0x1a351,18,52),(0x68cff,19,45),(91122,19,52),(0x3cec0,19,53),(0x67c24,20,45),(6139,20,47),(31722,20,52),(0x5b505,20,53),(72568,20,55),(0x3c61b,20,60),(0x3c0a5,21,47),(0x29a85,21,55),(77562,22,47),(0xae136,22,52),(0x396b4,22,60),(0x2d9f4,23,53),(36617,23,55),(0x22a6e,24,51),(47629,25,25),(3597,25,43),(0x3df1b,25,52),(0x46217,25,59),(0x69fe2,26,55),(0x66ec0,26,60),(0x2d5ca,27,55),(0x1a4f1,27,60),(0x5a69b,28,55),(0x65514,28,60),(0x5490a,29,36),(0x64a05,29,45),(0x191d2,29,52),(0x7955b,29,53),(0x1a2d1,29,54),(0x611e5,29,55),(14137,30,55),(0x89c48,30,60),(0x10cd77,31,36),(0x49e9f,32,36),(0x1daf4,33,53),(24634,33,55),(75236,35,43),(0x24e5ca,35,45),(0x3330ed,35,52),(0x2fe41e,36,47),(0x11ce0c,36,51),(0x1d88e3,36,53),(1344,38,43),(6518,38,55),(49605,38,60),(2068,40,43),(18154,42,53),(21763,43,44),(2669,43,59),(16213,44,45),(0xf837e,44,52),(0x756db,45,51),(0x10b6ce,47,47),(0x17ba18,47,51),(0x55b76,47,54),(0x2d9d6,47,60),(0x7304f,50,58),(0xe1c37,51,52),(0x4a7a7,51,56),(0x6a7b7,51,59),(0xb79a3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(650,![16,25,-8,1,-15,8,1,-40,21,19,19,-38,-5]),(170,![32,-32,40,1,-36,-15,1,-4,-4,20,-5,2,28])]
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
theorem conclusion : AffineWireTree.Solves t4992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4992

namespace W113Vega13.C08.N4993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1481b4d63703d8b408,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x8f4630b8c6572e004,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x158ba3bf71e769866ac,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x36652c5077370bfcf4,0x1000100121100,[.raw 2 0x1fdf75f 28 0x135021937642f322e642c062b01263c1e0a1b0a190a18640d02ac17]⟩,⟨2,0xce63b4a944e1b02f78,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x1350232371933192f322e192d032a022864231e1e1e19019615]⟩,⟨2,0x57029121725e0a1edc,0x1001010210011,[.raw 2 0x1f77df5 34 0x413a193919370f34032b012a3222041a56191a18061604141e1001f01b0133020604]⟩,⟨2,0x482536c81cbe143614,0x100100111200,[.raw 2 0x37df57f 25 0x130020a3b05380a35142f0a2402180217040e020d1e061915]⟩,⟨2,0x59986ac2f2e1cc8d98,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1ae2946c864bdfac8,0x110101201100,[.raw 2 0x35ddf5f 34 0x133020604413a193919370f34032b012a3222041a56191a18061604141e1001f01b]⟩,⟨2,0xb5a86717a4a5fa086c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4993.length) := [(0x362763c688bc100f6a,13,43),(0x101869ce5193c9ac490,13,49),(0x24ce7577457d217274,13,53),(0xd21d75a89c8aa12f40,13,54),(0xa9945a73ad7420318,13,55),(0x45b5dcc572db2f68,14,43),(0xe3224eafcc54914ab8,14,53),(0x1766276a26f073fa2a0,14,56),(0x46b79bfdd470e2416,16,43),(0xc2b1b6f6da733b273c,16,55),(0x13212ad6135cf81650,18,43),(0x25dce2a95847c332b8,18,55),(0x1091ea6d4123d3e36d4,18,56),(0x10165c09de3e735a584,19,54),(0xb95b2e0c63892b510,20,43),(0x7f2f856e4a4d9339f8,20,47),(0xaad5d9ba0800b854e4,20,49),(0x9fa4f4cdd2dde126b8,20,52),(0xd0db9e1465033f5594,20,53),(0x27e9bb1fc876c2c0b3c,20,59),(0x2b9151357183662472c,21,47),(0xfdd6452e5c52acaed0,22,36),(0x2d89b9779014ad53e,22,43),(0x12e0ac3fa747ce2b36c,22,56),(0x380a620f42faa8ecd8,23,24),(0x557a083b70f9d52c30,23,25),(0x23eb80615835239460,23,29),(0xc5fd3313073f033234,23,39),(0x138b7aa1e60c8dcccc,23,43),(0x37c9ce9f60587faa684,23,44),(0x2aeda10d2df9d2a9464,23,47),(0x17695c2158d98c040e4,23,52),(0x8d94eef92136f6bb0,24,43),(0x1fa178955e886a8418c,24,49),(0x36619ab4e77ac653498,24,59),(0xfd61db483cedf78e8,25,25),(0x15b9bfb399e51e37c,25,43),(0x12daefbe4e9b35d0e48,25,44),(0x1083221841e41fc158,25,45),(0xda0db6ec1ceb180838,25,50),(0x10aea1f5aa0fa4efd08,25,52),(0x5b8f479f53046bc6a4,25,53),(0x12e69a7b5449a664ca0,25,59),(0x23f93e80cc787b84a48,26,36),(0xc2f4ca405fadc17ef4,26,52),(0x71753a30cbb3fce970,26,53),(0xa54399a30712de2288,26,59),(0x59962a7815cf40dc34,29,45),(0xf44ebe6618f5162d3c,29,49),(0x3b48d26f7f59e2f3d0,29,54),(0x1ab799db8ea0cedf454,29,59),(0x13b753dd22db2b80c08,30,36),(0x1667e5add5f7721d4d8,30,45),(0x65bd1586fe5fda15c0,31,47),(0x7c5c2b9e15fbd598b0,31,49),(0x1ee58935f8fc1ebc8,31,51),(0x13e2b4519eb00c59c70,31,55),(0x25ef5efb727ca5dfc38,32,36),(0x975545623ed6ed01f8,32,45),(0x29ba0a193b1f55cb00,33,49),(0x11532ce313625f93a78,33,54),(0x90bd1f93e3f8780d4c,36,42),(0x7bcfd4c24e016540,38,40),(0x33070b3f0f87a14e4,39,47),(0x170442a860aa430ba96,39,51),(0x12f90ef04fed01304,40,43),(0x519af53f94b51eb52,40,51),(0xec4fcf162c73d3362,40,55),(0x2d8461a7f549ab8606,40,56),(0x17e17a16f5808cd39a,41,45),(0x2aae66522a823e59c,41,49),(0xe2e8dddd51d36bfb0,41,54),(0xfb111c5ebd1a2a62,41,55),(0x1697f0b773395b12b2,42,55),(0x18849aa99c1f4c1cdc,42,56),(0x3a5ca869ef3877d929,43,53),(0x3eda0c6a8d300a1a89,43,57),(0x34cb6dddd718952640,43,59),(0x8063d6f0132d29cf34,46,59),(0x728ed1262d393a5a0c,47,47),(0xc95951eb824253e236,47,51),(0xad0837c49f7dc0c56e,47,59)]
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
theorem conclusion : AffineWireTree.Solves t4993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4993

namespace W113Vega13.C08.N4995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x108a910da20dad67154ee90,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x5e101b67bf47ae9046c41ee,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x953b2f4b2a77ce7d8b606c,0x1000200111100,[.raw 2 0x1fff55f 21 0x13502053805360534052f0a25041f041d02191411]⟩,⟨2,0x701909acd048e38b1ab528e,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x135021938193719361933192f322e032a022864231e1e1e19019617]⟩,⟨2,0xe80cdc8223dbe61cf11a02,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xaa2705091ff90ae912f448,0x1001010110002,[.raw 2 0x1f775ff 20 0x1390207040136013501330132012f022402060e]⟩,⟨2,0x3307ef4cf0fa2090b0a0c9e,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xdb117b599862bf09de2d32,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xbae345b2599981c4c90c46,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x9c6dd40ff385a9921a01e6,0x110101201100,[.raw 2 0x35ddf5f 37 0x13302060401c839323864373230642f062b01293c1d321a01f0193c1801a010140d05d51b]⟩,⟨2,0x3a30aebbaaf8e586996698,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,0x1bd757074117c157ed6a422,0x111011200011,[.raw 2 0x3575ff5 28 0x1938193719361933192f322e032a022864231e1e1e19019617013502]⟩,⟨2,0x7b67d50c129856de2e8ade,0x111010002011,[.raw 2 0x3577ff5 8 0x137020135020604]⟩,⟨2,0x242450a09d60c469fe838a6,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x31c462e89f14f6e83fe3b0c,0x1001000110002,[.raw 2 0x1f7f5ff 26 0x13902012a012801260f21421f051e0f1a05140513050d01a515]⟩,⟨2,0x679696cfafe4f04430d85a,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xbe810de230e65c5e19c592,0x111010200011,[.raw 2 0x3577ff5 35 0x1963802933701af33193001af2f042a0b2903f4231e1e46191e10048d170135020604]⟩,⟨2,0x42c718422e4ced52b572a04,0x1001000210001,[.raw 2 0x1f7fdfd 24 0x13902012a012801260f21471e0f1a05140513050d01a513]⟩,⟨2,0x42807d6a2a32daaf280776,0x1001001210001,[.raw 2 0x1f7ddfd 34 0x13902060419373230192f012b0129221e021d021c021b041a0a141810020f018c1b]⟩,⟨2,0x4d922872e544b64f5ece5a,0x10110201110,[.raw 2 0x3dd7f57 34 0x127027d39193419337d321930642d0428012601962402de231411280e640602ac1b]⟩,⟨2,0x722997816a84d9a9cda18c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0xf3eefba4b912cee3aff760,0x111210000011,[.raw 2 0x3577ff5 40 0x1e13801fa3701963401e12f012a042901962501fa240a1f0a1e3c1d14100a0d048d1b0135020604]⟩,⟨2,0x2a28a69b0c4bab999ffc744,0x1001000111002,[.raw 2 0x1f7f57f 33 0x139013601350619340d2b022a012604a6240a210a1f781e781b6e0e0a0d04f117]⟩,⟨2,0xc15bd6b3632f1949c39cbc,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x5731dee0e52f1cef378e8,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x110f1e4829d693d5b474b4a,0x101200010001,[.raw 2 0x377fdfd 10 0x138020127020c020606]⟩,⟨2,0x13a52486e628ef5c1005a7c,0x110110000112,[.raw 2 0x35d7fd7 27 0x1438142f012b2824081e021b0a10080e2d11013901360135020608]⟩,⟨2,0x8a803859bdeb25fae60094,0x110110001112,[.raw 2 0x35d7f57 28 0x413832370f2f042b1421481f0e1b1418141642100298150139020604]⟩,⟨2,0x23d81996a6845e713c83c6,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1935012b012a1907013602]⟩,⟨2,0xd8bd02201fad278670f458,0x1010010100112,[.raw 2 0x1df77d7 16 0x12f02240223020c0801360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4995.length) := [(0x293708fc9d2f0a1046cdff4,3,38),(0x2fb8b6bdeeb2add52ec7970,6,38),(0x859d56f953f68ff8a2d168,6,41),(0x64306d999b1dea99e316988,12,22),(0x6826190119b1a0bf5e960d2,12,43),(0x4cc1b767f8998c55889aa18,13,13),(0x16a08157049799fa0c031bc,13,14),(0x3dc4f29d7c296647f9d67a6,13,50),(0x6e2610c72177974c3ffae74,13,54),(0xc617d6bc4409c2ce0613a0,14,14),(0x3161a874de948147b677be4,14,47),(0x400380c97115b6a8e251d0,16,50),(0x54ade15aaaad2283f4d80a0,16,55),(0x3c370341c1f05a9c3466108,20,20),(0x2ba4e5155afca3b7c008636,20,49),(0x940b6ced9c709b0870e494c,20,54),(0x34b83330b154b450ec0a4ae,21,55),(0x35c7d697d1feb1a4aa068c8,22,50),(0xf9046be003ad32f0195532,22,55),(0x11aa7606d07acb59d7433c,23,38),(0x6a76e2fb8e7c01138c68aae,23,44),(0x17360bef633f45b30d7aa864,23,47),(0x2193c8263dc797bd4299b2,24,40),(0x9fb57f637dc78f22a1ff8fe,24,57),(0x2ab3ee0f0c72f7d2a43c108,25,25),(0x5ab7f7fea4ad2abac039c0,25,40),(0xc8a19a188afa2e07ebc75a6,25,44),(0x93665dac7053238b09233a0,25,57),(0x71060dbd7b617e725fa1274,26,53),(0x3814895e78239d021af86cc,26,54),(0x59fb23e5b629fe8665edb9c,27,47),(0xae782aae1b22a20480f0a0,28,36),(0x166fe1aea1ab03b82375d68,29,29),(0x3be81ec28e920b4c5e3b548,29,31),(0xc07bfb57c3c66ad25dbf61c,29,45),(0x215461f474f8beb52849ea0,30,30),(0x1bd0d1e9fe0b0effddf4130,31,31),(0x134b31abe57c8a42b58e9b6,31,47),(0xff2b05a1164610d2d56cfc,31,55),(0x48f0f3cc9cb3ac9be05a46,32,40),(0x826321fd9da3b4740dc36e6,32,56),(0x480a26c64aa32314b15b408,33,55),(0x26623d972c0c5e2c5f74868,36,38),(0x4dc15ad2050fb0268f3456,36,43),(0x90c7cd09b3d65b2a320787,38,39),(0x213c2b003236f98e0bf38,38,40),(0x701c5929d354f7b60fe282,38,51),(0x3318b20f15c49c9cd34f44,38,53),(0x3a2dcfdad9a820c1b36cf0,39,40),(0xaa07223221f4b1b5b0f38,40,43),(0x2bfd6cbd1042a4beba9bf,40,47),(0x2739507719acf62b7a0fbb5,40,53),(0x1b319c031aaa6d68f3eb0c6,40,54),(0xddca6d8570d1f04a3b99e9,41,51),(0x6869748d757dbed29d1b76,41,57),(0x1a814a5f0dc2fc84c46e54a,42,47),(0xe9cc0fb3b7c7a6ac996eab,42,53),(0x58176af603f922ab538a45,43,50),(0x1356f33500d736fe5e8e1e,43,53),(0x214ab69498c2d20c5857f23,43,55),(0x876c8f95926c648a39db0c,43,56),(0x1c5d1c36668a4bf02eb785,43,57)]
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
theorem conclusion : AffineWireTree.Solves t4995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4995

namespace W113Vega13.C08.N4998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11dfcdb0c4a0c52e,0x1101000010021,[.raw 2 0x177fdfd 8 0x13a020127020604]⟩,⟨2,0x5723cca830ecc4ba,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4c4d11985383748,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x6460a81be8c55b4,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x4d3607856a1bdb16,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x386d63b8cc25d4e,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x33e5f54be8b4be8a,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x29eabbd3d79106ce,0x110101201100,[.raw 2 0x35ddf5f 35 0x13302060402ac3a01963701962f122b0d2904d822461a03a41978183c1478100bf517]⟩,⟨2,0x60b8d341d7a39a2,0x1000100111200,[.raw 2 0x1fdf57f 23 0x135020a3b05370a2f0a2c0420041b021a0219080e2313]⟩,⟨2,0x10b495cf08845da0,0x1000101111200,[.raw 2 0x1fdd57f 28 0x135020604193b193a643701af3001c82f042a01261e0e1e0d02ac13]⟩,⟨2,0x2195ec02b8f29848,0x1000100121100,[.raw 2 0x1fdf75f 28 0x135021937642f322e642c062b01263c1e0a1b0a190a18640d02ac17]⟩,⟨2,0x364e2719dc1ddd54,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x32c958a81e006c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1d555d731ad4b18,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0xadcaf18577110a0,0x1101200010001,[.raw 2 0x177fdfd 10 0x138020c040127020604]⟩,⟨2,0x4a21257f066fcf64,0x110011000211,[.raw 2 0x35f5ff5 10 0x13b0201350131012e06]⟩,⟨2,0x28eeda1a9cd7f570,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1fcd12c48d5697d4,0x210011000111,[.raw 2 0x3df5fd5 15 0x13b02013a01370235012c0125020b]⟩,⟨2,0x11f438ccb636d276,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1935012b012a1907013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4998.length) := [(0x191215fcca41c532,6,40),(0x36197983fe922b38,6,42),(0xc820a5b73a5177c,12,43),(0x53fd1489802b25298,12,47),(0x209145ab45f3afde4,12,59),(0x6ff28534928d567c,13,53),(0x24fe955edf74d56e,13,55),(0x9d205213888f7068,14,36),(0xfe0a8605a1f932c0,14,55),(0x4507aa953a99fef0,15,53),(0xe15a2c4a73f06006,15,55),(0x31673a4aa705b841a,16,53),(0xadbcc938eaf0e48c,16,54),(0x1bd3b891293b20d94,17,53),(0x1b8fe045971b2188,18,47),(0x16b9d0078b26cdc4,18,53),(0x4e1e796bbf7969fc,20,47),(0x28801757ebad6d64,20,51),(0x80d84d50578dcaea,20,54),(0x16fe67ec7d6716a0,21,47),(0x1b73f873b2d69504,21,55),(0xa7005e7df3918eb8,22,36),(0x2b3842123ba09068,22,52),(0x20ab9cb26ac95cc2,22,55),(0x66074fbda8873160,23,25),(0x6df3c3aa304e39a0,23,51),(0xc9463788117a53c4,23,54),(0x16765e68d566a882e,24,53),(0x113bc360a828419b0,25,47),(0x13f4f70c695e9d6d8,25,52),(0x3e7490a14bd1d7d0,25,53),(0x1038fe1ea74b40d28,26,36),(0xa5030d08793da05e,26,53),(0x87551fb6c53b6898,26,55),(0xd98f1eeb190a55dc,27,51),(0x13e7ac8876cd6fa8,29,29),(0x93af0dd155e0d7c,29,44),(0x301db3bd4c643768,29,56),(0x172649b458d969290,30,36),(0xe6ce7a437d79fec8,31,36),(0xca5712607768e2a8,31,51),(0x23ed46d1c04efe1e,31,53),(0x52d588ededb99650,31,54),(0x87a8e1834967082,31,55),(0xd2d95bf2ff07a8,32,38),(0x2993536185c041c,32,40),(0x19e8fd6d1f98aa80,33,55),(0x437f430eec9cf58,36,40),(0x76f1f5805f54478,36,42),(0x19609c08f1c003590,36,49),(0xdf2858de0a74a3da,37,47),(0x511b32ca9a7a983e,37,51),(0x5be92a275178266,38,55),(0x1e3d76306e53472fc,39,45),(0x19a507eb8ca3d3f4,39,49),(0xd8ace4da48568460,39,51),(0xef795678f9520,40,40),(0x1dd73247bb67b8,40,43),(0x207d3500db92b68f,40,53),(0x3b4f88ee00ad9a1,40,54),(0x17e0d65594dfa63e,42,53),(0xc319530f676a82,43,43),(0x6f1382f4dbb48f9,43,45),(0xd43a83daa94a71f,43,56),(0x338d283bab277ac,43,59),(0x12bf6e05846c7054a,44,45),(0x3f2624656f98c157e,47,49),(0x142abecbc7fb194ce,47,51),(0x24207ded56cde213e,47,52),(0x49262397a71875fa,49,51),(0x2ae2d6e836df7ef8,52,52),(0x1332e6a8317aab02e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4998

namespace W113Vega13.C08.N4999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x185ea0bbb999eebc8247744,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x97e23a5da880d60e0102e6,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13b020537322f322c022b0420141e041b021a02192c0e7315]⟩,⟨2,0x2a9dfbdcc4bf71ac831614,0x1002101111000,[.raw 2 0x1fdd57f 27 0x13b0206040a381e373c30462f012a0a23021e0210100e0c0d6915]⟩,⟨2,0xa23bb32df6893e4cc6e96c,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x10058890db3c69ec25677d4,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x135021938193719361933192f322e032a022864231e1e1e19019617]⟩,⟨2,0x191b7d1f2413c16ee2c8a8,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1612d958083c71b07bffe56,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x12f6fcb8852b99eeec8f7c,0x1101000010021,[.raw 2 0x177fdfd 8 0x13a020127020604]⟩,⟨2,0xac4bc6207e0214cbb31ea8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1c43d95958fc1b277f0ace,0x1101000210001,[.raw 2 0x177fdfd 12 0x1380223020c060127020604]⟩,⟨2,0x2e60151f16eb5d3520d33c,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x165a6251d76febf569826ac,0x1001000110021,[.raw 2 0x1f7f5fd 14 0x13b0132012f022402230a013902]⟩,⟨2,0x10bf9d58af3d310037b87a2,0x1101000010012,[.raw 2 0x177fdf7 17 0x13a0219341933192f012b01286406190d]⟩,⟨2,0x7ad23ef7e51a39b84ddea4,0x1001200110001,[.raw 2 0x1f7f5fd 11 0x193b012b012a1907013902]⟩,⟨2,0x3b4ae246dbac2858315364,0x111010200011,[.raw 2 0x3577ff5 35 0x1963802933701af33193001af2f042a0b2903f4231e1e46191e10048d170135020604]⟩,⟨2,0x135c1e32082603315e007a,0x110010200111,[.raw 2 0x35f7fd5 27 0xf380a330f2f012b14243223081e04190810080e2315013b020604]⟩,⟨2,0x82bd89e72a55b03ab5b122,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013b02]⟩,⟨2,0xa18d63447a22180ad4d97a,0x110211000111,[.raw 2 0x35f5fd5 11 0x1939012b012a1907013b02]⟩,⟨2,0x30b9e1346c97d6e79beb24,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x8e5dcd672555f249d64a2,0x10111201110,[.raw 2 0x3dd5f57 12 0x12702060401380223020c06]⟩,⟨2,0x9e1efaf56ac1fc7cbd57c4,0x1001010210011,[.raw 2 0x1f77df5 35 0x2ac3a01963701962f122b0d2904d822461a03a41978183c1478100bf5170133020604]⟩,⟨2,0xaae121051f9ff92756512,0x1201010010011,[.raw 2 0x1f77df5 10 0x13a0207040133020604]⟩,⟨2,0x6186c6221ff1915e2fdec,0x12110101100,[.raw 2 0x3dd775f 14 0x13b0133012f020702060a013202]⟩,⟨2,0x26388c7bacb24cd7018b34,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4df7361357a01aa4db016,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x208d1d296af75c7055e3f8,0x1100101010021,[.raw 2 0x17dddfd 14 0x132022404013b0139012f022308]⟩,⟨2,0x29d6bf8e9dc3da663ab6be,0x11010101120,[.raw 2 0x3d7775f 14 0x13b0139012f0223080132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4999.length) := [(0x11070a7d850c0b41dd76eac,6,40),(0x32b64ce3ee709ea00e0344c,13,14),(0x4b9950ba62fc0ae6550da8,13,22),(0xf8cc608effb35f560d1920,13,31),(0x156d55c92e0ec22e199580,13,40),(0xc5b01f31a8031fdc68050,13,43),(0xa2c91c108e57edaaa73ec6,13,55),(0x1c985fb7404f7ed3a1cb94,14,16),(0x1e0b5649af95da472c5ece,15,43),(0x5c9343487f845c6e089da6,15,55),(0xf2eec4fd6480e94e954a4,16,16),(0x7d11f25b1bd2ddde871ea0,16,31),(0x1b874191d533463dcc11e8,18,50),(0x478d20c1f18b4ffbe5b4e0,18,53),(0x18ef3506d713c8ea6d87ba,19,43),(0x150515ff3893309b7950d8,20,22),(0x125f834eae7b252981944c,21,24),(0x141214dbbe0647590e3af78,22,22),(0x7219f718e37aa1a12d3088,23,25),(0x3bde1a9c51b9c1f48a3864,23,29),(0x25b81877963c79902c07a8c,23,47),(0x7387cfa386772c8d6986e4,25,25),(0x62308dc12c1c8a375c2394,25,28),(0xa8925f6745dddde755712,25,40),(0x31423f99b75a3a73f7bf0c,25,42),(0x31a402eac0c50260626be1e,25,59),(0x9882bfb77afea118476be,26,43),(0x2600f2a26d28058f0bfad16,26,53),(0x1033a297c4b345455a0afc0,26,59),(0xea21154c85ea01eff27e6,28,43),(0x16c853af32a0121df72fff4,28,53),(0x1d09ee4ac25d54b27958c0,29,31),(0x13d1cdca9e4ea7e7ab4b758,29,44),(0x660652ca2ce6db5e7f92a8,29,45),(0xc4c1b8006cdd8d23185418,30,56),(0x16591a3aff7783763be5298,31,31),(0x3ebb4f283f1abfd1406ee0,31,32),(0x1acddafa22ac2781ca00352,31,55),(0x195b7ece6ea9f0d7234810,32,42),(0x7ec74ff24f3b8286d9d7a0,32,45),(0x95ab4286cc5064e3598cfa,33,58),(0x609272dfa511328ce74a2c,35,38),(0x65ee5c827c1b15063aa3d,38,43),(0x74aa80aae4be6d97639005,38,51),(0x4522f78ebe967d925606a,38,53),(0x9b01d4d530347f2ddc0381,38,59),(0x3a36622f74fa6bc4c36e9,39,42),(0x578004b175bb925abbecf,40,43),(0x232180dcd15912557ebdb2,40,47),(0x671e0be9630d3eb4bd1018,40,53),(0x7bc2c23bd668cb688fd040,40,57),(0x6e05c9ccfbd1e232ef33a4,40,59),(0x3eb69dba8fdcbea8c08c5,41,43),(0xe221f791a9de9d78a812a,41,47),(0x626d1bdf115d280d5487b5,41,51),(0xeb9fb181ff67af4666721,41,52),(0x354a3a272b6c318263c6c7,41,54),(0x2c2d03e58e0c75275ad560,41,59),(0x98c4638add0730b91cc784,42,47),(0x151a87361f65a2fc1388c1,42,53),(0x3431a715e0d21926957a35,42,57),(0x1bc27fd11849decc8d28b3,42,59),(0x2d3e8a8b39b2580935f41,43,43),(0x4caf8d2d39be870bd03c6b,43,55),(0x80441449eca0e9da5491fa,43,58)]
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
theorem conclusion : AffineWireTree.Solves t4999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4999

namespace W113Vega13.C08.N5000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x12f60b2bedccce0,0x12110101100,[.raw 2 0x3dd775f 31 0x7d3a323832374b354b33193101af2f4b2c0228032614192814029319013202]⟩,⟨2,0x63e74b991eb9426,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x46d74ef08f761aa,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x4b2f68d8d40b5c8,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x9406e8a0a5c8b8,0x110101201100,[.raw 2 0x35ddf5f 31 0x1330206040a3805370a32052f012b0a2314221219041806140810020d3719]⟩,⟨2,0x164b57a2294d3a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x343c4696d07bbe2,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1a131705082a9c6,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xbce0d8cfbc89ac8,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x13502193819371936192f192e032a02280196231e1e0a1d1419019617]⟩,⟨2,0x6a8b5ad16d7cbc0,0x210111001110,[.raw 2 0x3dd5f57 10 0x1390201380223020c06]⟩,⟨2,0xadf46082ec538,0x111011200011,[.raw 2 0x3575ff5 29 0x193819371936192f192e032a02280196231e1e0a1d1419019617013502]⟩,⟨2,0x135aeeb0375c438,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0xc386bedc40fcc8,0x1010010101112,[.raw 2 0x1df7757 16 0x1360135012f02240223020c0c012d02]⟩,⟨2,0xcba1f1f5f85098,0x1100100110002,[.raw 2 0x17df5ff 18 0x13802240223020c0801360135012f020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5000.length) := [(0x50440704aac7be8,3,40),(0x508fc1485ab4f6c,3,42),(0x25c00bc9a31c8,12,43),(0xf8166d17b9d90ec,12,47),(0xe9d87e2b5871b0,14,14),(0x1f30b4c9e7a3588,14,50),(0x4f78311ecca4d4c,15,55),(0x9c7777185912c80,17,36),(0x1b5c30ca49674c7c,17,53),(0x4d6b6b9a4f52798,18,45),(0x134fd1cdfdad2262,18,47),(0xb4a79c49d3ad532,18,53),(0xa0ee4360a185be,19,51),(0x47d9613d2cdc9ec,20,47),(0x430b8197b536d18,20,51),(0x2bfd241e8541708,20,54),(0xe61000a4c66c68,20,55),(0xde06f6d1fdc9c24,20,58),(0x5f852458109cb14,21,56),(0x6ebae7489e85c12,22,47),(0xff32c7d2a087ec,22,56),(0x8b71e9be3bce64a,23,47),(0x1cce8f22a2c13dda,23,51),(0x325d7d88cc12bf8,23,54),(0x7a4dcfe658c5176,23,58),(0x907e5c8faf3db76,24,51),(0x10f5c85b7e02b9dc,24,58),(0xaae622e497f75c8,25,25),(0x2dfe784e54ccd8a4,25,45),(0x1f2dddc1fbf77a64,25,52),(0x1372b2b53b2abde4,26,53),(0x1c8c8cae3ca963b4,26,55),(0x8248da070f06b92,26,58),(0xb7a9bbd2899c9c2,27,51),(0x809813027848f3e,27,54),(0x31169baa124e40e,27,55),(0x147d664f64e82a5a,28,53),(0x67a2e3fb3d50d94,28,58),(0x2d690f3d9342510,29,29),(0xffb8c5e5e53396a,29,45),(0x6ffb2e240a7df06,29,56),(0x10d35ada8a0b169a,30,51),(0x45863bf328ec25c,30,55),(0x17be8efed397cb1a,30,58),(0x12d22ea81af2ca8,31,49),(0x72c334b64fa7376,31,51),(0xee8bbd7de219350,32,36),(0x82cd2558b892140,33,53),(0x1000816fda594738,33,55),(0x3024c22034dc30,35,40),(0x39adb15f1cee2758,35,52),(0x13692ed7417f3c8,36,43),(0xc558eff1a8e4b9e,36,47),(0x371455fe767354c,38,55),(0x1e1b2ab4d17a0d4,40,50),(0xb2df3c2aa68bf8,40,53),(0xeceb9011519410,40,58),(0x2b6d739e8f901b3,41,53),(0x15af01383fd615c,41,55),(0x222a3c615ee6765,41,58),(0x32bece131619422,42,47),(0x567141d3d12c0a9,42,50),(0x2f5c4ac1764c3d4,42,51),(0x1bd1bbde7aeeee1,42,53),(0x36a4ad61bad0023,42,58),(0x352e5dca9cc134,43,49),(0x1171245cf6545de,43,52),(0xc7cdefa3adcfca,43,53),(0x2531f59397272fc,43,55),(0x2c220853834dc88,43,58),(0x5318728c94ede14,44,44),(0x26307554cac7985,47,49),(0x2dbe382ee71af95c,47,52),(0x75fbfefa4919d52,48,52),(0x11482361df07497e,49,52),(0x225238cb0a4d8668,51,52),(0x3e84721d512f5e4c,51,56),(0xf280001247eefb2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5000

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5000 : AffineWireTree.Solves t5000 goal := N5000.conclusion
theorem solve4999 : AffineWireTree.Solves t4999 goal := N4999.conclusion
theorem solve4998 : AffineWireTree.Solves t4998 goal := N4998.conclusion
theorem solve4997 : AffineWireTree.Solves t4997 goal := AffineWireTree.combine t4997 l4997 goal solve4998 solve4999
theorem solve4996 : AffineWireTree.Solves t4996 goal := AffineWireTree.combine t4996 l4996 goal solve4997 solve5000
theorem solve4995 : AffineWireTree.Solves t4995 goal := N4995.conclusion
theorem solve4994 : AffineWireTree.Solves t4994 goal := AffineWireTree.combine t4994 l4994 goal solve4995 solve4996
theorem solve4993 : AffineWireTree.Solves t4993 goal := N4993.conclusion
theorem solve4992 : AffineWireTree.Solves t4992 goal := N4992.conclusion
theorem solve4991 : AffineWireTree.Solves t4991 goal := N4991.conclusion
theorem solve4990 : AffineWireTree.Solves t4990 goal := N4990.conclusion
theorem solve4989 : AffineWireTree.Solves t4989 goal := AffineWireTree.combine t4989 l4989 goal solve4990 solve4991
theorem solve4988 : AffineWireTree.Solves t4988 goal := AffineWireTree.combine t4988 l4988 goal solve4989 solve4992
theorem solve4987 : AffineWireTree.Solves t4987 goal := AffineWireTree.combine t4987 l4987 goal solve4988 solve4993
theorem solve4986 : AffineWireTree.Solves t4986 goal := N4986.conclusion
theorem solve4985 : AffineWireTree.Solves t4985 goal := AffineWireTree.combine t4985 l4985 goal solve4986 solve4987
theorem solve4984 : AffineWireTree.Solves t4984 goal := N4984.conclusion
theorem solve4983 : AffineWireTree.Solves t4983 goal := AffineWireTree.combine t4983 l4983 goal solve4984 solve4985
theorem solve4982 : AffineWireTree.Solves t4982 goal := AffineWireTree.combine t4982 l4982 goal solve4983 solve4994
theorem solve4981 : AffineWireTree.Solves t4981 goal := N4981.conclusion
theorem solve4980 : AffineWireTree.Solves t4980 goal := N4980.conclusion
theorem solve4979 : AffineWireTree.Solves t4979 goal := AffineWireTree.combine t4979 l4979 goal solve4980 solve4981
theorem solve4978 : AffineWireTree.Solves t4978 goal := N4978.conclusion
theorem solve4977 : AffineWireTree.Solves t4977 goal := N4977.conclusion
theorem solve4976 : AffineWireTree.Solves t4976 goal := N4976.conclusion
theorem solve4975 : AffineWireTree.Solves t4975 goal := AffineWireTree.combine t4975 l4975 goal solve4976 solve4977
theorem solve4974 : AffineWireTree.Solves t4974 goal := N4974.conclusion
theorem solve4973 : AffineWireTree.Solves t4973 goal := AffineWireTree.combine t4973 l4973 goal solve4974 solve4975
theorem solve4972 : AffineWireTree.Solves t4972 goal := N4972.conclusion
theorem solve4971 : AffineWireTree.Solves t4971 goal := AffineWireTree.combine t4971 l4971 goal solve4972 solve4973
theorem solve4970 : AffineWireTree.Solves t4970 goal := AffineWireTree.combine t4970 l4970 goal solve4971 solve4978
theorem solve4969 : AffineWireTree.Solves t4969 goal := N4969.conclusion
theorem solve4968 : AffineWireTree.Solves t4968 goal := AffineWireTree.combine t4968 l4968 goal solve4969 solve4970
theorem solve4967 : AffineWireTree.Solves t4967 goal := AffineWireTree.combine t4967 l4967 goal solve4968 solve4979
theorem solve4966 : AffineWireTree.Solves t4966 goal := N4966.conclusion
theorem solve4965 : AffineWireTree.Solves t4965 goal := N4965.conclusion
theorem solve4964 : AffineWireTree.Solves t4964 goal := N4964.conclusion
theorem solve4963 : AffineWireTree.Solves t4963 goal := N4963.conclusion
theorem solve4962 : AffineWireTree.Solves t4962 goal := AffineWireTree.combine t4962 l4962 goal solve4963 solve4964
theorem solve4961 : AffineWireTree.Solves t4961 goal := AffineWireTree.combine t4961 l4961 goal solve4962 solve4965
theorem solve4960 : AffineWireTree.Solves t4960 goal := N4960.conclusion
theorem solve4959 : AffineWireTree.Solves t4959 goal := AffineWireTree.combine t4959 l4959 goal solve4960 solve4961
theorem solve4958 : AffineWireTree.Solves t4958 goal := AffineWireTree.combine t4958 l4958 goal solve4959 solve4966
theorem solve4957 : AffineWireTree.Solves t4957 goal := N4957.conclusion
theorem solve4956 : AffineWireTree.Solves t4956 goal := N4956.conclusion
theorem solve4955 : AffineWireTree.Solves t4955 goal := N4955.conclusion
theorem solve4954 : AffineWireTree.Solves t4954 goal := N4954.conclusion
theorem solve4953 : AffineWireTree.Solves t4953 goal := AffineWireTree.combine t4953 l4953 goal solve4954 solve4955
theorem solve4952 : AffineWireTree.Solves t4952 goal := AffineWireTree.combine t4952 l4952 goal solve4953 solve4956
theorem solve4951 : AffineWireTree.Solves t4951 goal := AffineWireTree.combine t4951 l4951 goal solve4952 solve4957
theorem solve4950 : AffineWireTree.Solves t4950 goal := AffineWireTree.combine t4950 l4950 goal solve4951 solve4958
theorem solve4949 : AffineWireTree.Solves t4949 goal := AffineWireTree.combine t4949 l4949 goal solve4950 solve4967
theorem solve4948 : AffineWireTree.Solves t4948 goal := N4948.conclusion
theorem solve4947 : AffineWireTree.Solves t4947 goal := N4947.conclusion
theorem solve4946 : AffineWireTree.Solves t4946 goal := N4946.conclusion
theorem solve4945 : AffineWireTree.Solves t4945 goal := N4945.conclusion
theorem solve4944 : AffineWireTree.Solves t4944 goal := AffineWireTree.combine t4944 l4944 goal solve4945 solve4946
theorem solve4943 : AffineWireTree.Solves t4943 goal := AffineWireTree.combine t4943 l4943 goal solve4944 solve4947
theorem solve4942 : AffineWireTree.Solves t4942 goal := N4942.conclusion
theorem solve4941 : AffineWireTree.Solves t4941 goal := AffineWireTree.combine t4941 l4941 goal solve4942 solve4943
theorem solve4940 : AffineWireTree.Solves t4940 goal := AffineWireTree.combine t4940 l4940 goal solve4941 solve4948
theorem solve4939 : AffineWireTree.Solves t4939 goal := AffineWireTree.combine t4939 l4939 goal solve4940 solve4949
theorem solve4938 : AffineWireTree.Solves t4938 goal := AffineWireTree.combine t4938 l4938 goal solve4939 solve4982
theorem solve4937 : AffineWireTree.Solves t4937 goal := N4937.conclusion
theorem solve4936 : AffineWireTree.Solves t4936 goal := N4936.conclusion
theorem solve4935 : AffineWireTree.Solves t4935 goal := AffineWireTree.combine t4935 l4935 goal solve4936 solve4937
theorem solve4934 : AffineWireTree.Solves t4934 goal := N4934.conclusion
theorem solve4933 : AffineWireTree.Solves t4933 goal := N4933.conclusion
theorem solve4932 : AffineWireTree.Solves t4932 goal := N4932.conclusion
theorem solve4931 : AffineWireTree.Solves t4931 goal := N4931.conclusion
theorem solve4930 : AffineWireTree.Solves t4930 goal := AffineWireTree.combine t4930 l4930 goal solve4931 solve4932
theorem solve4929 : AffineWireTree.Solves t4929 goal := AffineWireTree.combine t4929 l4929 goal solve4930 solve4933
theorem solve4928 : AffineWireTree.Solves t4928 goal := N4928.conclusion
theorem solve4927 : AffineWireTree.Solves t4927 goal := AffineWireTree.combine t4927 l4927 goal solve4928 solve4929
theorem solve4926 : AffineWireTree.Solves t4926 goal := N4926.conclusion
theorem solve4925 : AffineWireTree.Solves t4925 goal := AffineWireTree.combine t4925 l4925 goal solve4926 solve4927
theorem solve4924 : AffineWireTree.Solves t4924 goal := N4924.conclusion
theorem solve4923 : AffineWireTree.Solves t4923 goal := N4923.conclusion
theorem solve4922 : AffineWireTree.Solves t4922 goal := AffineWireTree.combine t4922 l4922 goal solve4923 solve4924
theorem solve4921 : AffineWireTree.Solves t4921 goal := N4921.conclusion
theorem solve4920 : AffineWireTree.Solves t4920 goal := AffineWireTree.combine t4920 l4920 goal solve4921 solve4922
theorem solve4919 : AffineWireTree.Solves t4919 goal := N4919.conclusion
theorem solve4918 : AffineWireTree.Solves t4918 goal := N4918.conclusion
theorem solve4917 : AffineWireTree.Solves t4917 goal := AffineWireTree.combine t4917 l4917 goal solve4918 solve4919
theorem solve4916 : AffineWireTree.Solves t4916 goal := N4916.conclusion
theorem solve4915 : AffineWireTree.Solves t4915 goal := AffineWireTree.combine t4915 l4915 goal solve4916 solve4917
theorem solve4914 : AffineWireTree.Solves t4914 goal := N4914.conclusion
theorem solve4913 : AffineWireTree.Solves t4913 goal := AffineWireTree.combine t4913 l4913 goal solve4914 solve4915
theorem solve4912 : AffineWireTree.Solves t4912 goal := AffineWireTree.combine t4912 l4912 goal solve4913 solve4920
theorem solve4911 : AffineWireTree.Solves t4911 goal := N4911.conclusion
theorem solve4910 : AffineWireTree.Solves t4910 goal := AffineWireTree.combine t4910 l4910 goal solve4911 solve4912
theorem solve4909 : AffineWireTree.Solves t4909 goal := AffineWireTree.combine t4909 l4909 goal solve4910 solve4925
theorem solve4908 : AffineWireTree.Solves t4908 goal := AffineWireTree.combine t4908 l4908 goal solve4909 solve4934
theorem solve4907 : AffineWireTree.Solves t4907 goal := N4907.conclusion
theorem solve4906 : AffineWireTree.Solves t4906 goal := N4906.conclusion
theorem solve4905 : AffineWireTree.Solves t4905 goal := AffineWireTree.combine t4905 l4905 goal solve4906 solve4907
theorem solve4904 : AffineWireTree.Solves t4904 goal := N4904.conclusion
theorem solve4903 : AffineWireTree.Solves t4903 goal := AffineWireTree.combine t4903 l4903 goal solve4904 solve4905
theorem solve4902 : AffineWireTree.Solves t4902 goal := N4902.conclusion
theorem solve4901 : AffineWireTree.Solves t4901 goal := AffineWireTree.combine t4901 l4901 goal solve4902 solve4903
theorem solve4900 : AffineWireTree.Solves t4900 goal := AffineWireTree.combine t4900 l4900 goal solve4901 solve4908
theorem solve4899 : AffineWireTree.Solves t4899 goal := AffineWireTree.combine t4899 l4899 goal solve4900 solve4935
theorem solve4898 : AffineWireTree.Solves t4898 goal := AffineWireTree.combine t4898 l4898 goal solve4899 solve4938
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
    have v4897 : Valid t4897 x := by
      refine push_valid 38 t4719 ⟨negLinear l4719, true⟩ x v4719 ?_
      change 0 < evalLinear (negLinear l4719) x
      rw [evalLinear_neg, e4719]
      exact neg_pos.mpr (hneg 3665 (by decide))
    have e4897 : evalLinear l4897 x = signedMass w 4412 := eval_mask w 4412 l4897 (by decide +kernel)
    have v4898 : Valid t4898 x := by
      refine push_valid 38 t4897 ⟨l4897, false⟩ x v4897 ?_
      change 0 ≤ evalLinear l4897 x
      rw [e4897]
      exact hpos 4412 (by decide)
    exact solve4898 x (fun j => hw.nonneg _) (weights_mass w hw) v4898
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
