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
def t5001 := AffineClosure.negative t4897 l4897
def l5001 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5002 := AffineClosure.positive t5001 l5001
def l5002 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5003 := AffineClosure.positive t5002 l5002
def l5003 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t5004 := AffineClosure.positive t5003 l5003
def t5005 := AffineClosure.negative t5003 l5003
def t5006 := AffineClosure.negative t5002 l5002
def l5006 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5007 := AffineClosure.positive t5006 l5006
def t5008 := AffineClosure.negative t5006 l5006
def l5008 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5009 := AffineClosure.positive t5008 l5008
def l5009 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t5010 := AffineClosure.positive t5009 l5009
def t5011 := AffineClosure.negative t5009 l5009
def l5011 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t5012 := AffineClosure.positive t5011 l5011
def l5012 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5013 := AffineClosure.positive t5012 l5012
def l5013 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5014 := AffineClosure.positive t5013 l5013
def l5014 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,-1]
def t5015 := AffineClosure.positive t5014 l5014
def l5015 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5016 := AffineClosure.positive t5015 l5015
def t5017 := AffineClosure.negative t5015 l5015
def t5018 := AffineClosure.negative t5014 l5014
def l5018 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,1,1,-1]
def t5019 := AffineClosure.positive t5018 l5018
def t5020 := AffineClosure.negative t5018 l5018
def t5021 := AffineClosure.negative t5013 l5013
def t5022 := AffineClosure.negative t5012 l5012
def t5023 := AffineClosure.negative t5011 l5011
def t5024 := AffineClosure.negative t5008 l5008
def l5024 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5025 := AffineClosure.positive t5024 l5024
def t5026 := AffineClosure.negative t5024 l5024
def l5026 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5027 := AffineClosure.positive t5026 l5026
def l5027 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t5028 := AffineClosure.positive t5027 l5027
def l5028 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t5029 := AffineClosure.positive t5028 l5028
def l5029 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5030 := AffineClosure.positive t5029 l5029
def t5031 := AffineClosure.negative t5029 l5029
def l5031 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t5032 := AffineClosure.positive t5031 l5031
def l5032 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t5033 := AffineClosure.positive t5032 l5032
def t5034 := AffineClosure.negative t5032 l5032
def l5034 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t5035 := AffineClosure.positive t5034 l5034
def t5036 := AffineClosure.negative t5034 l5034
def t5037 := AffineClosure.negative t5031 l5031
def t5038 := AffineClosure.negative t5028 l5028
def l5038 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5039 := AffineClosure.positive t5038 l5038
def l5039 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5040 := AffineClosure.positive t5039 l5039
def t5041 := AffineClosure.negative t5039 l5039
def l5041 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,1,-1,1]
def t5042 := AffineClosure.positive t5041 l5041
def l5042 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5043 := AffineClosure.positive t5042 l5042
def t5044 := AffineClosure.negative t5042 l5042
def l5044 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t5045 := AffineClosure.positive t5044 l5044
def t5046 := AffineClosure.negative t5044 l5044
def t5047 := AffineClosure.negative t5041 l5041
def l5047 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t5048 := AffineClosure.positive t5047 l5047
def l5048 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t5049 := AffineClosure.positive t5048 l5048
def t5050 := AffineClosure.negative t5048 l5048
def t5051 := AffineClosure.negative t5047 l5047
def t5052 := AffineClosure.negative t5038 l5038
def t5053 := AffineClosure.negative t5027 l5027
def l5053 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5054 := AffineClosure.positive t5053 l5053
def t5055 := AffineClosure.negative t5053 l5053
def l5055 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,1,-1,1]
def t5056 := AffineClosure.positive t5055 l5055
def l5056 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5057 := AffineClosure.positive t5056 l5056
def t5058 := AffineClosure.negative t5056 l5056
def t5059 := AffineClosure.negative t5055 l5055
def t5060 := AffineClosure.negative t5026 l5026
def t5061 := AffineClosure.negative t5001 l5001
def l5061 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5062 := AffineClosure.positive t5061 l5061
def l5062 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5063 := AffineClosure.positive t5062 l5062
def l5063 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t5064 := AffineClosure.positive t5063 l5063
def l5064 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t5065 := AffineClosure.positive t5064 l5064
def t5066 := AffineClosure.negative t5064 l5064
def t5067 := AffineClosure.negative t5063 l5063
def t5068 := AffineClosure.negative t5062 l5062
def l5068 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5069 := AffineClosure.positive t5068 l5068
def l5069 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5070 := AffineClosure.positive t5069 l5069
def l5070 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t5071 := AffineClosure.positive t5070 l5070
def t5072 := AffineClosure.negative t5070 l5070
def l5072 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5073 := AffineClosure.positive t5072 l5072
def t5074 := AffineClosure.negative t5072 l5072
def t5075 := AffineClosure.negative t5069 l5069
def t5076 := AffineClosure.negative t5068 l5068
def l5076 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5077 := AffineClosure.positive t5076 l5076
def t5078 := AffineClosure.negative t5076 l5076
def l5078 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5079 := AffineClosure.positive t5078 l5078
def t5080 := AffineClosure.negative t5078 l5078
def t5081 := AffineClosure.negative t5061 l5061
def l5081 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5082 := AffineClosure.positive t5081 l5081
def t5083 := AffineClosure.negative t5081 l5081
def l5083 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1]
def t5084 := AffineClosure.positive t5083 l5083
def t5085 := AffineClosure.negative t5083 l5083
def l5085 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5086 := AffineClosure.positive t5085 l5085
def l5086 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t5087 := AffineClosure.positive t5086 l5086
def t5088 := AffineClosure.negative t5086 l5086
def l5088 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5089 := AffineClosure.positive t5088 l5088
def l5089 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5090 := AffineClosure.positive t5089 l5089
def l5090 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t5091 := AffineClosure.positive t5090 l5090
def t5092 := AffineClosure.negative t5090 l5090
def l5092 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5093 := AffineClosure.positive t5092 l5092
def l5093 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5094 := AffineClosure.positive t5093 l5093
def t5095 := AffineClosure.negative t5093 l5093
def l5095 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5096 := AffineClosure.positive t5095 l5095
def l5096 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t5097 := AffineClosure.positive t5096 l5096
def t5098 := AffineClosure.negative t5096 l5096
def t5099 := AffineClosure.negative t5095 l5095
def t5100 := AffineClosure.negative t5092 l5092
def t5101 := AffineClosure.negative t5089 l5089
def t5102 := AffineClosure.negative t5088 l5088
def t5103 := AffineClosure.negative t5085 l5085
def l5103 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5104 := AffineClosure.positive t5103 l5103
def t5105 := AffineClosure.negative t5103 l5103
def l5105 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5106 := AffineClosure.positive t5105 l5105
def l5106 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t5107 := AffineClosure.positive t5106 l5106
def t5108 := AffineClosure.negative t5106 l5106
def l5108 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t5109 := AffineClosure.positive t5108 l5108
def t5110 := AffineClosure.negative t5108 l5108
def l5110 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t5111 := AffineClosure.positive t5110 l5110
def t5112 := AffineClosure.negative t5110 l5110
def t5113 := AffineClosure.negative t5105 l5105
end W113Vega13.C08

namespace W113Vega13.C08.N5004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x93b7c514365e8d97d28f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x4d16e34b45edd474a4240,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x6f3ed1b052d3450b8c518,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x7cd53c63fe37ada81ae4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020133020c020706]⟩,⟨2,0x4eb1037ec6b27252c68d0,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,0x41c0aa504ba30fe7986d8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xaf98ab89ca4593bb4448,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x43ec2c824fba0bb10bcc,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x949904aa589c16448544,0x1012110101100,[.raw 2 0x1dd775f 37 0x7d3801af3301af3101fa2f042b07280c26019624141f1e1614156e1402de0c058a1b013602]⟩,⟨2,0x792d8c0c89e171ae112f4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020a04]⟩,⟨2,0x213d85f02542ee544cebc,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xa87ecab2232f9cb2dcbcc,0x110210000111,[.raw 2 0x35f7fd5 23 0x14351430282f142d012b5024021b1210080e4113013802]⟩,⟨2,0x19f4d271ad6c61763fb08,0x112010000111,[.raw 2 0x35f7fd5 25 0x32361935193319304b2f012b01280a181410140e6415013802]⟩,⟨2,0x6b9a13cccaf90224a0318,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x19bfbf48e53f7ecb5977c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x439d2ed7bea89ebc3198,0x1001211010011,[.raw 2 0x1f75df5 25 0xa38053405320a2f052d1424021f02190218040d0f15013302]⟩,⟨2,0x4f63ca458c7eb3b88a90,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1380214351430282f142d012b5024021b1210080e4113]⟩,⟨2,0x2cb6c3ec928c2165001c,0x1001101211000,[.raw 2 0x1f5dd7f 27 0x138020f3519330f300f2f012b14241423021e0a190810080e2317]⟩,⟨2,0x28c77ef3ababf5ad5f34,0x1002101111000,[.raw 2 0x1fdd57f 25 0x1380232361935193319304b2f012b01280a181410140e6415]⟩,⟨2,0xb76d160015f30c15e884,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x3e750c9fb35d581f6580,0x12110101100,[.raw 2 0x3dd775f 21 0x1938193519331931192f012b192701263211013202]⟩,⟨2,0xdff30a8b7907ce0f7e00,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0x151147fda6deee7e29dc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x524c6b93312336fa3acf0,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080138020704]⟩,⟨2,0x2a8f7adbd45b853ec298,0x1010010101112,[.raw 2 0x1df7757 23 0x193732341933322f012b01283223640c32063213012d02]⟩,⟨2,0x2ce44d271d211288f3d0,0x1001010010211,[.raw 2 0x1f77df5 17 0x19341932192f012b0126190b0133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5004.length) := [(0x2c9a67678c6a212af1928,6,41),(0x1329c4ba7fac3819058758,13,14),(0x812a14972434067723a0,13,40),(0x754c9755bc904257e840,14,14),(0xe6becd1c325e11e3e140,14,31),(0x1140adcab2cc52f1d678,14,55),(0x105e0bcaf62f6c22b0d490,16,16),(0x6f5392c47d7a0a2c463a0,16,31),(0x37169243e47e8c84778b6,16,43),(0xbd39f54f737d0e651511c,16,55),(0x1121c118697741208154a4,17,56),(0x412959368c9a9c4f1bc8,18,29),(0xacf22a64e77b88bad19dc,18,55),(0x775f49285ccbe5d0a70e,19,43),(0x7dab4a037af8286e63210,19,55),(0x184b5f3ec5559e24c3a134,21,47),(0x1c28f8ffd7ce7b9c5dce0,22,31),(0x567476f19ca3c74e905a4,22,52),(0xad3e84b20258937527e8,23,25),(0xef95d1f1e6b502b650c,25,38),(0x1440af5872345d696c88,25,40),(0x3399bb4afc68d7615bd1c,25,47),(0x54e0ea69a5a2033f9ba0,26,31),(0x4284491f0af969138c6b8,26,36),(0xb2dce6ac2b0cadb7c70,26,43),(0x75dfc5f0047323b9eb004,26,55),(0xd419410e983ab08d1010,27,31),(0x16ab14f2847afdd149ba,27,43),(0x2ca0ef08e1513857ef1a,28,43),(0x13f840aaca7d929fef6ac,28,52),(0x7c73b046519c7613316c4,28,56),(0x238cef33a2c6b835464e,29,43),(0xa2cc81243ed4bdf2c87c,29,54),(0xcdfbda610c40ad411680,30,30),(0x1462699904b1a432ea348,30,31),(0x55f018d9fb6e81713d8c,30,42),(0x26d50b2a6bc8a9a67aef8,31,31),(0x8b6d645794cbd598d060,31,43),(0x17bcf22f7c97c8c5832d20,31,53),(0x4d57e121b6cbcd3350f5c,32,52),(0x8ca669f0039f8837fcc70,33,51),(0x139f2a4b86b851ba97e8fc,33,54),(0x4498d7b41d53d5e5afdd0,33,55),(0x436a252d173b3bf5a58d8,36,38),(0x12df54ed460988184571c,36,42),(0x59452276d1062b59607b4,38,51),(0x633e30d35978fcff18dc,38,52),(0x49e43610fd2ff37b991e0,38,56),(0x3c2c4a31f505c757ce48,40,43),(0x2d318bed5b908d1da695a,40,47),(0x55292fb05aff3c0238f8,40,54),(0x55df8aecf517af26ba4c,40,55),(0x2d711252fa25a0b5a158,40,56),(0x217b2d1bb9f8fdde6a25,41,43),(0x2601636b138ac75f0946a,41,51),(0xbc3be708b7b2352735e4,41,52),(0x2b96723aab307261eff10,41,56),(0x1565a073bc08b576fe6a8,42,47),(0x1908a143a8700f8863ca2,42,51),(0x3b0c63485cf89cf80266a,42,52),(0x328d882190536483ec15a,42,54),(0x400375c44c82228c001e,42,55),(0x156133ecb7845c16a056,43,43),(0xb79f025a2d6941de3c54,43,44),(0xe600f52c7ec2bbdeeca1,43,48),(0x34df7441b7b4b224d0ac2,43,54)]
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
theorem conclusion : AffineWireTree.Solves t5004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5004

namespace W113Vega13.C08.N5005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x34e1b,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0x26fc6,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,71109,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,60538,0x1210110101100,[.raw 2 0x1dd775f 22 0x193864346433042801261e0f1e0e320c01c811013602]⟩,⟨2,11326,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,45191,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x2260e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,34354,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3ef8a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,2446,0x110001012011,[.raw 2 0x35fddf5 6 0x13702013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5005.length) := [(30536,0,0),(59154,0,1),(58400,0,2),(59522,0,3),(60181,0,4),(59568,0,5),(59660,0,6),(59842,0,7),(59641,0,8),(59576,0,9),(59997,0,10),(59105,0,11),(59594,0,12),(30024,1,1),(59804,1,2),(59571,1,3),(59005,1,4),(59574,1,5),(59681,1,6),(59614,1,7),(60099,1,8),(59873,1,9),(59884,1,10),(59565,1,11),(59810,1,12),(30140,2,2),(59937,2,3),(58853,2,4),(59764,2,5),(59833,2,6),(59752,2,7),(59745,2,8),(59853,2,9),(59708,2,10),(59983,2,11),(59691,2,12),(29901,3,3),(59717,3,4),(59834,3,5),(59533,3,6),(59482,3,7),(59357,3,8),(59512,3,9),(59626,3,10),(59358,3,11),(59421,3,12),(940,3,47),(30115,4,4),(59965,4,5),(59754,4,6),(59403,4,7),(59326,4,8),(59483,4,9),(59262,4,10),(59908,4,11),(59717,4,12),(30279,5,5),(59539,5,6),(58892,5,7),(59100,5,8),(59329,5,9),(59229,5,10),(59469,5,11),(59668,5,12),(29731,6,6),(59556,6,7),(59531,6,8),(59527,6,9),(59510,6,10),(59473,6,11),(59547,6,12),(0x351a0,6,15),(0x6f39b,6,16),(0xc529f,6,20),(0xa2a15,6,23),(0x98ae1,6,27),(99694,6,38),(0x1df8be,6,39),(28581,6,40),(18204,6,41),(0x182f2e,6,44),(0x158928,6,52),(30543,7,7),(59387,7,8),(59346,7,9),(60199,7,10),(59271,7,11),(59434,7,12),(30048,8,8),(59960,8,9),(59826,8,10),(59452,8,11),(59532,8,12),(29959,9,9),(59810,9,10),(59420,9,11),(59460,9,12),(30245,10,10),(58725,10,11),(59370,10,12),(30231,11,11),(59726,11,12),(0x286be2,11,55),(0x76687,12,12),(0xb5986,12,23),(32894,12,24),(0x2147f,12,25),(0x13190e,12,44),(0x1009dc,12,49),(0xcb167,12,50),(0x22f5f,12,52),(31137,14,52),(0x6c516,18,55),(0x1ec2b,20,23),(5374,20,43),(0x1043b1,20,49),(0x63dda,20,51),(0x19f3a,22,55),(0x227b7,23,25),(44981,23,29),(0x1deaa,23,51),(44894,24,43),(0x52b14,24,45),(0xe2d31,24,51),(0x19f55,24,55),(17037,25,43),(0x75bde,25,49),(0x5c3c6,25,51),(0x21b34,27,55),(0x2a032,28,55),(67995,29,49),(42287,31,55),(0x554b0,32,45),(0x95c51,34,55),(0xbde4d,35,36),(88768,36,40),(0x220e2,36,43),(0x141b25,36,49),(0x2fdd84,36,50),(0x4e20b8,36,51),(0x23bcfc,36,52),(0x31949e,36,53),(0x11b975,36,56),(1790,38,43),(12788,38,47),(6239,38,51),(85516,39,47),(2474,40,43),(51604,40,47),(5982,40,51),(1342,40,55),(11298,43,44),(32918,43,52),(65061,43,53),(11555,43,55),(0x39e0f,44,45),(0x1004f5,45,54),(0xdbbbe,47,52),(0x2102c7,47,53),(0x40205,51,53),(0x40553,51,55),(0x567cd,52,52),(0x106e37,52,53),(0x49369,52,56),(0x3b281,53,55),(0x1fbc9,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30888,![1,1,-1,0,-1,2,0,-4,2,2,1,-2,0]),(1412,![10,15,-7,3,-6,16,0,-40,21,20,12,-24,0]),(533,![21,10,-7,-4,-19,-28,0,40,12,8,39,-29,-8]),(43,![24,26,-39,-28,-8,16,0,10,1,-22,-14,7,40]),(142,![10,-14,-1,21,7,40,0,12,-28,-17,11,-29,0])]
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
theorem conclusion : AffineWireTree.Solves t5005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5005

namespace W113Vega13.C08.N5007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,95422,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,85659,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x259cd,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0x2c3da,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,6601,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x1e525,0x1010110121100,[.raw 2 0x1dd775f 13 0x1934012b0126320a1909013602]⟩,⟨2,6403,0x1012110101100,[.raw 2 0x1dd775f 8 0x131020a04013602]⟩,⟨2,50604,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x1d240,0x1001011111002,[.raw 2 0x1f7557f 23 0x19381931012b012832233206320d01330132012f022408]⟩,⟨2,53106,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,1118,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1dd92,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f02240819381931012b012832233206320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5007.length) := [(1950,0,0),(5321,0,1),(5972,0,2),(4375,0,3),(2233,0,4),(3916,0,5),(4430,0,6),(4796,0,7),(5422,0,8),(4272,0,9),(4490,0,10),(3627,0,11),(4602,0,12),(2130,1,1),(4509,1,2),(4062,1,3),(4276,1,4),(3661,1,5),(4195,1,6),(4987,1,7),(4807,1,8),(3717,1,9),(4973,1,10),(3472,1,11),(4203,1,12),(2750,2,2),(3875,2,3),(3525,2,4),(3676,2,5),(4290,2,6),(4698,2,7),(5324,2,8),(3826,2,9),(4622,2,10),(2595,2,11),(4338,2,12),(2162,3,3),(4864,3,4),(4473,3,5),(4297,3,6),(4207,3,7),(4002,3,8),(4370,3,9),(4255,3,10),(4538,3,11),(4275,3,12),(72830,3,32),(0x234284,3,35),(0x11f912,3,36),(9249,3,43),(0x13438a,3,56),(2307,4,4),(5289,4,5),(4666,4,6),(3849,4,7),(3491,4,8),(4783,4,9),(4195,4,10),(5914,4,11),(4374,4,12),(2978,5,5),(4266,5,6),(2572,5,7),(3589,5,8),(5895,5,9),(2822,5,10),(4369,5,11),(4169,5,12),(2314,6,6),(3585,6,7),(4303,6,8),(4470,6,9),(0x10afc7,6,10),(4748,6,11),(4390,6,12),(0xe2dfc,6,20),(88505,6,29),(50339,6,32),(0x1f7489,6,46),(0x2d3630,6,47),(2552,7,7),(5312,7,8),(4226,7,9),(4818,7,10),(4187,7,11),(4209,7,12),(2376,8,8),(3155,8,9),(4548,8,10),(3567,8,11),(4347,8,12),(2096,9,9),(3782,9,10),(4245,9,11),(4273,9,12),(2159,10,10),(5217,10,11),(4419,10,12),(0x5a8d4,10,45),(0x1c7ee5,10,49),(0x4edb0,10,55),(0x715f2,10,56),(2877,11,11),(4352,11,12),(2299,12,12),(0xb8495,12,24),(0xd97ec,12,30),(0x43b89,12,31),(0x35393,12,32),(0x24a36,12,43),(0x27b082,12,47),(0x20f472,12,52),(0x1b7b7,12,54),(0x4724e,13,36),(32421,13,43),(0x151b89,13,51),(0x50a9f,13,56),(0xd58a7,14,36),(865,15,43),(44616,16,36),(2239,16,43),(94209,16,56),(15615,20,43),(0x1a55d,20,55),(91002,22,52),(0x46ad0,23,52),(15350,24,43),(66507,25,51),(0x28283,30,56),(67077,31,36),(0x3ae40,32,36),(5567,32,40),(0x5a317,32,45),(0x138a53,32,51),(0x42b11,35,36),(0x5c4a1,35,49),(0x27224b,35,56),(24556,36,43),(0x1129bd,36,47),(0x2ff69a,36,51),(0x2d46d9,36,54),(11693,38,51),(0xb4a03,39,49),(0xfec0b,39,51),(0x2c665,39,56),(628,40,43),(40103,40,56),(1908,43,43),(39991,43,44),(67953,43,51),(0x2b88e,46,56),(0xc3ee2,47,47),(0x1fee28,47,51),(0x45cf5,47,52),(0x11ae47,47,53),(0xfd293,50,54),(0x227ea4,51,52),(0x7bc61,51,56),(12788,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(416,![24,13,34,-8,-15,-40,25,-15,21,-27,-2,16,16]),(21170,![1,-1,-1,2,0,-3,-2,2,2,1,4,-1,0]),(297,![1,0,1,-2,-2,-1,0,-1,-4,3,3,2,-2]),(1001,![3,-22,-13,0,1,36,11,7,0,8,23,-40,-2]),(1117,![1,3,5,0,-5,-18,-8,-23,34,40,1,-17,-2]),(79292,![1,1,0,0,-2,-3,2,2,1,0,4,0,0]),(2322,![3,3,-11,0,14,-4,18,1,18,-14,-13,-5,-40]),(699,![8,-11,11,-2,-11,40,9,-21,3,23,-16,-40,0]),(11461,![0,0,1,1,0,3,-3,3,-4,-3,0,-1,0]),(469,![24,22,36,-7,-40,-31,-13,28,34,-9,13,-37,0])]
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
theorem conclusion : AffineWireTree.Solves t5007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5007

namespace W113Vega13.C08.N5010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f3fe98af8c3c2b438cf4,0x201001010011,[.raw 2 0x3f7ddf5 10 0x136020133020c020706]⟩,⟨2,0x78d6457f71e6c9ed64036,0x102001011011,[.raw 2 0x37fdd75 10 0x1360203040137020a04]⟩,⟨2,0x320318277ec210480dac56,0x101001010021,[.raw 2 0x377ddfd 25 0x1360201fa3a19390b2b012903c2240a1f01d2146e10068711]⟩,⟨2,0x29c7978083dd4265942868,0x201001011011,[.raw 2 0x3f7dd75 12 0x1360203040138020c020706]⟩,⟨2,0x1482f7ac6e78c9aabdb8ca,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b012f020c0206020308]⟩,⟨2,0xad89d2d285e7ffe877fa0,0x1010110101120,[.raw 2 0x1dd775f 25 0x1fa3a19390b2b012903c2240a1f01d2146e10068711013602]⟩,⟨2,0x4a9a775a1684febcbacb8,0x1210110100100,[.raw 2 0x1dd77df 12 0x138020c0207060136020304]⟩,⟨2,0x160b600a72948620199e78,0x1210110101100,[.raw 2 0x1dd775f 10 0x133020c020706013602]⟩,⟨2,0x1f17903dfc683ea9ed19e8,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x277445fde3227559b374f6,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xa43636001ce0927830c1e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x636bc617dd655c75c4f42,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0x2131e81883ede5474fc576,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x2d2caed073a0083d404ac,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x23d368458e8351296ea24,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0xaac160547b656f5bba9a6,0x1001011211001,[.raw 2 0x1f75d7d 34 0x193a19361931012b0128190b193a553837361934012b02210a1d02190c140c105515]⟩,⟨2,0x1f4078f4301dc7c7d1f7a,0x111010000211,[.raw 2 0x3577ff5 25 0x32361935193319304b2f012b01280a181410140e6415013902]⟩,⟨2,0x4eb911faf253d8ee2e3890,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193a19361931012b0128190b]⟩,⟨2,0x70db2c6a2c03370846392,0x110100001112,[.raw 2 0x35dff57 23 0x1330132012f022402030a193a19371936012b0128190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5010.length) := [(0x11d9ed1c855b12448b64f2,3,41),(0x78795615e38bb6f04f4b0,12,16),(0x8d61f7b7a06328e9d4b0c,12,43),(0x32e6ed849a0a13a62f48bc,13,51),(0x1ba462129007654c2fedd8,14,14),(0x257767ff6bd10949750cf4,14,31),(0x37b0f423289405e501746,14,43),(0x5db60eac3671b274b1ba0,14,47),(0x5b3e4a7f503c2c11fab536,14,51),(0x69fae45df13a2c396ab1ce,14,52),(0x5eeb7f8fb2a1d44eb68890,14,58),(0x1f5bedd6818c138d7092a0,15,36),(0x4e0d33aa0caa152e5ec8a,16,58),(0x15f06a0a708399c1a3fa88,17,57),(0x1b2666807becad1ed9ae2a,18,54),(0x45bb22fa4d325763262ac,18,58),(0xd89bfdc274893740c36fe,19,56),(0x72764a1a94a4cedcdf32d4,19,57),(0x445a61b6a47af857da6774,20,49),(0x5616204049fd6a8c8bcf6c,20,57),(0x32230139882adc790fea72,21,47),(0x31219162dd440a09fa05b6,22,52),(0x17dbd9db716c5c99a49378,23,56),(0xf5aa8e955547b950904a,24,40),(0x1115744926b57e30a67b6fa,24,51),(0x262e2a54869b24ea5a3954,24,56),(0x382ea709a6233263532584,24,58),(0x23494435fcf63c692a8e7c,25,25),(0xb2f5bc70937d9a4c70274,26,58),(0x192066c2a6ec56874f9808,27,51),(0x5ba8d8b956fcd9a2ffe4,29,29),(0x10ede39a109b9572eb2ca8a,29,45),(0x1404bbd878fdd5fc526ab4c,29,47),(0xf73bf2db9a4be676fdf62,29,51),(0x96bbf69f30f7f77e00eac4,29,57),(0x3610ff7958ff38fcafe68,31,31),(0x28789e2df0e67bc7fe0fc4,31,47),(0x2dc10f08cf76ffda9815f8,31,58),(0xbe0cb1b1d08239a43beb60,33,36),(0x11672b0c33d87d9c89b6d64,33,51),(0x87b24a4d74d375ccbc6144,33,56),(0x7077f0d858bfeb7dec4fe,35,40),(0x8c66160083feef8749f90,35,43),(0x19ecc25b40195e74acbe44,36,38),(0x175f0b764fa4194525a2a20,36,48),(0x875b25b5c901002c4ba7,38,40),(0xaf25420ea9896d72eb60,38,43),(0x12a7f70587535dec5dea9,38,53),(0x1b3f08ee7e22fba4bacf8,40,43),(0x5bbb6d8306f5f3b5a0d18,40,53),(0x5ccfd849ad008b87f285,40,54),(0xcca720d5b79716607bc1b,40,58),(0xb9bfd92be4c1e69c3c83b,41,51),(0x13b81c481376add6add697,42,52),(0x183760090f2883748e7028,42,56),(0x1cd3aa7f25090c95641ab,42,58),(0x8dbe25dfb4637648b58d,43,43),(0xf81d200dc72c01f691d96,43,50),(0x271e63def6631c72432040,43,52),(0xf54a1e0a46343de2c1c7,43,55),(0xba606ce8d0fbe90e10e66,43,56),(0x102142bc383125fa11d57ad,45,47),(0xdbeeac7fc5935253db44bc,47,47),(0x3121d199637ed64e35920a,47,49),(0xc2d4beed271a78db558b4f,47,57),(0x152e12abc3367700681f290,50,50),(0x14911dd7305c03c83088b26,51,52),(0x137b9d5f426909dcf3ee1e,52,52),(0x94bb253e459d1acf63067a,52,56),(0x6ebc7c124ac8d6c6fe8b65,54,57),(0xa2ef226a89692f5a9e51e7,55,57),(0x4545af6a8874fa83c13de0,56,57),(0x35fa89124962bac17b4bf9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5010

namespace W113Vega13.C08.N5016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1ad43602faa02da0426b8,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x29074314476a74fa5ee4,0x102001010011,[.raw 2 0x37fddf5 26 0x13602193f193a323919381931322f032802260a16321401af15]⟩,⟨2,0x4914facfe35107959aca,0x102001011011,[.raw 2 0x37fdd75 10 0x1360203040137020a04]⟩,⟨2,0x154c64d5cbee02057b0ae,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,0x6a5ca4f9ce55be7d8d34,0x1101000010021,[.raw 2 0x177fdfd 12 0x13e020c0401390135012706]⟩,⟨2,0x175097b28817865edff1c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x13e0768888397910c772,0x1210110101100,[.raw 2 0x1dd775f 22 0x4b3f19383233022a03281e183c10140f029311013602]⟩,⟨2,0x6134ae5faeb9c593881c,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013602]⟩,⟨2,0x478a428c737c5aca1742,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x6ff46afb541844773bfe,0x1012110100100,[.raw 2 0x1dd77df 10 0x137020a040136020304]⟩,⟨2,0xc4a35c2b357174fd6794,0x1002110100100,[.raw 2 0x1fd77df 8 0x13702012e020304]⟩,⟨2,0x9668c899290d64ac6b46,0x1010210101110,[.raw 2 0x1df7757 8 0x134020a04012d02]⟩,⟨2,0x339fc388b00b692a9a4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x30c258f2997b8dbb7656,0x1200100111100,[.raw 2 0x1fdf55f 21 0x53f0f3e0f390538021802120410020f1411013502]⟩,⟨2,0x1d19a05201aaad9ccd234,0x100100111200,[.raw 2 0x37df57f 12 0x1300201390135012f020c08]⟩,⟨2,0x142cca323f7a5b85ea6a,0x1101001210001,[.raw 2 0x177ddfd 32 0x323f4b397d387d377d36029332042b092803902314151e120a1103c219012702]⟩,⟨2,0x1f16c6f6e9fb50c3dc3ba,0x110010001211,[.raw 2 0x35f7f75 14 0x13f013e01270601390137012e06]⟩,⟨2,0x3aa4bdf3f9e5104d7058,0x1000201111100,[.raw 2 0x1ffd55f 25 0x1390202ac3a03a935062b012901fa240a1f78143c1003c211]⟩,⟨2,0x17dfac2df5cf87eea372,0x1001010210011,[.raw 2 0x1f77df5 23 0x193e012b012914190a180a160a104b0f01390135013306]⟩,⟨2,0x5a6f54e6a609de3a9f9c,0x210010001111,[.raw 2 0x3df7f55 14 0x13f013e012706013e0139012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5016.length) := [(0x12d57a737271bf6962920,3,38),(0x163f59dbda0a15cdb1b82,3,40),(0x86d1cf9ad749e537c07a,3,42),(0x7263cb18ab5dbb97c7e0,3,43),(0xbe62a97647d0dbf00156,10,40),(0x4c27d93966f335d5c846a,13,62),(0x13928ad6c08375ead7702,13,63),(0xdf45dedd3543c8dbe278,14,62),(0x14ae718183cd3c880260e,15,51),(0x1675a7cb7f1a7f95c85f2,16,63),(0x25da952858e9d01b6c2dc,19,36),(0x418c9dcf0f233f7e1ee94,20,47),(0x108184c4df1d35e76e7a4,20,56),(0x1bc5df0d8c9c97123099e,20,58),(0x7e1e2eecebc9ed3c3d8,21,25),(0x55df4b024d62e2c5c59ce,21,47),(0x68a2bfc3b42d90101c1e,21,62),(0x5cf62a1273cdb31972806,22,52),(0x19f5b4bb76be858e5c5a8,23,25),(0x250748cc76532008ee7fe,23,47),(0xb6d6a10004f243db434,23,56),(0xd379ab1655aebb863962,24,57),(0x190630bebe5fe013c02b8,25,25),(0x1723e625abeb61aef2ed4,25,45),(0xbe898222621ab8e5cbb8,25,55),(0x2ad07cfa15383a07edfc0,26,36),(0x14f2a3cfa139dc1d10b40,26,56),(0x3d3b020cf80cf43e988b4,26,57),(0x485a0fab8bf3cd92bf08,28,57),(0x116680edd121689f6a2da,29,45),(0x59038926b57941f3dda2,29,58),(0xc6674ab1f594c72f6698,30,36),(0x20711535015c024ccc2e,30,56),(0x1a64fad5573214fd480d6,30,57),(0x202f0b467dd5e5635b5e4,30,63),(0x2a355a2fb22ea70e35230,31,35),(0x213bd5fb594d294afcc5e,31,39),(0x2108f80881e2936355886,31,51),(0x36fc268a1fd63287653ea,31,53),(0x486f62343fda7545ab4,32,40),(0x36b2ae133a7744fcc56,32,43),(0x192640aa1e9b0de042e6a,32,45),(0x3e3ee21298707a2f7b042,32,58),(0x13a2691d51290e3c1f346,33,56),(0x1a5f50bd7e005037be22a,36,42),(0xa7fab3b40e61c89d4fc0,36,43),(0x257fd274a5b116bf823,38,43),(0x24ce30114f91099afc5e,38,47),(0xaf2ab0820414b835fb69,38,57),(0x6465a88d16f3b72b7c58c,39,45),(0x1d40df10f4632512d6a,40,40),(0x6b6073b1b82bfe51d42,40,43),(0xc760c95e40776177785b,40,47),(0x459f0c367d4725e05b21,40,57),(0x71fbd6e9a81dcc46954f,41,51),(0x543f944e31c5802783d,41,56),(0x5c7ca91095a9472d8e30,41,57),(0x9cee076909199b7be7b5,42,47),(0x9376fd476ac0c1e2d29,42,51),(0x73cd6b1445bdc5dc7d62,42,57),(0x27f7e41de4da38253915,42,62),(0x8b81d33122aace7b7de,43,48),(0x15cfeb936b67cd915c9e,43,51),(0x641e763a92b26a55b0cb,43,52),(0x104e344b23c5c4a4d261,43,57),(0x2b2da57fcad834a1581f,43,59),(0x1e0ed11fda17e31bac31,43,60),(0x1943db3a88af613c8921d,43,62),(0xb4919cc1b7f4550d0330,43,63),(0x13ef88f68d3b0a1489eb8,48,57),(0x2fe67be213ef998406384,52,52),(0x42ca6689daa0a07a92778,61,63)]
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
theorem conclusion : AffineWireTree.Solves t5016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5016

namespace W113Vega13.C08.N5017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x188e6,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013602]⟩,⟨2,10246,0x1010110121100,[.raw 2 0x1dd775f 13 0x1934012b0126320a1909013602]⟩,⟨2,27343,0x1012110100100,[.raw 2 0x1dd77df 10 0x137020a040136020304]⟩,⟨2,0x51349,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1884a,0x1110010001211,[.raw 2 0x15f7f75 31 0x13d02193f053c553914380a370f361e35322f192d0a2c012614230219461b]⟩,⟨2,11095,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,13112,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,31840,0x210100100100,[.raw 2 0x3ddf7df 10 0x1380201320207020306]⟩,⟨2,36514,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,80057,0x100100110200,[.raw 2 0x37df5ff 18 0x13c013801320601390135012f020c02030a]⟩,⟨2,0x25358,0x100100111200,[.raw 2 0x37df57f 12 0x1300201390135012f020c08]⟩,⟨2,7444,0x1201000110001,[.raw 2 0x1f7f5fd 21 0x193e193819321931012b01283223320c3211013b02]⟩,⟨2,96317,0x210111001110,[.raw 2 0x3dd5f57 21 0x13b02193e193819321931012b01283223320c3211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5017.length) := [(2453,0,0),(5582,0,1),(5469,0,2),(4647,0,3),(4591,0,4),(4766,0,5),(4640,0,6),(4838,0,7),(4629,0,8),(4702,0,9),(4717,0,10),(4647,0,11),(4763,0,12),(2511,1,1),(5015,1,2),(4693,1,3),(5663,1,4),(4388,1,5),(4430,1,6),(4490,1,7),(4720,1,8),(4747,1,9),(4591,1,10),(4603,1,11),(4781,1,12),(2731,2,2),(4858,2,3),(5280,2,4),(4483,2,5),(4135,2,6),(4741,2,7),(4745,2,8),(4686,2,9),(4520,2,10),(4388,2,11),(5064,2,12),(2547,3,3),(4756,3,4),(5041,3,5),(5021,3,6),(5021,3,7),(5064,3,8),(4985,3,9),(5004,3,10),(5002,3,11),(5046,3,12),(7090,3,21),(0xdbdbc,3,37),(21069,3,38),(0x2d1c2,3,40),(2913,3,42),(0x1c25c3,3,47),(0x2650ab,3,55),(40995,3,56),(0x2bae6e,3,61),(2302,4,4),(4813,4,5),(4965,4,6),(4629,4,7),(4778,4,8),(4807,4,9),(4834,4,10),(4892,4,11),(4614,4,12),(2635,5,5),(5216,5,6),(5218,5,7),(5042,5,8),(5025,5,9),(5117,5,10),(5101,5,11),(5011,5,12),(2790,6,6),(4974,6,7),(5113,6,8),(5118,6,9),(5237,6,10),(5379,6,11),(4793,6,12),(0xdd718,6,32),(0x101f9f,6,62),(2672,7,7),(4968,7,8),(4979,7,9),(5065,7,10),(4963,7,11),(5125,7,12),(2541,8,8),(5030,8,9),(5077,8,10),(5094,8,11),(4960,8,12),(0x150bc5,8,57),(2523,9,9),(5052,9,10),(5107,9,11),(4975,9,12),(2561,10,10),(5162,10,11),(4918,10,12),(0x920c4,10,49),(0x3f166d,10,58),(2636,11,11),(4880,11,12),(2572,12,12),(0x4222d8,12,36),(0x5d9f01,12,47),(59608,12,63),(0x36d58,14,36),(0x2d380,14,63),(86860,15,51),(0x1bd1b,15,57),(18893,18,36),(97184,19,57),(96045,20,51),(0x6520d,20,57),(0x81f6a,21,36),(0x90cf9,21,47),(0x1f1e3,22,47),(0xc8d00,23,47),(0x4a9f3,23,57),(99557,24,51),(0x2359c,25,47),(0x5da8e,28,57),(8263,30,57),(94425,31,51),(20885,32,45),(0x32225,32,53),(0x3c594,33,51),(0x18f1c5,34,57),(0x585cf,35,36),(0x42e47,36,43),(0x1d63a0,36,49),(0x7ea7a,36,50),(0x38aee5,36,51),(0x161b21,36,52),(0x488dac,36,53),(0xca165,36,57),(6040,38,43),(1120,40,43),(12778,40,63),(14359,41,57),(29882,43,50),(12134,43,52),(0x1902b,43,54),(7285,43,58),(87498,43,61),(59113,43,62),(64593,45,63),(0x1dd26,47,49),(0x2895ad,47,51),(0x270cec,47,53),(0x5e686,47,63),(0x28895,51,51),(0xab4f3,51,59),(0x1ddb0,51,60),(28406,51,61),(0x18061e,53,59),(0x293a8,54,62),(39548,55,63),(0x4dccc,56,60),(0x4b0b7,56,62),(0x92527,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3781,![4,1,0,0,-4,2,0,-3,1,1,0,-1,2]),(11028,![1,1,2,0,0,0,0,0,-4,-4,-2,3,1]),(135,![15,-40,-15,0,-10,27,0,37,-5,-5,5,-4,11]),(0x31316,![2,0,-2,0,-2,4,-1,0,0,0,1,-2,1]),(75,![20,4,-15,0,-17,40,-6,2,-3,-3,7,-22,8]),(1562,![4,19,40,0,-14,-13,-34,3,-6,-6,-13,-21,14])]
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
theorem conclusion : AffineWireTree.Solves t5017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5017

namespace W113Vega13.C08.N5019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38ad115,0x1010110121100,[.raw 2 0x1dd775f 13 0x1934012b0126320a1909013602]⟩,⟨2,0x4acf1cc,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013602]⟩,⟨2,0x2fa53f,0x210100100100,[.raw 2 0x3ddf7df 10 0x1380201320207020306]⟩,⟨2,0x4ca8661,0x102001010011,[.raw 2 0x37fddf5 28 0x13602323e323a193919331931322f0228032614162814320c01c817]⟩,⟨2,0x2015a56,0x1201001010011,[.raw 2 0x1f7ddf5 32 0x1320201c83d03c23c4b384b3702c53503c233022a082805261e1e321006d217]⟩,⟨2,0x2021f5e,0x1201001011011,[.raw 2 0x1f7dd75 37 0x13202030401af3d02f73c05bc387d3702de354b340328072601c8240a1f32193c0d05ee19]⟩,⟨2,0xba52df2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x144822a,0x1012110100100,[.raw 2 0x1dd77df 10 0x137020a040136020304]⟩,⟨2,0x72bb60e,0x100100110200,[.raw 2 0x37df5ff 16 0x13c0138013206013e0132012f020308]⟩,⟨2,0xc92966d,0x100100111200,[.raw 2 0x37df57f 10 0x13002013e0132012f06]⟩,⟨2,0x1108118,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0x6789dd,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x8455a41,0x210111001110,[.raw 2 0x3dd5f57 10 0x13b02013a0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5019.length) := [(0xcd9cb,0,0),(0x19b092,0,1),(0x19ada2,0,2),(0x19af1f,0,3),(0x19b3b5,0,4),(0x19ad7d,0,5),(0x19b0ee,0,6),(0x19b150,0,7),(0x19afe9,0,8),(0x19ae6a,0,9),(0x19ae74,0,10),(0x19b17d,0,11),(0x19adf8,0,12),(0xcd693,1,1),(0x19ae0a,1,2),(0x19b031,1,3),(0x19b447,1,4),(0x19afaf,1,5),(0x19b346,1,6),(0x19b18c,1,7),(0x19b079,1,8),(0x19af3a,1,9),(0x19b090,1,10),(0x19b269,1,11),(0x19ae0c,1,12),(0xcd77b,2,2),(0x19b0e5,2,3),(0x19b183,2,4),(0x19b035,2,5),(0x19b5d0,2,6),(0x19b158,2,7),(0x19b0bd,2,8),(0x19b0b2,2,9),(0x19b1fa,2,10),(0x19b3a7,2,11),(0x19ae36,2,12),(0xcd84c,3,3),(0x19aff0,3,4),(0x19b0aa,3,5),(0x19b099,3,6),(0x19b0c3,3,7),(0x19b0b9,3,8),(0x19b0bc,3,9),(0x19b0f1,3,10),(0x19b0e4,3,11),(0x19b0b5,3,12),(0x1950ab08,3,28),(0xa8e76f92,3,37),(0x45171e9,3,38),(0x116f2ef,3,40),(0x6745a05e,3,58),(0x3e683458,3,60),(0xc0a02c14,3,61),(0xcd6c8,4,4),(0x19b0f4,4,5),(0x19ae4f,4,6),(0x19ae33,4,7),(0x19af55,4,8),(0x19b132,4,9),(0x19afad,4,10),(0x19ad46,4,11),(0x19b141,4,12),(0xcd834,5,5),(0x19adf3,5,6),(0x19b303,5,7),(0x19b197,5,8),(0x19af72,5,9),(0x19af55,5,10),(0x19b1f6,5,11),(0x19b213,5,12),(0xcd81b,6,6),(0x19af66,6,7),(0x19b0bd,6,8),(0x19ae96,6,9),(0x19b178,6,10),(0x19aed9,6,11),(0x19b0a0,6,12),(0x15e4dcd52,6,36),(0xcd70a,7,7),(0x19aff9,7,8),(0x19b26e,7,9),(0x19b11c,7,10),(0x19adf7,7,11),(0x19b1e4,7,12),(0xcd897,8,8),(0x19b16e,8,9),(0x19b10b,8,10),(0x19afda,8,11),(0x19b0c1,8,12),(0xcd7c1,9,9),(0x19afc6,9,10),(0x19b1cb,9,11),(0x19b188,9,12),(0xcd894,10,10),(0x19b197,10,11),(0x19b078,10,12),(0xcd69c,11,11),(0x19b223,11,12),(0xcd873,12,12),(0x26d9c86c,12,47),(0xb82f7ba,12,58),(0x7f5e715,13,56),(0x1020876b,14,36),(0x1ca0c01,15,43),(0xbefc59,16,43),(0x1c1cbc1b,18,47),(0x225ff7cb,18,57),(0x21dbba0,20,49),(0x60e8e1,20,55),(0x14b9bc3,20,57),(0x1c8a8b7d,20,62),(0x35c799,24,43),(0x12860141,24,51),(0x15d8a05f,24,57),(0x15215d77,25,47),(0x17c448f7,25,57),(0xf148376,25,58),(0x65bd1b,25,62),(0x892ca0,29,43),(0xa713dc7,29,56),(0x11a87910,29,58),(0x11332c11,29,62),(0x9822f0,31,43),(0x3655b9,32,43),(0x67f2304d,34,57),(0x9e7d3404,35,36),(0x46166aed,35,47),(0x101fd0,36,40),(0x36b67b4,36,43),(0x346ec29,36,45),(0xafb982c5,36,49),(0x1a619c15,36,50),(0xf616efbc,36,51),(0xadb1c497,36,53),(0x1ec679f2,36,56),(0x1edd2,38,43),(0x18f9051,38,51),(0xfcf4870,39,62),(0xb35a63,40,47),(0x3ceab2e,40,57),(0x3c9f07,41,57),(0x740c90,43,44),(0x454d10,43,51),(0xdc8d8d,43,58),(0x5e13f4d,44,57),(0x6a8aa5f4,47,49),(0x5dfa7236,47,51),(0x6f7cd793,47,53),(0x52209846,47,62),(0x1db9b1cb,51,59),(0x55a9ba7,51,60),(0x229944c5,52,62),(0x5d5fb24,55,57),(0x1d830b52,55,63),(0x3df22beb,56,57),(0x2db40300,56,59),(0x366bfde7,57,58),(0x2586d100,58,62),(0x6bcce253,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d9afd,![2,2,-2,0,-2,2,0,-4,3,3,2,-4,0]),(0x2bcb976,![0,4,4,0,-1,-4,-4,-1,1,-2,-2,0,2]),(0x4b6ca,![0,40,38,0,-6,-35,-39,-5,7,-25,-20,-4,22]),(0x13f039,![8,16,16,0,-3,-18,40,-10,1,-15,12,1,-24]),(0x14df09,![29,24,16,0,-27,22,-12,-35,-7,20,6,-40,11]),(0x15ed0dd,![0,3,1,0,0,0,1,0,-2,-4,0,1,0]),(0x79b4f,![6,-7,30,0,-3,-40,19,-15,9,9,13,1,-8]),(0x7b51a8,![3,1,-3,0,-2,3,-2,-1,4,3,-1,-4,1]),(78773,![27,14,-32,0,-24,33,-16,-13,40,27,-12,-35,6]),(0x13e2b9,![6,6,33,0,-11,-11,-40,10,0,-14,-2,-18,17])]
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
theorem conclusion : AffineWireTree.Solves t5019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5019

namespace W113Vega13.C08.N5020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 38 → CachedRows.Data := ![⟨2,0x1445ad906cf077be111b8,0x1012110101100,[.raw 2 0x1dd775f 28 0x323e323a193919331931322f0228032614162814320c01c817013602]⟩,⟨2,0x3cc0dad8714baf5921cac,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,0x15bc192151c1131e3e58,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x106e7e988876f0dfe3638,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x13a18bee93337a0b84938,0x101002010011,[.raw 2 0x377fdf5 6 0x13602013e02]⟩,⟨2,0x72a7ad99be304e83b8868,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xecccd78badb29f069c7c,0x110121100,[.raw 2 0x3fd775f 8 0x13c02012e020c04]⟩,⟨2,0x33e732d3be209dd2ecc0,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x28bb4f7532fe445c6c08c,0x201001011011,[.raw 2 0x3f7dd75 33 0x13602030402ac3f04d83802ac370c2b0129062801b410460f460e01aa0d079d15]⟩,⟨2,0xa78f29a4b55aeb171474,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x278dbf69438b3023d0e1c,0x200100110100,[.raw 2 0x3fdf5df 14 0x13c01380132060135020c020306]⟩,⟨2,0xe83749a23dcc4a26c144,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x8e520154ec98108e3a48,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0x508a7cecbc81098b98c8,0x100100110200,[.raw 2 0x37df5ff 16 0x13c0138013206013e0132012f020308]⟩,⟨2,0x7ee270c94d1ef5a1ed50,0x100100111200,[.raw 2 0x37df57f 10 0x13002013e0132012f06]⟩,⟨2,0x2a359e02cfbbaa4588f74,0x1002110100100,[.raw 2 0x1fd77df 8 0x13702012e020304]⟩,⟨2,0x2182c032a0898de3948f4,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013702]⟩,⟨2,0x13ddcb5f78cb0327da900,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020a04]⟩,⟨2,0xf398b4ade6262e2fe048,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x179b55a401725cfab6158,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013f012f012e06]⟩,⟨2,0x9e1531d7152f4cc43914,0x1001210100100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0x54ad90236287c4555ca8,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1cb3a2400d91bbb6c2484,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x4f2784422011fc88e83c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xa1fa13d5ec0346ce4378,0x1010210101110,[.raw 2 0x1df7757 8 0x134020a04012d02]⟩,⟨2,0xb49e5e38aae8cfd300ac,0x110100201110,[.raw 2 0x35dff57 34 0x1340133012e06643f19391938193719364b32642f042b0628032664233c1901fa19]⟩,⟨2,0x2ad6cb703edc6d8014a0,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x10f7ef22dc644239a455c,0x1001011210001,[.raw 2 0x1f75dfd 34 0x643f19391938193719364b32642f042b0628032664233c1901fa1901340133012e06]⟩,⟨2,0x29691bf3ad8ec27cf43cc,0x100101010012,[.raw 2 0x37dddf7 36 0x136022404643f19397d336432193101c82f042b0628032664233c1601960c640301fa1b]⟩,⟨2,0x1bc3addf77252b4faee10,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0x7009332833bd04020430,0x1211011001011,[.raw 2 0x1d75f75 14 0x135020c020306013c0138013206]⟩,⟨2,0x4b35595dd2f442b13668,0x110100000112,[.raw 2 0x35dffd7 39 0x1330132012f022408643f19393236323219314b2f042b06280326642332190a1602de0301fa1b]⟩,⟨2,0x259d63f32b4e641400008,0x110100001112,[.raw 2 0x35dff57 38 0x1330132012f022402030a643f19391938193719364b32642f042b0628032664233c1901fa19]⟩,⟨2,0x57f35050b2aaf22ba110,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x8421c5ed7189fdec4940,0x1011010001112,[.raw 2 0x1d77f57 29 0x12f020c020306193f2d382d36022b012828240a1e0819021308124615]⟩,⟨2,0x75830945c493d79b59ac,0x1011010101102,[.raw 2 0x1d7775f 36 0x643f19397d336432193101c82f042b0628032664233c1601960c640301fa1b0136022404]⟩,⟨2,0x1d635334fb433807c84c,0x11010001112,[.raw 2 0x3d77f57 32 0x12f020304323f193e5a387332042b022850240a1e1019041310120a10018c19]⟩,⟨2,0x1b9d0dd689c58cf8c7d0,0x1011010100102,[.raw 2 0x1d777df 39 0x323f4b397d384b37323201fa2f042b0828012601c8232816140e01fa0c02ac1b01360224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5020.length) := [(0x4b9d519fac429f6c96738,3,38),(0x7ea29f0ccd4ae566a6c8,10,40),(0x5055d0273550125bfccc,12,38),(0x6bb8b7cf7bd7be3e83a44,13,13),(0x71bb4e79bca8c8432380,13,40),(0x28e5ecb879f0cefd7d31c,15,51),(0x1109fbebc523def3dca894,16,56),(0x4cfd8e346178af51745a8,16,61),(0x10c88fb9afb5127970a4,17,57),(0xb674c1da6e0ad9be68c8,18,43),(0x47ae77f74d7987df6366c,18,57),(0x303fc7decec38e67c488,19,43),(0x291c1032dbd3cd2a0e90,20,40),(0x44663cd4c60fba02e0544,20,55),(0xb8f5d8e3c89aabc0f54c0,21,47),(0x381d6bf87012e95cfd6d8,21,58),(0x53d5c2430501c330760c4,25,25),(0x37b714b72d1c184f878,25,43),(0x1302435c8a6d95ceed71d0,26,63),(0x31ebd0e426786a495551c,29,29),(0xe5eed5ab00c4b9e2368,29,40),(0x2719fa20a0677195aa568,29,58),(0x13987b232d09f8e565554,30,51),(0x3cd1616eedfca31fa96c4,30,56),(0x3aa4483f50ae6ae082ef0,31,31),(0x849b6fcd6b4aa57b1c00,31,32),(0x95d9a792cc5b079a7a850,31,56),(0x251352bf04caa43b4c60,32,43),(0xcd72100a8aca0ddc6d30,32,58),(0x3574718b30fdfa932d63c,32,63),(0x147c6f3b36ff7598e701ec,33,51),(0x67aa86f13b69c9820b4d4,33,63),(0x369a45adc7c968144d,38,38),(0x1520c04327c53a18d830,38,43),(0x28247011284a47c8f20bc,38,51),(0x41c88647fff0225469c0,38,57),(0x10a7c3a32835eb860ceb0,38,58),(0x29be51c8b87c1f7cd9cce,38,63),(0x241fd76341c491e5e2bc,40,46),(0x17b91ebe1d03ba3019a2e,40,47),(0xd88951fa59177f0460e,41,43),(0x30c039da8b08c680d239a,41,51),(0x20072634fc3d7dca2c782,41,54),(0xb401e7de71db8502c638,41,56),(0x82e7a8b2f95d83234a06,41,58),(0x3ccc4533982b5a26b181c,41,63),(0x204b1f64e61a0a9b0c2ac,42,47),(0xa8980ffb74232eb3c2ae,42,52),(0x1e0cdf297b2bd677727b8,42,54),(0x34594c8b27e512336f204,42,57),(0x7782177e8d048a3369bc,42,63),(0xbd0f3f75398fed74936,43,43),(0x1c11c2d270e5550137180,43,48),(0x1aa7060751888a535a2d6f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5020

namespace W113Vega13.C08.N5021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x1f16b1ad2f01938b0716838,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0xa80dc5e3e21c30d97f93c0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xa44304f49d820a23c7fde8,0x100100110200,[.raw 2 0x37df5ff 18 0x13c013801320601390135012f020c02030a]⟩,⟨2,0x12c32fb425919fec2cd7ae0,0x1100100110200,[.raw 2 0x17df5ff 21 0x193819341932012b0126190b01390135012f020308]⟩,⟨2,0x9eb385f29ffc017a9317b8,0x2100111100,[.raw 2 0x3fdf55f 29 0x1e3d193937363733192f012b0221181802160a14320355170135020c04]⟩,⟨2,0x1415feddbcf47ce1f9ac6d8,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,0xe062f8e189f5f5c1bf5478,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4edc15bd95f2cefa25d398,0x1101001210001,[.raw 2 0x177ddfd 21 0x19391937193519333232012b012832233211012702]⟩,⟨2,0xb3c646d61a32b0c0c78648,0x110100200100,[.raw 2 0x35dffdf 29 0x138020539052c0421061e061a16190417041602140412080d5a034619]⟩,⟨2,0xe581eee6df400ec226010,0x1101210000,[.raw 2 0x3f5ddff 36 0x13d024b32212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,0x100354a1761f47ebcec9ce8,0x1101211000,[.raw 2 0x3f5dd7f 33 0x13d020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x712c45ef36058d7da63ba0,0x2101110000,[.raw 2 0x3fdd5ff 21 0x13d02053a0532052f02160210020f040e1e030f11]⟩,⟨2,0x8f81936b85638b97351260,0x2101111000,[.raw 2 0x3fdd57f 21 0x13d020304053a0532052f02160210020f040e0f0f]⟩,⟨2,0x72ff1eeb842ec0968e4fa0,0x1201110000,[.raw 2 0x3f7d5ff 37 0x13d0202933a3232162b0228142101f01f141814166e1401f0106e0e08cc0c03c20306eb1b]⟩,⟨2,0x10d18f0033d49975a80d288,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020a04]⟩,⟨2,0xf442dcae4e8eb64ad6e8e0,0x110200100100,[.raw 2 0x35ff7df 32 0x13802283d233b0a3a1e342332282f012b28240e1702140c0d500c018c03411b]⟩,⟨2,0x3205a629c4b21a871055c0,0x101001010012,[.raw 2 0x377ddf7 21 0x136021939193519341933192f012b0128320c1911]⟩,⟨2,0x41c0340870486b867d8118,0x101001011012,[.raw 2 0x377dd77 23 0x1360203041939193819351934192f012b0128320c1911]⟩,⟨2,0x4d568456843e2f242077b0,0x1002110100100,[.raw 2 0x1fd77df 8 0x13702012e020304]⟩,⟨2,0x5ab926b5e8da02133a6998,0x1101001010012,[.raw 2 0x177ddf7 19 0x132021939193519341933192f012b0128190f]⟩,⟨2,0x91dd0e24119ae148080a58,0x110210000111,[.raw 2 0x35f7fd5 27 0xa3a143814340a2f012b081f061b0610080d2d13013d020c020306]⟩,⟨2,0x12b8ad699481a33e98a86c0,0x1110210000111,[.raw 2 0x15f7fd5 37 0x2f73a3234222b022a02280bdc241421141d141801961402d41003ea0e09c919013d020304]⟩,⟨2,0x645c30edc37badd77ef178,0x1112010000111,[.raw 2 0x15f7fd5 21 0x53a0532052f02160210020f040e0f0f013d020304]⟩,⟨2,0x380ead126e3891749fc4c0,0x1211010011,[.raw 2 0x3f75df5 33 0x283d143b0a3a053623340a32192f012b061f021d08170c0d0a03321b0133020c04]⟩,⟨2,0xbce5fd0a962d3daedbb078,0x1001010210011,[.raw 2 0x1f77df5 31 0x143a05360a34012b1e230e190218021608140610060d321701390135013306]⟩,⟨2,0x2a6c857f56b7a962807f68,0x1001211010011,[.raw 2 0x1f75df5 31 0x283d233b0a3a1e342332282f012b28240e1702140c0d500c0a03411b013302]⟩,⟨2,0x3c1cbe07209886f992e620,0x1011011200011,[.raw 2 0x1d75ff5 18 0x13d0135012f02240223040c02030e013002]⟩,⟨2,0x2f4056238fe8e1791cc20,0x1010110201110,[.raw 2 0x1dd7f57 10 0x134020a04012d022304]⟩,⟨2,0x7a922136858d89507e87f8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x14daed5a7abcea976d9ef8,0x12010001111,[.raw 2 0x3df7f55 23 0x12f020304323d3238323464320129012803260a127d11]⟩,⟨2,0x1018e0b7ad14f67f8ec8f0,0x201000110001,[.raw 2 0x3f7f5fd 10 0x13a022304013b020c04]⟩,⟨2,0x9bb117007b2acd77516838,0x1201000110001,[.raw 2 0x1f7f5fd 10 0x13a0223020c06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5021.length) := [(0xa1be97f057b7f5ede1de90,3,40),(0xa190fc7aeebce0ce465d48,12,40),(0x41119d814b0475df0a017f0,13,14),(0x3991bc305077a9a08934c8,13,40),(0x1d4ef4df86276c161adffe,13,43),(0xcb6389c005964cfbfe9fe0,14,14),(0x3765da49351ac28efce002,14,43),(0x4151b9932879db99218b660,16,16),(0x7c8e094df8c5b385002040,16,31),(0xdaed39b7b7a572c8e8036c,16,43),(0x2c28a4163265d21432d8300,17,57),(0x6c595edfc6468c5b3b3fb4,18,43),(0xa56b989815c6ce17907d20,18,57),(0xf3cbfc3e88d70f246c1400,20,21),(0x1772d1d9f8f6744da4cd8d0,20,25),(0xbb37da00e45a4446f65210,20,57),(0x51c390c44bb68e210435a0,22,22),(0x50c00bd23b78d4828b4260,22,24),(0x23b09d1ed72f459a4057d58,22,49),(0x69b30e35f2827489ab1958,22,55),(0x13da5f70d936fc9a6c515a0,23,57),(0x181257871bf4fc1bbd08d60,23,61),(0x1dfde111b6bee14646fb8f0,24,25),(0xc6b8f2eb8a21d9e0674e80,24,57),(0x1059154699edce12949a4b8,25,58),(0x33f63860246325c85c32ca,26,43),(0xf5cebaa9005bc8340478c,27,43),(0x4597faff7c34ee7034c5a,28,43),(0x48e2f419c6556131cab4908,28,61),(0xcc40884a31e60b731e020,29,32),(0xf524426d0b1b12a0fd0ff0,30,31),(0x16e70e6d644548710733b60,31,31),(0x557182b3ec64953087168a0,32,58),(0x9fb21ef7360f753272f588,33,56),(0xce49b644c986527049c958,36,38),(0x8f62617195f2b757d25490,36,41),(0x6e07f3184773da90a1e08,36,42),(0x10315a2e0a635a73a0ab608,38,51),(0x3efda955cb388ccdd74238,38,57),(0x85891bd956713c99f20df4,38,61),(0x5795b8ef3ed7d4103a550,40,43),(0x997d295bfbfc5a09f52218,40,47),(0x1981e7a76b8d9296a8f894,40,52),(0x29ec159cfcc2cd1ef02594,40,59),(0x77dece54b538885906f4c,41,43),(0x9530e739126fecb132d8c,41,51),(0x48834f44aea839c7c5a140,41,54),(0x3cddc317800db93219b25c,41,57),(0x2c529b3895d671763c6904,41,61),(0xce034b649ee8638b959974,42,47),(0xb753d655afb8b62e8b6f8,42,51),(0xb77941ec00ff3bb26b66b8,42,52),(0x5b2aeee63ed76ffba7718c,42,54),(0x93bedeb4e85525517efb4,42,56),(0x42c291f47272e4ec0b3d20,42,57),(0x653f60e659b77e8e2d19c,43,43),(0x11f4d72e8c1f56436faf2b,43,48),(0x43f1f1004d619497f92098,43,54),(0xd6998aac0f239e8947b0b,43,58)]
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
theorem conclusion : AffineWireTree.Solves t5021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5021

namespace W113Vega13.C08.N5022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8a078f3b201650336b24,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x9c45808b5776bbf3523e4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x8842252c2b26a00fe89f0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x1032c74fe632237540d0c,0x102001010011,[.raw 2 0x37fddf5 29 0x13602323c7d394b337d3101af2f012b082803265a14140f0a0e039017]⟩,⟨2,0x6f9c581676a749894b42c,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x341243803e7646fb75688,0x112011000011,[.raw 2 0x35f5ff5 21 0x13502143c143914361433012b10180a1402112d11]⟩,⟨2,0x1dd8dd6d2826cc7faba28,0x110100200100,[.raw 2 0x35dffdf 29 0x138020539052c0421061e061a16190417041602140412080d5a034619]⟩,⟨2,0x2c09dfa48dbab0a1b56a4,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x1ae9833718033c46af9cc,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x282b869f2f06e7a150ba8,0x1001011211011,[.raw 2 0x1f75d75 29 0x539052c0421061e061a16190417041602140412080d5a034619013802]⟩,⟨2,0x284cdab5caeee961a6f40,0x100100110200,[.raw 2 0x37df5ff 23 0x193819361934012b0126190b013c0139012f020702030a]⟩,⟨2,0x1c036dc48e4cffb6ec670,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x19792ebcfd5db889213e8,0x1001010211011,[.raw 2 0x1f77d75 31 0x143a05360a34012b1e230e190218021608140610060d640332190138020604]⟩,⟨2,0x183a655cbf3ba6986c9b4,0x1101001210001,[.raw 2 0x177ddfd 32 0x53c19390f381e370a334b32192d012b0228018c23021f0412060e6e1b012702]⟩,⟨2,0x1c4a873b6604b6f07a518,0x111010000211,[.raw 2 0x3577ff5 25 0x53a05360a35053305300f2f021a0210020f040e1915013902]⟩,⟨2,0x6f16c58136de4bf73495c,0x210111001110,[.raw 2 0x3dd5f57 10 0x13b02013a0223020c06]⟩,⟨2,0x787338b1d8885623ca5c,0x1011010001211,[.raw 2 0x1d77f75 16 0x12f020c020306013901380136020708]⟩,⟨2,0x20ebb87146c14c7327be8,0x1201000110001,[.raw 2 0x1f7f5fd 10 0x13a0223020c06013b02]⟩,⟨2,0x20531fa854820b95c0078,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5022.length) := [(0x6633a53314c316b559428,3,40),(0x1e728ed9d90940805bf8,3,41),(0x3e35edd5308bb2573a3fc,3,42),(0x157675f1ba3275bfd004c,13,43),(0x9f9dc9ec4d77deb5a35dc,13,60),(0x13c15bc24dc807d3f43ec,14,43),(0xf306cc968e3e9175b701c,14,52),(0x1ddf2704821f83370961c,16,43),(0x7bb2050d5982d9be8b858,16,52),(0x222424347b015b264b8ec,18,43),(0x18f70c428e5204071da8a4,19,57),(0x98b3cf226af6c533b0ac,20,23),(0xe6e512edea26fae01f90,20,43),(0x2e878f12e62bea727039f8,20,49),(0x83b5065c92f7ebb9fd0e0,20,55),(0xc764968a9a88b404b6c96,20,60),(0x160ed9301b17e9889da300,21,47),(0xcf564fde69c24fbf31fda,21,60),(0x581dc56dac7ad75713228,22,52),(0x5bce038ca24a75d926c0,22,60),(0xdacb9122bafd9a45754c,23,24),(0x7569026b667d5417525f8,23,25),(0x3c88cb865414eb3db9f48,23,29),(0x9af34a039a08e16c8409a,23,39),(0xc2ad83e864a398ed7c70c,23,47),(0x59e0814cd9cffaae9e9e8,23,54),(0x289717b8d23ab2a4bdd8c,24,43),(0x1ab48dca5a2a733b82fa78,24,57),(0x1fbbd86bfdeaa8976d518,24,58),(0x9173942b41d1159969d58,25,25),(0x6bc7f6531bbe9504c6138,25,29),(0x3647df787f40913524e58,25,44),(0x165966bfdd7a7b1fd1514,25,45),(0x96ba4169034492bc32f4,25,55),(0x5d07eb1a0293ad3f3fd1c,25,56),(0x4f7a090d763ba8f43ad20,25,58),(0x724f3a50e5405cb8e4570,26,52),(0x18ed78798f84dc765b6c7e,26,60),(0xa37589117d4803720afd4,28,47),(0x292df1676d364feeb426c,28,54),(0x1c37c93b7723242f140fa0,28,57),(0xcced03120ff7d9c2c44,29,43),(0x992974ffa54d2f2ebe58c,29,45),(0x43114965e07eedecb27b8,29,47),(0x53166e56f01741fdb2e38,29,54),(0xa767fcce614030ad81a38,29,55),(0x31895f0979cb4a3c12e14,29,57),(0x91c79cb53f52c88ccb3f8,29,60),(0x7a304297a007a46fe0c0,31,31),(0x23435df005726cacd0328,31,47),(0xd6adfa3e9b8052e9b5958,31,51),(0xba5be6ef7182ca649ec90,31,52),(0x1356325fe52911453b945c,31,53),(0x139fe2b3941328d271f0c,32,55),(0x67b5f10cf1348d82f930c,32,56),(0x6521fcfe74ecf8151dc58,32,58),(0x10f40b8a2f3e473184514,33,43),(0xb85dd6a6988fe900679f8,33,60),(0x23c5c9060be44f83ce1a0,36,38),(0xa88652a98ce0ef421ca,38,40),(0x168662b84f708651abdc,38,58),(0x14567037df8ce0956316f,38,60),(0x89cf01f5d54ad0da66c8,39,40),(0x61058416d03bbdc0874,40,43),(0x8247f7b1805fd201f3e4,40,47),(0x42c88ca45b8a173fc196c,41,51),(0x3010544e8a8411a56edef,41,60),(0x4d48c9f883637848113a,42,47),(0xad322846ec26708c0c5e,42,52),(0xf0ef2426220d8040df8,43,43),(0x12a3801897ca7d4ecd98e,43,58),(0x8d6e837b2568dfd1387e,43,60),(0x1b11caa1f879712236abc,44,45)]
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
theorem conclusion : AffineWireTree.Solves t5022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5022

namespace W113Vega13.C08.N5023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x3b5819df69f6280b5c9c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x9ba214d5ae73f8c813b8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x593c396985afe26b95f4,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0x15fdc5065b3ef6234edee,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x2cfe6e90416de7cc17ce,0x102001010011,[.raw 2 0x37fddf5 26 0x136023239323332314b2f012b0428022632140a0e320c01c815]⟩,⟨2,0x126026b737accd05cb28a,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0xe4aaf2a2ab3263960e5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x25132ae6f3784da8379a,0x1001010110002,[.raw 2 0x1f775ff 18 0x13b02070401330132012f0224020602030c]⟩,⟨2,0x83159bc903c86116703a,0x1001010111002,[.raw 2 0x1f7757f 18 0x13b020702030601330132012f022402060a]⟩,⟨2,0x2261183d3e470a9c1356,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13b02070206060133020104]⟩,⟨2,0x789e175a90e9826dd528,0x201001011011,[.raw 2 0x3f7dd75 12 0x1360203040138020c020706]⟩,⟨2,0x56fd9f8aae3a1e428b3e,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2bfeff4ae9a492fc7642,0x110100200110,[.raw 2 0x35dffd7 14 0x138020104013b02070206020308]⟩,⟨2,0x1da986e6e25a674e80a8,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,0x11b363ed05890bc50a210,0x1001210100100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0x31ee28355fbf93ba4764,0x112011000011,[.raw 2 0x35f5ff5 25 0x13502053b053a0f390a330a32052f052e061804140a031915]⟩,⟨2,0x2cfb9cc0a35edf861606,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x1525f47567ffa3f62ab6,0x110110200110,[.raw 2 0x35d7fd7 29 0x323819361934192f012b0129141e0a180a100a0d4b15013b0206020306]⟩,⟨2,0xb0517b3d4c15c51d437c,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13b0206040a3a0a350a30052f052e0f270a1e021c041a0c10020f3717]⟩,⟨2,0x13f48104da2f721b5256,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x2864687252f09fb567b6,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013702]⟩,⟨2,0x30f62e7b15ba3bf6a5aa,0x111010200011,[.raw 2 0x3577ff5 8 0x135022204013902]⟩,⟨2,0x28ddea20da1bde6ea402,0x111210000011,[.raw 2 0x3577ff5 25 0x2ac3a03a935062b012901fa240a1f78143c1003c211013902]⟩,⟨2,0xcc86d9139f409a4a5a,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x2802ea5297ce9b1fa482,0x110111200110,[.raw 2 0x35d5fd7 25 0x5391438053402210a1e041b06190218060d1e13013b020304]⟩,⟨2,0x7a70765fe2c679aab340,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x81f44ea80d15cf8fa368,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0x13e153de566670830aa0,0x1001000111002,[.raw 2 0x1f7f57f 36 0x13b02030419391934172b032a07e8240a21141f01dc1e01e61b0a0f01c80e140d08fe19]⟩,⟨2,0x14d761fb9c96ed525fde,0x110110000112,[.raw 2 0x35d7fd7 27 0xa3a143814340a2f012b081f061b0610080d2d13013b0206020306]⟩,⟨2,0x403fc81431d902eeeaa8,0x110110001112,[.raw 2 0x35d7f57 29 0x233a0f2f0a2e012b201f041a041604141410040f1e035f17013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5023.length) := [(0x47f98ffa93fb0d7a282c,3,38),(0x1dda1a303492d8b9663a,3,40),(0x148c252c71835cf057f6,3,41),(0xf029463716bb96776b9a,3,43),(0x3039fc6a99387388369e,6,38),(0xe5eaa07d99fb25659736,12,43),(0xfbd57131543a815fe194,13,14),(0xe1cde2a00a863b25306,13,40),(0x129e8c21a3bfabce352b4,14,14),(0xdca85da188b2c2aebcd0,15,51),(0x673fc5b098d80fc2daec,15,57),(0x1faf45014d34ab12e4580,16,16),(0x18b99722935a87bdfa622,17,52),(0x3b33b3310f0c98c7bf0da,19,57),(0x6e3baca31a3ee2f0fa5c,20,20),(0x784a9cb340ecb841e8a0,20,23),(0x1084a20b8858b2774013a,20,55),(0xc02ddef0ec11dba4280,21,24),(0x329d06c67a77b05dfae0,21,58),(0xfeccb5b026bb716894c8,23,24),(0x3fbc876a481634b5c2598,23,47),(0x14f76c12fba0ca90f88ae,24,59),(0x73ef47ac7ad106449900,25,25),(0xcaae1894344610229ce,25,38),(0x1a1d974e3d1059f14cd0,25,40),(0x2f1594f576d4a3cc8d88,25,44),(0x43250387a074aa710ac02,26,59),(0x22983684d7d74d6363206,28,57),(0xb030413f90d03f915d14,29,29),(0x6890bcf20e6415a16a3c,29,31),(0x644be26422ffa24cc654,30,32),(0x930a886d5826108a7a24,30,44),(0xb864d4d571d617a9002,31,43),(0x66df9d9b38c30f81626e,32,44),(0x17bf09fa16b96b75402be,32,58),(0x110ba3c3f2f3f05689236,33,51),(0x99597be20f28996577b0,36,38),(0x6842562f9fe0fc138424,36,42),(0x13b4e95f568617c238c1c,36,43),(0xc664b20eb54a2e63bc7,38,39),(0x3f46fa4996fa6ab7be9,38,40),(0x27b90c9adeb73f453e88,38,52),(0x4dddbac1e2606397e539,38,57),(0x646da163fa740b37ddf8,38,59),(0xf7734b0f314a49b3fd0,39,40),(0x2d66b376f8a0e42b5f1,40,43),(0xb7c1ab226d00c575be6,40,47),(0xcd71105b21f826ead09,40,54),(0xd220c4f30e90c3b715c,40,57),(0x7a4d5d96f98c61891cf2,41,51),(0x8d73fc1bb90ea0892b3d,41,54),(0xf56b743fd1d8d26427,41,57),(0x8d8bfe317618ee30338a,41,59),(0x6df678289f74be275ed4,42,47),(0x29ea2c59da63a80c4b55,42,52),(0x3b123495a9d04e5cd8d6,42,57),(0x51f1108a53444f03fb,43,43),(0x8ac9feec0801b0af8c8d,43,50),(0x6d940ae294383f05d124,43,51),(0x22c33577d848e8a8d008,43,57),(0xb94cf7ffd702e6fff2d,43,58),(0x1443c18b98fadd010fbb,43,59)]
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
theorem conclusion : AffineWireTree.Solves t5023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5023

namespace W113Vega13.C08.N5025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x86a768ef51184d7ea446e,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x18fdefd249642d2a1af80,0x200100110100,[.raw 2 0x3fdf5df 19 0x193819361934012b0126190b0135020c020306]⟩,⟨2,0x842c2b2c8d1dc0feacb94a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0xd25385459a97559c12844,0x100100210100,[.raw 2 0x37dfddf 29 0x193819361934012b0126190b013a0135012f02240223020c0206040310]⟩,⟨2,0x5a4de32ad3a27289bb4f9a,0x1001200110000,[.raw 2 0x1f7f5ff 20 0x13a02022901260a214c1f0a1a0a160a1101a50f]⟩,⟨2,0x363c2e99c571d4b13ad1f6,0x1002100110000,[.raw 2 0x1fdf5ff 27 0x13a025036053505310a2f03260a230220201f1c16040e28035f17]⟩,⟨2,0x1dc51ea0df505f77030cac,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13a0203041e35192f012b02200a1e021b021a0a110c0e3c13]⟩,⟨2,0x8f0c6141b9a62e00d0e04,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x70a7a5523423db5ee5e592,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xf9fceef86df91f9fb2e1c,0x102001011011,[.raw 2 0x37fdd75 32 0x136020304323a323832374b2f012b02280426642414151e140a0e320c01c819]⟩,⟨2,0x855f16c895db964ff0bc0,0x201010011011,[.raw 2 0x3f77d75 21 0x193919361934012b01263203190d0138020c020606]⟩,⟨2,0x5b86a10eee4f909491f09c,0x1001010210011,[.raw 2 0x1f77df5 21 0x193a1939012b0129141a14190a10640f0133020604]⟩,⟨2,0x2bb836586a49dada114924,0x1201010010011,[.raw 2 0x1f77df5 17 0x193919341932012b0126190b0133020604]⟩,⟨2,0x192b11f5970ecd411de70a,0x1001010211011,[.raw 2 0x1f77d75 31 0x7d3a7d390196360b2b06286e1a01a0193c146e10089a0305a3150138020604]⟩,⟨2,0x59a63e04c82bbdf3c7652c,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b012f020c0206020308]⟩,⟨2,0x15b84c3fa7c8a07b85f44a,0x2101110100,[.raw 2 0x3fdd5df 34 0x373a193732361e3419313c2f052d012b22200219021101a00655190139020c020306]⟩,⟨2,0x1e84a9cf2c8968afdbe8ce,0x2101111100,[.raw 2 0x3fdd55f 30 0x373a37361e3432313c2f012b22200217021101a0066e0355170139020c04]⟩,⟨2,0x6f1a83f31a844bb57619c0,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13a02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x1113d7b70bf1ee9f1cc7b4,0x1100100110200,[.raw 2 0x17df5ff 19 0x193819341932012b0126190b012f0206020306]⟩,⟨2,0xb42006b5af45208dc6ce,0x101001011012,[.raw 2 0x377dd77 21 0x13602030419381934192f012b0128320c3206190f]⟩,⟨2,0x7c44e7edb934bff4634dc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x598782ab6b7f9d07e1c8a2,0x110211000111,[.raw 2 0x35f5fd5 31 0x19340d2b012a0129012604a6240a210a1f781e781b780e04f117013a020304]⟩,⟨2,0x854af1c8dbb0cbbca2eaa,0x1100100110002,[.raw 2 0x17df5ff 19 0x193819341932012b0128190b012f0206020306]⟩,⟨2,0x3817ff89566d3b7e1c060,0x1011010000112,[.raw 2 0x1d77fd7 19 0x12f020c04193619341933012b01283206190d]⟩,⟨2,0x2fb898f822212205b96aca,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013a020304]⟩,⟨2,0x33e70cd3d4618b000d8218,0x210100100100,[.raw 2 0x3ddf7df 10 0x1380201320207020306]⟩,⟨2,0x48edcf54b4685b980a7f10,0x110100200100,[.raw 2 0x35dffdf 29 0x1380201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0xe877fabf91bf6603d674c,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x567239caabf11eeccf6a,0x1000211101110,[.raw 2 0x1ff5757 35 0x13402060401c83a7d394b33192f192d052b022803262821141f0a1d1e0e640301c81b]⟩,⟨2,0x16391a7586122d555a2ffe,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193832321931012b012832233206320f]⟩,⟨2,0x103d57ecb4b642c7b677f2,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5025.length) := [(0x8cb1c982af65ab34de6370,3,38),(0x7ac71a96e8b38619e3117c,6,40),(0xf38f5d5a1f48a6430530c,12,40),(0x18a2021a104f26c22951c00,13,14),(0x6cc1bbdec441fc519de6e,13,40),(0x5dceac8d72563d272e23d4,14,57),(0x12d90173a802e1ad2e8c04,15,43),(0x2e67c6a49a4b41c85284ec,16,16),(0x100881998492ed2c478854,16,43),(0xa6012ad599931454b1be6,18,43),(0x1b9b86d09cf6f332fe9b66,18,50),(0x4f1b9509191989a19395e8,19,32),(0xabea678b47efa66a27672,19,43),(0x2cb3de648a03ee60414614,19,54),(0x18b86e2ec90b921c77a9c,20,22),(0x2bd53c45bc6f23e7202ec0,20,25),(0x63fe274acbe695a1a30454,21,47),(0x2f0d87c0d03ee54cfd9fec,22,22),(0xe93e8f77a9ab1163af200,22,24),(0xb2d04ae6b5d736651fac10,22,52),(0x7dbe48ad81d8601b44c9bc,23,25),(0x60abd6221a6b6e0c7c2b8,23,32),(0x42ca993f3a0d8aa84ccf4c,24,25),(0x4e32afbf15e7f94ad3d91c,24,35),(0xdebb13e1ab5d1b7b60fc0,25,28),(0x2f0d87c0d03ee54cfd9fec,25,29),(0x2b4d9baaaa7efaf6edfc0e,25,58),(0x62a8df6c9f6619b3262b0,26,43),(0x5b4218be12f313996298ba,26,52),(0x405104fcd88c2973d2eee,26,58),(0x603fb0e3a599d2435a566,27,43),(0xbaeef1d4e757a0bccbede,28,43),(0x37abe1203a1b571f001c88,28,58),(0xca38d9c3e1f648f9e8ce0,29,32),(0xc414333d8ab677444aa2,29,43),(0x1444849577aec4e6e2909a8,30,31),(0xf28877130c3e9e2c1c17a,31,43),(0xb7bb2dc221c8837137d81c,31,57),(0x4096790adbcc6734454c0c,32,32),(0x2371a5b37f4a8108055e6a,32,42),(0x5ee41874e548079101ebe0,32,45),(0x652216c0113c6b81059db0,33,56),(0x1107f6687e54ba86d8e15a,35,38),(0x1b961bb2785152f527282e,35,42),(0x4c66e6da82685dc6d58508,36,40),(0x2b5fed3244881e3a1bcaea,36,41),(0x643ab7c1f9495856c31aa4,38,51),(0x506770dc9933b9ec7af341,38,58),(0x23abf7f51693d73641df1,39,42),(0x36734a1864aa823808f8ec,40,47),(0x7288d68a126dd97e29c0,41,43),(0x150839cce1cca92cebead1,41,51),(0x10fe455aceaa4f6cc0ac13,41,54),(0x13704ab9993883c75eb871,41,58),(0x53ff0d84d0fe083d2f3ad8,42,47),(0x6c845ce31d1652ad3a43c8,42,52),(0x239c93cbb4a730655f110b,42,54),(0xb9cdf1463529d39f7a16b,42,58),(0x485c410627be9d7b4156f,43,44),(0x1f8d70c6e26493da35b30,43,48),(0x138b3a76c140519e3d4f8c,43,57)]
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
theorem conclusion : AffineWireTree.Solves t5025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5025

namespace W113Vega13.C08.N5030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9290d302d5fd3b22286de,0x201001010011,[.raw 2 0x3f7ddf5 25 0x136024b3e19374b333231022a03283c10320f01960c02de13]⟩,⟨2,0xfd50ea6cad02a3b7f630,0x101001021011,[.raw 2 0x377df75 17 0x136020304193b19381934012b0126190b]⟩,⟨2,0x67f0cd8a7c96afe0dd3e8,0x101001010021,[.raw 2 0x377ddfd 26 0x13602193e323d193b19386434012b012819270a202814019615]⟩,⟨2,0x28535d571b2c7a78961a8,0x101001011021,[.raw 2 0x377dd7d 12 0x136020304013b0138013406]⟩,⟨2,0x4b88b321ceea660862dec,0x102001010011,[.raw 2 0x37fddf5 10 0x13602013b0133013106]⟩,⟨2,0x3a8ae3338c73a7ff86d84,0x1110001020011,[.raw 2 0x15fdff5 30 0x13d0204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x164ef098abdd63f1196aa,0x1110001021011,[.raw 2 0x15fdf75 17 0x13d02030419371936012b19270126190b]⟩,⟨2,0xb15f60a3df19b96003ac,0x110201011011,[.raw 2 0x35fdd75 33 0x2ac3d193401962c062b012801962701fa240a213c1f781d06d20304d817013702]⟩,⟨2,0x57ab9e856c409a3e24f02,0x210010000111,[.raw 2 0x3df7fd5 25 0x193e193d1939193819363234192f012b01263213012c020c04]⟩,⟨2,0x4b1ad4af0376cd3f3b130,0x1210010000111,[.raw 2 0x1df7fd5 29 0x3c3e503d283c1439143828373c34282f012b0a10080f0a0e7d19012c02]⟩,⟨2,0x8db129a34510241f083a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x32c947e5bbe8371d8c6a,0x1012110101100,[.raw 2 0x1dd775f 10 0x13b0133013106013602]⟩,⟨2,0x29b73504b964ec7a4f372,0x1010110101120,[.raw 2 0x1dd775f 26 0x193e323d193b19386434012b012819270a202814019615013602]⟩,⟨2,0x24f1926901506342409e4,0x1011010000211,[.raw 2 0x1d77ff5 23 0x12f020c04053e05360a340530052d0620021902111411]⟩,⟨2,0x3e4155a4c2b3f1d938b6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x5e4ea9159de15742884d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x6ae876afa07f05b31700,0x100101010012,[.raw 2 0x37dddf7 25 0x13602240419331931322f012b01283223640c320632033213]⟩,⟨2,0x123e2656047780622429a,0x100101111200,[.raw 2 0x37dd57f 23 0x53e05360a340530052d0620021902111411012f020c04]⟩,⟨2,0xb3fd3e5992684cd38d72,0x200101111100,[.raw 2 0x3fdd55f 23 0x53e05360a340530052d06200219021114110139020c04]⟩,⟨2,0x34c2cf4be969c7bb1de00,0x1010210101110,[.raw 2 0x1df7757 26 0x193e323d193b19386434012b012819270a202814019615012d02]⟩,⟨2,0x351f75610118d2595c1d2,0x210010001111,[.raw 2 0x3df7f55 14 0x13e013c012706013d0137012c06]⟩,⟨2,0x2f9808e4a936a2807e9ca,0x1010010101112,[.raw 2 0x1df7757 36 0x1c83e02ac3d4b380390341933092b042864272820281901f0160a150a1005d51b012d02]⟩,⟨2,0x44de285e3a9130f857622,0x110101201100,[.raw 2 0x35ddf5f 32 0x13302060401963c0196390c2b072902ac22461a01f0193c183c143c10079d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5030.length) := [(0x66a342991de8d55de18ba,3,40),(0x1aea63b72fc37b51738b08,6,17),(0x13df02791f7bf115458610,6,28),(0x2a4d9fce7a1aa3eac4c030,6,29),(0x4d69cd8a829c0c3916d82,6,38),(0x7b2e9bcf5356e17b15e48,6,41),(0x1c7d3d33b8bac606bdec60,13,62),(0x1035f212faf601e25e176,14,52),(0x3ebb43fd834f3f7302524,14,61),(0x6002fe1da00c3704db572,15,62),(0x2c642525d80b92fb134cb2,16,52),(0x4630874fec05c9d168ad0,18,25),(0x6be95fd1c19985aabd0d0,20,23),(0x90e57bac0d57e5cae003e,20,47),(0xa81877157396178dae960,21,52),(0x8d51b98b83325be0b89c8,22,36),(0x443e1f16b79243f4fce38,22,52),(0x3bbd2455e56730d972a28,23,29),(0x597046846e7f5e69abe9c,23,39),(0x1112e9798f014f6ce117a2,23,47),(0x150ca574b4727e5cb3564,25,25),(0x1620cb8e59b559e574a3e,25,43),(0x6061976c01a1ec8b6dd54,25,55),(0x349f9da3c31e3be7c057a,25,56),(0x526e934344301ca292048,29,29),(0x5355a088043b88bc9f2a8,29,45),(0xafd5eec2c381a45c764a8,29,47),(0xd1dcb36d4330a854616c6,29,51),(0x5b5d094dd68f9a6ba8310,29,56),(0xfbb43fa89d7bd834fc8be,30,56),(0x177722d80397df3e6ba57a,30,62),(0x28de00757c0fb1af34170,31,47),(0x20e19c06bbf1869652ab4c,31,61),(0x12641035bb612b3ca90516,32,51),(0x52d5aa926fdff6c361c0,32,54),(0x33a7bf29600ec06f5e8a0,36,40),(0x11f5c7a06469b53871e50,36,41),(0xe9e19c7e6127f25c2a3a,36,42),(0x46adf75a50ecae6e5aa,36,43),(0x29d9e7a9a775b0605e52dc,36,57),(0x2f0108ed1fc98bc39584,38,43),(0x228672375e51f2b7d8345,38,62),(0x3444ca2ad86d4a6b14168,39,56),(0x326e9197ca2b1a39418f94,39,62),(0x41db2f1a633835e813fb,40,43),(0x1871538616e935b145160,40,47),(0x1d6ce6bc5f01dec774d4f,40,51),(0xc167893e7b5534af1a63,40,52),(0xdc8a7ffaa6d8ca7f7e26,40,54),(0x2e979143ab3c59b32458d,42,52),(0xc60675a491b2a51e8068,42,61),(0xf687eda45c8daa68e90,43,43),(0x1bc644a35fec10dad6a73,43,44),(0x4efe8ee839b25cd301979,43,52),(0x2ffebd3a8ac14d8466e7e,43,56),(0x2cb29daab5329b42f1b66,43,60),(0x22e315c5d476051b3506,43,61),(0x3e48546db44c04e801799,43,62),(0xf3805c497e321355dd2bf,44,51),(0x6a7d58c6811b70dbfdb84,44,56),(0x29e3f550cac003cee6dd7b,47,47),(0x301f7090a01b6b31b5281a,47,53),(0xb995b516ec4c8be558eab,47,57),(0x33044b2826f8b8416ab1d9,52,62),(0x1bc4d7f835865e043cc2,54,61),(0x31da18585f67d84995be28,57,61),(0x410613b2be3722e211ba9,57,62),(0x1bcfb1497f83e95583a2cf,60,61)]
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
theorem conclusion : AffineWireTree.Solves t5030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5030

namespace W113Vega13.C08.N5033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa34b2033def569543f8de,0x1210010000111,[.raw 2 0x1df7fd5 10 0x140013a013706012c02]⟩,⟨2,0x85077ecb1178458836aaa,0x101001010021,[.raw 2 0x377ddfd 10 0x13602013d0131012706]⟩,⟨2,0x24596ce39c65cb7f286f2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x537d46bfbb721681a54a,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x13c0201330207020606]⟩,⟨2,0x2edeaaf7983fcffef504,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x1320a59b3750a36f91a1c2,0x102001010011,[.raw 2 0x37fddf5 10 0x13602013b0133013106]⟩,⟨2,0x1c3b235e78ddbe2a6c562,0x200100110100,[.raw 2 0x3fdf5df 21 0x193819361934012b0126190b013d01350131020308]⟩,⟨2,0x31ae5d94936b0e0d33126,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013d0135013106]⟩,⟨2,0x6ff33961a5a05018e3196,0x100100111200,[.raw 2 0x37df57f 12 0x13002013d0131012f020608]⟩,⟨2,0x847de6fb7574310568204,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0131013006013502]⟩,⟨2,0x11a1dbb49060dac86a860a,0x210011001111,[.raw 2 0x3df5f55 10 0x13a0201400137012c06]⟩,⟨2,0x5c5edb4811c57471a262,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xab78b4bd7a77f4f88f72,0x1010110100120,[.raw 2 0x1dd77df 12 0x13b01380134060136020304]⟩,⟨2,0xb48fb46f8521d1380a5a,0x1101201010001,[.raw 2 0x177ddfd 10 0x13d0131012d06012702]⟩,⟨2,0x1ec7fdcd9b7b5775ad12,0x110201010011,[.raw 2 0x35fddf5 22 0x1963d062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x43d51cdbea7fef391166c,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8d3c92b533b1c1fcc3d6,0x1001010211011,[.raw 2 0x1f77d75 33 0x3240323e323c4b393234192c012b06284b275a1a461903c2030390190138020604]⟩,⟨2,0x13bfa39011b9c21ea12a4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x33ab39c7f36cb273128c,0x1001011211011,[.raw 2 0x1f75d75 31 0x53d052c0421061e061a161906170416021402120211060d5a03461b013802]⟩,⟨2,0x878cc85c04e497bf6efe,0x1021011011011,[.raw 2 0x1f75d75 8 0x13b020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5033.length) := [(0x1257e6623566a1e52aa0d2,3,38),(0xf7cdec39d1e698f5b0044,3,40),(0x46c74a889455e268e22a,3,41),(0x3d45c0a9f1f6f3967b704,3,42),(0x8e342764973bb0a615374,6,20),(0x13f57f9c0c9c4133e6ec08,6,29),(0x6cc27193d76f942d4d67e,6,40),(0x11a23e2e646dddd976d7f8,6,41),(0x31dd789ea470ba101bcc30,6,62),(0x1269fb9bfda44c8b5d4336,13,56),(0x2de95f0445f0c2bfd1e06,14,52),(0x8b2cea7c9d69040c1c404,16,36),(0x5a386868545ecb4dae9b4,18,36),(0x38d3b5020503e6599a973a,20,47),(0x16a956e9b633e7c8ffca04,21,62),(0x82d1e557e25d5dd39e43c,22,25),(0x812227a056fc0afc82da0,22,52),(0x461a602ff72d0ea148195c,23,62),(0x6e20e94c48a27b40604a8,25,36),(0x917ac9323717f1a4a3d8,25,43),(0xb2866a5a8443a6a035432,25,47),(0xae86dab2ba18d3c2a57c2,25,49),(0x7cd80fd8981173fb877ca,25,51),(0xe75f809f21d8496e0c5bc,25,64),(0x21ff8916b233059e1b7084,26,36),(0x7adb4676a2add05cd11d8,29,62),(0x82078b65d99f4c154efc,30,36),(0xbf01a311a21df33131786,30,51),(0x3e791c833795dc339b044,30,64),(0x3d560b6653bfeba9ad0d7e,31,57),(0x14e67fed950ae7a76d7bde,32,45),(0x2edc7686a5ff40d9d71b54,32,51),(0x7030bb097b1a479bf81b4,32,57),(0x4adf09062fdcaebefa30e,35,43),(0x4b93e0c10196eccce5286,36,40),(0x5c12dd18ab9cfde3e1bc0,36,42),(0x6a714206178c73235f0ba,36,43),(0xc2b4e24ef905f8ec8b4c22,36,58),(0x2ba540caa77daeb7b27a,38,43),(0x112b46fc664f0520e4043,38,47),(0x22eaa7ea9eabb2596683c,38,64),(0xbb151f5b4003443cdd43c,39,45),(0x3c6475892e1601533e322,39,53),(0x5b1661ae940c7ba98328,40,43),(0x65c2836aba5232ea83d7f,40,47),(0x1378229c2381f867c6729,40,51),(0x257fda01f4a04a2311b65,40,61),(0x11541bf93826d98d380a,43,43),(0x1e03a69068cd34e0c044c,43,44),(0x46ea63b8f74a87298412b,43,57),(0x215e66c2a6433bae5e322,43,63),(0x1d9c744e87fd35aeb06581,44,51),(0x19b34e9615efa978eab117,45,61),(0x5352026c84d97b78b9c0fb,45,62),(0x1c0121f8a1a28f40cda73a,47,53),(0xd458b4e5c2d365c0cedc7,47,55),(0xd767b5839d31768359191,47,62),(0xe17b84922f31117aad722f,51,62),(0x2970541dd75cc0d054d933,52,52),(0x1612206ee0889e581156a9,52,61),(0x3d646ef4d82f153b0d64c7,52,64),(0x6cb82384dae66f5667c024,54,54),(0xd54042be437b80dbd23fc,54,61),(0x4bc8b9a1d3c24cf5875e9,54,63),(0x2634af1d4cfc52ee85bea,54,64),(0x1091895d2cdf811401caa0,55,61),(0x3a91d835a6979525e998f,56,59),(0x16d2b7450668e91cdcbf3b,56,61),(0xe5a0747f0fd4012a1a18d,57,63),(0x73e9d774bee8a01b5dfaef,60,64),(0x15d5a2cc331f3c458d4a7c,61,62),(0x191978d537ad746c77a60f,62,62)]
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
theorem conclusion : AffineWireTree.Solves t5033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5033

namespace W113Vega13.C08.N5035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3739f17f2b9b89f22dd28,0x1110201001110,[.raw 2 0x15fdf57 34 0x1410203f44001c83e02f739029337193401af30272b0f29092801af27141706d217]⟩,⟨2,0x378f90711afff7ec5d404,0x1110101001120,[.raw 2 0x15ddf5f 31 0x141020a400f3e373905361e300f2f0f2c022b23271423021a1e190418641b]⟩,⟨2,0x14605c61382acf91094c0,0x1210101001110,[.raw 2 0x1dddf57 38 0x141021940643a02f739323801e13701fa3601963401fa300f2b0b28092602de233c1903f41b]⟩,⟨2,0x19ec982550f79fb4f3dda,0x120100101100,[.raw 2 0x37df75f 6 0x13302013b02]⟩,⟨2,0x7f0413f210ffa4a100368,0x1110101001210,[.raw 2 0x15ddf77 30 0x14102644032394b3819374b304b2f092b042632231e1a2819140e01e119]⟩,⟨2,0x61669d81d0574f73a95ca,0x110100200100,[.raw 2 0x35dffdf 29 0x138021941192c01280a210a1e141a34190a170a160a0d01a003019b17]⟩,⟨2,0x166ebbe055e3c5405f1e4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2e8beeae0c45649913a1e,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b012f020c0206020308]⟩,⟨2,0x3ac31a9172319ef05ed12,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x240c57948fe719351c188,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0x431dc7428717e16c55512,0x201001010011,[.raw 2 0x3f7ddf5 25 0x13602193d19390196347d33022b04280326140f280e01c813]⟩,⟨2,0x7f4977a315a35fbff5a8,0x201001011011,[.raw 2 0x3f7dd75 34 0x136020304323d32390196381937019634032b0328052632240a190a0f280e01c819]⟩,⟨2,0x611ae4f05702b8be3a580,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x15e1ce1494ae17943d54,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0x2cd470fe2017c610ba288,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0x2397e473632c261ec2362,0x101001010012,[.raw 2 0x377ddf7 23 0x1360214410540053805370f340f2f012b012814230f13]⟩,⟨2,0xc16530756d5f5b1aaeba,0x101001011012,[.raw 2 0x377dd77 27 0x1360203043241193d323832374b344b2f042b0428322364064b15]⟩,⟨2,0x663dd50342d51d56b374c,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x1905601c74a74094c4334,0x1010110201,[.raw 2 0x3f775fd 30 0x644032394b3819374b304b2f092b042632231e1a2819140e01e119014102]⟩,⟨2,0x3a1a788c17f50b560d454,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x29d15fbf47512cb17950,0x210110001110,[.raw 2 0x3dd7f57 21 0x13f0219411940193819374b32022b022864234b11]⟩,⟨2,0x1a854fca85a942e2c0388,0x1001010211011,[.raw 2 0x1f77d75 24 0x193e1939012b0128141a14190a1001960364110138020604]⟩,⟨2,0x14ecfe09395eaa32e903e,0x1021011010011,[.raw 2 0x1f75df5 6 0x13b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5035.length) := [(0x1d27226b5f85ea307de48,3,40),(0x3256691ae5dc57a56fa60,3,42),(0x26466e99792afc6e4d8cc,6,41),(0x1a083e83af2c63afee412a,14,52),(0xf79a97071015eda044a36,14,57),(0x16a54c4fc0059f7dd9fd2,15,43),(0x50baaac249a0284f5e748,15,51),(0xc4e72c153a4962b15732,16,43),(0x5e260964ccf7031c69048,18,52),(0x187683f7ca6bd9f10487e,20,51),(0xc82e10548c52403964c72,20,56),(0xb7de38ed7202396e9f456,20,64),(0xdd041145b43f5ec556842,21,47),(0x780dbb8b6c4f13cebfe22,21,62),(0xf9bdff5d930d57f27850a,22,47),(0x96b580b98dacb1f222d20,22,52),(0x99fbc952bfa4c458cf282,23,64),(0x228edc7c8705901b11cbe,24,43),(0x101cadf37b9c08dbf56f1c,24,49),(0x4d5e0f99e8ac430db29fa,24,51),(0x497084b05ccbf5cce76ce,24,64),(0x64eaa62e69c6403da6e10,25,25),(0xea582edddd71cbd1540d8,26,51),(0x42acc2523aafbf9b87aca,26,52),(0x20888c7f778a8621bd034,28,43),(0x1039734c748d99d46b41ca,28,64),(0x8738fbac56dd725a168,29,29),(0x4e80e3b0638d708a7e35c,29,32),(0x76c54d228712dfb641c4,29,43),(0x7ddcbbdb5c7ee57891142,29,47),(0x84ce3b4a79827894e683e,29,53),(0x3f921f7ddbb72b730cf44,29,56),(0x941324f39d74401d43696,29,64),(0x6390ffcdb01bda97dd6ee,30,51),(0x2ed1a63641bb947e0675c4,30,56),(0x9ad41b81fe2d228b9890,31,31),(0x330d0d43c6bb276e7b522,31,53),(0x6da94b435971c7d2e172a,31,57),(0xb0b13c606195d916e2604,31,58),(0x18b8035949b7e49b207750,32,36),(0x3f9d7871ddf28259cad3c,32,45),(0x15f6961f6d4f6a5de7f86,32,56),(0x5ead6df777b75790685a0,33,56),(0xc140bf389b5558bf762fc,33,64),(0xcdaf40ff9aa21e5186b4,36,38),(0xcdef09bc216a9ecc70d8,36,40),(0x15769300529285e16363a,38,51),(0x2599393397e9f2b73e0b5,38,57),(0x106f34d0d0cc4c998836c,38,64),(0x25b4a71cabb6c81327e49,39,40),(0x484eb3e002f05cc62d2,40,43),(0xaedc3410709ce7acf82c,40,59),(0x357919e690503b11037b,40,61),(0x1044108a069854a40e818,40,63),(0x252d852036ee164663677,41,54),(0x18b926459d4ab7c375779,41,56),(0x307948c42df4458c97081,41,64),(0x23c671250e3c30761a7c,42,43),(0x179607674ef0c75dcc526,42,47),(0xd95ee279c7a0243d7739,42,65),(0xf6f0a1d236a44d360f9,43,43),(0x3bbcaec63ec33857fd3,43,48),(0xd4fa01c7807c6b326c7e,43,51),(0xe3068919da61e5b42923,43,56),(0x1e9d245fe85365f577c00,43,57),(0x1ebd5bcbb4ce26452cd89,43,60),(0x2202799b8db2f30896ef13,52,52),(0x9cc59af2e624be7df02c6,52,58),(0x5acefa40d75e35e38238a,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5035

namespace W113Vega13.C08.N5036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x64afee18a9dae3ae5c06,0x110100000112,[.raw 2 0x35dffd7 18 0x1330132012f0224080141020c0206020308]⟩,⟨2,0x8caf0fa5b050dd1e4b1e,0x110100001112,[.raw 2 0x35dff57 18 0x1330132012f022402030a0141020c020606]⟩,⟨2,0x4a42c407af55675e7b1e,0x110101001112,[.raw 2 0x35ddf57 18 0x1330132012f0224020602030c0141020c04]⟩,⟨2,0xa619a0a56d715ca4c646,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x57058c32ad9edfdc62ee,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0xa723abae4244aca3a1ae,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x68303a5100f1e46753e8,0x201001010011,[.raw 2 0x3f7ddf5 25 0x13602193d19390196347d33022b04280326140f280e01c813]⟩,⟨2,0x20599c8c0817ebe98388,0x201001011011,[.raw 2 0x3f7dd75 30 0x1360203043241193f4b3d7d3832376434032802263224140f280e01c817]⟩,⟨2,0x1b96e1a3a167b4ad26ac,0x1010110120100,[.raw 2 0x1dd77df 17 0x193d1937012b19270126190b0136020304]⟩,⟨2,0x153013e81a72cb07d2d8,0x1001010111002,[.raw 2 0x1f7757f 18 0x141020c02030601330132012f022402060a]⟩,⟨2,0x258949656557c76b2c02,0x1001011210001,[.raw 2 0x1f75dfd 31 0x141020c020606053e053d0f360534193305270221021e0216021402101e17]⟩,⟨2,0x2bc1dee5babb4fa83a26,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b012f020c0206020308]⟩,⟨2,0x3fd0dea969884db8229a,0x110011001121,[.raw 2 0x35f5f5d 6 0x13a02013e02]⟩,⟨2,0x4c70cddbe71bbb02ba2a,0x1211010000011,[.raw 2 0x1d77ff5 10 0x139020c040130020604]⟩,⟨2,0x325f998efef0153b2300,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4025759b7841d78e8fd6,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x4b8c0ae359060b3953c,0x1001210100100,[.raw 2 0x1f777df 33 0x13702193e02ac3d01962c062b012801962701fa240a21461f6e1d06d20304d817]⟩,⟨2,0x2f5406e33bf4d4af8f82,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1c745bc9ee0ba8bc73d2,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304013d0137012706]⟩,⟨2,0x17bbabeacea0819140be,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2d3d9d1932ce6480b42,0x110120001110,[.raw 2 0x35dff57 10 0x13f020141020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5036.length) := [(0x2df911b81b5fb348d204,3,38),(0x69d0287fd1795d6265ba,3,40),(0x42147c4eaed415937d30,14,36),(0x2636a2ef7ac91c2cfe2a6,14,47),(0x13e3bc8dd4b68b2333ec,14,51),(0x1a61706f1c6aace3b7044,14,52),(0x17e8b3ec4cfe8750f8fe8,15,61),(0x80f94e9278fcc43e9302,16,51),(0x979f9b56d54f1c9aa58c,16,61),(0x9e633578b3136e36948c,17,52),(0x2fb182cc76e4001fb5fe,17,54),(0xbbf76667819e1e9dca14,17,60),(0x79b177da6ee2e8ae6a98,18,47),(0x87eb9a63d3174f6059ae,19,61),(0xe72abf86a8dcaa18842,20,43),(0x28c48a3db26b85d285d88,20,47),(0x626fee424574f12cfa16,20,51),(0x21eb82f4e92a32c8f0cce,20,64),(0x50e6d4c58b1e3f1e928,21,51),(0x4e9f29df6003c61bb5b8,21,56),(0x4307450a25b51ca214e,22,47),(0x5353f885be00e4dcb69e,22,52),(0x23dd5ed51abc8c88ee0e,24,45),(0x2b35d5e4e01ebd2510764,24,51),(0x5feedf99a77bdf11b3bc,25,25),(0x534f36540865635d2124,25,56),(0x197beecdbd3da17da945a,26,61),(0x9395b31e1162e5c9cfc6,27,61),(0x15624ae1bc546c937f1e8,28,61),(0xd20fa38a0278ee7b349a,29,45),(0x17eb3bd7184d3e9f37998,29,47),(0x1c5fef33ef5dfeab49bc4,29,64),(0xe460dabfa0cb67c912c,30,51),(0xaa651d954f23db3284e2,30,56),(0x24f25a95c7add18e43b2,30,61),(0x1260134046426621c546,31,47),(0xa51eb861d14c4482a880,31,51),(0x209e6d3a06d29a97d7e26,31,63),(0x5e761002963db6a9d74e,32,53),(0x1469f34d2135c8471ce06,32,56),(0x19a023c217e0cbd63f202,33,45),(0x38c36a8205b5dffdf897c,33,51),(0x911b85fca63761961dd8,33,61),(0xbd2cd65caee1107053ba,35,52),(0x6fd178dbd9ab1143bfc8,36,38),(0xe2a104a5a07ea003f92,36,40),(0x4a69d4ab1cb48cdaadbc,36,42),(0x23e44e00214d33005c8a,36,43),(0x1457a9e82c450f68dde,38,54),(0x3bd96361dfbbee6245,40,43),(0x2c77c49b4f75e0f6f44c,40,65),(0x145e852c7f2dc8e76f9b,41,61),(0xd05f25138fb25e905d9,41,64),(0x20b69cf8787a4c6f200,42,56),(0x19f5240cf92eb7390755,42,61),(0x1dfb4fed4f2bbf34540,43,55),(0xb891775c4e5d674b76c,43,56),(0x1c927d29f516bed5221f,43,57),(0x11f38faa5b51159a311a,43,63),(0xf41cf9c6a9f8b3346e67,45,45),(0xd768f16315792164a0b0,45,47),(0x4f69707b2def9cdf1dfe,50,50),(0x305a37780990c8816fd1,50,60),(0x7e51495df574e174f2981,51,52),(0x2cf609fe5f07d90f95437,52,52),(0x18e896b0523a3bd991598,52,60),(0x1146739454aa269fdc87e,54,54),(0xee606408df5202e3beb3,55,62),(0x14c364a078a69d0fbac13,56,62),(0x6ac589ea1f092fb02f6,58,63),(0x222f762379e2563b6d6db,65,65)]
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
theorem conclusion : AffineWireTree.Solves t5036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5036

namespace W113Vega13.C08.N5037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x15f6811faf9ec4fbab2123e,0x101001010021,[.raw 2 0x377ddfd 32 0x13602193f7d3d0196341933322f01286427042601962414162814320302ac19]⟩,⟨2,0xb441467959cd57a910a9c2,0x1101000010021,[.raw 2 0x177fdfd 8 0x13c020127020604]⟩,⟨2,0x194f3e2e85a6b7168e6fa56,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xe6e2d0ddfb1e6eaf69c2fa,0x102001010011,[.raw 2 0x37fddf5 30 0x13602323f323332314b2f012b0228042632240a1f3214640c320301c819]⟩,⟨2,0x1f493845cae24d442703a2e,0x201001010011,[.raw 2 0x3f7ddf5 25 0x13602193d19390196347d33022b04280326140f280e01c813]⟩,⟨2,0x544e42bba0a22617fac4b0,0x1201000010011,[.raw 2 0x1f7fdf5 10 0x13c0201330207020606]⟩,⟨2,0xbe453ba3081b5b5c2c05ca,0x111020000011,[.raw 2 0x357fff5 13 0x139021934012b012632061909]⟩,⟨2,0x1fbdd76769ec2edcf64e0d8,0x1001010110002,[.raw 2 0x1f775ff 27 0x193f19391934012b0126190b013d01340133012f012d020602030e]⟩,⟨2,0x2e3028d75fdf3ae574ad46c,0x110011001112,[.raw 2 0x35f5f57 39 0x13a0203f43f643e01c83c643901af38193301c83101c82d132b042804d82401be141e1206871b]⟩,⟨2,0x21513924a7194d502f0b4c,0x201001011011,[.raw 2 0x3f7dd75 34 0x136020304323d32390196381937019634032b0328052632240a190a0f280e01c819]⟩,⟨2,0x2b89e663348ff06a1d2fa5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x38399aaf5b7361b7e95072,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13d01370130060135020304]⟩,⟨2,0x86968f84e27d6af9a3260e,0x101001011021,[.raw 2 0x377dd7d 12 0x136020304013d0137012706]⟩,⟨2,0x5a0a943703bfd9ee1f0d54,0x101001021011,[.raw 2 0x377df75 17 0x136020304193d1937012b19270126190b]⟩,⟨2,0x2a1f213b82050d959bac588,0x1001010210001,[.raw 2 0x1f77dfd 32 0x193f19391934012b0126190b053f053d0a3605340f330221041e041414061413]⟩,⟨2,0x10777c25fa27a6dcc586b84,0x1101000010012,[.raw 2 0x177fdf7 25 0x13c02193f193a19331931192f012b01281927322464063215]⟩,⟨2,0x943368a910b1310727c85a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x35e61f58b1b177446e0444,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b012f020c0206020308]⟩,⟨2,0x1f93836a8a0592bb917138,0x110100001112,[.raw 2 0x35dff57 16 0x1330132012f022402030a013f020704]⟩,⟨2,0x12157d29304e2a77a28c9ca,0x1110001020011,[.raw 2 0x15fdff5 30 0x13d0204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x95f7f023fd5b6d5b5c6c96,0x1110001021011,[.raw 2 0x15fdf75 17 0x13d02030419371936012b19270126190b]⟩,⟨2,0x9efe95a8dc1f5614712522,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13f027d397d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x139a43cc45d6705d2b2d23a,0x100100120100,[.raw 2 0x37df7df 17 0x193819361934012b0126190b013b020304]⟩,⟨2,0x9a9e3d29c7c1c149ddeb34,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x719de69c413d0f0c8de3c6,0x110110000112,[.raw 2 0x35d7fd7 33 0x53c0539143805370f34052f012b0a1f021d041b02180410060d281b013f020304]⟩,⟨2,0x1d94d2e99feac07ea29fb48,0x1001210100100,[.raw 2 0x1f777df 33 0x13702193e02ac3d01962c062b012801962701fa240a21461f6e1d06d20304d817]⟩,⟨2,0x5962180bb5827f117b93d0,0x1110120100,[.raw 2 0x3f577df 17 0x19371936012b19270126190b013d020304]⟩,⟨2,0xd6c542c791d6436d051ad0,0x110110200110,[.raw 2 0x35d7fd7 36 0x4b3e193901aa3869374b364b2f092b01821e081b081912184e10320d02f21b013f020304]⟩,⟨2,0x11a96299dad82ff02327ee,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5037.length) := [(0x7aecca0aca0d3597311682,3,40),(0x19be699f10cf3ddbcfcb490,13,51),(0x2e47093db62db6e9a078bb4,14,14),(0x59944b1ae975d70e715ce4,14,43),(0x51fef0430fbdfeb1eb6751e,14,47),(0x4c2f4b0d90b099ad9e8d4,14,61),(0x49cbfa0021592bbe1383c34,15,51),(0xcceb36d7fe3faf2702bc6,15,60),(0x1f3da02a2a6938136eae00,15,61),(0x9a645f1076e8fe962d8a80,16,16),(0x1200b12e4e4d278d019e2b2,16,60),(0x4bbc96fc85dc23957253902,16,61),(0x5c21286ceb572d105c4d8c,17,32),(0x13ceaeca4fc5cac2de5d714,17,61),(0x2e5e4de7ec1aa0bba4a702,18,43),(0xa33c22f53be65dad553c58,19,32),(0x7653d6533f1a36e2812a502,21,47),(0x7a96cdf422f6716703898a,22,47),(0x80aab9cd3ec05f26c3448e0,22,52),(0x1e57154b4468894cf71d0b0,23,24),(0xb9f75c99eff1e562fcd1a,24,40),(0x42513f2f6d3b51723e67fb4,24,55),(0xeba2e07f6f60ac4e8eb21e,24,63),(0x4c06963658081beb1193a5c,25,51),(0x8790273c92b46daea10721c,25,63),(0x1e7f90743e38ee6bc5d6414,29,29),(0x65a7292e092061bbbbb228,29,45),(0x3bacaf59810fe354a4ae5fc,29,63),(0x605be0cc2f39f9129d9ac9c,30,51),(0x396eb7383594a8e183afd24,30,56),(0x123cba9f748b89be7aa8848,31,31),(0x523c3229dd829cd094a7fc,31,38),(0x131a63a712dfdd81c0ccc,31,40),(0x6729b5c245cdf075ce20f2,31,47),(0x1c9f9f2990d89e935537620,31,51),(0xcb09cdeff80fc3142fe942,32,45),(0x3f4baab6b4a5f406f4a257c,33,56),(0x6b70c0de68951bd56386c9a,33,61),(0x42b758319d13203da0f3c0,36,38),(0x5be4988e5fa4e94d7f6172,36,41),(0x1534dd2ac02f70afece572e,36,42),(0x1d4882bf2817f3a1147f603,38,51),(0x156f3d5b6df661c6486ec34,38,52),(0x363aff164e7c4614e99b9c,38,57),(0x2127341fd9563d2e690ece0,38,63),(0xbef2a30bb282762d6478a,40,43),(0xf058a6194d4f3ea4a70179,40,47),(0x22e72ab4535db31d541644,40,52),(0x120b81a7d29cf87705ac825,40,59),(0x4d9595e96a3996d3d4f277,41,51),(0x190346d98e3ef0a6361c995,41,63),(0x5502e086fe0a04240f1efb,42,47),(0x18d4938b59ac9fa32151164,42,52),(0x4646f81fed76bd04a56f7a,42,54),(0x91d9b97265bbbcf9ecf4c7,42,62),(0xc85a626bdde9ad58e7862,43,43),(0x5202436e85d0755bb6b8db,43,49),(0x1d08e743ce052fbc7724559,43,51),(0x130c385d7872e021b752112,43,52),(0x68c78af2f0e1ebaff6879c,43,55),(0x74f5f1978451bc35a67fd7,43,60),(0x1e104f4a548f667fc5dc94,43,61),(0x6198738d640925a9e3f7e2,43,63)]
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
theorem conclusion : AffineWireTree.Solves t5037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5037

namespace W113Vega13.C08.N5040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3e8fb,0x101001010021,[.raw 2 0x377ddfd 8 0x136020134020a04]⟩,⟨2,88509,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,95249,0x1102000010011,[.raw 2 0x17ffdf5 10 0x13c02013d020a020606]⟩,⟨2,48621,0x1210110101100,[.raw 2 0x1dd775f 22 0x193e64346433042801261e0f1e0e320c01c811013602]⟩,⟨2,0x1b544,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13e020c04012c02]⟩,⟨2,92883,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,15140,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,27040,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,24957,0x200101111100,[.raw 2 0x3fdd55f 10 0x1300206040139020c04]⟩,⟨2,87000,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013602]⟩,⟨2,0x2535c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13e02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5040.length) := [(11265,0,0),(21919,0,1),(21082,0,2),(21164,0,3),(21714,0,4),(21252,0,5),(21102,0,6),(20985,0,7),(21227,0,8),(21254,0,9),(21169,0,10),(21032,0,11),(21184,0,12),(10637,1,1),(21319,1,2),(21321,1,3),(21803,1,4),(21253,1,5),(21301,1,6),(21006,1,7),(21624,1,8),(21685,1,9),(21698,1,10),(21027,1,11),(21307,1,12),(10785,2,2),(21526,2,3),(21322,2,4),(21556,2,5),(21503,2,6),(21741,2,7),(21405,2,8),(21400,2,9),(21489,2,10),(21494,2,11),(21632,2,12),(10760,3,3),(21382,3,4),(21510,3,5),(21529,3,6),(21493,3,7),(21537,3,8),(21506,3,9),(21513,3,10),(21510,3,11),(21500,3,12),(10579,4,4),(21314,4,5),(21338,4,6),(21455,4,7),(21306,4,8),(21231,4,9),(21259,4,10),(21586,4,11),(21232,4,12),(10623,5,5),(21524,5,6),(21139,5,7),(21911,5,8),(21872,5,9),(21905,5,10),(21344,5,11),(21270,5,12),(10787,6,6),(21505,6,7),(21545,6,8),(21519,6,9),(21508,6,10),(21547,6,11),(21552,6,12),(0x4eecc,6,24),(0x354d3,6,25),(0x232bb1,6,37),(78219,6,38),(0x3a576a,6,39),(8309,6,40),(0x1a77ea,6,44),(0x35ecb8,6,52),(0x3ea8de,6,59),(0x2c46a,6,61),(11136,7,7),(20988,7,8),(20993,7,9),(21166,7,10),(22207,7,11),(21185,7,12),(10833,8,8),(21640,8,9),(21452,8,10),(21238,8,11),(21571,8,12),(10819,9,9),(21433,9,10),(21235,9,11),(21576,9,12),(10604,10,10),(21421,10,11),(21483,10,12),(0x1da4c4,10,61),(10812,11,11),(21956,11,12),(10363,12,12),(48222,12,25),(0x81c8e,12,39),(0x3999e1,12,61),(0xb9030,15,63),(0x401aa,18,36),(0x1b60aa,20,61),(96377,20,63),(0xa673c,21,63),(0x1344f3,22,36),(35498,23,36),(0x753e2,23,61),(0x1fa6e,23,63),(0x52ee1,24,63),(45780,25,43),(8066,25,45),(0x5c740,25,47),(0xefc48,25,49),(0x22384,25,51),(0x82277,25,56),(18338,27,63),(0x87e2e,28,63),(25166,32,43),(0x53507,32,45),(48085,32,51),(0x5c0ff,32,54),(0x10e8bc,32,61),(0xb9425,35,61),(0x22bbc,36,43),(0x1837db,36,45),(0xe830a,36,49),(0x1562f4,36,52),(0x31ea2f,36,56),(0x108ba0,36,57),(0x1e7846,36,63),(4940,38,43),(41092,38,47),(0x19db3,38,56),(20519,39,40),(0x6e96f,39,51),(0x94be6,39,53),(0xd5aef,39,56),(1713,40,43),(71034,40,47),(29924,40,52),(4132,40,54),(41678,43,44),(28005,43,54),(83900,43,57),(3892,43,59),(84927,43,61),(0xf7e94,47,47),(0x4b76c,47,52),(0xa2539,47,62),(10419,52,55),(0x1aa7f,52,56),(0x29f8e,52,58),(0x19a1d1,52,62),(0x57adb,53,53),(0x5b771,54,54),(53193,54,56),(0x74acf,55,61),(83566,55,63),(0x6cb4d,56,61),(26066,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23956,![1,2,-1,0,-1,1,0,-4,2,2,1,-2,0]),(1669,![9,18,-7,0,-7,15,0,-40,20,20,10,-23,0]),(320,![2,-24,1,0,6,-33,0,18,20,20,40,-19,21]),(23537,![3,3,-4,0,-2,0,0,4,0,0,1,-1,-2]),(2683,![6,-6,7,-3,-1,-23,0,-14,6,6,7,19,-40])]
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
theorem conclusion : AffineWireTree.Solves t5040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5040

namespace W113Vega13.C08.N5043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x12dd898bf683f2c132738,0x101002010011,[.raw 2 0x377fdf5 6 0x13602014002]⟩,⟨2,0xb617408cc4a3a2d79c04,0x101001010021,[.raw 2 0x377ddfd 29 0x1360241410540413b3c38018734032b1c20021d02153814061001d717]⟩,⟨2,0x4a9ac0342b542399a418,0x1101000010021,[.raw 2 0x177fdfd 8 0x13c020127020604]⟩,⟨2,0xc19211610c9b080fb24,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xcf73d5ad2431edddfdb0,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0x7ba03ded6048583e6154,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x31f26ca117851d795af4,0x110201011011,[.raw 2 0x35fdd75 23 0x19411434052c012b02210820101d02141e032d13013702]⟩,⟨2,0x1cfcfaf14bc257d4428c,0x1112001011011,[.raw 2 0x15fdd75 10 0x132020a020306013f02]⟩,⟨2,0x12657075b1004d6b0a268,0x1011010000211,[.raw 2 0x1d77ff5 27 0x12f020c041941193f193619340530012b1620021f02190c113c15]⟩,⟨2,0x9ede21c2922c83e98cb8,0x101200010011,[.raw 2 0x377fdf5 31 0x1af3d02c53c7d390293340196307d2d062b01290a1f01b41d04d815014002]⟩,⟨2,0x2504098e34dd6f56dc30,0x101000010211,[.raw 2 0x377fdf5 31 0x1e3e373c05383c3619341930502f012b02210a20021a02181611731b014002]⟩,⟨2,0x21561c1179109e8def268,0x200100111100,[.raw 2 0x3fdf55f 13 0x1300201410132012f01250209]⟩,⟨2,0x13d7fbea20ce97219014,0x1010110101102,[.raw 2 0x1dd775f 38 0x997410cd9400aad330aad3101b52b372a0628501f501604ce14501278103c0e189c1b013602]⟩,⟨2,0x30cf69ce310c302af8dc,0x200101111100,[.raw 2 0x3fdd55f 50 0x1941193f193619340530012b1620021f02190c113c1501fa4101fa3c323b0196397d387d37642f042801262814140d03db17]⟩,⟨2,0x7ea48f1edf6311693a64,0x1211010000011,[.raw 2 0x1d77ff5 50 0x1fa4101fa3c323b0196397d387d37642f042801262814140d03db171941193f193619340530012b1620021f02190c113c15]⟩,⟨2,0x593420d6a58cf42a90e4,0x1211010001011,[.raw 2 0x1d77f75 49 0x5ee4101af3d06a03c01e13901af3302de2f10280926141f141601a01406a00309b019193819361934012b01263206190d]⟩,⟨2,0xaebb96106294cdb45778,0x210010000111,[.raw 2 0x3df7fd5 8 0x13e02012c020c04]⟩,⟨2,0x68d7b6d9354ff20be800,0x100100121100,[.raw 2 0x37df75f 6 0x13002013b02]⟩,⟨2,0x4b61297c9b75854f5d88,0x1110021001011,[.raw 2 0x15fdf75 17 0x14102053f053e0220021d021904180a0d]⟩,⟨2,0xec865d69e35bd9d0a0a4,0x100101010012,[.raw 2 0x37dddf7 27 0x1360224041940193319321931322f012b01283223320c32033215]⟩,⟨2,0x3e54e596f14e86919d64,0x100101011012,[.raw 2 0x37ddd77 27 0x13602240203061940193719331932322f012b01283223320c3213]⟩,⟨2,0x32bd210c16014648da8,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xb36daf86ed3666bd1794,0x11010000112,[.raw 2 0x3d77fd7 38 0x12f02089a4103a93804bf342c2b042a07b62401fa2001be191413058a1201be11140f10e619]⟩,⟨2,0x1c58c7edbb92c9eb7bb0,0x11010001112,[.raw 2 0x3d77f57 41 0x12f02030405ee416440099738643703a932642d272b052a09260f9e2403ae190284120284110dbd1b]⟩,⟨2,0x3416415dd5580c492d84,0x1011011021011,[.raw 2 0x1d75f75 17 0x13b020304193819361934012b0126190b]⟩,⟨2,0x146f37e43c140b891acdc,0x1010210101110,[.raw 2 0x1df7757 29 0x41410540413b3c38018734032b1c20021d02153814061001d717012d02]⟩,⟨2,0x1ae445ccb42617af5d2c,0x110101201100,[.raw 2 0x35ddf5f 32 0x13302060401963c0196390c2b072902ac22461a01f0193c183c143c10079d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5043.length) := [(0x3f74c07ef8b7f01fdd50,3,40),(0x2ddae54c9a165cc6f04fc,13,47),(0x41859004dc5fd2ca3d36c,13,65),(0x2eac1a74760cbb9699910,15,65),(0x654ee98ced4bd17a98a8,16,56),(0x210a399169feeaa70b40,17,25),(0x71d9757ca8b54ea859c8,17,52),(0x9044eb6e6276c4105e10,18,25),(0x7bd4bf1c05139fdc9978,20,23),(0x249656e02167e0ba66038,20,45),(0x65a7b7dedbf76653b1950,20,61),(0x345130bd799dc84c211d4,20,63),(0x5f92d49c8a69d1c69ee18,20,65),(0x385b3bb80b31051323394,21,47),(0x475a2bbb88356e15dca4,21,64),(0x2e7956ddeea07a341d50,22,25),(0x2bc1d04af4b026ffa2f5c,22,52),(0x9a0f70e2379b328905d8,23,32),(0x1412d0bb683957218a30,25,32),(0x2e7956ddeea07a341d50,25,33),(0xaca9154875813f90754c,25,51),(0xc6c8e9165d8e7c23e568,25,61),(0x2a16c4858295008c1aac,26,43),(0x1359de40817c21881d6b8,26,52),(0x16be5d2871bb0df2b49d8,26,65),(0x1a934156af981645cb834,27,65),(0x1e70749563d35129a10,28,43),(0x8bc577bcb20c2cc99bc0,29,29),(0x478daa3ac6a3571f330c8,29,45),(0x1a6c9cdf4a5601a215ae4,29,47),(0x107b0531d8b587c1a839c,29,64),(0x26b43b15513c12939a98,30,43),(0x55986103a3ca261678c60,30,56),(0x658561087424b8f0e3058,30,65),(0xea6cfa22ec187e6a36d0,31,47),(0x2c509a51efabcb99e7db0,32,32),(0x145b0229e349cc2e6319c,32,61),(0x6243cb5b7b944698d427c,32,63),(0x37935cee8833407d0a444,33,56),(0x61f67dd14e705f5d1a518,33,65),(0xfa110139993cbe4ee78,35,43),(0x587868355f8e1f5784d,38,43),(0x432c35fb599736bf42cc,38,52),(0x1b7900185faf1fc1ae78,38,61),(0x5e3eb7e31b7cb5854744,38,63),(0x33aaa1dffb7b1cb77e7c,38,64),(0xade29890dba7b8ee21cc,38,65),(0xdcc903339c70059da6c,40,43),(0x7ed7471f9db60fcf24a,40,47),(0x4d8d01e2a6c853498d5c,40,54),(0x386c71c3b7275d620474,40,59),(0x3a1dbbad464f4826842,41,56),(0x6f0c7aa4b1bd1fa1ab3e,41,64),(0x5855a07702b34f6514e,42,43),(0xed60b4feb73d817712ee,42,52),(0xaf547766995f5dd08cc4,42,54),(0x891163195d7cb3ffcaea,43,48),(0x149e8de48504789bf709,43,56),(0x5f7afd7df54b23203c35,43,57),(0x1abcea70e84e6484592c,43,61),(0x81091f122517875f12f,43,63),(0x63e1862758206cf44bc54,47,47),(0x2a5008e825142a690a7b6,47,59),(0x4a0a7b5255ad3f604c094,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5043

namespace W113Vega13.C08.N5045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x29eb7,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201400139013206]⟩,⟨2,0x2c31c,0x101001010021,[.raw 2 0x377ddfd 10 0x136020140013c012706]⟩,⟨2,51546,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1b162,0x100100211100,[.raw 2 0x37dfd5f 12 0x1300201420240013c012e08]⟩,⟨2,0x1975a,0x1001010110002,[.raw 2 0x1f775ff 25 0x19421940193c012b0126190b01330132012f0224020602030c]⟩,⟨2,3857,0x1001010111002,[.raw 2 0x1f7757f 25 0x19421940193c012b01263203190d01330132012f022402060a]⟩,⟨2,19179,0x210110100100,[.raw 2 0x3dd77df 34 0x7d4201e13f03a93e03a9380329062810260390243c1e1e193c0f079d170132020304]⟩,⟨2,8403,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,23808,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,33172,0x12110101100,[.raw 2 0x3dd775f 10 0x13d013b013306013202]⟩,⟨2,88618,0x1012110100100,[.raw 2 0x1dd77df 41 0x4b4102f74001fa3c01fa3b03a93803db3701fa2f042b0a280926141d1415018c1408811b0136020304]⟩,⟨2,3259,0x1010110101120,[.raw 2 0x1dd775f 10 0x140013c012706013602]⟩,⟨2,33153,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1400132012f06013002]⟩,⟨2,55759,0x1011010001211,[.raw 2 0x1d77f75 23 0x140013c012f020308193819361934012b01263206190d]⟩,⟨2,18621,0x110011000211,[.raw 2 0x35f5ff5 14 0x13e02060401410140013c020308]⟩,⟨2,16636,0x110011001211,[.raw 2 0x35f5f75 10 0x13a0201410140013c06]⟩,⟨2,16844,0x110101000112,[.raw 2 0x35ddfd7 25 0x1330132012f022402060a19421940193c012b01263203190d]⟩,⟨2,53667,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f022408194219401932012b01263203190d]⟩,⟨2,5527,0x110100001112,[.raw 2 0x35dff57 23 0x1330132012f022402030a194219401932012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5045.length) := [(22205,0,0),(44487,0,1),(44314,0,2),(43941,0,3),(43212,0,4),(43167,0,5),(43968,0,6),(44342,0,7),(43782,0,8),(43789,0,9),(44412,0,10),(44250,0,11),(44020,0,12),(22316,1,1),(44391,1,2),(43980,1,3),(43019,1,4),(42904,1,5),(43951,1,6),(44283,1,7),(43925,1,8),(43864,1,9),(44687,1,10),(44315,1,11),(43947,1,12),(22186,2,2),(44008,2,3),(43220,2,4),(43269,2,5),(43974,2,6),(44320,2,7),(43907,2,8),(43832,2,9),(44550,2,10),(44262,2,11),(43970,2,12),(21991,3,3),(43945,3,4),(43957,3,5),(43937,3,6),(43959,3,7),(44005,3,8),(43987,3,9),(43995,3,10),(44003,3,11),(43939,3,12),(0xd0153,3,13),(0x278e9,3,43),(22735,4,4),(45525,4,5),(43919,4,6),(43394,4,7),(44039,4,8),(44154,4,9),(42788,4,10),(43320,4,11),(44012,4,12),(22779,5,5),(43950,5,6),(43399,5,7),(44152,5,8),(44179,5,9),(42841,5,10),(43355,5,11),(43967,5,12),(21985,6,6),(43944,6,7),(43971,6,8),(43943,6,9),(43974,6,10),(43994,6,11),(43977,6,12),(67059,6,31),(68832,6,49),(0x8a320,6,52),(0x48a34,6,63),(22159,7,7),(43718,7,8),(43679,7,9),(44390,7,10),(44284,7,11),(43928,7,12),(22142,8,8),(44248,8,9),(43997,8,10),(43743,8,11),(43958,8,12),(22096,9,9),(43898,9,10),(43778,9,11),(43921,9,12),(22430,10,10),(44360,10,11),(43972,10,12),(22167,11,11),(43984,11,12),(21970,12,12),(0x20756,12,43),(0x38c48c,12,47),(0x44f8e1,12,52),(3846,12,58),(0x26ab54,12,63),(0x44d4a,14,36),(0x1b608,14,54),(41328,20,45),(0x9e796,20,64),(0x370d2,21,64),(0xcc2c4,24,51),(0x4cb2d,24,64),(0x3d0c9,24,66),(15634,25,43),(1096,29,43),(91412,29,63),(0x837a4,31,51),(0x40bda,31,64),(0x6fb67,32,36),(0x4d242,32,56),(3071,32,64),(0x79a30,32,66),(86,33,56),(0x2f7c2,33,64),(0x58050,35,60),(0x28354,35,66),(81806,36,43),(0x25e7c5,36,47),(0x33971,36,51),(0x147099,36,56),(0xbb893,36,58),(0x6e0c7,36,63),(71648,36,64),(44308,37,43),(0x37db8,39,45),(10159,42,64),(23620,43,44),(11113,43,51),(19908,43,60),(27276,43,66),(0x9ee9f,44,52),(0x5f682,45,46),(0x65c4d,45,47),(0xaf614,45,59),(0x167a7e,47,47),(0x3fdd6,47,51),(0xc09c3,47,66),(0x15e209,50,52),(57176,50,54),(0x7dc2a,50,63),(0x101a5d,51,52),(0x67c87,51,62),(0x30d3b,51,65),(0x37978,52,52),(0xaaad3,52,53),(0x30f4f,52,56),(0x88dbb,52,61),(0x1b13e0,52,66),(28591,56,56),(0x22fd2,56,61),(0x5a89e,56,65),(0x3f9ba,59,66),(0x6692a,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(847,![3,-14,4,0,8,7,0,26,-40,-40,-15,26,0]),(1406,![21,26,19,0,-39,-40,0,16,-5,-6,28,16,0]),(0x219c1,![1,0,-1,0,-2,2,0,4,-4,4,0,-4,-3])]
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
theorem conclusion : AffineWireTree.Solves t5045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5045

namespace W113Vega13.C08.N5046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2457a,0x1210110101100,[.raw 2 0x1dd775f 24 0x1940193e193c64346433042801261e0f1e0e01c813013602]⟩,⟨2,13920,0x1010110101120,[.raw 2 0x1dd775f 10 0x140013c012706013602]⟩,⟨2,43295,0x1012110101100,[.raw 2 0x1dd775f 28 0x324219411940193719333231322f042801261416281401e117013602]⟩,⟨2,30793,0x2010111101100,[.raw 2 0x3dd575f 6 0x14002013c02]⟩,⟨2,4873,0x1012110100100,[.raw 2 0x1dd77df 33 0x32421941194001963b01af3801e137322f042801261416281402f7170136020304]⟩,⟨2,94489,0x201001011011,[.raw 2 0x3f7dd75 32 0x1360203044b421940643e193c7d384b373234042801261e1914100a0d01c819]⟩,⟨2,12077,0x101001010021,[.raw 2 0x377ddfd 10 0x136020140013c012706]⟩,⟨2,38544,0x1201000010011,[.raw 2 0x1f7fdf5 32 0x13c021e40193f373a19380f30052d022801260420021f161e0419041101821b]⟩,⟨2,23697,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x13202643e4b3d193932347d33022b04280326281e140f02ac15]⟩,⟨2,36109,0x102001010011,[.raw 2 0x37fddf5 28 0x13602324219411940193719333231322f042801261416281401e117]⟩,⟨2,1781,0x101020010011,[.raw 2 0x377fdf5 15 0x193919361934012b0126190b014002]⟩,⟨2,92952,0x1102001010011,[.raw 2 0x17fddf5 10 0x13202013d013b013306]⟩,⟨2,0x1ea06,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b01400132012f020308]⟩,⟨2,91699,0x100100111200,[.raw 2 0x37df57f 10 0x1300201400132012f06]⟩,⟨2,73505,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201400139013206]⟩,⟨2,41482,0x1011010001211,[.raw 2 0x1d77f75 23 0x140013c012f020308193819361934012b01263206190d]⟩,⟨2,14524,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,16919,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,95039,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020140013c012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5046.length) := [(2512,0,0),(4287,0,1),(4036,0,2),(3957,0,3),(3339,0,4),(3954,0,5),(4922,0,6),(5467,0,7),(4213,0,8),(3986,0,9),(5648,0,10),(4829,0,11),(4354,0,12),(2827,1,1),(5353,1,2),(4599,1,3),(1760,1,4),(4129,1,5),(4373,1,6),(4530,1,7),(4600,1,8),(4369,1,9),(4609,1,10),(3884,1,11),(3935,1,12),(2045,2,2),(4646,2,3),(2029,2,4),(5168,2,5),(4388,2,6),(4229,2,7),(5559,2,8),(5492,2,9),(4524,2,10),(2841,2,11),(3146,2,12),(2225,3,3),(3704,3,4),(4206,3,5),(4111,3,6),(4199,3,7),(4201,3,8),(4127,3,9),(4180,3,10),(4155,3,11),(4174,3,12),(0x36139,3,16),(58730,3,41),(0x78e11,3,56),(0xc2b56,3,60),(0x94306,3,62),(0x2fd45,3,66),(3292,4,4),(5283,4,5),(4687,4,6),(3824,4,7),(5262,4,8),(5589,4,9),(4073,4,10),(4556,4,11),(4901,4,12),(1644,5,5),(3886,5,6),(4197,5,7),(2712,5,8),(2535,5,9),(3812,5,10),(5597,5,11),(4990,5,12),(1931,6,6),(3909,6,7),(3909,6,8),(3864,6,9),(3888,6,10),(3863,6,11),(3906,6,12),(0x5b5c9,6,37),(0x2ff4d,6,46),(1611,7,7),(5292,7,8),(4971,7,9),(3927,7,10),(2852,7,11),(3625,7,12),(666,8,8),(1476,8,9),(4243,8,10),(6176,8,11),(4957,8,12),(616,9,9),(4246,9,10),(6615,9,11),(5026,9,12),(2145,9,43),(1984,10,10),(3237,10,11),(3654,10,12),(754,11,11),(3083,11,12),(1656,12,12),(0x2a9ac5,12,47),(0x1e3ef3,12,52),(0x27cf9,13,64),(19323,14,64),(2847,15,43),(0x49133,18,52),(7224,20,43),(0xa80b8,20,64),(23313,21,64),(26727,24,43),(80856,25,47),(0x66f0c,25,52),(0x24cb4,25,56),(0x5f679,25,64),(52626,25,66),(0x34c44,26,64),(70223,27,64),(5841,28,43),(0xb30f2,29,54),(8481,30,43),(0x6df5a,30,64),(0xc6b06,32,36),(18173,34,43),(0x7363dd,35,36),(84053,35,43),(0x1fcd62,35,61),(0x6fb7a1,36,36),(0x36223a,36,47),(0x4f102,36,51),(72187,36,58),(0x258b02,36,66),(1368,38,43),(0x5ad2a,39,51),(0xb56e7,39,56),(0x2477d3,39,61),(2099,40,43),(11704,40,52),(23555,40,66),(1513,41,43),(5514,43,57),(0x25989,47,50),(0xd2842,47,53),(0x87917,47,57),(0x8cec8,51,52),(0xebd51,51,59),(0x14f960,51,66),(0x6fef9,52,53),(0x79613,52,56),(0x3e508,52,57),(0x179a08,52,60),(0x40ce6,53,66),(0xec3df,54,56),(0x3e2dd,56,65),(0x3adae,59,61),(0x10f495,61,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(237,![10,9,-20,0,-9,11,0,-24,40,37,17,-37,-13]),(432,![10,-32,-17,0,26,-26,0,3,2,-5,40,3,0]),(0x1a2a6,![1,-1,0,0,-1,1,0,-3,4,4,-2,-3,0]),(211,![13,-8,-1,0,-12,12,0,-31,39,40,-17,-31,2]),(620,![40,28,24,0,-35,-14,0,7,-7,-7,11,-15,-10]),(417,![1,-3,-36,0,-5,33,0,-3,33,38,-5,-40,-31]),(657,![40,39,-7,0,-35,-27,0,28,10,-25,40,-8,-35]),(357,![19,20,28,0,-13,8,0,19,-40,26,-20,-38,18])]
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
theorem conclusion : AffineWireTree.Solves t5046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5046

namespace W113Vega13.C08.N5049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,19990,0x101000010021,[.raw 2 0x377fdfd 12 0x14002013b01340133020608]⟩,⟨2,17774,0x1101000010021,[.raw 2 0x177fdfd 8 0x13c020127020604]⟩,⟨2,22755,0x102000010011,[.raw 2 0x37ffdf5 12 0x14002013b01330131020608]⟩,⟨2,20257,0x102001010011,[.raw 2 0x37fddf5 10 0x13602013b0133013106]⟩,⟨2,0x1d52c,0x1102001010011,[.raw 2 0x17fddf5 10 0x13202013d013b013306]⟩,⟨2,52831,0x1010110121100,[.raw 2 0x1dd775f 15 0x193b19341933012b0126190b013602]⟩,⟨2,4046,0x1210110101100,[.raw 2 0x1dd775f 22 0x193e64346433042801261e0f1e0e320c01c811013602]⟩,⟨2,42603,0x110101011002,[.raw 2 0x35ddd7f 42 0x14202060404a64002c53f01e13706eb341a2b062a04a623281901aa1601b4155a12281101f00e0bf51b]⟩,⟨2,3525,0x110200011001,[.raw 2 0x35ffd7d 25 0x1420205410a3705360a34021d021902150214021114061415]⟩,⟨2,0x29424,0x110201011001,[.raw 2 0x35fdd7d 35 0x142020604464150400a3c0a380187376e34012b0c1d161912152a140613121102841b]⟩,⟨2,15635,0x1010110101120,[.raw 2 0x1dd775f 10 0x13b0134013306013602]⟩,⟨2,34607,0x1010111101120,[.raw 2 0x1dd575f 12 0x13b01340133020608014002]⟩,⟨2,42924,0x1210111100100,[.raw 2 0x1dd57df 29 0x7d384b340328072602de2464230a201e19500e640601fa150140020304]⟩,⟨2,0x239db,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,74220,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,44830,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,21346,0x1010110100120,[.raw 2 0x1dd77df 12 0x13b01380134060136020304]⟩,⟨2,0x1db63,0x210010000111,[.raw 2 0x3df7fd5 8 0x13e02012c020c04]⟩,⟨2,14582,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13e020c04012c02]⟩,⟨2,11390,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5049.length) := [(12861,0,0),(26225,0,1),(26205,0,2),(25764,0,3),(25563,0,4),(25671,0,5),(25775,0,6),(25930,0,7),(25724,0,8),(25686,0,9),(25910,0,10),(25773,0,11),(25762,0,12),(12844,1,1),(25731,1,2),(25793,1,3),(26125,1,4),(25635,1,5),(25734,1,6),(26025,1,7),(25712,1,8),(25703,1,9),(25922,1,10),(25747,1,11),(25767,1,12),(0x145050,1,66),(12785,2,2),(25733,2,3),(26067,2,4),(25894,2,5),(25734,2,6),(25457,2,7),(26035,2,8),(26101,2,9),(25755,2,10),(25570,2,11),(25769,2,12),(12954,3,3),(25803,3,4),(25869,3,5),(25874,3,6),(25889,3,7),(25907,3,8),(25898,3,9),(25916,3,10),(25938,3,11),(25899,3,12),(0x9433c,3,15),(0xe1b25,3,20),(13542,3,38),(11221,3,40),(0xf45f4,3,60),(12862,4,4),(26175,4,5),(25832,4,6),(25115,4,7),(26159,4,8),(26116,4,9),(25452,4,10),(25599,4,11),(25791,4,12),(13019,5,5),(25891,5,6),(25874,5,7),(25591,5,8),(25606,5,9),(25566,5,10),(26113,5,11),(25899,5,12),(12966,6,6),(25878,6,7),(25920,6,8),(25887,6,9),(25879,6,10),(25946,6,11),(25898,6,12),(0x99985,6,16),(0x1bb5b2,6,29),(0x889f8,6,32),(0x14fa66,6,35),(29928,6,41),(12703,7,7),(26735,7,8),(26730,7,9),(26324,7,10),(25295,7,11),(25852,7,12),(12557,8,8),(25074,8,9),(25891,8,10),(26479,8,11),(25890,8,12),(12547,9,9),(25848,9,10),(26468,9,11),(25902,9,12),(13146,10,10),(25921,10,11),(25896,10,12),(94243,10,52),(12777,11,11),(25919,11,12),(12937,12,12),(0xee1b6,12,13),(0x38e20,12,25),(0xb3efd,12,35),(0xe34ae,12,65),(0x264bb,15,52),(0x40704,18,52),(0x6b6fc,20,51),(0x2d669,20,61),(0x3f7a5,21,36),(0x2255e,22,36),(0x2f96f,23,32),(163,24,35),(61251,24,51),(0x4fe3f,24,52),(0x408b1,24,56),(0x23df1,24,64),(0x663b7,25,52),(10746,26,66),(18367,32,40),(0x246f3,32,45),(0x65bfe,32,51),(0x88dd9,32,52),(0x7a8a2,32,54),(0x22c63,32,56),(0x386e1,32,61),(0x465d6,33,36),(0x2d5cd,33,66),(0x4c9fc,35,36),(80668,35,43),(0x18fe7e,35,47),(0xf6a0c,35,52),(0x6903a,35,65),(0xee736,36,39),(23740,36,43),(0x60544,36,47),(0xe3b4b,36,56),(0x13da38,36,64),(5793,37,43),(451,38,43),(13370,38,64),(0x5b883,39,63),(5506,40,43),(3584,40,47),(4374,40,59),(4425,43,56),(0x81251,50,64),(0x244b8,52,59),(0x3d7e8,52,60),(0xe9373,54,64),(0x58a13,58,62),(0x57330,58,66),(0x1a7672,59,61),(0x1e40a,59,63),(0x7a721,60,66),(0x5dcff,62,65),(0x5fe9f,64,66),(35848,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(626,![3,4,-15,0,-19,12,0,-39,40,40,5,-27,0]),(2168,![13,16,-7,0,-31,-29,0,34,6,6,40,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t5049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5049

namespace W113Vega13.C08.N5050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,40738,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,50203,0x1010110120100,[.raw 2 0x1dd77df 17 0x193b19381934012b0126190b0136020304]⟩,⟨2,20022,0x110100010021,[.raw 2 0x35dfdfd 14 0x140013b01330224080142020304]⟩,⟨2,39259,0x110100010201,[.raw 2 0x35dfdfd 39 0x1c83c02ac381937643302932f4b2d152b102602de245021321f0a1d03900c04d81b0142020304]⟩,⟨2,0x28517,0x101001010021,[.raw 2 0x377ddfd 10 0x13602013b0134013306]⟩,⟨2,0x1e00a,0x102001010011,[.raw 2 0x37fddf5 10 0x13602013b0133013106]⟩,⟨2,8450,0x12110101100,[.raw 2 0x3dd775f 10 0x13d013b013306013202]⟩,⟨2,9132,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,13619,0x200100110100,[.raw 2 0x3fdf5df 23 0x1942194019381930012b01263224320f0135020c020306]⟩,⟨2,82066,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,33359,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x29fba,0x110100000112,[.raw 2 0x35dffd7 19 0x1330132012f0224081942012b012832031909]⟩,⟨2,56623,0x1001011110002,[.raw 2 0x1f755ff 19 0x1942012b0128190701330132012f022402030a]⟩,⟨2,7621,0x1001011111002,[.raw 2 0x1f7557f 19 0x1942012b01283203190901330132012f022408]⟩,⟨2,0x1c423,0x100100110200,[.raw 2 0x37df5ff 25 0x1942194019381930012b01263224320f012f020c0206020308]⟩,⟨2,19807,0x1011011001211,[.raw 2 0x1d75f75 25 0x12f020c02060203081942194019381930012b01263224320f]⟩,⟨2,43362,0x1001011211001,[.raw 2 0x1f75d7d 17 0x1942012b01283203190901380134012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5050.length) := [(1719,0,0),(3069,0,1),(2890,0,2),(3078,0,3),(3417,0,4),(3341,0,5),(3226,0,6),(3008,0,7),(3075,0,8),(3051,0,9),(3071,0,10),(3176,0,11),(3050,0,12),(1615,1,1),(3209,1,2),(3157,1,3),(3012,1,4),(3128,1,5),(3161,1,6),(3241,1,7),(3106,1,8),(3224,1,9),(3176,1,10),(3229,1,11),(3193,1,12),(1637,2,2),(3259,2,3),(2871,2,4),(3205,2,5),(3201,2,6),(3356,2,7),(3157,2,8),(3185,2,9),(3211,2,10),(3264,2,11),(3270,2,12),(1605,3,3),(3118,3,4),(3184,3,5),(3141,3,6),(3215,3,7),(3171,3,8),(3174,3,9),(3160,3,10),(3139,3,11),(3203,3,12),(0x1fa29,3,15),(0x2ae65,3,58),(1635,4,4),(3042,4,5),(3236,4,6),(3115,4,7),(3261,4,8),(3071,4,9),(3394,4,10),(3375,4,11),(3075,4,12),(1180,5,5),(3106,5,6),(3405,5,7),(3303,5,8),(3317,5,9),(3816,5,10),(3407,5,11),(3187,5,12),(1549,6,6),(3144,6,7),(3098,6,8),(3131,6,9),(3120,6,10),(3133,6,11),(3120,6,12),(65508,6,29),(0x1393a1,6,32),(45652,6,45),(0x2aa5e8,6,47),(0x12e411,6,64),(1406,7,7),(3463,7,8),(3485,7,9),(3011,7,10),(2678,7,11),(3202,7,12),(1406,8,8),(2782,8,9),(2923,8,10),(3461,8,11),(3172,8,12),(1416,9,9),(2923,9,10),(3453,9,11),(3200,9,12),(1222,10,10),(2935,10,11),(3147,10,12),(3815,10,43),(1274,11,11),(3150,11,12),(1602,12,12),(0x5a44e,12,14),(0x76e1e,12,22),(0x935e0,12,27),(0x59abc,12,33),(0x6f208,12,56),(0xcb3d5,14,36),(0x5f227,17,36),(10194,20,55),(25571,20,61),(0x270ca,20,63),(6128,24,43),(40311,24,51),(0xb33ae,24,56),(7827,25,43),(72703,29,45),(0x79208,31,47),(0x25e29,32,36),(14677,32,40),(11666,32,43),(0x63479,32,45),(22126,32,51),(0x2451f,32,53),(0xd4a48,32,56),(0x603f2,33,51),(23169,35,43),(26408,36,38),(0x1b463,36,43),(0x10f93e,36,45),(13173,36,47),(0x197db6,36,51),(0x751ee,36,56),(0x4af25,36,60),(0x11bbe5,36,64),(0x235726,36,65),(716,38,43),(47424,38,64),(32534,39,43),(2917,40,43),(10697,40,52),(2058,43,56),(85105,43,60),(32671,43,64),(0x5da85,45,47),(0x39528,45,59),(0xa1645,47,47),(0x201736,47,56),(0x59f3f,49,59),(0x63f42,50,60),(0xa0b15,50,65),(0x137494,51,52),(0x3b786,51,59),(0xc26ea,51,60),(0xd4ca3,51,65),(76678,52,52),(0x8c74c,52,56),(0x66173,54,60),(0xb4e3a,54,64),(0x52184,56,59),(0xaaa96,56,60),(24561,57,66),(0x60953,59,61),(0x57e4e,60,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14801,![0,0,1,0,0,-1,0,-3,4,4,2,-4,0]),(521,![3,4,7,0,-1,-11,3,-34,40,40,19,-39,0]),(42847,![0,4,3,0,-1,-3,1,-3,0,0,-4,3,0]),(1686,![9,-1,-2,0,-10,-40,0,16,3,3,34,21,0])]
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
theorem conclusion : AffineWireTree.Solves t5050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5050

namespace W113Vega13.C08.N5051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x3361bfeb33db8681a1d3b456,0x101000010021,[.raw 2 0x377fdfd 10 0x140020127020c020606]⟩,⟨2,0x83b3fc17378d96410baaf4e,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x2122a2bddf30407690b76632,0x1101000010021,[.raw 2 0x177fdfd 8 0x13c020127020604]⟩,⟨2,0x4446eb041f655aeb305f9950,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x210751671c03ef550fc6e4aa,0x102001010011,[.raw 2 0x37fddf5 28 0x136024b4119371933322f0128042664240a1f28140a0e3206019617]⟩,⟨2,0x4310409c8cd8e2bfacfeb714,0x201000010011,[.raw 2 0x3f7fdf5 23 0x14002193a19386434042801261e201e0e320c32067d13]⟩,⟨2,0x5ebfcdd8cc8cb92a975e5c56,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x6e6e1be2b54ecf458895d90,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0xb6d9b41c9224f18210856e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x3f1394836202ffa435e1f8cc,0x1001010111002,[.raw 2 0x1f7757f 16 0x14102070401330132012f022402060a]⟩,⟨2,0x627484097072f949f523318,0x201010010011,[.raw 2 0x3f77df5 12 0x1400207040133020c020606]⟩,⟨2,0x16ef3ac1ba8601f34b237fc0,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02013002]⟩,⟨2,0x3f75e010d74991698671078,0x1001010211001,[.raw 2 0x1f77d7d 14 0x141020704013801320127020608]⟩,⟨2,0x130a4b160e74abd8cfc192b0,0x1001010210011,[.raw 2 0x1f77df5 21 0x1940012b012914190a180a160a104b0f0133020604]⟩,⟨2,0x11b49aeb6c4f14d308fadf3c,0x1010210011,[.raw 2 0x3f77df5 27 0x3240193f1939012b012832270a200a1a1e1964130133020c020606]⟩,⟨2,0xacb42879e22f23971898d40,0x1011210011,[.raw 2 0x3f75df5 33 0x193d193601fa2f01e12c0b2b0126781e0a1d0a1c0a1a01e61904bf170133020c04]⟩,⟨2,0x2d6d487a1026df76219465a,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,0x31092b290babdbc3fecdcf6,0x12111101100,[.raw 2 0x3dd575f 10 0x13d020a020606013c02]⟩,⟨2,0xec91ba6674b0fb12fc86784,0x1001210100100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0x8fae1a17d88923e35b94af0,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1b79dba64bd437c8b0e8cdf2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19cdf941bd36f8d1bea877ea,0x110100000112,[.raw 2 0x35dffd7 16 0x1330132012f02240801410207020606]⟩,⟨2,0x2479c3f943814bdc149c570,0x1211010000011,[.raw 2 0x1d77ff5 10 0x139020c040130020604]⟩,⟨2,0x24da768f5278f6ea563a073e,0x110010000112,[.raw 2 0x35f7fd7 27 0x13e020f41052d0f240121011d0217011503140112011119061417]⟩,⟨2,0x38192de52584bc20799928ca,0x110011000112,[.raw 2 0x35f5fd7 19 0x13e0206042841142d012b282412140a12410d]⟩,⟨2,0x5ec4d17859ae3578e820db2,0x1110010000112,[.raw 2 0x15f7fd7 23 0x13e020c040f410a3d0a240220021f041d021914060f11]⟩,⟨2,0xca62fb4e82e4202424f3d3a,0x2111101100,[.raw 2 0x3fd575f 10 0x13d020604013c020a04]⟩,⟨2,0x69a39c707255f4d6a8ea15e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xabd6877f0aaa3fb2f3613ea,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xcb09487235344b077ab77b2,0x1000210101110,[.raw 2 0x1ff7757 8 0x13402012d020a04]⟩,⟨2,0x10f237fed30f89d69276430,0x1000111201110,[.raw 2 0x1fd5f57 40 0x13402060402ac4101fa4002ac3904a63802932e152b0a29152603f4230a20641c0a19641608b31b]⟩,⟨2,0x594826b4aeae80c113827c4,0x1011010200011,[.raw 2 0x1d77ff5 16 0x141013b0138013501340a0130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5051.length) := [(0x462f2721a321bcc5f60cc514,3,40),(0xad5692f9854fd73a09f6966,6,40),(0x30aeefd253caabfb0f0f256e,6,41),(0xd8d21ea5f84c57e3c71caf4,13,14),(0x725e24a08ac952ab55b6b8bc,14,14),(0xc672544b7986d3f7421ce45e,16,52),(0xc2f17aa080a6513e7ebadec,16,58),(0x196b447fdb064d77497edfdc,16,62),(0x3dc9ee3bd80325bffa52e1de,17,60),(0x60a709308c1b567d2d0856bc,18,32),(0x227578d840f160f0a1829f84,18,54),(0x2be3f72f3dcc2ea739de4f0,18,64),(0x31d59ff6d30530f00b2ed55e,20,47),(0x29d69b26e8e896aba1c0a702,20,61),(0x43d92d04696de443972da62e,20,63),(0xab855d84b10ca30bd7208788,21,47),(0x6f3afc3fde3c478ededed22a,22,52),(0xdc780de8c9cbb41432b3ae8,23,24),(0x430143b3f8c022d3b18703c4,23,61),(0x2688b169cd2be26ff127be5e,24,65),(0x28ea8c354d3ff688d0fe90,25,29),(0x396d6fb53c1801fca64503c,25,32),(0x6faeb5355b76435b6ddd2886,25,61),(0x8cc62c225204f72950baf02c,26,36),(0x1598911166601978e7aa24500,26,65),(0x81a713e9a65421d04007fe7e,27,47),(0x13c4117025bd0fee0982b0e8,28,52),(0x47561b63bc9f56af99c890c0,29,29),(0x774797d6ebe04b195e307a66,29,55),(0x8af3046732a7a7ab5fb86d4,29,65),(0x1098641485286698b1d364714,30,51),(0xf39df83e308f73636eef64,31,43),(0x489fa7f1d5f9335666d7bb8,32,40),(0x789036a66e46f9bf58b2c00,32,42),(0x6d6c8105537764c068ddb16c,33,52),(0x49730b4ecf949d973db7a092,36,38),(0x2894a5500f07a71b68040a8,36,41),(0x5801fd301bec08fa749893f4,36,42),(0x3e26f8ee3a7c849551695078,36,43),(0x3af3c1276c1da4c75c8ef396,38,56),(0x261f3e947f87dd35cfb002f,38,62),(0x2e18a7817342c71fa7615842,38,65),(0x14ad4c466ce4bc6d45b4384,40,43),(0xb7c4911d315c56a2e606377,40,47),(0x1ba12497fc1d363dadae3752,40,52),(0x7e3911e8173ee8a908a7741,40,54),(0x28d4b43e6fdd6f9927dec174,40,59),(0x3cb0de73c9027616d3d6fe91,41,65),(0x4feea4369ac441ee3d5794b,42,47),(0x1c987dedda93c8083f97a4de,42,52),(0x5ae3a407adfe2ade2e78ff5,42,59),(0x1e6d2b021952c101f5dc001e,42,64),(0xc9c5e6b4a29b566935dd5,43,45),(0x3dac710329097405ed546d87,43,51),(0x3fdd7366c9beee5f18a74f5,43,54),(0x1c5422c8b8d22aaaaaab436e,43,60),(0x116fbefb368c2a07c106b9e5,43,64),(0x6bbc5ed491b16570a59ba36,60,60),(0x4de20a3160ee1f7c6b8ce01c,62,62),(0x564605c91da591ee52b51188,63,63)]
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
theorem conclusion : AffineWireTree.Solves t5051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5051

namespace W113Vega13.C08.N5052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3566df9012b5e65ccf6568,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x164b8afbdb4c5220bfbd0,0x100100210100,[.raw 2 0x37dfddf 27 0x193819361934012b0126190b013e0135012f02240223020c02030e]⟩,⟨2,0x59434396359343dab577c,0x100100211100,[.raw 2 0x37dfd5f 16 0x13002013e0135012f02240223020c0c]⟩,⟨2,0x19a8b14fb344a2be9b2154,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xe38655d0a1d4ac6288160,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b013e013a012f020c08]⟩,⟨2,0x3952c34b10a4910ab1a518,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x50b1fe1b7e553d7d805fc,0x1002100110100,[.raw 2 0x1fdf5df 21 0x193e193819341932192f012b0126190f0135020304]⟩,⟨2,0x4fbb7fc943bfd34ef3c2c,0x102001010011,[.raw 2 0x37fddf5 37 0x136027d3e01af3301af3101fa2f042b07280c26019624141f1e1614156e1402de0c058a1b]⟩,⟨2,0x37f224ff6d288ef6070620,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1642894daf0790b375c798,0x1101000010012,[.raw 2 0x177fdf7 17 0x13c0219341933192f012b01286406190d]⟩,⟨2,0x685d33b377acb8cdd62fc,0x1001210111000,[.raw 2 0x1f7757f 23 0x193e19391934012b0126190b01330132012f022402060a]⟩,⟨2,0x20b06826cd3b21eec19314,0x1002101111000,[.raw 2 0x1fdd57f 24 0x13e02693919383730372f01260a210a1b141a200e01b913]⟩,⟨2,0x189410414116b909e397e4,0x1001101211000,[.raw 2 0x1f5dd7f 28 0x13e02323a4b397d38072b022a6423281e1e1a14191e10140e01e117]⟩,⟨2,0x993ba712f76671564f5d8,0x1100110200,[.raw 2 0x3f5f5ff 21 0x193e193819361934192f012b0126190f013a020c04]⟩,⟨2,0x39f76ce33e5055332df94,0x1012110100100,[.raw 2 0x1dd77df 41 0x643e01c83b03903803903702932f052b08280c2601c82428150182140a0e02de0c07841b0136020304]⟩,⟨2,0x15ffea576e60a594bd9b64,0x110011001112,[.raw 2 0x35f5f57 38 0x13a0206873e02933c01e13901e13801e13732343233252b0f2a022802de244616281406b91b]⟩,⟨2,0x1fcd46a375d039cc1ebf68,0x1110011001211,[.raw 2 0x15f5f75 21 0x13a020c04193e193819361934192f012b0126190f]⟩,⟨2,0x21b5a2bdec29c5419870c0,0x110210000111,[.raw 2 0x35f7fd5 31 0x53c0539143805370f34052f012b0a1f021d041b02180410060d281b013e02]⟩,⟨2,0x2c5c556e803828baa239f0,0x101201010001,[.raw 2 0x377ddfd 10 0x12d02013b0134013306]⟩,⟨2,0x456397c67fa4562efa85c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x406efe5431938d1192a094,0x1001010210011,[.raw 2 0x1f77df5 32 0x1963c0196390c2b072902ac22461a01f0193c183c143c10079d150133020604]⟩,⟨2,0xecd30d52d4c3a7e26edc8,0x1021011010011,[.raw 2 0x1f75df5 6 0x13b02013302]⟩,⟨2,0x3fab15936771b6bdf9a0c,0x1011010200011,[.raw 2 0x1d77ff5 18 0x13e0139012f02240223020c0c0130020604]⟩,⟨2,0x21244b967973cffec47d8,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13e0135012f02240223020c0c013002]⟩,⟨2,0x5f88b121ef20d2d6c2848,0x110100200100,[.raw 2 0x35dffdf 29 0x13802323e01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x16eb4f87f71363e2dddea0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0xc9e06c0a1008349720a58,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193719333232012b012832233206320f]⟩,⟨2,0xbe823d4b4fabf9e3110c4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5052.length) := [(0x88468a2a9d68d96b1a1ac,6,42),(0x455114badc94eb94a8ab90,13,14),(0x50880b99a81df971bb00e0,13,57),(0xe996ddc83033af838c4c0,14,14),(0x24b03c24d0405d6b238aac,14,57),(0x20fa7a761b43d005a00a60,14,60),(0x30b8e022e508f48afb1ae,15,43),(0xe8eb156a46b63cbe58574,15,51),(0x1fa2c3c9be41bbb14c25a4,15,52),(0x1de258119799765ae3662c,15,60),(0x3790f6cdae7fa08bb8b6b8,16,16),(0xb93b386e9b6512066fba8,16,43),(0x2b68181c725b0e7c69f1fc,16,52),(0xe9b8e631b22036eaa1424,16,60),(0x6de9b99d7d8045461e446,17,43),(0x44a710cb0bc5e09808e050,17,62),(0xcafe99bae9de5659075a8,20,22),(0x8b83b29e94aa78938ba244,21,47),(0x958ecffac0d62f26cc174,21,61),(0x1065fe5fe708d5fc539d00,22,24),(0x899f7b9ce9e661ca65cf8c,22,52),(0x10aab89951a8857a2fadd0,25,29),(0x57f72eeb5de5ff383af680,25,61),(0x35e85905df726c79a6ea0,26,43),(0x102b76169e5f8a1cabf45c,26,52),(0x68b37a92d6f29a71b55e6,28,43),(0x2c7de674b2bb79c98d7a50,28,62),(0x37bb0a76098cf385200e7c,29,54),(0x1c7224b7972d22b8c05cd8,30,31),(0xea873e1f910ec23dff9fb4,30,56),(0x10aab89951a8857a2fadd0,31,31),(0x4454c635dbbdee363cd66c,31,58),(0x8ae91c617501df33fc78,32,40),(0x1346f8eef03b31b7a83ee,32,43),(0x872bb6d6575e444a2f63e8,32,45),(0x6c46dc3a3727c9616469c,33,54),(0xe518de5c82dc90269a688,33,57),(0x3212dde7ad875a9280076,35,43),(0x8e11213d45f3f3a21f40,36,38),(0x39e4c5a48b1cb3b55cdc,36,40),(0x1a8f49ff4621c5e57ab128,36,41),(0x41b3708140938da4dcfcc,36,42),(0x53f8ee1e2156f61991b,38,43),(0x2de43a8c19ca2a17227402,38,51),(0x186f116aba5f18f222f10,38,56),(0x3381c8f6a9d163e9c7c76,38,57),(0x28e787328f0499121e04b6,38,62),(0x195f36e4c4ebe889872c3,40,43),(0x11d29cd98915fa10ed17f6,40,47),(0x8aea6aadb5db021379106,40,52),(0x11f961686dfecd73fcb930,40,58),(0xc9b31e2b01f79b2641fe2,40,59),(0xf0c8f07d7ca63cece833,41,43),(0x9c945deb5fc0482bc8344,41,47),(0xc167e1f41961d5d293076,41,51),(0x80c0d35b0d4809731b372,41,52),(0x257beb377a70711bd6ca32,41,62),(0x7c1e58d10a411352cd28,42,43),(0x1294716df85705733f34f2,42,47),(0xabcfe5ca8c43c2daa96d4,42,52),(0x10b1ee306cac6f19e7847a,42,54),(0x2213feeedd61b3662fb1c,42,62),(0x9a0362c38e204ae311d8c,43,48),(0x1f1347f653f9c86d54ccef,43,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5052

namespace W113Vega13.C08.N5054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,31181,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x312c6,0x1010110101120,[.raw 2 0x1dd775f 10 0x13b0134013306013602]⟩,⟨2,54378,0x201001010011,[.raw 2 0x3f7ddf5 36 0x1360203a93d03a93303a931042a11280426281f2816281202fc1001fa0f06d20c0fd019]⟩,⟨2,11565,0x201001011011,[.raw 2 0x3f7dd75 34 0x13602030401963d01c83801af370429012832240a1946103c0f140d02ac0c03f417]⟩,⟨2,0x39040,0x102001010011,[.raw 2 0x37fddf5 10 0x13602013b0133013106]⟩,⟨2,15388,0x101001010021,[.raw 2 0x377ddfd 10 0x13602013b0134013306]⟩,⟨2,4258,0x101001011021,[.raw 2 0x377dd7d 12 0x136020304013b0138013406]⟩,⟨2,39648,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,35397,0x1012110100100,[.raw 2 0x1dd77df 12 0x13b01370133060136020304]⟩,⟨2,78625,0x1210110100100,[.raw 2 0x1dd77df 34 0x1963d01c83801af370429012832240a1946103c0f140d02ac0c03f4170136020304]⟩,⟨2,16415,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,36015,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,85539,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0132012f020c08]⟩,⟨2,7864,0x11010001211,[.raw 2 0x3d77f75 29 0x12f020304193d1938323732346432012b0126322428200a19320c6417]⟩,⟨2,12313,0x100101110200,[.raw 2 0x37dd5ff 31 0x193d193832374b3632341932012b0126322428200a196417012f020c020306]⟩,⟨2,34455,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x18e78,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5054.length) := [(10624,0,0),(21094,0,1),(21209,0,2),(20847,0,3),(22124,0,4),(20692,0,5),(20854,0,6),(21426,0,7),(20207,0,8),(20526,0,9),(20334,0,10),(21407,0,11),(20813,0,12),(10234,1,1),(21181,1,2),(21043,1,3),(22142,1,4),(21132,1,5),(21064,1,6),(21170,1,7),(20789,1,8),(21210,1,9),(20704,1,10),(21141,1,11),(21067,1,12),(10486,2,2),(21196,2,3),(21168,2,4),(21059,2,5),(21165,2,6),(21362,2,7),(21121,2,8),(21008,2,9),(21364,2,10),(21357,2,11),(21233,2,12),(10634,3,3),(21010,3,4),(21267,3,5),(21259,3,6),(21284,3,7),(21269,3,8),(21276,3,9),(21288,3,10),(21237,3,11),(21251,3,12),(45468,3,22),(0xa5c67,3,39),(0x9981d,3,57),(0x11154f,3,58),(0x15f96c,3,59),(0xf6924,3,61),(10216,4,4),(20997,4,5),(21062,4,6),(20520,4,7),(21503,4,8),(21124,4,9),(21341,4,10),(20718,4,11),(20955,4,12),(10520,5,5),(21218,5,6),(21795,5,7),(20926,5,8),(20811,5,9),(21377,5,10),(21698,5,11),(21248,5,12),(0x1e4bea,5,52),(10603,6,6),(21422,6,7),(21133,6,8),(21130,6,9),(21290,6,10),(21345,6,11),(21281,6,12),(0xf7608,6,59),(10092,7,7),(22213,7,8),(22222,7,9),(21461,7,10),(20298,7,11),(21323,7,12),(10223,8,8),(20573,8,9),(21022,8,10),(22001,8,11),(21288,8,12),(10170,9,9),(21377,9,10),(22068,9,11),(21261,9,12),(10467,10,10),(21347,10,11),(21334,10,12),(53899,10,43),(10206,11,11),(21259,11,12),(10622,12,12),(0x1132e4,12,24),(0x6b270,12,25),(0x63a14,12,26),(0x242623,12,47),(0x38ea5,12,50),(0x5790bf,12,52),(90257,12,54),(0x1f94e,15,52),(0x5616c,18,52),(17970,20,43),(0x16fed9,20,60),(0x2fa5f,22,52),(28464,23,32),(6657,23,60),(22283,24,25),(0x2cfaf,24,35),(18715,24,43),(0x6ae05,24,60),(0x1874f,25,25),(66800,25,32),(4182,25,43),(14739,28,60),(0x468cf,29,60),(14885,30,60),(18158,32,43),(0x546d1,32,49),(0x3eaf5,32,51),(49287,32,52),(0xbfa52,32,61),(0x232b1,33,51),(42067,35,43),(0xadcd8,35,45),(0x1556af,35,49),(0x24e456,35,52),(0x31541a,35,61),(0x1ee4a,36,43),(0x31c3dc,36,47),(0x383d96,36,50),(0x4571f6,36,51),(0x21b889,36,52),(0x1cd770,36,54),(0x1d876,36,56),(0x3ccadd,36,60),(0x17f749,36,61),(1176,38,43),(15540,39,43),(4342,40,43),(5818,40,52),(46635,40,60),(54780,44,60),(0x1c2e13,47,47),(67846,49,59),(24466,50,50),(0xc5dad,50,59),(0x134272,50,61),(0x152cf1,51,59),(0x8cb72,52,56),(0x8cd55,52,60),(0x100847,52,61),(0x48c05,54,56),(69158,54,61),(0x1b54cb,59,61),(0xc9d55,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(601,![27,9,3,0,-19,15,5,-40,34,31,9,-33,0]),(239,![38,40,-23,0,-32,-19,-5,13,4,-36,36,14,0])]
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
theorem conclusion : AffineWireTree.Solves t5054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5054

namespace W113Vega13.C08.N5057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x80ee50f5f13718a3c52c,0x102001010011,[.raw 2 0x37fddf5 32 0x1360201e13e193c193301fa31322f01280926501f50160a14640c3203048d19]⟩,⟨2,0x18bcb582131fcf06e1d6,0x201001011011,[.raw 2 0x3f7dd75 31 0x1360203044b3f64383237022803266424141914100a0f0a0e01960c01c817]⟩,⟨2,0x2154cf03b768667f12fe,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xa91cce06e6b6c322092e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x1238c702f53b8d7b5a7a,0x1200100110100,[.raw 2 0x1fdf5df 17 0x193819341932012b0126190b0135020304]⟩,⟨2,0x12cfaa4a73fff4682cb8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x1525ff1c8c6f31b564ee,0x1012110100100,[.raw 2 0x1dd77df 39 0x3c23e02ac3c01963804d83701962f0b2b052a0628052601aa143c0f01b40e0aad190136020304]⟩,⟨2,0x1cd5e0b706872aea0d2,0x210110101100,[.raw 2 0x3dd775f 26 0x643f193c1939193464331930042801261e1e1e1801e115013202]⟩,⟨2,0x2e0bc725b80da0fd0110,0x1010110100120,[.raw 2 0x1dd77df 12 0x13b01380134060136020304]⟩,⟨2,0x492a01b6af7d76f79968,0x1010110101120,[.raw 2 0x1dd775f 8 0x134020a04013602]⟩,⟨2,0x4a1315b483cc5b7e6148,0x1001210100100,[.raw 2 0x1f777df 10 0x13702012e0224020306]⟩,⟨2,0xa65347521e2012b4968,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c02013f020c04]⟩,⟨2,0x261b0771e164cb8cd1bc,0x100100110200,[.raw 2 0x37df5ff 23 0x193819361934012b0126190b013c0132012f020c02030a]⟩,⟨2,0xd68c637d9145ef43f98,0x100101110200,[.raw 2 0x37dd5ff 23 0x193c1938193619341932012b0126190f012f020c020306]⟩,⟨2,0x263e0649ebe800763364,0x100101111200,[.raw 2 0x37dd57f 12 0x13c0132013006012f020c04]⟩,⟨2,0xcf4b5d20c7f4770f766c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13f02012c020c04]⟩,⟨2,0xb967b0460a0a79b1954,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x6b440f73bc09113cbdc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1786ef0077b9dfcf9448,0x100101111002,[.raw 2 0x37dd57f 21 0x193c1936193419331932012b0128190f012f020c04]⟩,⟨2,0x1578e915e91fdc00b424,0x1001010210011,[.raw 2 0x1f77df5 36 0x323e0f3d73390a380a370a32052b2a1a601914180e1302122e1002d91b013c0133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5057.length) := [(0x397b1cd64d67770da4ac,3,16),(0xe2b0c424c94f74e588f0,3,33),(0x59c2a094a06b68c5e3d6,3,40),(0x384fa9f332991762644,3,41),(0x10908b59f9db7abc690ea,6,55),(0x1e59bf364ee0e5fb0a810,12,24),(0x10157ab71b2458d28edc,12,40),(0x8e0c42690f66db177cd4,17,60),(0x1be451adc564bcf9d36c8,18,50),(0x3987278c1d0c0ee9fd26,18,54),(0x1010b19ab1a26456ea65c,18,56),(0x1a51dda04fad0a0b10c4c,18,61),(0x91714d1495fe25c50bac,20,36),(0x13cc6fda0d39e4bbf81e0,20,60),(0x2a1f0e3454c2a6884e80,21,61),(0x91b9416e21e988868e5c,21,62),(0xf239f9ad0b69844bd6c,22,36),(0x1c331773ed8d898285230,22,52),(0x155fb60b573edf739d32c,23,47),(0x1588a900563c6833c925a,23,52),(0x340a33375c8532956bd8,23,56),(0x3af88690c6ac9baeb5f88,24,35),(0x4bd112ea6fcae50d1896,24,52),(0x10826db4542e105432802,24,60),(0x6cb4ba9d35e3dda51a98,25,32),(0x900da870d3b94e1745e,25,43),(0xd1eb52d5bf96d5783392,25,52),(0x3c3d3ee9d54990c96624,25,54),(0xb0f3d0e5373f23bfec18,26,36),(0xc017708007f5bc04a984,27,36),(0x204d595c7399aa497444,28,36),(0x20cdad35bb197f7c12fec,28,60),(0x441fd3db42b04389eede,29,54),(0x4a0a8a7a09a4cb1c750,29,60),(0x2a01202c54bdc992f3b20,30,36),(0x269905b144921dfbe54,30,43),(0x2430c08701f11b14973b0,32,36),(0x6aafe32d9cef938769c,32,40),(0x22a8bb53d4746bcfb70,32,43),(0xe7cdd9bc743f6c292798,32,51),(0x83ece6c865531ca91a24,32,54),(0xe20242b343d4d77d5db4,32,56),(0x71ec45147bf99b008f20,33,51),(0x513b88cc8b98ab7150dc,33,57),(0x39038368b4c1fd8989aa,35,43),(0x60eb1f3f6daa618343c4,36,43),(0x4d1db3014834d64dab9,40,43),(0x491a742af2640286a14,40,47),(0x13d874495b6a2edb0b71,42,52),(0x1c6242b1fb7cafba8b79,42,60),(0xc73c7c45376cf90a510,43,44),(0x1812bc55cc6f780adb3d,43,52),(0x1dadbb14a41b99eb7e1f,43,56),(0xc7e2909ab10ddd2a4a5,43,57),(0xcee6b8dbc179946a765,43,60),(0x235ada1d547107e14d48,43,61),(0xc770db5cc0e7a40e7145,45,50),(0x2ac4156013270ac44d1bc,45,62),(0x3a576883df3a2d9d60600,47,57),(0x186fbdc5329775658912f,47,62),(0x15859204f87e53d24ee9d,49,62),(0x1d8b77e0eae8d3af147,50,55),(0x48885162a61d7b41f190a,51,61),(0x4ec9574b3a163f420087,52,52),(0x4380c0d3cf2f46afc6e06,52,56),(0x3dd2fda3776dbb39eb6f,55,62),(0x67cb8aa6b8f4086cdb0c,56,60),(0xe9e50ab1204106e268a8,57,63),(0x1484db2b808c1c25cb64a,60,61),(0x1cb7d00e7479aea85faee,61,61),(0xd9ded19ae8a41d560ead,61,62),(0x89d8175dadc17c7c1c0e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t5057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5057

namespace W113Vega13.C08.N5058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xac0376276062ea724030c2,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x464ed3509d3bc6f50ee504,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x8cc48358ac49f13a52c98,0x2100111100,[.raw 2 0x3fdf55f 12 0x13f0130012f060135020c04]⟩,⟨2,0x6aa1760ad2b963d9c878e,0x100100120100,[.raw 2 0x37df7df 17 0x193819361934012b0126190b013b020304]⟩,⟨2,0x1a8078f567c66af5b38304,0x100100211100,[.raw 2 0x37dfd5f 16 0x13002013f0135012f02240223020c0c]⟩,⟨2,0x6c92caba3f971a0c20c3ea,0x100100110200,[.raw 2 0x37df5ff 21 0x193819361934012b0126190b013f013a012f020c08]⟩,⟨2,0x75f2dbe851b752293916a4,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0132012f020c08]⟩,⟨2,0x1d92255054b94a42319bbe,0x1002100110100,[.raw 2 0x1fdf5df 21 0x193f193819341932192f012b0126190f0135020304]⟩,⟨2,0x2b37da16df251bb433019e,0x12110101100,[.raw 2 0x3dd775f 23 0x53f1e3c05391e33372f192c01280c180a145513013202]⟩,⟨2,0x2a6f3b240da04ce09bc426,0x101002010011,[.raw 2 0x377fdf5 8 0x13602013c020c04]⟩,⟨2,0x2370b548b1f2e235599e32,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xe543d1fab341e995766370,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x674ce5219efde807951db0,0x1002101111000,[.raw 2 0x1fdd57f 24 0x13f02693919383730372f01260a210a1b141a200e01b913]⟩,⟨2,0x20962a5b32256807262a8e,0x1001210111000,[.raw 2 0x1f7757f 23 0x193f19391934012b0126190b013c01330232012f02240a]⟩,⟨2,0x519349d51ade463e73ee58,0x1001101211000,[.raw 2 0x1f5dd7f 28 0x13f02323a4b397d38072b022a6423281e1e1a14191e10140e01e117]⟩,⟨2,0x3d29402f7270156b1842e4,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013c0132012f06]⟩,⟨2,0x186063bea61a37b7356f2,0x1100110200,[.raw 2 0x3f5f5ff 21 0x193f193819361934192f012b0126190f013a020c04]⟩,⟨2,0x1f931a6100783495dca60c,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13f0135012f02240223020c0c013002]⟩,⟨2,0xc89fc5882d1c50677a00aa,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020a04]⟩,⟨2,0xb7c59e1535a55ad927d9dc,0x1001010210011,[.raw 2 0x1f77df5 36 0x323e0f3d73390a380a370a32052b2a1a601914180e1302122e1002d91b013c0133013206]⟩,⟨2,0x1efa108c2e60007ca4d74a,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x70bf5aa64183632bdbc32c,0x1110011001211,[.raw 2 0x15f5f75 21 0x13a020c04193f193819361934192f012b0126190f]⟩,⟨2,0x5ff7869de7139e914c256,0x112010000111,[.raw 2 0x35f7fd5 24 0x693919383730372f01260a210a1b141a200e01b913013f02]⟩,⟨2,0xb62110d8ade412abd8d0a4,0x110210000111,[.raw 2 0x35f7fd5 31 0x5390f380a3705360a34052f012b0a1f041d02180610020e040d231b013f02]⟩,⟨2,0x465d3f6cec12ed5a54fa9c,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x9c003cbc66234cb98d1e2,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1234e6742503b305f0fb7c,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193c19384b321931012b01283223320f]⟩,⟨2,0x12c5a34675880f7d3e29ec,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1f14c1c3c922bddd710242,0x1010210100110,[.raw 2 0x1df77d7 12 0x13b0138013406012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5058.length) := [(0x1ab5c63d766e1e7c403bc2,3,41),(0xdc6ec9f7213eed6d390c2,3,42),(0xcf2e57474085487051e1c,12,38),(0xf1e816764133892e0a9950,13,14),(0x6479b7badc07eb49b81a0,13,43),(0xa461e35ecbdafdbe8468a8,13,57),(0x88baee156dc5b6a91257c,14,43),(0x83b7ce34103003a2e4c4fa,14,50),(0x15a0017c7a2bd2728c74db0,14,57),(0x357bea5d6c43fa11f0df84,15,43),(0x174c0d3daaca0a9f6ad05d4,16,16),(0x1f4e1a8f3df58829c46232,16,43),(0x3670a9d28124358652ca4a,18,43),(0x2151ab75fe41906032868c,19,43),(0x44cd6eaf972b909937cafe,20,52),(0x244c3c16012723b73a19aa0,21,47),(0x4f0f71d0c33e66ffc2444,22,24),(0x1aa1bd94125f56ab73e79d8,22,52),(0x10bde2070b92ebe8e32432,22,62),(0x2499528834247b6527fbec,24,25),(0x13682baaf4ddd4cf6bf544,24,35),(0x4df9fbff95a37f1044c08,26,43),(0x15a7e117e55e240659a294,26,52),(0x71964af32c2e6efe32bb18,26,63),(0x469668c58a723971bb168,28,43),(0x36c61f5c6631a5018d6344,28,60),(0x1971b5ef34fb470dfdd55b8,28,63),(0xea42b204b391cfd92732c4,29,54),(0x825ed9d713ce7014deaca8,30,31),(0xabd73e5f730421ed42a16,30,43),(0x18b5977694c4beae64742fa,30,56),(0x1947eec4189ecc8115ee56,30,60),(0x153542f28e9bd8fcebf5a8,31,32),(0x160553f96e982cbde4ff274,31,53),(0x12cf735a6fd76fa39e05462,31,58),(0x28d57d1a7a4c3f612088,32,40),(0x26aa1c3c889fc66a2341118,32,45),(0x6287b75672ecb79a7d55ce,33,56),(0xe92458b83957e7a8b69dc,35,38),(0x49680561d92586c3d93c4c,36,41),(0x87681f7b28379e6343306e,38,51),(0x1654a8078c591364707363,38,52),(0x22ab264d67e175fb54df8e,38,56),(0x7f585456dd78d9e189f78f,38,63),(0x54f99243964cf3bc7abf0e,40,47),(0xecb8a3d4fd78369413c63,40,52),(0x2c588cb9184d699e07ee95,40,58),(0x2ca6f95cd15450908a7db8,40,59),(0xa965e04ace3f6bbbbf8e6,40,60),(0x1fbc1b7bb60249e0e4b56a,41,51),(0xa283321330b433feaade3,41,52),(0x1559a9364b90cd648fa6f4,41,54),(0x565d260643d06e3cf21d6,41,60),(0x3d8332bbc94ea2cc7a1765,41,63),(0x28cc3aaa45fbbf3ae99e,42,43),(0x53be65b929accb3901e882,42,47),(0x5235cff8e26821769e23fb,42,52),(0x5f15ebf942840f14c14893,42,54),(0x32b86ee3455338bf03d0a9,42,60),(0x11e69343247c89ae07aaa6,42,63),(0x4835ce37e6e257c8f83c,43,43),(0x70d69c17a8bac2530109d1,43,57)]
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
theorem conclusion : AffineWireTree.Solves t5058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5058

namespace W113Vega13.C08.N5059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4ac2f,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,14748,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,27787,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,33283,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,64700,0x100100111200,[.raw 2 0x37df57f 12 0x13002013c0132012f020c08]⟩,⟨2,27909,0x12110100100,[.raw 2 0x3dd77df 40 0x1c83d02f73c01963902de3802ac3703c22f322c052b03280c26321d3219141806871b0132020304]⟩,⟨2,44568,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,54054,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,1579,0x210110101100,[.raw 2 0x3dd775f 40 0x4a63e03c23c06b939058a3806b9330b2b1a28281f02ac1e02f2182816461002840f14f31b013202]⟩,⟨2,61921,0x1010110100120,[.raw 2 0x1dd77df 12 0x13b01380134060136020304]⟩,⟨2,0x1d68d,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,19317,0x1010110121100,[.raw 2 0x1dd775f 15 0x193b19341933012b0126190b013602]⟩,⟨2,71761,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013c0132012f06]⟩,⟨2,19350,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,83451,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,48888,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5059.length) := [(6564,0,0),(14711,0,1),(14951,0,2),(14696,0,3),(15521,0,4),(14522,0,5),(14399,0,6),(15924,0,7),(13825,0,8),(14059,0,9),(14909,0,10),(15591,0,11),(14680,0,12),(7623,1,1),(14706,1,2),(14497,1,3),(15224,1,4),(14363,1,5),(14424,1,6),(15113,1,7),(14056,1,8),(14212,1,9),(14692,1,10),(15010,1,11),(14475,1,12),(7077,2,2),(14647,2,3),(15342,2,4),(14489,2,5),(14606,2,6),(15147,2,7),(14216,2,8),(14384,2,9),(14810,2,10),(15146,2,11),(14669,2,12),(7416,3,3),(14832,3,4),(14824,3,5),(14870,3,6),(14832,3,7),(14857,3,8),(14864,3,9),(14899,3,10),(14890,3,11),(14844,3,12),(0x7762e,3,15),(0x32778,3,20),(0xa322f,3,22),(0x19433f,3,39),(43737,3,51),(0xfa27b,3,57),(6879,4,4),(15149,4,5),(14894,4,6),(13713,4,7),(15653,4,8),(15293,4,9),(14368,4,10),(13810,4,11),(14857,4,12),(7362,5,5),(14827,5,6),(15042,5,7),(14601,5,8),(14737,5,9),(14973,5,10),(15085,5,11),(14846,5,12),(7437,6,6),(15077,6,7),(14756,6,8),(14796,6,9),(14992,6,10),(15082,6,11),(14829,6,12),(0x23dd92,6,36),(6776,7,7),(15811,7,8),(15507,7,9),(14473,7,10),(13797,7,11),(14870,7,12),(7061,8,8),(14435,8,9),(15152,8,10),(15699,8,11),(14813,8,12),(7304,9,9),(15086,9,10),(15387,9,11),(14865,9,12),(7393,10,10),(14620,10,11),(14921,10,12),(6999,11,11),(14827,11,12),(7446,12,12),(0x5c5e0,12,22),(0x236c89,12,47),(0x2635b6,12,49),(0x17e7f6,12,52),(0x1cba0e,12,62),(27785,13,43),(0x4417d,13,62),(1398,14,43),(42922,15,60),(0x2d342,15,62),(5583,17,43),(13072,18,43),(0x5a086,18,52),(351,18,60),(0x2f78d,20,60),(0x65dc7,21,36),(0x29174,22,47),(0x2bee5,22,52),(0x27a6d,22,60),(27312,23,47),(66769,23,52),(85778,24,56),(9660,25,43),(0xb2810,25,52),(0x49f45,26,60),(0x86342,27,60),(2378,28,43),(0x55e0e,28,60),(532,32,40),(587,32,43),(82711,32,49),(8734,32,57),(63536,32,62),(77867,34,60),(23113,35,43),(0xc2ded,35,49),(0x16954f,35,55),(0x6bc29,35,62),(0x1d5f17,36,36),(0x3156d9,36,47),(0x5fd6be,36,51),(0x53408,36,54),(0xa0d82,36,61),(22032,37,43),(288,38,40),(44068,38,56),(19243,38,62),(1488,40,43),(15798,40,60),(6805,43,44),(4849,43,45),(77640,43,48),(0x7a5a7,45,47),(0xea97d,45,61),(0x1bb6d5,47,47),(0x1076ff,47,51),(0x57681,47,56),(0x1f927,47,61),(0x44204,49,59),(0x10f9b2,49,60),(0x110c68,49,61),(58923,50,55),(0xf5863,51,52),(0x1532d1,52,56),(9082,52,57),(0xa10df,52,62),(0x3cc15,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(366,![38,19,17,0,-34,8,6,-40,29,19,-12,-34,0])]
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
theorem conclusion : AffineWireTree.Solves t5059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5059

namespace W113Vega13.C08.N5060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x333f27cda37e3a0,0x102001010011,[.raw 2 0x37fddf5 8 0x136020131020a04]⟩,⟨2,0xddfbe3ceaef8080,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x4905f270626ce80,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xde6e71058ff868,0x201001010011,[.raw 2 0x3f7ddf5 30 0x13602193b193a19384b343233192f042801260a101e0f140e640c01c819]⟩,⟨2,0x5cf617192e6840,0x1201001010011,[.raw 2 0x1f7ddf5 30 0x13202643b193a1939193819344b2f012b0428192702261e1e1e0f01e119]⟩,⟨2,0x1caff3ed2c1f8e0,0x102001011011,[.raw 2 0x37fdd75 10 0x1360203040137020a04]⟩,⟨2,0xc82ae14d1a5a00,0x210110101100,[.raw 2 0x3dd775f 30 0x643b193a1939193819344b2f012b0428192702261e1e1e0f01e119013202]⟩,⟨2,0x1b823433b8e2140,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0xc5e423d34f03c0,0x1200100111100,[.raw 2 0x1fdf55f 21 0x143b1432012b0820081802110a10280c2d11013502]⟩,⟨2,0x27a4ea5d241af80,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x7546b98bdf0358,0x201001011011,[.raw 2 0x3f7dd75 35 0x136020304193a4b3901c838019634042b02280726642414191e0e0a0d01c80c01e119]⟩,⟨2,0x4376835ba0f0300,0x200101111100,[.raw 2 0x3fdd55f 25 0x193b19361934012b012614200a1f0a190a114b130139020c04]⟩,⟨2,0x649af061b5e540,0x1002110100100,[.raw 2 0x1fd77df 8 0x13702012e020304]⟩,⟨2,0x169d1c3805d07c0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x2dbd01f9d399ac0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x2572663b80b0a40,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,0x23742aa5c372e18,0x110101200100,[.raw 2 0x35ddfdf 35 0x138020604143b41394132192c072b012828230c1a461910182c14241003860301f51b]⟩,⟨2,0x192c4c707233e68,0x110101201100,[.raw 2 0x35ddf5f 29 0x1330206044b394b32062b01290196220a1a5a191e181e141e1002c515]⟩,⟨2,0x1da3dfeb2edb00,0x1110101200100,[.raw 2 0x15ddfdf 33 0x138020c020606053b14390a360a2c012b14270a23021a0a19041802143c032819]⟩,⟨2,0x34956fea8573880,0x100101201100,[.raw 2 0x37ddf5f 27 0x13b020604192e0b2b062901fa230a190a166e140a0f320d02ac13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5060.length) := [(0x269098de1f7c180,3,20),(0x686566406467bf0,3,24),(0xb84e897cf85fb80,3,29),(0xb8c5219591c960,3,38),(0x2127c110e0d53e0,3,40),(0x216e62248686820,3,41),(0x372c3f6b42b01580,6,17),(0xf8107c5afd33580,6,19),(0xa4ed8a8e542c0880,6,20),(0x2e5cf37239bc8980,6,24),(0x4ffd5ff1240d300,6,28),(0x231431d2c808dc80,6,32),(0x900a0122407eb00,6,41),(0x3ca7a5642bb1f80,6,42),(0x6b570d2c7f59580,12,15),(0x349b650518fbc780,12,16),(0x10a95e9f43e0ba00,12,22),(0x14b10adeeff37480,12,26),(0x2fdb17bd261f2600,12,33),(0x2655fd8d17a500,12,42),(0x1b21f75ca4968e00,16,59),(0x4596c6a476db34,17,43),(0x32ca10c62994500,18,47),(0xaf05834ae253b00,19,47),(0xee174d97e712c0,19,59),(0x193cd94ecf1f4800,20,20),(0xb0c49fa42687200,20,23),(0x10778f6ca7af62e,20,43),(0x23e138ceb1cf8100,20,47),(0x364ac40d51a64840,20,59),(0x2939f1a1acc58800,21,36),(0x3be37a322adf840,21,47),(0x5722e7dd5fc5500,21,59),(0x17b1568c6df9d8,22,43),(0xb9db06b70c3c640,22,47),(0x4946d10a4da9e80,22,52),(0x268f056a0baf200,24,25),(0x28089375d21200,24,40),(0x21a50858c2b3152,24,43),(0x11dd6fe464410800,24,59),(0x54c81a477156500,25,47),(0x162ec4165746ef80,25,52),(0x15afc8dece9a3900,25,59),(0x1014df7b877f902,26,43),(0xb9e1e07a71013c0,26,59),(0x7c452ecb95e5a,27,43),(0x160e3cdd74f55d4,28,43),(0xe23176abe562180,29,51),(0x28dd36bf8e1b00,30,36),(0x7f60bdf2ba9f1a,30,43),(0x10962cafea7c700,31,36),(0x1a7f31fc9297e00,32,40),(0xaec02d988098c00,32,47),(0xfc06ec620d52300,32,53),(0x31b26ed4dd9d8640,32,59),(0x28308ed6ae1dc100,33,36),(0x1d2486eab6df23c0,33,59),(0xa135754f2e2e80,36,42),(0x26795180d66e7d80,36,46),(0x171a62eb5ac5ab00,36,56),(0x3950cc73055ef780,36,57),(0x39346b04b5dd80,36,58),(0x2fa45eae1e1b9,38,43),(0xc964c9f42ea72,40,43),(0x467ea8f71f6fc00,40,52),(0x201736ee421a50,42,43),(0x1261dcf4bd629a0,42,59),(0x1841ee791c6276d,43,44),(0x3314f22de53be0,43,59),(0x7dd811649f6ee360,52,59),(0xaba7bc5a633ae80,57,58),(0x3087b33dd391bc80,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5060

namespace W113Vega13.C08.N5065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x298c710,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x3d57200,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1fc96e3,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x14d3aca,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x55fa58b,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xae4681f,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xc4008ec,0x110101011002,[.raw 2 0x35ddd7f 23 0x1380136012d06193419321931192f012b012a3223320f]⟩,⟨2,0x3d392a0,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13901370136012f012c0a013502]⟩,⟨2,0x86102f0,0x1200100111100,[.raw 2 0x1fdf55f 33 0x193a01e13901af3732364b344b3301fa30042801263224140f280e039019013502]⟩,⟨2,0x92a131d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5065.length) := [(7433,0,0),(14515,0,1),(14351,0,2),(14546,0,3),(14789,0,4),(14611,0,5),(14481,0,6),(14804,0,7),(14470,0,8),(14551,0,9),(14496,0,10),(14358,0,11),(14445,0,12),(7224,1,1),(14866,1,2),(14693,1,3),(14666,1,4),(14292,1,5),(14240,1,6),(14165,1,7),(14656,1,8),(14673,1,9),(14521,1,10),(14825,1,11),(14690,1,12),(8308,2,2),(14741,2,3),(13582,2,4),(13208,2,5),(14104,2,6),(12415,2,7),(14984,2,8),(15015,2,9),(14859,2,10),(15275,2,11),(15288,2,12),(7241,3,3),(14345,3,4),(14525,3,5),(14881,3,6),(14690,3,7),(14582,3,8),(14549,3,9),(14686,3,10),(14544,3,11),(14523,3,12),(0x759e6650,3,36),(0x842ad4b,3,38),(7406,4,4),(15376,4,5),(15138,4,6),(15975,4,7),(14318,4,8),(14357,4,9),(14551,4,10),(13891,4,11),(14110,4,12),(7786,5,5),(14810,5,6),(16045,5,7),(14303,5,8),(14262,5,9),(14319,5,10),(14129,5,11),(14166,5,12),(7060,6,6),(14387,6,7),(14603,6,8),(14552,6,9),(14311,6,10),(14799,6,11),(14708,6,12),(8050,7,7),(14284,7,8),(14275,7,9),(14130,7,10),(13816,7,11),(14083,7,12),(7321,8,8),(14607,8,9),(14654,8,10),(14786,8,11),(14654,8,12),(7286,9,9),(14615,9,10),(14765,9,11),(14617,9,12),(7283,10,10),(14858,10,11),(14729,10,12),(7494,11,11),(14891,11,12),(7406,12,12),(0x12d016ad,13,52),(0x565075b,17,52),(0xabb789d,17,54),(0x584284a,18,54),(0x89baaf5,18,56),(0x28b00168,20,52),(0x901b7d0,20,56),(0x467b69,24,40),(0x266c2793,24,45),(0xd829fe5,24,49),(0x1df00f9f,24,51),(0x183cf2f8,24,52),(0xef4a6c1,24,55),(0x30795302,24,56),(0x89e2d6,25,43),(0x31f350ac,25,49),(0x26cba97,25,51),(0x7c74330,25,52),(0x442a0b7f,25,55),(0xa3dd1a5,26,52),(0xff69101,28,36),(0x9c761c2,29,49),(0x4c60352,29,51),(0xf47788,29,54),(0x16eafa87,29,56),(0x7345ada,30,52),(0x27cf934f,31,36),(0x265efb0b,31,56),(0x2bab0ee1,32,52),(0x193e2b25,32,54),(0x586d327,33,36),(0x531abb2,33,54),(0x26c08e8,36,38),(0x1521a41,36,40),(0x2b48484,36,43),(0x73d3adae,36,45),(0x3059128e,36,51),(0x283647e,38,45),(0x3366ac5,38,49),(0x495fa40b,39,45),(0x3dcf155d,39,49),(0x36f1604,40,47),(0x1f636d,40,55),(0x1da0f10,40,56),(0x4cb251,43,55),(0x40591c2,43,57),(0x2cdd921,43,58),(0xade5b091,44,45),(0x646a23b,44,49),(0x3bc9e5f,44,52),(0xb4153eca,44,56),(0x3f1f4b0f,45,54),(0x274f8af6,45,57),(0x4f8fa177,47,51),(0x644fe340,47,53),(0x12cf115f,47,58),(0xb53b39d0,49,54),(0xa2aad486,49,57),(0x577956f3,51,54),(0x7036a687,51,55),(0x224b3830,51,56),(0xef1e01e,51,57),(0x178d4392,51,58),(0x275beaec,52,56),(0x1b77633,52,57),(0x391726a2,53,55),(0x316f6528,54,55),(0xbdadff5e,54,56),(0x3b1daf00,55,57),(0x1860d4ae,56,56),(0x8c3cb93f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70182,![19,17,-11,0,-17,16,3,-34,17,17,17,-40,-5]),(0xba969,![40,4,36,0,-12,-28,-2,-18,4,4,4,-35,0]),(0x4f2722,![3,-2,3,0,2,-4,-1,3,-2,-2,-2,1,3]),(0x3fecd,![1,-8,-32,0,19,24,13,40,-8,-8,-8,-11,-10]),(0x9eeb4,![4,12,20,-14,-27,-8,40,19,-2,-2,12,-9,-9]),(0x6b3ab,![1,2,-40,4,9,30,-7,-1,6,6,2,-15,-6]),(0x97b8c,![10,13,4,0,-20,14,27,-13,13,13,13,-40,-27]),(0x1817b0,![11,-5,-40,0,24,24,-16,27,-4,-4,-5,-21,-12])]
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
theorem conclusion : AffineWireTree.Solves t5065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5065

namespace W113Vega13.C08.N5066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c36709,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x3b07c50,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x3bf54cc,0x1101000010021,[.raw 2 0x177fdfd 8 0x139020127020604]⟩,⟨2,0xba3c698,0x110101011002,[.raw 2 0x35ddd7f 23 0x1380136012d06193419321931192f012b012a3223320f]⟩,⟨2,0x5c9b43e,0x1200100111100,[.raw 2 0x1fdf55f 37 0x3a939193802de37643601af3401963303c2300728032664243223280f500e06871b013502]⟩,⟨2,0xcae4b3f,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5bb03d1,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x2929054,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x4f5ae63,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x608893f,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5066.length) := [(0x34bf7,0,0),(0x69745,0,1),(0x6992f,0,2),(0x69550,0,3),(0x692ed,0,4),(0x69125,0,5),(0x6958e,0,6),(0x690ec,0,7),(0x69724,0,8),(0x6976e,0,9),(0x69751,0,10),(0x69310,0,11),(0x6976e,0,12),(0x349e4,1,1),(0x69744,1,2),(0x6956b,1,3),(0x69650,1,4),(0x6929c,1,5),(0x69591,1,6),(0x6980d,1,7),(0x693e5,1,8),(0x693db,1,9),(0x693be,1,10),(0x696ff,1,11),(0x6984d,1,12),(0x349d4,2,2),(0x69599,2,3),(0x6937a,2,4),(0x699da,2,5),(0x69579,2,6),(0x69143,2,7),(0x697c1,2,8),(0x6974f,2,9),(0x69766,2,10),(0x68dd5,2,11),(0x691ad,2,12),(0x34abb,3,3),(0x69577,3,4),(0x6956d,3,5),(0x69564,3,6),(0x6955e,3,7),(0x69588,3,8),(0x69556,3,9),(0x69565,3,10),(0x6956c,3,11),(0x69566,3,12),(0x12e975f3,3,38),(0x34aa0,4,4),(0x697f2,4,5),(0x69557,4,6),(0x693f7,4,7),(0x69639,4,8),(0x6965b,4,9),(0x6963a,4,10),(0x69591,4,11),(0x69321,4,12),(0x141432a6,4,52),(0x3466c,5,5),(0x6954f,5,6),(0x69b3b,5,7),(0x69277,5,8),(0x69275,5,9),(0x6928c,5,10),(0x69fb5,5,11),(0x69d2b,5,12),(0x34ab4,6,6),(0x6955a,6,7),(0x6954e,6,8),(0x6957e,6,9),(0x69565,6,10),(0x69568,6,11),(0x69544,6,12),(0x14913516,6,20),(0x348e1,7,7),(0x697ee,7,8),(0x697f4,7,9),(0x69835,7,10),(0x693fc,7,11),(0x6906e,7,12),(0x349e9,8,8),(0x693b4,8,9),(0x693d3,8,10),(0x696f6,8,11),(0x697e8,8,12),(0x349f0,9,9),(0x693e9,9,10),(0x69704,9,11),(0x6980c,9,12),(0x349f3,10,10),(0x696f9,10,11),(0x69817,10,12),(0x348ab,11,11),(0x68d80,11,12),(0x21c40cb7,11,54),(0x3474b,12,12),(0x10deeb1e,13,58),(0x4b14719,15,52),(0x907872,15,54),(0x1c029f,15,55),(0xd27cf25,15,58),(0xb3e359c,16,54),(0x378c69b1,16,56),(0xf6be8d5,18,54),(0x131298e3,18,56),(0x1ca1908,20,45),(0x1120c7b6,20,49),(0x12ce71d,20,51),(0xcc38f7e,20,52),(0xecd6199,20,53),(0xfac2167,20,56),(0xb23c846,22,52),(0x1aa2cb4,23,24),(0x244ae57c,23,56),(0x2e72626,24,25),(0xe31dd5e,24,51),(0x16aa35a2,24,52),(0x12595a7e,24,55),(0x8bd067,24,56),(0x29308bb1,24,58),(0x1b7704f,25,25),(0x3d4ce6,25,45),(0x8d59e38,25,49),(0x3cd8259,26,52),(0x428ae7f,28,52),(0x1f0edc2,28,54),(0x2fbc08b,29,45),(0x6c70ec8,29,49),(0x13ab74ca,29,56),(0x1001efc0,30,53),(0x16e5803,31,54),(0x2e545f0,31,56),(0x8dbd82d,32,49),(0x1e4f3f23,33,52),(0x9952d4,33,54),(0x7655b3d,33,56),(0x7a1c07e,34,55),(0x72656f1e,35,55),(0x574b8f1,36,38),(0x1fdcd663,36,39),(0xaf104139,36,44),(0x7764f497,36,51),(0x766255d3,36,54),(0x355eb30a,36,56),(0x4a95c8f1,36,58),(0x24e1605,38,51),(0x5f6b2c6,39,52),(0x25493b67,39,55),(0x4e22530,40,47),(0x19767e9,40,55),(0x39cb298,41,49),(0x455305b,41,55),(0x2a05d6d,41,58),(0x2615594,43,52),(0xd21c008,44,45),(0x47c5edaf,44,49),(0x2188e881,44,55),(0x48125dc9,44,56),(0x5132edfb,44,58),(0x7706f16a,47,51),(0x1572809f,47,52),(0x470d1f84,47,53),(0x21b60348,49,57),(0x492b20a,51,55),(0x1455eac4,54,56),(0x15fbb605,55,57),(0x3e6c4b59,56,56),(0xa157b76f,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9aa54ad,![0,0,1,-2,-2,-1,4,1,3,-1,0,1,-1]),(0x1230d3,![40,4,33,0,-16,-26,0,-20,4,4,4,-26,12]),(0xa2b73,![21,3,-18,0,-5,40,0,-8,3,3,3,-35,-34]),(0x353d6,![24,-24,31,0,12,-40,0,37,-24,-24,-24,26,35]),(0xe8030,![3,-11,-40,0,25,28,0,36,-11,-11,-11,-8,-4])]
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
theorem conclusion : AffineWireTree.Solves t5066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5066

namespace W113Vega13.C08.N5067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,13707,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013202]⟩,⟨2,0x22e92,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,50502,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x27c85,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3aadf,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1f674,0x110101011002,[.raw 2 0x35ddd7f 23 0x1380136012d06193419321931192f012b012a3223320f]⟩,⟨2,0x256f5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,1011,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0x1a01d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5067.length) := [(6870,0,0),(13189,0,1),(13366,0,2),(13602,0,3),(14174,0,4),(13375,0,5),(13432,0,6),(13952,0,7),(13389,0,8),(13335,0,9),(13504,0,10),(13944,0,11),(13414,0,12),(6859,1,1),(13829,1,2),(13581,1,3),(13447,1,4),(13582,1,5),(13669,1,6),(13931,1,7),(13412,1,8),(13446,1,9),(13503,1,10),(13927,1,11),(13579,1,12),(0x1f7553,1,49),(6742,2,2),(13632,2,3),(13302,2,4),(13757,2,5),(13646,2,6),(13554,2,7),(13705,2,8),(13745,2,9),(13758,2,10),(13518,2,11),(13596,2,12),(6815,3,3),(13576,3,4),(13547,3,5),(13558,3,6),(13630,3,7),(13637,3,8),(13631,3,9),(13560,3,10),(13582,3,11),(13680,3,12),(0x2583f5,3,56),(6843,4,4),(13623,4,5),(13650,4,6),(13150,4,7),(13753,4,8),(13685,4,9),(13836,4,10),(13330,4,11),(13572,4,12),(0x2e166d,4,52),(6849,5,5),(13681,5,6),(13743,5,7),(13456,5,8),(13516,5,9),(13389,5,10),(13747,5,11),(13609,5,12),(6793,6,6),(13666,6,7),(13543,6,8),(13577,6,9),(13468,6,10),(13576,6,11),(13504,6,12),(0xe930c,6,47),(6423,7,7),(13979,7,8),(13951,7,9),(13924,7,10),(12954,7,11),(13810,7,12),(0x340070,7,56),(6747,8,8),(13496,8,9),(13411,8,10),(13905,8,11),(13623,8,12),(6748,9,9),(13439,9,10),(13901,9,11),(13645,9,12),(6678,10,10),(13836,10,11),(13552,10,12),(6454,11,11),(13642,11,12),(0x15d9bd,11,56),(6830,12,12),(0xf3235,12,57),(0x610b6,13,49),(0x2bb8d,13,52),(32297,14,47),(0x1a58f,14,49),(0x4a20d,16,49),(0x9eec6,16,56),(0x2edb8,17,52),(75609,18,57),(0x2ee81,19,52),(14544,20,43),(0x9fd3c,20,49),(0x356a9,21,52),(26462,21,57),(0x5baa3,22,57),(27456,23,51),(0x2eeb5,23,52),(0x21747,23,57),(30429,24,40),(9151,24,43),(0x8e39a,24,45),(0xdbb9f,24,51),(0x3f6f7,24,52),(0x21820,24,55),(0x3ef48,24,56),(12707,25,43),(0x45113,25,48),(0x262b9,25,55),(0x2e800,25,57),(45046,26,52),(0x1d1f0,28,56),(0x4ad9a,29,45),(0x2e806,29,52),(0xc9ed4,29,56),(0x4354f,29,57),(4300,30,49),(0x4f5cb,32,49),(0x10a1dd,35,49),(0x26425,36,47),(0x4f41c8,36,51),(0x201563,36,57),(38450,38,45),(16668,38,56),(0x164095,39,45),(54023,39,55),(2173,40,43),(11034,40,55),(11249,40,56),(1733,43,43),(15030,43,44),(0x22ab2,43,50),(10370,43,52),(25236,43,54),(12802,43,55),(0x8caf7,44,45),(0x87114,44,55),(72309,44,56),(0x6e24c,45,45),(0xc3ef9,45,51),(0x190a34,45,53),(0x6e4fa,45,56),(0x40172,47,47),(0x1afe90,47,51),(0x16ea0b,47,53),(0x148862,47,54),(0x86dae,49,50),(0x124564,51,54),(0xe35fa,51,55),(0x17e0e2,51,56),(0x74f98,53,55),(0x2cdcc,53,56),(0xd4ed5,53,57),(0x5b3cd,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(889,![22,17,-7,0,-20,10,3,-40,18,17,19,-36,5]),(1093,![19,-4,40,-8,-15,-15,16,-11,-9,-12,-6,9,18]),(381,![14,-12,-8,20,-5,-40,-23,15,22,9,20,6,22])]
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
theorem conclusion : AffineWireTree.Solves t5067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5067

namespace W113Vega13.C08.N5071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4722e3caed8e749829a0da,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x48a340637abcfef342522,0x1010210101100,[.raw 2 0x1df775f 21 0x1360205390a34053205300a2d061d021b02191911]⟩,⟨2,0x20fd723422e7e1346ead5e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x829da860bbcccf9521e28,0x102001011011,[.raw 2 0x37fdd75 10 0x1390201380136012e06]⟩,⟨2,0x12907f82e2e7c88ce42a86,0x101002011011,[.raw 2 0x377fd75 10 0x13902013b0136012d06]⟩,⟨2,0x2c5cd67d26191d2ad8c8be,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0xf7dd07e0638d2123404d2,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x2c8b493ecc43fcfdea990e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x32f40dd6ec5a518b14238,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x2f29d5600bffcec53cdda8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x89c756797fce1031cf0b6,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x22c247590fce8e16c720a6,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x570ac910cc78eaae1c092,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0x174e3f2ba99fdcf4283bc0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0x9bc3162401e959cde73a,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x12132a7e7afee433f98f26,0x1001011210001,[.raw 2 0x1f75dfd 17 0x193b19391938012b0128190b0133020104]⟩,⟨2,0xa40c55176a8870651cf8a,0x111010000211,[.raw 2 0x3577ff5 30 0x193919383235193319324b307d2f012b01281410140e0a0d019619013702]⟩,⟨2,0x538146d5a14235e532128,0x110100201110,[.raw 2 0x35dff57 17 0x133020104193b19391938012b0128190b]⟩,⟨2,0x3f194345d0db94d945ea2e,0x110100001112,[.raw 2 0x35dff57 23 0x13a01340133012f012d0a193b19391938012b0128190b]⟩,⟨2,0x2027b741c02176366547f2,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193b19391931012b0128190b]⟩,⟨2,0x63a479a9a95d90e2d05c0,0x110100000211,[.raw 2 0x35dfff5 21 0x1330132012f022408193b19391931012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5071.length) := [(0xbae46488acf3db78537ec,3,40),(0x27fc62dd1ffd37546028ec,12,43),(0x3200d35d103f29fe36ad3c,13,57),(0x2ca357041303e78bb0ea8c,14,14),(0x1b386cb58bb937f40b3f6,14,43),(0x7d180c2b8a295cdbde541e,14,52),(0x62503919698de1be094394,14,58),(0xa08f8f275efadfda050cd0,15,36),(0x1583bfde69e7c7c638f56,15,43),(0x2a37ed8bcdda5396400b6,16,43),(0x3fb7cc51c62db0e6d99324,16,51),(0x2984e69d051fdb0ed9d312,16,52),(0x9b24890c4e96f354ed9bbc,16,58),(0x10aee9cdc4b72f530a0f30,17,52),(0x120e7d52ad5e00cacce72a,17,55),(0x1ae8c4bbec6cec02475d9e,19,55),(0x5afdd0d5ba06765f446a7a,20,49),(0x652d1ada62ec61dd14d7d0,20,55),(0xef6b09c68b4916912638e,20,57),(0x2fd80e2869335acb206e48,21,47),(0x330ddf2308a407328983f6,22,49),(0x32fe321832219c8c1d3f9c,22,54),(0x8d2d4805ef4c18ea1431a,23,47),(0x480f76d65699908b27ada2,23,57),(0x1480f2f3f572ba13c985d4c,24,51),(0x5adc7065954bd1fe41d6d8,24,58),(0x2a81f7656822e261d69db8,25,25),(0xdb5c4d0d6f7500695f2d6,26,57),(0xf3a7c13f5e25213d6af62,28,55),(0x13c442643b1e77788817f3e,29,45),(0x174163988b1fb27202ff91c,29,47),(0xa5d0d76aa0adcea10e14ca,29,55),(0x1c3f9aac7578deb89edb26,30,45),(0xd6ce61925d8d2c6b41df4,31,31),(0xaf7839bd0e6b29fd46b922,31,47),(0xa918cb434ccf40c1f4a68e,31,51),(0xb19c22692c75a69bab14,31,58),(0x13f7f8cba5f03d0f5aea300,32,36),(0x313bc2d1c0376b75e88ab2,32,45),(0x3e8cb9375de29b73b79962,32,59),(0x2857294b8028f5c0f74c68,33,36),(0x1acfc289b305c8b247270ea,33,51),(0x12f20f0a73929ae7e4d0800,33,57),(0x29a8647b73bfdbde07fc2,35,43),(0xb10b1e8da7a881d27fbb8,36,38),(0x3e61bf4760a8084b814a,38,40),(0x25e3bdd4f45eb555e00ca,38,53),(0xebcc453a05895edd9460d,38,57),(0x223df51362061ca55aa4,40,40),(0x1e869129a6cce49d4334f,40,43),(0x279bf7af6ecfb1d29e34a,40,44),(0x7599b83bbe050ceea7c58,40,53),(0x773ce66a13907bc25a28,40,54),(0xf4c8c67fade71f650d679,40,59),(0x16664a9afc00cb9b280779,41,51),(0x38e5ba98319a7b0015cb2,41,57),(0x108a5ef097f2de668ac6a9,42,47),(0x11d84ad527d0653f9296a8,42,51),(0x1d055642fd8c84bd49ea80,42,52),(0x11f4be8bfc75e346f76277,42,55),(0x41a981048b898c51f1bb3,42,59),(0x518fd3be0179193e80d8,43,43),(0x9067544a65caeecd34fe8,43,48),(0x11e1e0d22f55ca26e0ac4c,43,50),(0x13012291517d4b3f8c22e9,43,52),(0x4c63d5e24df3343ec7f8a,43,56),(0x7c90aabb9d8e63fe86a81,43,59),(0x9a2df8ee4da21637947496,50,52),(0xe198a14a8e9b08906ad339,51,52),(0x85cb368252de627fdeadc9,51,55),(0x1459074b7a5381650aeacad,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5071

namespace W113Vega13.C08.N5073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x67d849c5891de93e6fd2928,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x10646a408fdf856fe1cc0a0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x1e644a5a37be1352a366d20,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x38b8445f801b4c2d46e076e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x7714d499e807e8e7c137b5a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x342bb355e555a77a1d9d624,0x1010210101100,[.raw 2 0x1df775f 21 0x1360205390a34053205300a2d061d021b02191911]⟩,⟨2,0xa8ad1af2e84e8abff1850a8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1d537189eedecf8aed0bc26,0x110100201110,[.raw 2 0x35dff57 10 0x133020104013c020604]⟩,⟨2,0x6a9ee3de15c705728c2597a,0x110101001112,[.raw 2 0x35ddf57 16 0x13a01340133012f012d02060c013c02]⟩,⟨2,0x1f03650705736923ba1f218,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x6a387f35cfa8fd035c7ba66,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x2f8aa378cfd94795d0f0794,0x1001010111002,[.raw 2 0x1f7757f 16 0x13c02030401330132012f022402060a]⟩,⟨2,0xb854cb71699249c3c7864,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x2efa0edb9c19ee08d4a7960,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13c0201330206020106]⟩,⟨2,0x3c5d38885c20925657fc802,0x111010000211,[.raw 2 0x3577ff5 21 0x53c053b0a350f30142f052e0410060e1e11013702]⟩,⟨2,0x3aff8fbbe52f673cbb02b62,0x110101000112,[.raw 2 0x35ddfd7 16 0x1330132012f022402060a013c020304]⟩,⟨2,0x1ebaa51d5fdc55bf76ecd52,0x111010200011,[.raw 2 0x3577ff5 8 0x135022204013702]⟩,⟨2,0x269fd7cb3ff03eb4859fd0,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x410b3a46f6a2998e5bc049c,0x101001011012,[.raw 2 0x377dd77 11 0x139021936012b012a1907]⟩,⟨2,0xb6931272271895fb654ace,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5073.length) := [(0xf411528baee19e503200a6,12,43),(0x2fc4bbd02b4fb91635f0a96,13,51),(0x3081ac372b46e81d48dcf14,14,14),(0x505fae5dbd5a463ed05806a,14,47),(0x43f60ed2eeb79a240ad8ea2,14,50),(0x5b79d42f7d3dbb63aeefd2e,14,58),(0x1fa8ee90767d821c8cf913a,15,51),(0xae0eed6efe09542d3688c4c,15,58),(0x2fcb7d44aa890f1dde8877e,16,51),(0xe2dacfe6702e2cb4e43664,16,52),(0x14d888a5f1a05b86127767d4,16,58),(0xe40d6cf0b803c6f8afa743e,17,52),(0x27db168e56a7d4363b6d1e6,18,52),(0x1cea29f69ab6be676c3ccc,20,20),(0xdc6111750a245c56dff7208,20,47),(0xe25bd0487d730e7734930a6,20,49),(0x718872ed046311bcf9d834,20,51),(0xd242d9079a45be171a9c99e,20,55),(0x10843e26d4c00fbf99fd2770,20,57),(0x10aa0f08c767210786aac44,22,52),(0x52bc40fab9572482c14e160,22,54),(0x451194926f18a92ea243af6,23,57),(0x2bac9c56cf6502ff6e406d0a,24,51),(0x12ac01990c82698861e764a0,24,55),(0x6253ea4a47a547c949dd888,24,58),(0x5854022c904076e3d023c40,25,25),(0x191bfa316d04cda65dde08c,25,40),(0x7a06c9d6d6ebd0343ef9764,25,44),(0x85f48adff6f1a7220518186,27,57),(0x13742d198a3d9a96ca34f30,28,57),(0x278f8c24f3836eec3efb8c4,29,29),(0x2177fa849b5162605c2ec506,29,45),(0x1a7ff002e74f0aca2c5b7f24,29,47),(0x184c8ba25e1aa134be07cf5c,29,55),(0x230a85a54e374867618f040,29,57),(0x543b8fb696390d1e3980840,31,31),(0x2eb4008deda6750f12dd4c8,31,47),(0x180736ff1ab4868dac3b47ac,31,51),(0x2b55f6d341526f98121f02a4,32,36),(0x10c1dee8af7f076df50e1374,32,45),(0x36b2eee1ac6d658cc8cbb40,32,55),(0x27006039d1ee5c6eea950dc6,33,51),(0xe441013d9abfc9bb4bfd4a,33,55),(0x1314b8cf7aa3bc7e1e16659e,33,57),(0x3a096722dad89311bad162,35,40),(0x4742325a81dd2aca1acf998,36,38),(0x4e80bc41e853b9384f5b0f0,36,42),(0x76e935e566c7ec4c230b26,36,43),(0xffd47a38c6d37f9e531be,38,40),(0x17cfad5e9b4d453ef46523,38,43),(0x10b25a597656aae748199ab,38,51),(0x1b7bdbe4281f4a5b403a302,38,55),(0x15bcc8fced3d99e5b0d8016,38,57),(0x1244033a61e32750a0c1ddb,38,59),(0x35f6337f62b5c30280c00,40,43),(0x207a7431b896b747b623164,40,47),(0x128ca439f098ecdf7a85a32,40,53),(0x25e62ea50a2a752f3334eb8,40,54),(0xf3dd3a2d70de08016f6477,40,57),(0x4412b1d0e0dd10350828458,41,51),(0x1e1da26a501e9a3a71c7c39,41,55),(0x5b4e322a0bf475ed0aac882,42,47),(0x2dd63a2ac60bf20e2b18c89,42,52),(0x1e1a70f9845247762a47f43,42,55),(0x19620c6a6e598bf8e92f017,43,50),(0x388ded857b3b9e2612ffa61,43,52),(0x22ce2acc9639c67c1370a5e,43,58),(0x31829840707eb90b2698745,43,59),(0x2a0ab923b6bb276aa24e239,43,60),(0x7ea90053513c066324f4b91,50,50),(0x146ca819637371d6ed0f9bf6,53,53),(0x130104898411b56c9e2f6de8,58,59)]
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
theorem conclusion : AffineWireTree.Solves t5073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5073

namespace W113Vega13.C08.N5074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x21e1eafad021a5dbf547c,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x21a9e383fc1f045c96dc38,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x129fdf856f4a3e65db08ac,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x10dd819c2f9e84ade3e91c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x12458a7e96d12d9b518240,0x110101001210,[.raw 2 0x35ddf77 23 0x13c0202ac38192b072a0d2602ac2301821a3c0e04f10f]⟩,⟨2,0x923baab07db5dcabc190,0x1010110102100,[.raw 2 0x1dd77df 6 0x13602013902]⟩,⟨2,0x1460b8e98f8759e2c912a0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x1a1ff161355bf1fa37774c,0x110201001110,[.raw 2 0x35fdf57 27 0x13c024b3b01af384b340c2b022a0c29032832181e171e1603c215]⟩,⟨2,0x15997e05fb5bc8c9595ddc,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x1f5c55c02b62af7c1a1d0,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xdab3e07a3a4e7c2cfbd18,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3c8ae8eada93210a8230,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0x181e1272ffbf013a58600,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x2496e228d4cedf0451ebc,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x937f1d21ca7c3e7e4b0c8,0x110101011002,[.raw 2 0x35ddd7f 39 0x193c012b0128190702ac3904d83804d83402ac3202ac2f182b132a0784230a1a78163c0e09c917]⟩,⟨2,0xd032296c0dedda4e3ac5c,0x110201011001,[.raw 2 0x35fdd7d 30 0x193c012b01281907053c0f38053405320530052f021d0419021402101415]⟩,⟨2,0x68f7eb8c566ecc7f21428,0x111011000012,[.raw 2 0x3575ff7 25 0x135020f3c0f380f3705340533022b0616061204100a0c2315]⟩,⟨2,0xd2ba28a6ccecad2966b38,0x1001010110201,[.raw 2 0x1f775fd 23 0x2ac38192b072a0d2602ac2301821a3c0e04f10f013c02]⟩,⟨2,0x13639c9eaca40eed9677c,0x1101001210001,[.raw 2 0x177ddfd 19 0x193819333232012b012832233206320f012702]⟩,⟨2,0x40da256aaac727c38e500,0x101201010001,[.raw 2 0x377ddfd 33 0x12d027d3c193a19370196363234062b0129322728190a1546143c100a0d03901b]⟩,⟨2,0xf842aa6e2bc1e40c73104,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x35cf96b8a6cfdff6d114,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1020d3002538ce7541244,0x1001211010011,[.raw 2 0x1f75df5 27 0x503c1e3b2d3814360534022b0a241a1906170414140d3217013302]⟩,⟨2,0x823eca5578909c714a144,0x11010001112,[.raw 2 0x3d77f57 23 0x12f020304193819333232012b01286424322332063211]⟩,⟨2,0xf5ce9b52041e843f5404,0x1010110000112,[.raw 2 0x1dd7fd7 25 0x12f0224020c06323919331931192d012b0128642332064b11]⟩,⟨2,0x44cf67568d8db5181fb5c,0x10110000112,[.raw 2 0x3dd7fd7 25 0x12f022404193a193932334b324b31022b0228642364066413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5074.length) := [(0x6ba71b4d5afc935e1558,6,41),(0x1cbd628bfa6b4754f84278,13,14),(0x116a8c91c691a55003c98,13,40),(0xbb70e3d993236d30b61a0,14,14),(0x867cc75b0bba2d627e538,14,16),(0x172014e80d994127197c0,14,43),(0x14d463a32202824d7f0a4c,14,59),(0x184e433691e5626e11f44,15,43),(0x1858b0c94ee46f0f10ccb8,15,51),(0x2ee8af1af8253e1e8a1384,15,58),(0x208ac77b4f34c41886e450,16,16),(0x915d6ebb027ff3ec18cb0,16,31),(0x53653ef1c89309210024e,16,43),(0x1cff011e75c55c9e9de920,18,24),(0x3b4426ce8e9f5b6cf4738,18,43),(0x2695122284294f80c7eabc,19,57),(0x4eb54b9cb055c4fbb0e48,21,47),(0x3aae8fb3e615f8350c264,21,56),(0xd63decddd2cbf18362078,22,22),(0x8bc27a264d82c761de0c0,22,24),(0x1d538a69f272fdc8421fe,22,43),(0x65ee07636bccc87624dc,22,47),(0x643f44da8158598a28b74,22,54),(0x1b444da25fd15c5e8607c8,22,56),(0x1042c10d36b78b4e0efae0,24,24),(0x4b037d0d7f09a776da9a0,24,43),(0x190bec08efe1183439b570,25,25),(0x6171852d63e99ef9ea860,25,29),(0x4eb54b9cb055c4fbb0e48,25,44),(0x4be5f6b45a3cdec834afd8,25,56),(0x1a4268128f3e6d0178e584,26,59),(0xe07c8bfe195737880bbc,29,40),(0x7915d1d5b52642150460,31,31),(0x83ce2c7f35420a2b812c,31,43),(0x1a2994df88df32839924d0,31,51),(0x2f3d5a801e769cdc81d44,31,59),(0x17cc27c65c557339300ef0,32,55),(0x14d9ef94179f854e127e68,33,51),(0xda7b00243a3bedaaf4c44,33,59),(0x173c62b6cd51fdafb9f2ec,35,41),(0xab54b168b1915c21410c,36,38),(0x76980b74371c71bcbfa,38,40),(0x82932b0377f2950a7d6ce,38,51),(0x103e2bbcb1828abfd16dd4,38,52),(0x532eb73adb11bfdf87ece,38,56),(0xaf7b36d38f4db88dd3b00,38,59),(0x231832651363e193bca0,40,40),(0x60751315381927fa6d0c,40,43),(0x1347402fbd87fdb0c7bd8,40,47),(0x91e54c46aa0dec750a3e2,40,53),(0x9b134b0183cd5c5376ed4,40,54),(0x2a6f9011cabba12ac81ee,40,59),(0x4e587caee8ea11db7c60e,40,60),(0x12e3bbde9371f5dd525e4a,41,45),(0x104eaf6bdbcfbe0d9debda,41,55),(0x412d8cb3703697bd607d4,41,56),(0x168455fee4b7d48ffca9a,41,57),(0x44917305961ce1ed4010c,41,60),(0x5f04430b6dfee801d937,42,43),(0x86b357cdff845b13ea108,42,47),(0x568a76be08c1bd961f1d8,42,52),(0xc149488583a55fb7f6f36,42,54),(0xd7553f06fe5e1a3e1ecc6,42,60),(0x50d0be38647ded6d0df8,43,43),(0x34cbe766bfc44befb136,43,54),(0x5ed23a588346df8e4dd6d,43,59)]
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
theorem conclusion : AffineWireTree.Solves t5074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5074

namespace W113Vega13.C08.N5075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,15541,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x2778b,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,38361,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x18aff,0x1010110102100,[.raw 2 0x1dd77df 6 0x13602013902]⟩,⟨2,0x1a17e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,41838,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x457a5,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,87234,0x1012110100100,[.raw 2 0x1dd77df 10 0x1380136012e06013902]⟩,⟨2,24516,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x1a7cf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,5073,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,12980,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013302]⟩,⟨2,11708,0x1010110100102,[.raw 2 0x1dd77df 11 0x1936012b012a1907013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5075.length) := [(10897,0,0),(21855,0,1),(21799,0,2),(21377,0,3),(21704,0,4),(21414,0,5),(21426,0,6),(21198,0,7),(21559,0,8),(21511,0,9),(21617,0,10),(21277,0,11),(21377,0,12),(11454,1,1),(21866,1,2),(21273,1,3),(20957,1,4),(21413,1,5),(21279,1,6),(21105,1,7),(21530,1,8),(21612,1,9),(21474,1,10),(21036,1,11),(21394,1,12),(10720,2,2),(21575,2,3),(21357,2,4),(21449,2,5),(21561,2,6),(21801,2,7),(21334,2,8),(21480,2,9),(21330,2,10),(21726,2,11),(21608,2,12),(10880,3,3),(21666,3,4),(21718,3,5),(21687,3,6),(21608,3,7),(21702,3,8),(21634,3,9),(21605,3,10),(21630,3,11),(21710,3,12),(0xfbda4,3,20),(0x5ab2b,3,22),(0x1b3fb9,3,30),(0x15ee4a,3,46),(10997,4,4),(21526,4,5),(21682,4,6),(21812,4,7),(21499,4,8),(21435,4,9),(21601,4,10),(21819,4,11),(21593,4,12),(0x198da,4,51),(0x1bf840,4,54),(10885,5,5),(21626,5,6),(21506,5,7),(21797,5,8),(21789,5,9),(21749,5,10),(21521,5,11),(21741,5,12),(10819,6,6),(21716,6,7),(21605,6,8),(21565,6,9),(21611,6,10),(21709,6,11),(21603,6,12),(0x41a238,6,47),(0x297159,6,58),(11074,7,7),(21283,7,8),(21269,7,9),(21359,7,10),(22165,7,11),(21533,7,12),(10946,8,8),(21912,8,9),(21820,8,10),(21340,8,11),(21680,8,12),(10902,9,9),(21850,9,10),(21360,9,11),(21570,9,12),(10891,10,10),(21426,10,11),(21662,10,12),(0x8938e,10,58),(11055,11,11),(21580,11,12),(10799,12,12),(0x356772,12,47),(0xdaa08,12,52),(0x325c7,13,54),(0xce88d,13,57),(0x7f04f,14,54),(4495,16,43),(57248,16,58),(0x1ac52,17,57),(0x735da,18,55),(0x23310,19,55),(1520,19,57),(17297,20,43),(64064,20,55),(0x9dd49,20,58),(0x292a2,21,52),(0x5eac3,21,54),(29418,21,58),(29734,24,43),(0xf6f17,24,51),(0x35bdc,25,31),(20909,25,43),(0x80ea9,25,52),(0x52ca8,25,54),(0x5232e,25,58),(0x543e4,27,57),(0x29f97,28,55),(0x7e688,28,57),(0xcfa02,29,36),(0x7f2c1,29,58),(0x26cf7,30,55),(0x566ba,31,51),(0x1a8d32,32,36),(8412,32,40),(50759,32,51),(0x30426,32,57),(0x2c20d,32,58),(838,34,43),(0x769db,35,55),(0x1a56ef,35,58),(0xf6550,36,36),(0x59af2,36,39),(0x2e702f,36,47),(0x737355,36,51),(0x377603,36,53),(0x62949,37,58),(1086,38,40),(9554,38,51),(0x83376,39,51),(0x8a71e,39,55),(1897,40,43),(693,41,55),(7022,41,57),(45131,42,55),(20645,42,57),(2172,43,43),(40849,43,44),(82670,43,52),(0x173a7e,45,47),(0x7c300,46,58),(0xf73a0,47,47),(0x34cdeb,47,51),(0x223f6b,47,53),(0x1b371a,49,52),(0xdc6b4,50,52),(0x1a6f2,50,58),(0x35f34,51,55),(0x5eb0c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(839,![15,23,-17,0,-15,13,-5,-40,27,25,20,-36,4]),(77476,![4,-1,3,0,-4,0,0,-1,-1,0,-2,1,3])]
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
theorem conclusion : AffineWireTree.Solves t5075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5075

namespace W113Vega13.C08.N5077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x131b0984659dd2149fa7a4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020133020704]⟩,⟨2,0xd7d0875c4945df3414f4ae,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x9d372696a84ce1ed69147c,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xb25e1f98fe1d9dc363db52,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x1787fccc2683490e3026d6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x705364309f03c463b5ca52,0x1001010111002,[.raw 2 0x1f7757f 16 0x13a02070401330132012f022402060a]⟩,⟨2,0x4b229b15016a14d2b113de,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013902]⟩,⟨2,0x199288dceb1b5f4e6a0c87,0x1001010210011,[.raw 2 0x1f77df5 25 0xa3a053905350a340a30052f021d0419040d0f130133020604]⟩,⟨2,0x5507edd136ecc2abc1995b,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x92782170e7b67edc46dc0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x116cec1225c39314c18d94,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x5b9a150eebbbc6419a04c0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x496c3ed95bb16e8225cd00,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x1a6a176bae26b1a3cb40c7,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13a020604013901350130020108]⟩,⟨2,0x4966b0c36c3f71d6ae54bc,0x1001210100100,[.raw 2 0x1f777df 10 0x13802012e0224020306]⟩,⟨2,0x17a8c4db901a111c10350,0x112011000011,[.raw 2 0x35f5ff5 21 0x13502053a0a370a330a32052f021d061802141411]⟩,⟨2,0x434bb5808dfc3f586640f4,0x111021000011,[.raw 2 0x357dff5 11 0x135021934012b01261907]⟩,⟨2,0x138cf18c665e15f13a4528,0x110110200110,[.raw 2 0x35d7fd7 14 0x13901350130020108013a020604]⟩,⟨2,0xcb4b8a72584f5f5010de,0x101201011011,[.raw 2 0x377dd75 28 0x53a32343732192f142d372c012b0e1f161d0218018c036917013902]⟩,⟨2,0x6532252969a742fb17aed2,0x110111200110,[.raw 2 0x35d5fd7 17 0x5390530041e021d0219020e0a0d013a02]⟩,⟨2,0x20c43e874fa9bd4155cc2c,0x1000210101110,[.raw 2 0x1ff7757 23 0x13402193a32361935322d012b01260a201e1d0a0e6413]⟩,⟨2,0xd8b47f56537c5c764352f,0x1001000211001,[.raw 2 0x1f7fd7d 17 0x13a0205390530041e021d0219020e0a0d]⟩,⟨2,0x3d52d549a4ed3702f5a846,0x1001000111002,[.raw 2 0x1f7f57f 37 0x13a0203f4391937193403f432172b012a02290a2101dc1f01dc1e01e61b0a0f140e08fe1b]⟩,⟨2,0x14cbd739c0933599197a1c,0x111010200011,[.raw 2 0x3577ff5 8 0x135022204013702]⟩,⟨2,0x2890ac5a1540f259991504,0x1000101211100,[.raw 2 0x1fddd5f 8 0x137020135022204]⟩,⟨2,0x8f25b0ea4e14d96c314fe,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x4f37c27cbe9d2bcf7136e,0x1010010100112,[.raw 2 0x1df77d7 14 0x12f02240223020c08012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5077.length) := [(0xedce2f19bd53a30e71986,3,40),(0x1e1a0230fc2cf50d4a4f20,3,43),(0x251f035982466c8cde56f4,13,13),(0xa06dc6dab0df3ce7cc6af0,13,14),(0x59bb48282cc7050cd4639c,13,50),(0x3092e31503f8337e5b45b4,13,53),(0x41c02273ed28c2e79cb6cc,13,58),(0x77dc2d7a00a6b492f1ea70,14,50),(0x50206d2d0f571a68794e30,15,36),(0x16d62a3b8888e31312c10f4,15,51),(0xb576632b1f2a3cd9d924c4,16,16),(0x6b2bffe4ffe964cf46076,16,43),(0x298f8c26640bca580d0734,17,55),(0xf21319d7291c18fc7ff912,18,52),(0x75fc8fd35013fefe80f1ce,19,52),(0x10716bd6a0beae98f772210,19,55),(0x1e8c9efe74e4eeea476c30,20,20),(0x17d3b51f01b5d2a1ebc0d6a,20,55),(0x8d8577aefac000ecfd53ae,20,58),(0xac10ede98958a1e15356c,21,47),(0x2f32248f54ee3b32b40a6c,23,25),(0x69667e0291933b1ec93b4,23,39),(0x1a9496d086e5b05683fd496,23,47),(0x32305ca67bc5022eb68470,24,55),(0x36a2e447966bed103ab5b0,24,56),(0x4f415634011b40e730150f6,24,58),(0x9e6f84f97d3a579ee26dc,25,25),(0x89c4bf01765087e000a0,25,38),(0x20735ec26db70396f7981dc,25,44),(0x915f57bb5d1b34a9828502,25,58),(0x1f6acc593a48b7642917c6,26,52),(0x3722abe20cd60ed1202a38,26,58),(0x12998b8fc1eafa357c81324,28,55),(0x5a77d96d95016010e79008,29,29),(0x108b139b505ba2aff2c46,29,42),(0x25df4cee530bb4aeb0a1fc4,29,45),(0x9416fe10f188dd01bc8e2,31,43),(0xa46352b13b7b158e967a1a,31,58),(0x1e590808a293a877236184,32,32),(0x4a1fa17d5dd5ce5ca5cfa,32,40),(0xfdcd54cbf755306f9e0cfe,32,44),(0x254d4b6db46a06c2d8af884,32,45),(0x3810550cbe35126a3e8c3e,35,40),(0xabcac862e50b07a174542e,36,38),(0xacb69966ad47a722684878,36,43),(0x13a995e67e9f5395ea0b15,38,45),(0xfb0136eca837cfe7baba,38,53),(0x904575dfb00bdaebf6fd3,38,57),(0x39b5d685266eb3af6f6632,38,58),(0x9e0fc007e2983fe284838,39,40),(0xc4a08924e670cb18f670,40,43),(0xb407f6d76164700b56dd5,40,47),(0x752127266582c46c30cfd,41,50),(0xeef7e2beceea6a0ef6a49,41,51),(0xda34c2eb19c218896e29a,41,55),(0x3047839ba2b1a169f2c245,41,58),(0x2bcafc3f94b3531abfa17a,42,45),(0x8692f23045799d4e4a9a66,42,47),(0x4894e82d5bbdc8c85e6ada,42,52),(0x2a011797c8bb216d5c82fc,42,55),(0x87ce7c9c48d950e7da97f0,43,50),(0x2d55a7430dd7e082a7b69b,43,51),(0x154367946760d4b18d5403,43,52),(0x2021a41fa1de1b2c213000,43,54),(0x73e9100254dec3d0f81434,43,58)]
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
theorem conclusion : AffineWireTree.Solves t5077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5077

namespace W113Vega13.C08.N5079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x3c306055416e5d8757b2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2610bb0d269b7d0dcda,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13202030401390135013006]⟩,⟨2,0x10fe4952d61a3c0cca8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x3c322c455ba45e382a2,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013902]⟩,⟨2,0x3a02e254475de87c17a8,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x15eaa26cf1a9933d180,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x1dcae2f17e14498abd46,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x10cbd20a0a614b026242,0x2010110100100,[.raw 2 0x3dd77df 8 0x139020132020304]⟩,⟨2,0xf440f8d08b44388b8aa,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x3b523eb7cc3abba7f54,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x86b2a8f5936a8b1ec76,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013902]⟩,⟨2,0x102fe2787a8638e8164,0x1020110100100,[.raw 2 0x1fd77df 8 0x13902012e020304]⟩,⟨2,0x115569f434c74217f8d2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x70489c15ca6756efd88,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x501b4a31c0da54a3520,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x1a07f8a3eb20fcf211ec,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13901320130060135020304]⟩,⟨2,0x62d34f964cea54ac09c,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x1172b95039251013c998,0x1010210100100,[.raw 2 0x1df77df 26 0x1390237343732192f1e2d372c012b0c1f181d021a01aa037315]⟩,⟨2,0x7d0040689f4fc4d1658,0x1002110100100,[.raw 2 0x1fd77df 8 0x13802012e020304]⟩,⟨2,0x1647e75ed5ec4d945d2,0x1001210100100,[.raw 2 0x1f777df 10 0x13802012e0224020306]⟩,⟨2,0x324878074373a5c1194a,0x110010001211,[.raw 2 0x35f7f75 12 0x13b02030401380137012e06]⟩,⟨2,0x8f4818a0746ed19efae,0x110201011011,[.raw 2 0x35fdd75 10 0x12e0224020306013802]⟩,⟨2,0x6763e91e5a7a322a49c,0x1010210100110,[.raw 2 0x1df77d7 10 0x139020104012d020304]⟩,⟨2,0x13ba24cfc77bf62a1cc4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0xb7295c141df0a78fb14,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x287381dee7740f973d4,0x1010010100112,[.raw 2 0x1df77d7 14 0x12f02240223020c08012d020304]⟩,⟨2,0x280e796c7ab18290404,0x1010010101112,[.raw 2 0x1df7757 14 0x12f02240223020c02030a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5079.length) := [(0x2b006a77853374ee3d68,3,38),(0x5db06c2650227083aa,3,42),(0x359e252df261dd700396,3,43),(0x195fb3e934d52fc4209e,16,51),(0x1054fb72196b37deed72,17,55),(0x993ec15367e88858929a,21,47),(0xc33bfe4b36e925c2b04e,21,52),(0x3ab37e929f49aa1c25e0,22,36),(0x8797414d1ebf4472ffe,22,52),(0x226a4d4a5aff989e61c0,23,39),(0x6564f848b91accd26c4c,23,47),(0x7279d98c92b668b9cec8,24,51),(0x3b42b2e8f0e9e91dcf28,25,25),(0x282064e692d67c528928,25,36),(0xba7d584ec3f1523cfc80,25,45),(0x1faffc055e5490dca492,25,53),(0x4f3bb976e3d85890d330,26,55),(0x527be72f2f296a8515cc,27,55),(0xd9d3382695bb3cf24cc,29,29),(0x71bd9281de3269221dee,29,45),(0x73caec81bf0080a486c4,29,47),(0xab4a7fa5463c61f56398,29,51),(0x740e6460fb72f13815c4,29,52),(0x1dfff25ad02bfd195b2c,30,36),(0x3a123933e8b16cdd3d8e,30,51),(0x648bf7e06e41075095a4,30,55),(0x22dd69fb54334e51d494,31,35),(0xb53a94a5391aacf23cf6,31,51),(0x5ad97a2e824aa53ef4a,31,52),(0x10b199a5d066f0b20f4f2,31,53),(0x40e397978372f6a0a01a,32,45),(0xc85aa9d4788a31ad9e6,35,43),(0x2b4ae60878b0b82a68d6,36,43),(0x8514affbb86e6f97f0,38,43),(0x2094ca500f493ab76f1,38,55),(0xd5aadc8282ce898a9cb4,39,45),(0x18b60cecb4e4682974f2f,39,53),(0x121e820980929364673,40,43),(0xa6bf8134bf2f8f0d5e9,40,47),(0x31324fb18023f3b766,40,55),(0x882528e99bfa131d812,41,51),(0xd7ffec00b8e08ca5930,41,55),(0x1344223be07f9ca852d,42,47),(0x4497d4bf19e7e6430f3,42,52),(0x693fe0f1c6b0923fb08,42,55),(0x5624903ef0b2c2ced3d,43,48),(0x19179786dd040ddc8493,43,50),(0xa1c09df4566f60913d2,43,51),(0x17ed8cd37e5aaa871b1d,43,52),(0xe2d0b1ba7dfc19b783c,43,59),(0xc26ff910dbdc26d5465,44,44),(0x10aca2ea84115a166ac6b,44,55),(0x190685b17300810ca3794,45,46),(0x6e37f87dc67c4e8cabbf,47,53),(0x5d64488df9b30c47b8f9,48,55),(0x16b68f77577b75275391,50,50),(0x4b46a2962427d8b44305,50,52),(0xec2ab9c513fc241ec344,50,59),(0x1030be2d9b012bdca73cf,51,52),(0x5b91826ce5d36fa206a2,51,57),(0x1669e6ee14b9ac3e2a2e8,52,52),(0x1cc9b6f20caf56a93c55,53,55),(0xd15a7bf1891e998973d2,54,57),(0x2f6a4df7661bc1dfc20e,57,57),(0xaf148d517349be119919,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5079

namespace W113Vega13.C08.N5080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x25e479e40858a2df7d28a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x941847e6d1c0983a3a260,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xe1c122a4a206bfce1c1a0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13901320130060135020304]⟩,⟨2,0xa3b06292fe231f102a5e0,0x1002100111100,[.raw 2 0x1fdf55f 23 0x143b143728332832142f012b10180a1402114113013502]⟩,⟨2,0x321cb1495c196ec4c4080,0x1002100110100,[.raw 2 0x1fdf5df 16 0x13b013901320130012f0a0135020304]⟩,⟨2,0x477eae766674d9675fada0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x745275584562c6fa13b20,0x110100201100,[.raw 2 0x35dff5f 23 0x1330201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x93efd828b2070bae92520,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x3d3dc4b1cc4902ea367240,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xcde50100051f3ca18a820,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x3180dd18a8bafdcfc71e0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x4fc9f44877e8a25074c80,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x642a8c95042beae4352a0,0x2010110100100,[.raw 2 0x3dd77df 8 0x139020132020304]⟩,⟨2,0x14032671fe6950c1050cc0,0x1101001210001,[.raw 2 0x177ddfd 19 0x193819333232012b012832233206320f012702]⟩,⟨2,0x35ec0642c5ffad1f93ce0,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13b0135012f02240223020c0c013002]⟩,⟨2,0x136684413ec3bbc74f4d80,0x1001210100100,[.raw 2 0x1f777df 10 0x13802012e0224020306]⟩,⟨2,0x291b8dc8fb49adacb89ae0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x53f5657e9999c9df678e0,0x1001201111000,[.raw 2 0x1f7d57f 30 0x13b02323a1938193519331932642f4b2d062b012a3224141f461001c819]⟩,⟨2,0xd32af410b7e58491637c0,0x1002101111000,[.raw 2 0x1fdd57f 26 0x13b024b35193332324b307d2f012b01280a181410140e019615]⟩,⟨2,0x5f94dfb941893e59bd660,0x12110100100,[.raw 2 0x3dd77df 12 0x139012f012c060132020304]⟩,⟨2,0xd72de6e92a9fd68d19060,0x12110101100,[.raw 2 0x3dd775f 23 0xa3b05360f350f330f2f05270220061802171913013202]⟩,⟨2,0x3a0f977068643bceb5f680,0x110210000111,[.raw 2 0x35f7fd5 30 0x323a1938193519331932642f4b2d062b012a3224141f461001c819013b02]⟩,⟨2,0xeb496190b4891b0f2d5c0,0x112010000111,[.raw 2 0x35f7fd5 26 0x4b35193332324b307d2f012b01280a181410140e019615013b02]⟩,⟨2,0x106420ef2341b012e8cb40,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1725464f2a80538e25c980,0x1010210100110,[.raw 2 0x1df77d7 10 0x139020104012d020304]⟩,⟨2,0xc546a7dd7f3b4b9730280,0x1001200111001,[.raw 2 0x1f7f57d 19 0x193b193419331932192f012b0128190f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5080.length) := [(0x7eca3e33ca31ea1f1cce40,3,13),(0x6fefc908ed553e8f418600,3,15),(0x12412f308f9cc7bca1b7c0,3,22),(0x45e530adb1d233ebe48c0,13,13),(0x28304759257d02248be40,13,14),(0x15744948adbf14d1d4f68,13,43),(0x5c4a0dfbf60cbb8e48fe20,13,50),(0x503f46af6e489ea623df2,14,43),(0x35043be7f073b750db4980,14,50),(0x47a2b9a61d2af044c9e3e0,14,53),(0x3d0228c9b4265daece3200,16,16),(0x17a6059a5a3d0d93e4e332,16,43),(0x4662e2ed3a6cb93977aac0,17,52),(0xa373d3577912db1185852,18,43),(0x1717c244e6a228baaf4000,19,55),(0x6abefeb344e6c056d6bf00,20,54),(0x1409085812eea4e4ff4620,20,59),(0xe9d9cf0ca68ba070115520,21,47),(0xff2bcc84b7f2c146db540,21,59),(0xbd804caa45dd911fd5c7e0,22,52),(0xc689a6db739f560ebeec0,23,59),(0x482ecaa2ef61eff73364a0,24,59),(0x17924af38c841fed488900,25,25),(0x4b160f6552624edabac80,25,32),(0x62eda757d3dffa4e7071e0,25,45),(0x448239aa5c54ae6efccce0,25,55),(0x34427714d6b2043336cb6,26,43),(0x25b25a15bdd4116154fa0,26,52),(0x3298216bdd2fcd57a0956,27,43),(0x1dc310100fffde04b82ca0,27,53),(0x1217beb3b13993bde1796,28,43),(0xc73a0553ba521510a96d20,28,59),(0x27ffebf6f495aa7d3b1b60,29,45),(0x1d46468b2a169f7a83de40,30,30),(0x34216d3ab1d53845713840,30,31),(0x68061725e7310ad655b16,30,43),(0x1a1f62af0345c9aae9eaa0,31,46),(0x330731e98697a53bae55c0,31,47),(0x8e53630ab31951db61bea0,31,53),(0x1121ba8e8b9c0a7268e56e0,32,45),(0x306bf3859745c6ed5c1060,32,52),(0x62a9a36525f3c5f952d80,32,55),(0x8438dedd007f1b6af144a0,33,51),(0x112779d9df982786074ac0,35,38),(0x26a910bfb317c8c05f20,36,42),(0x1b777792e778f0f2e72da0,38,51),(0x3fe73fd36ede5ad016f0,38,52),(0xf258fd5bed8084291c190,38,54),(0x367ac5267c6a8b4aa4610,38,57),(0xe5d433c6582139e56e10,40,43),(0x187f0744bbd7a6388535e0,40,47),(0x45025d253dcfb27356250,40,50),(0x33a2d1cce993908123d30,40,57),(0x2b4962b3c6da99a3bb3f0,41,47),(0x61e5360d40dda76e38040,41,51),(0x7af00cf649f8cbe3e90,42,43),(0xc1e1aaaaa194e62f3f710,42,47),(0x195ec0f1223cc8439eb800,42,52),(0x1886f4a953bb96908c780,42,58),(0x5bcded4c1b6331efe3280,42,59),(0x13082f109f99f136a6830,43,43),(0x6f8ca97d87167b91ee93,43,48),(0x51639ae50c73e04436e0f,43,53),(0x506404f32c15ac8337ae10,44,55),(0x1d0c8e9e705b7e4e009c10,57,57),(0x3be0d38ab13ce9fc83b0e0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5080

namespace W113Vega13.C08.N5082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,22052,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,23179,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020136012f012c06]⟩,⟨2,0x36e86,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201360135013006]⟩,⟨2,34887,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x20467,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x1fc4b,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360132012f020608]⟩,⟨2,60445,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,42726,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1360132012f060130020604]⟩,⟨2,46983,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1360132012f020608013002]⟩,⟨2,47929,0x1010210101100,[.raw 2 0x1df775f 23 0x136020a340a320530052f0a2d052c021f061d02191913]⟩,⟨2,8777,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x1ec7e,0x1001011111002,[.raw 2 0x1f7557f 23 0x19381931012b012832233206320d01330132012f022408]⟩,⟨2,94894,0x110100000112,[.raw 2 0x35dffd7 23 0x1330132012f02240819381931012b012832233206320d]⟩,⟨2,4826,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5082.length) := [(1286,0,0),(2096,0,1),(1951,0,2),(2119,0,3),(2181,0,4),(2047,0,5),(2381,0,6),(2561,0,7),(2037,0,8),(2325,0,9),(2671,0,10),(2237,0,11),(1981,0,12),(993,1,1),(2455,1,2),(2315,1,3),(2051,1,4),(2759,1,5),(1675,1,6),(1991,1,7),(2055,1,8),(2791,1,9),(2289,1,10),(1867,1,11),(2893,1,12),(1076,2,2),(2375,2,3),(2172,2,4),(2160,2,5),(2132,2,6),(2454,2,7),(2334,2,8),(1868,2,9),(2172,2,10),(2630,2,11),(2412,2,12),(1145,3,3),(2164,3,4),(2263,3,5),(2224,3,6),(2248,3,7),(2273,3,8),(2224,3,9),(2198,3,10),(2212,3,11),(2234,3,12),(0x33471,3,13),(0x6c4fb,3,55),(1211,4,4),(2382,4,5),(3112,4,6),(1788,4,7),(2240,4,8),(2214,4,9),(1878,4,10),(2650,4,11),(2410,4,12),(1102,5,5),(3058,5,6),(2264,5,7),(2460,5,8),(1650,5,9),(1782,5,10),(2610,5,11),(1476,5,12),(358,6,6),(1512,6,7),(1578,6,8),(1898,6,9),(1708,6,10),(2498,6,11),(4040,6,12),(0xc1bba,6,29),(0x2814fd,6,39),(50521,6,46),(0x1165f3,6,47),(0x1bdce6,6,55),(1312,7,7),(2300,7,8),(3164,7,9),(2774,7,10),(1078,7,11),(1666,7,12),(757,8,8),(2146,8,9),(2494,8,10),(2662,8,11),(3564,8,12),(666,9,9),(2754,9,10),(2726,9,11),(1812,9,12),(1486,10,10),(1390,10,11),(1464,10,12),(0x115ea8,10,56),(941,11,11),(2662,11,12),(644,12,12),(0x216a14,12,45),(0x301da0,12,47),(0x4db4f9,12,52),(0x56b82,12,56),(0x1100da,13,51),(10716,15,43),(3852,16,43),(0x5663d,16,56),(6635,17,43),(58955,18,52),(9250,20,43),(0x4c0b0,20,49),(410,22,43),(697,23,43),(5623,24,43),(3074,25,25),(0x43c01,25,51),(330,27,43),(6389,28,43),(13140,30,43),(0x1ec63,30,51),(16146,30,56),(45854,31,52),(14577,31,56),(0x64d14,32,36),(0x1a150,32,45),(0x16d531,32,51),(58592,32,55),(53386,32,56),(0x2863d,33,56),(17693,35,43),(58469,35,45),(68533,35,47),(0x16c2c9,35,49),(0xe9817,35,52),(0x3414f9,35,56),(0x45efdf,36,47),(0x3546c0,36,51),(96589,36,56),(10578,38,51),(0x1f2c9,39,45),(0x10016e,39,49),(1338,40,43),(982,40,52),(37362,40,56),(0x29d22,44,54),(0x3c852,45,50),(0x26af9,45,52),(0x6868e,46,49),(0x13c4ff,47,47),(0x1b0fdb,47,50),(0x1e135f,47,51),(0x123ff9,47,53),(0x1e7eb,48,51),(0xde2c4,49,50),(0x14969b,50,50),(0x2949b7,51,52),(0xf8497,51,55),(0x66c81,52,52),(0x331df,52,53),(0x7fd93,52,55),(0x46d55,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(218,![8,10,-10,0,-6,19,7,-36,30,30,10,-40,-5]),(1330,![8,6,20,0,-13,-40,2,-8,19,6,13,9,20]),(1898,![13,-8,-15,0,17,-1,-40,-6,8,-9,-2,-3,20]),(823,![10,1,-4,0,-23,-10,-29,40,-12,15,40,-23,-24]),(1025,![3,-12,12,0,-3,13,10,-33,24,40,-13,-36,-4]),(466,![6,-5,-8,0,0,-40,-19,-6,38,4,19,4,32]),(1095,![0,19,-6,0,1,-23,35,1,33,-15,-9,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t5082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5082

namespace W113Vega13.C08.N5084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x35d516b7515cd38eccd6,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x2ef2adeb08e8350c414a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x1376350868c86e74d928,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1940372088152ee2f316,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x1f1b7619e4912e8ff7b4,0x1000110121100,[.raw 2 0x1fd775f 11 0x1934012b01261907012e02]⟩,⟨2,0x1b7004703c6784d4c740,0x111020000011,[.raw 2 0x357fff5 13 0x137021934012b012632061909]⟩,⟨2,0x7f94d02cc448a665e54,0x211010000011,[.raw 2 0x3d77ff5 10 0x137020130020c020606]⟩,⟨2,0x3e3424af6302b0b5779e,0x1211010000011,[.raw 2 0x1d77ff5 10 0x137020c040130020604]⟩,⟨2,0x224cf1799f10cea59832,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x31c182a29ca92844cc4,0x200101111100,[.raw 2 0x3fdd55f 10 0x1300206040137020c04]⟩,⟨2,0x4eaf7737d951bb0e0ae,0x1000121111100,[.raw 2 0x1fdd55f 13 0x1934012b012632061909013702]⟩,⟨2,0x680f9283922a84beb8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x16b007bc02a42e380cde,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x54686e9b1606dd3fb496,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x4c080fc28affb843a12,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x18a99bea105024d9b9a4,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x9cfd50363d7909d864,0x101001210011,[.raw 2 0x377ddf5 23 0x41390a3805323730372e412c022a021b34197d13013602]⟩,⟨2,0x4b6190b8a7444421d718,0x110000001112,[.raw 2 0x35fff57 28 0x13902092b0e2a0129092601c8240a21281d5a193218018c1704bf15]⟩,⟨2,0xc13a71d0c6d4ac7d7c2,0x110001001211,[.raw 2 0x35fdf75 23 0x13902060419381934012b01260a1d0a1914180a0e3211]⟩,⟨2,0x41f67c65a00f80a9d52c,0x210000001111,[.raw 2 0x3dfff55 39 0x13902643801963701c83401af32193004d82d192c0328252601fa240a1e02a21901b41006b91b]⟩,⟨2,0x12d5228299f04a5fe798,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x26df01f3d310d2c633e,0x1100101010012,[.raw 2 0x17dddf7 25 0x132022404193919361931322f192c012b0128322332063213]⟩,⟨2,0x178923dc59d775a0d60,0x11010101102,[.raw 2 0x3d7775f 25 0x193919361931322f192c012b01283223320632130132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5084.length) := [(0x50b30d73e2b2490a10a,3,40),(0x2124e0584642b0068ee,3,42),(0x15395c092adfae6d56e8,6,38),(0x12e14892074e12e2e7e,6,42),(0x4171d8c8a8cf2e029b30,13,14),(0x12ab6e3dc700cafeb7c,13,40),(0x2f22e81492adb4c5d63e,13,55),(0x71dd10e0d3854c3aa6c,14,53),(0x32d5c5273725f81e9750,14,55),(0x484f7db3d21de72e414,15,36),(0xb5e576bc3aab5b03f452,15,57),(0x1132fab09b0774f3937c,16,36),(0x65536f5a602b16c089b4,16,57),(0xeedda5ff0af634a7088,17,44),(0x5d6439865f943d15aea2,17,50),(0x11f0b4ce7298154f40f2,17,52),(0x3d69e16b4dac433b449a,19,56),(0x278bd29649cbb0d32980,20,23),(0x817c4441eb78c60e613c,20,47),(0x7788fc5ed5b21eb77576,20,49),(0x381883c73df0f7b61af4,21,29),(0x979267269baa78be83ec,22,36),(0x39069bc87a88d4323e3c,23,25),(0x1d60d28da02ef33844ec,24,25),(0x301250d088707968c6,24,43),(0x3f3643928128603d1530,25,25),(0x2f4ecf67462e8eef40e0,25,27),(0x2bf3abb3167ea845f40,25,29),(0x3e6af683e146fe68b88,25,42),(0x588e095c082e5faa5d2,25,43),(0x2ed9de9ea393ceb86a74,25,45),(0x2f7d636faf6e07a54746,28,45),(0x11f22e186429a5a200bc,29,29),(0x352be50a370f6260272,29,42),(0xcc9ee4a007f72df27c64,29,45),(0x6b365e687130b7b56f0,30,31),(0x33e7d741df9a1664a694,30,32),(0x465999314e58dc056ac,30,54),(0x2f1b0b24b69d083960b8,30,56),(0x8493dcc8c683a0580612,31,57),(0x37f2ace9958a3b5bbe4c,32,32),(0x99d09544fad1111b9a82,32,45),(0x547705a2e23a34963042,32,52),(0x1b1b1d2a47c6bb15ea7c,32,56),(0x5307128b04fd693c36e8,33,57),(0x28484aadc8ababbf8a,35,43),(0xd31a2ad6be2efa98b1c,36,38),(0x1484f854aa77d5cc03ac,36,40),(0x2ec6e89e4d2be0fd4262,36,41),(0xce3dc832ceae639996,38,40),(0x8560a803118d2721d0c,38,52),(0x12e9493223e82a008126,38,54),(0x15e6f45295e63df398ee,38,57),(0x4896abaf32e351269b6,39,42),(0x130481efa7629a02250,40,43),(0x63694bd23a263dc3220,40,54),(0xa64e08f9c9473fd17f3,40,55),(0x21a39f5c7b1d5111f30,40,57),(0xcb812eae858dbe9a78,41,56),(0x17c7168dce37cc81c0e,42,44),(0x2e7f2b69a27167db0d04,42,52),(0xf5387b256b30dab7657,42,57),(0x10cdaad2bf6ee122fee6,43,50),(0xf92b37f591f00d879b0,43,51),(0xef53a7b19141df329cf,43,52),(0x76d633e1a50c409c244,43,54),(0x9aa51dac2b408dbee99,43,56),(0xfdd2e4445da7106cd0db,45,46),(0x40cd67fa2f0dd6b0a611,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5084

namespace W113Vega13.C08.N5087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc9f5c070a7d8be1f24,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x5909330f6962c0a024,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x84dc8bbb729ff2b394,0x101001021011,[.raw 2 0x377df75 31 0x13a0202933b01963801af360b2b012a019624501d018c18320f3c0d03c215]⟩,⟨2,0x3cca5e481364bb6cb2,0x1010110120100,[.raw 2 0x1dd77df 31 0x2933b01963801af360b2b012a019624501d018c18320f3c0d03c215013a02]⟩,⟨2,0x3d8e43a31c4feb2526,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x133cad47bf8fbdfacd4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x594982492156632d5c,0x1011010001211,[.raw 2 0x1d77f75 14 0x12f020c020306013b0130012d06]⟩,⟨2,0x68e27e60d00dc0c09e,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x14c7cc48f9533fcad96,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x78bafba427b3aae70,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1e2a5478a2ff89d07a,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0xbdf883b19c21605e56,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0x57a2bb1d8a4ccac3f4,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x250833632fc2b48948,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1012a24cf93d5bc1734,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩,⟨2,0x13ea2333e6ba2bff020,0x110100000112,[.raw 2 0x35dffd7 21 0x1330132012f022408193b193a1931012b0128190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5087.length) := [(0x56463e06a3713102d4c,6,20),(0x1119cf40a74981759d4,6,24),(0x109d4712f2116a856fd6,6,47),(0x8ec0c535471e0ecbee,13,54),(0x5809b86724b05a37770,13,58),(0x66096050154e696580a,14,50),(0x9e4efaa537faf0bd46,14,51),(0x3dc63c15c77beaaca84,14,54),(0xce6f1d21ff5ac18988,14,55),(0xc665925be6ae190604,14,59),(0x28c87cd842b47b04cf0,15,54),(0x2779ed66be6ac967b82,15,59),(0x1bc190b5f519ca702e,16,43),(0x809e16c8043f73d89a,16,51),(0xff950f2f7bc7b5907a,17,56),(0xa6c79f108f9df199b0,18,52),(0x268dcdaf268894fefaa,19,56),(0x1fcdefbe07288ad7adc,20,51),(0x7b308afcd47f7c64b32,22,52),(0x22c54060a2c2f05bdc2,22,54),(0x687b4f5feb5a833b068,24,36),(0x5f13afed0bddb5880,24,40),(0x1f50a99c54b632b0098,24,45),(0x16eec9c97883e0de39e,24,59),(0x26d44ccbb7d41dc5b4,25,43),(0xb3fcadeab380243cfe,25,52),(0x121c21e6f2c6c8c3574,26,54),(0x2e3bc4f127444963bee,26,58),(0x32ffe4d23a227c8201a,27,51),(0x1dfcd3398d37a371acc,27,54),(0x2475d358fe731e0591e,27,58),(0xf44530e9c388f7abc,29,43),(0x5bc649025b338200d7e,29,45),(0x450a5a03785ec880d26,29,47),(0xa71bacc4bfa33ce884,29,49),(0x2641e8a2cc62d503bc2,29,59),(0x6206d1bd563fefe6c80,31,36),(0x25ebbb6eaf93dff5a6,31,47),(0x2458ca083fa1f8bb0c,31,51),(0x3a9fad146809dc79de4,31,55),(0x43139ad0172a8472858,31,59),(0xd2d3c6c6def9c493ae,32,45),(0x803d032abdb976fa1f8,33,36),(0x2a615cd413c56b75368,33,51),(0x4e92d9cf6bb46c313e6,33,56),(0x62ae2942745dfee3a38,33,58),(0x2357cd9b7d32c17d00,36,38),(0xd3e34da98fb2ffab4,36,43),(0x1017ebab66270effeee8,36,47),(0x45763d0f7dc5f507864,36,48),(0x43819a1d2fcfe6e49f,38,54),(0x79c2088cfcf605dbdc,38,55),(0x361ece86b621db6df8,38,59),(0x55ffdb909c7364cfb,40,43),(0x209b49a9638903f039,40,58),(0xff6eae3fc51feee3f,40,59),(0x36953dc982284635c5,41,58),(0xc01ad0a746b24625c,41,59),(0x42e562e925dd22da09,42,51),(0xa434f738c1b90cef7,42,58),(0x424e0faf4032e0a436,42,59),(0x3b670fb83c9e48858,43,43),(0x329c6167c32fc7088c,43,44),(0x150465540883eeb13e9,43,50),(0xedb4ad653a9f9dcf6c,43,51),(0x134c1ba34719ea6789f,43,54),(0xb88a4c325ede096e93,43,55),(0x7d286b0ee3bc8da571,43,59),(0x3ebf06c44b6ffae775b,45,47),(0x10ff04ae4f5f82800775,47,47),(0xab9abe6d06da46d176f,47,50),(0x1593e160ef6baee1c969,50,52),(0x1d457c7f7e09eb136ba,52,55),(0x13065b0c6accb1f45574,52,56),(0x60eaf1bc93d1f4208a1,54,55),(0x4e981df19b610d69744,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5087

namespace W113Vega13.C08.N5091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5ce3144d0a540e95e80,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0xbd122b8d35d87683c4e60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2bd0b1fdb9a9489a57340,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x44ab544efa4acf858e580,0x210110101100,[.raw 2 0x3dd775f 34 0x2933d02f73c01e137048d337d31012a0c2807260a1f1e1e0a1a5a1007cf19013202]⟩,⟨2,0x26433a4fee80ecefbe8040,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x27e493d3e5cc799b1cb20,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x296a996839532955bedfc0,0x1101001010012,[.raw 2 0x177ddf7 40 0x1320202c53e193c03a938193602c53302de2f1d2b0e2802de270a2001aa1f01aa1701aa1608fe1b]⟩,⟨2,0x10f5e8522fd4532a8b8ea0,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0x31350909d4cf32df1fac0,0x102001011011,[.raw 2 0x37fdd75 19 0x13a020139013801360131012f012e020c020f]⟩,⟨2,0x59b1b2f63cbade853a880,0x201001011011,[.raw 2 0x3f7dd75 23 0x13a02193e4b381934012b01280a180a100a0e140d4b13]⟩,⟨2,0x18cc52dc49fd4e220e24c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x5271a7cf8c707e28e400,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0xcdc1d6b447ab6fb8fc7c0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x38d454e7027ab63aa5440,0x111001210001,[.raw 2 0x357ddfd 19 0x193e193819314b2e012b01283223320f013402]⟩,⟨2,0x37bfabb56f7c6d59fdd80,0x1011010000211,[.raw 2 0x1d77ff5 33 0x12f020c040f3e053d053c0a3a053805321430052d02210820021e04190411321b]⟩,⟨2,0xbdd2c528e3d0de19fac00,0x1011010001211,[.raw 2 0x1d77f75 31 0x12f020c0203060f3e053d143c053a053919381e32052f0620021d02191e17]⟩,⟨2,0x116444356c6ebe2ea0ddc0,0x1001011210001,[.raw 2 0x1f75dfd 23 0x193e19391932192f012b01283223320f01340133012e06]⟩,⟨2,0x595594eb0d66339874c20,0x1011010100102,[.raw 2 0x1d777df 25 0x193e19381931322f192e012b01283223640c3213013a022404]⟩,⟨2,0x1790641955d69dc702d6c0,0x110100200100,[.raw 2 0x35dffdf 21 0x13802193a1934012801260a2118190a1614033c11]⟩,⟨2,0xaea106e91add9a5198ac0,0x1001010101102,[.raw 2 0x1f7775f 16 0x13e013b012f0223020c0a012e022404]⟩,⟨2,0x2387db79a6a75ff621940,0x110101200100,[.raw 2 0x35ddfdf 37 0x13e0138012e06643a323732343232082b032864233c191e180a163214281001c80302931b]⟩,⟨2,0x918cf0cf53be4ab08a3e0,0x100100110200,[.raw 2 0x37df5ff 18 0x13c0138013206013e012f012e020c02030a]⟩,⟨2,0x42d6a56ae70e1c861bb40,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0x663d4386134ade153fe80,0x110100001112,[.raw 2 0x35dff57 27 0x13a0133012f0224020c0a193e19391932192f012b01283223320f]⟩,⟨2,0x1d4f408c16cd91a257b60,0x1011010000112,[.raw 2 0x1d77fd7 30 0x12f020c04643e01c83a64386433092b042801c824321e2819321202c515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5091.length) := [(0x1715936ce274dab7ac5ce0,3,38),(0x27544b559c390af05e97e,13,43),(0x3fbf60db1d9abccdbdeac0,13,51),(0x2ff4bb5d395ed5d7af5a00,13,54),(0x76cbb0b644a3a1c94c5700,13,55),(0x1d2fb50aa48f2e0d4f7920,14,54),(0x56f27178a303729bcf3e0,15,43),(0x37cbac7a4018f924d8bf80,15,54),(0x74f0045765f47e90119c0,16,16),(0xfd2a7857d4c3e55cdc460,16,50),(0xf2cd432d30aabd03fa380,16,55),(0x7371bee7d84d6ee7019de0,16,56),(0xd9934f1ed5d494cf38f6,17,43),(0x3645850722baee64579bc0,18,20),(0x87d7a8cb0317234a7aca0,18,43),(0x778f544ddb5c657752b80,20,20),(0x8cf6171e14566ef348960,20,45),(0x245aed85a4301ee8c619c0,20,49),(0x16b52e88335bd1b1d2b2e0,20,56),(0x8335b14c389da01008240,20,62),(0x6cb7e4da88eedd3a4aaa60,21,47),(0x3abe697319cd253af0c1e0,21,62),(0x39e3ee1c5ab25178dd190,22,43),(0x2d0bebf8a7474dffe1ad80,22,47),(0x6f6b9d338405957ab6fa40,22,52),(0xcff269748e505cf60a460,23,47),(0x6424e71e31d63859fa2300,24,35),(0x46349a15f10b1eaada26a0,24,56),(0x475b78d2135b338599600,25,25),(0x5dc3c6c79ec48d79e109a0,25,44),(0xe017e9274bee7f9623420,25,56),(0x28ce52d92c057427a0740,25,58),(0x82226c53cfd7124b6a89c0,26,62),(0x1ee73932d541fc7cbcb680,28,47),(0x34d8441befd71a25843000,28,62),(0x2950c45e263c22479014c0,29,29),(0x6599be7db773e873d35140,29,47),(0x6c1381100718c46c8f8160,30,51),(0x112d585d310ec5be1bc1c0,30,58),(0x55fa98202c639a3be8cf60,31,58),(0x3584cd41e51e6522d7600,32,40),(0x507158142e8d5cd63de100,32,45),(0x14ea1ba2878ad771481f80,32,55),(0x56d5aabcc1af2ec287ae60,32,56),(0x200f2cbf84e3357b969ae0,32,62),(0x389ca2dc84df66cf31d320,33,51),(0x3a876af9426d44d50d7b00,33,62),(0x1373592221a8e5310e5c8,35,43),(0xa59dfa7da5baff2fe70,38,38),(0xfe3c5edb5ea14f259d1,38,43),(0x14922d988875b003058c0,38,47),(0x5385d757a4b45172fdcd0,38,58),(0x87f44886d7ca802ecb880,38,62),(0x23b76a432477bad6a8d3a0,39,56),(0x7a2014f99d89aa79e4860,40,47),(0x2787224985341093e8770,40,58),(0x50928e7cb1678204efdc,41,43),(0x3d38edc999c117c0cd770,41,56),(0x571a638011af87f7e3f40,41,58),(0x1555c98db81a8b2d67a0f0,41,62),(0x1b7693c8a92bb24ecdaa0,42,58),(0x334f322c59c476ea17e98,43,46),(0x4e498370187e886636801,43,50),(0x88d7ffa445427be03988,43,51),(0x2966cc843bb812860ea48,43,55),(0x196a328cdfd0ed5c17830,43,56),(0x8d0eab4865f0b5934a6670,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5091

namespace W113Vega13.C08.N5094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb72f45afac3721e186af2,0x110020000111,[.raw 2 0x35fffd5 8 0x13f020139020304]⟩,⟨2,0x66ec9502b96da99ba96c,0x121000010011,[.raw 2 0x377fdf5 8 0x13e020136020604]⟩,⟨2,0x78a578154351bfae3d6f4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x210ec6e7130a8facefb90,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x18065a950c32a4c347478,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1a4973e80b3a9a9537a26,0x1110201011001,[.raw 2 0x15fdd7d 18 0x1400136012d06013a013901380134012f0a]⟩,⟨2,0x5940ac3ba5cbc2a45ef8e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x25782451943bd540006aa,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x45f370024821bf7d0f2ec,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩,⟨2,0x58384103ab25ec51759d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x2040aa31eec3f8e214620,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x44e6853c7440ff44cf26,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2201f42ef6083866cf180,0x1211010001011,[.raw 2 0x1d77f75 16 0x1400137013106013c01380132020608]⟩,⟨2,0x141df7bb626e7a7c8fce,0x1012010001111,[.raw 2 0x1df7f55 14 0x1400131012f06013a0139013806]⟩,⟨2,0x9fa1e223671a8d876458,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x13494e71db9ea299d6e46,0x1010210101110,[.raw 2 0x1df7757 39 0x2ac4001963802c53604f134062b012902ac2701fa240a213c203c1501f014780d0adf1b012d02]⟩,⟨2,0x2068f6c6bf6a0864009d0,0x1001010210011,[.raw 2 0x1f77df5 31 0xa3e053b05380a370532012b161908180416021402130a103c190133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5094.length) := [(0x9af3d3c43502fad4ce120,6,20),(0x2d5434c1276e084eb1860,6,21),(0xcad02eb284499f9e273ac,6,25),(0x1d41ad9333d094d70db94c,6,29),(0x1ed7640e6773d6ea73b3ec,6,30),(0x516e3e897505093a720ec,6,38),(0x1ab788f362e0bfde4aab8,6,41),(0xafc94eb1143da150e99a0,13,58),(0x91dec4ad72351097c7b50,14,55),(0x1b77b807e2545597930b2c,14,64),(0x167eb8e60c61be71f4cdc,15,56),(0xa38112eb404c67b48d2ae,16,52),(0x1808cb259b51f1a6d8d498,16,56),(0xcebcccfc886ace1e266e4,16,64),(0xc4f1ee007360d5227f014,19,56),(0x19743beb1a4d7f2ecc6c0,20,23),(0xab933fededf754a79b8d6,20,47),(0x27162e49f0230f0cdb3f6,21,52),(0x122074890782bb3bd6dc64,22,52),(0x30e04a2730ed7e6e068a8,23,25),(0x776246fdd4d8fcaaf9850,23,29),(0xb636bb82b9bd9a3074b86,23,39),(0x106e8a9695f9f65876469c,23,54),(0xd119aa7d5b611c80d304,25,33),(0x11b326a901a0a77b185e6,25,43),(0x51371107e9cbef560cdd6,25,45),(0xf5376db721461286eb62a,25,49),(0x7f90ae36a3f97bc95bf2c,25,54),(0xcfbfd2ec987c3e18bb2d2,26,58),(0x72eecd1281ee35fd468fe,27,58),(0x93957c0dc3cf8a9dd502,28,58),(0x2d8e07de333ad7ea78bc0,29,29),(0x1552776fdc087cfcf73ddc,29,47),(0x499599175e508ce7d0ebe,29,51),(0x9b728e07e603a9d51400c,29,58),(0x4305179d6863ae65c1d90,30,52),(0x48c8243c99c8e3626ac6,30,56),(0x800e509db8b89c12b91c6,31,55),(0xac00fdb09bbd0fc7bd4e4,31,56),(0x440e57a13bac0fc8fc444,31,64),(0xdb9983caa49a8c74b97e,32,44),(0x74193e049d3a5c9a44cca,32,51),(0x135b1ff0a95dca7021be0,32,60),(0xd5d714d614ed9ba24970e,33,56),(0x143167effd1f69ee155042,33,58),(0x8539f608c0279ca1ef72,35,38),(0x3aa481e03468f31c11f6,36,40),(0x270093a49d245f693a8aa1,37,47),(0x6a998ea339df3c7576b2,38,58),(0x21d787de4ff0f402f2e7,40,43),(0x7ca1391088d8321722c1,40,47),(0x4f40fe382d0973dd3839,40,52),(0x1a8f5b9ac17d0da8d8634,40,54),(0x289bf38c6a29425f6db99,40,64),(0x453eb5ad7c268a233ee8,41,52),(0x18f12077d400f1628b6a5,41,56),(0x291e03279bd92554d3d41,41,58),(0x21d42ee659900eebcf848,42,52),(0x11f44dd22d61dba98c81,42,58),(0x6e4db41d771426abba82,42,64),(0x1d8efc003fab3529329a2,43,44),(0x1078b2f96cad131045b51,43,50),(0x1573ce63a127b8da63689,43,52),(0x1afd1e790bdaccb487025,43,55),(0x2e421cf3a53c2c13064fe,43,56),(0xe4f99f8e348394bb5bba,43,57),(0x3a2e1f83c63f4a697e147,43,64),(0x9f530dab9f731570145e3,44,51),(0x2b67a5e7b22c90db9f7f7,47,53),(0x10be7ddd75713be83a7fc5,51,60),(0x42beaf0cc45dc43ea6f928,52,64),(0x2dda4b0ce99973c0cda3e,55,63),(0xc491f91148cf982afc34b,59,64),(0x262b0c42212e3ad7bc8dc8,63,63),(0x40601331f788160f960fc,63,64)]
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
theorem conclusion : AffineWireTree.Solves t5094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5094

namespace W113Vega13.C08.N5097
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5097.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4aa47a98a09a066f5496058,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x2fec4f32a649a3f14743ca,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x282d0715321f1c2e35cc83e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x370e02d3ccbc66c27a0706,0x1101001010012,[.raw 2 0x177ddf7 30 0x132021942324032367d33192f062b012832271e1f1e170a16141501c819]⟩,⟨2,0x14fb12d43ca90edb71c4828,0x121000010011,[.raw 2 0x377fdf5 8 0x13e020136020604]⟩,⟨2,0xb8418b644d91d2b7c5df34,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013102]⟩,⟨2,0xbc83a0f03fa9bfff87aa76,0x110201011011,[.raw 2 0x35fdd75 31 0x3742053b0a3a2d34022b02211620221d0217061428035f1701400136013206]⟩,⟨2,0x2e399533c6d58ea8df06f5c,0x1011010000211,[.raw 2 0x1d77ff5 33 0x1360132012f0619422340053d0f3a1e3414320530052d012b1c20021908114119]⟩,⟨2,0x99e9e477d5899f9f0fd55d8,0x200100111100,[.raw 2 0x3fdf55f 13 0x1300201420132012f01250209]⟩,⟨2,0x70ff0d8b0d9aad8df876a4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360132013006013502]⟩,⟨2,0x1fb13767d6786e780de0986,0x110020000111,[.raw 2 0x35fffd5 8 0x13f020139020304]⟩,⟨2,0x8274835a7959789a583cf6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0xf26cef9ab02221d77b9aac,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0xb96744180fdb802c6e46c2,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1b3108a95be1a05313c7e56,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x4875795abb5a210141e6cc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩,⟨2,0x1119e0e27fab501d688d4a2,0x210010000111,[.raw 2 0x3df7fd5 10 0x13f0201360132012c06]⟩,⟨2,0x2912e7c4c5fa0774140e85c,0x110020001111,[.raw 2 0x35fff55 30 0x5a425f3f053c3c3a19343c33372f012b02210a2018180216019b19013902]⟩,⟨2,0x1e38e86e78ff099561d7110,0x110200001111,[.raw 2 0x35fff55 14 0x1330132012f022402030a013902]⟩,⟨2,0xbd76e40eecc96ff2211868,0x1101001210001,[.raw 2 0x177ddfd 19 0x193832321931012b012832233206320f012702]⟩,⟨2,0x164c11715ddd3f556a1fe4,0x100101011012,[.raw 2 0x37ddd77 25 0x13a0224041938323632321931322f012b0128322332063213]⟩,⟨2,0x864107642350aa889d0b0a,0x1012010001111,[.raw 2 0x1df7f55 16 0x1360132012f020308013a0139013806]⟩,⟨2,0xe2036efaef5a1ef1fa9d7c,0x100100121100,[.raw 2 0x37df75f 6 0x13002014102]⟩,⟨2,0x138e1b49cac28bea6d6c94,0x11010101102,[.raw 2 0x3d7775f 23 0x19331931322f012b012832233206320332110132022404]⟩,⟨2,0x78fecf4d6eb211f41dfaf4,0x1011011020011,[.raw 2 0x1d75ff5 6 0x14102013002]⟩,⟨2,0x22a24eb5d799e42525ec428,0x1010210101110,[.raw 2 0x1df7757 28 0x2d422d41283805365f34022b1420021d021526140410019617012d02]⟩,⟨2,0xf1c74373c7f84cab0eb888,0x1001010210011,[.raw 2 0x1f77df5 31 0xa3e053b05380a370532012b161908180416021402130a103c190133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5097.length) := [(0x2c40f8b12181c118e8e3644,6,40),(0xaadcc72ad90d40893a8660,6,41),(0x532ac1748ec4addee45ff46,13,66),(0xb19b19c125d36c8652ae32e,14,47),(0x97d0ed110ef1b9f3dcf0c2,14,50),(0x392c1fbac3ff5d74d1559be,15,58),(0xc0935cb3423d22aa3f54944,15,66),(0x778e706573d7abf1a7eaee,16,43),(0xa67e692f0424b7a2e07d458,16,52),(0x15f9ea8896fad2b97b2b15f8,16,56),(0x8d9a7ea161a7fe95b7e48c0,17,50),(0x147d57f503a7011acb07696,17,52),(0x25a09419f5b995b22930b08,18,32),(0x8de1be5254ee22067ff3d2,18,43),(0x83ca108fcf8c2484b73a70,19,58),(0x78ff973719b795204be3a1c,20,23),(0x4e26155729fa7352f97494,21,25),(0x3a2cc5b591f372ff4d4b09c,21,29),(0x1ac0895df7823a906c4e9bc,21,47),(0x6f4a72cfa4e911f7fb16280,21,52),(0x5a9c909ca95a085395e196,21,64),(0x5a147759c54324ba7e80930,22,52),(0x1c49c8badd662a1cc46c38,23,32),(0x385509773d548f15fc01946,23,54),(0x18203efa7995044149cb98,24,43),(0xd07e9d6e6a3a53862f7b26,24,66),(0x16f3ce436adcb37762199d8,25,31),(0x4257e87963facaf83be2564,25,32),(0x5003e87be39c6eca409b30,25,33),(0xc03e9e40b20600bc6fbc44,25,43),(0x23bbbea3549b597f23cfa80,26,52),(0x42cfa1eeb0b1861cfa698be,26,58),(0x3d2a0a928a8a526764b5838,29,29),(0x3f472e785761d0f4d12fc74,29,45),(0x9a4ed60026637c7f9404f72,29,47),(0x1fc4d9e210238a7e66fcac4,30,56),(0xfcd0a0e14ed9848b088008,30,66),(0xdcb1de618c3e933d63c3aa,31,66),(0x7e6db21363f3c5da9adad60,32,32),(0x7afe384510125ce9d7141e,32,44),(0x2d50218c496bcc2bc0b717c,32,51),(0xa3fd34a5f741c6e1949fc44,32,52),(0x196d90f45ef375729becb68e,32,64),(0x105873a450146b71a00f0aa2,33,56),(0xa8be099d78a24d4d2d0f62c,33,58),(0x19edbbe1fadd96d2e92fc2a6,33,66),(0x54f5b784f86c3f6ad06ab1,38,58),(0x6e7637f34e690769c0205,38,64),(0xe74aa849cfc452bbf746b9,38,66),(0x1a313985d01876349c4e07,40,43),(0x44ffe8dc28d62b1b7c43be,40,47),(0x459db4cc5bd0d10da19a72,40,54),(0x2d36994a28f020e811a80,40,64),(0xd1c3f76addbfebe4de7d3,41,43),(0x16ab74b2344e3cfa6743cec,41,58),(0x1d5d7566e7010c5a05dd15d,42,52),(0x4c41879b867dc0e1f6ce8d,43,44),(0xb7c180801418b25a5c6b39,43,48),(0x570fe50056a3e6e1f4e2a0,43,50),(0x1a8d9da1c6270c72dca1cea,43,56),(0xcd651005ffed441af2158b,43,62),(0x41fa40d0ace34349d92938,47,53),(0x854df8343926bacbf445b39,47,55),(0x152cc2926924ad9309a9ac9a,63,66),(0x52c393b51edbadae69d993a,64,65)]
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
theorem conclusion : AffineWireTree.Solves t5097 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5097

namespace W113Vega13.C08.N5098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1866e92,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020136012f012c06]⟩,⟨2,0xeca56c,0x101201010011,[.raw 2 0x377ddf5 28 0x19401e3c373a50345032502d012b0a1e361d0c1b0c1301f517013602]⟩,⟨2,0x5682622,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x1d36b06,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x1bd797f,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x1320201c83f4b3c193701e133323108280226461e28180a1003db15]⟩,⟨2,0x2d7ff49,0x1201001011011,[.raw 2 0x1f7dd75 30 0x1320203044b4001c83f193c643901c838042801261e1e0a10140f02f715]⟩,⟨2,0x14a8511,0x200100110100,[.raw 2 0x3fdf5df 16 0x13c0138013206013601350132020308]⟩,⟨2,0x526217d,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,0xad90cde,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x110424b,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0xbc7d6d,0x101001011012,[.raw 2 0x377dd77 11 0x13a021936012b012a1907]⟩,⟨2,0xa505b8e,0x100100110200,[.raw 2 0x37df5ff 18 0x13c013801320601360132012f020602030a]⟩,⟨2,0x47fd383,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x1ab6eaf,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401360132012f06]⟩,⟨2,0xb83cf2,0x1001211110000,[.raw 2 0x1f755ff 14 0x1390201330132012f022402030a]⟩,⟨2,0x3115308,0x110020000111,[.raw 2 0x35fffd5 8 0x13f020139020304]⟩,⟨2,0x2cb4e46,0x110020001111,[.raw 2 0x35fff55 8 0x13f020304013902]⟩,⟨2,0x2ac9aa6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩,⟨2,0x832245,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5098.length) := [(77122,0,0),(0x25e59,0,1),(0x260b8,0,2),(0x25a21,0,3),(0x25492,0,4),(0x25757,0,5),(0x259be,0,6),(0x25c75,0,7),(0x25658,0,8),(0x25bfe,0,9),(0x25b03,0,10),(0x2593f,0,11),(0x25af6,0,12),(75628,1,1),(0x257a9,1,2),(0x259d6,1,3),(0x25f71,1,4),(0x25586,1,5),(0x259ab,1,6),(0x2587e,1,7),(0x25587,1,8),(0x25a87,1,9),(0x264a4,1,10),(0x25ef8,1,11),(0x25ae1,1,12),(77275,2,2),(0x259a3,2,3),(0x25a6a,2,4),(0x256db,2,5),(0x259c0,2,6),(0x25857,2,7),(0x256f6,2,8),(0x25d00,2,9),(0x25f33,2,10),(0x259b5,2,11),(0x25abe,2,12),(77135,3,3),(0x25a1d,3,4),(0x25a7e,3,5),(0x25ab9,3,6),(0x25a9e,3,7),(0x25a8b,3,8),(0x25ab7,3,9),(0x25ab2,3,10),(0x25ab0,3,11),(0x25aad,3,12),(77268,4,4),(0x25f53,4,5),(0x259ba,4,6),(0x25a15,4,7),(0x25d6a,4,8),(0x2576e,4,9),(0x25285,4,10),(0x257a7,4,11),(0x258ee,4,12),(77343,5,5),(0x25ade,5,6),(0x259dc,5,7),(0x25a44,5,8),(0x2555a,5,9),(0x25a3c,5,10),(0x25f1c,5,11),(0x259b5,5,12),(77124,6,6),(0x25acb,6,7),(0x25a9b,6,8),(0x25a88,6,9),(0x4f4f841b,6,10),(0x25abf,6,11),(0x25ac8,6,12),(0x128b249c,6,13),(0x199bc106,6,20),(0x10945361b,6,35),(0x436481cc,6,37),(0xaa2ddc,6,38),(0x15c9c60,6,40),(0xb029abe9,6,65),(76657,7,7),(0x25d4b,7,8),(0x25bf9,7,9),(0x25fc0,7,10),(0x259be,7,11),(0x25a25,7,12),(77072,8,8),(0x25a01,8,9),(0x258e1,8,10),(0x25d25,8,11),(0x25a28,8,12),(76344,9,9),(0x25bc9,9,10),(0x26059,9,11),(0x25bd8,9,12),(76304,10,10),(0x256f6,10,11),(0x25b23,10,12),(76239,11,11),(0x25a4b,11,12),(77425,12,12),(0x48b0ed1,12,43),(0xbc54b8,13,43),(0x12a826b0,13,58),(0x198fac6,15,58),(0x55d01a7,17,58),(0x97aac92,18,52),(0x4961f85,19,58),(0xea730a0,22,54),(0x94ec0bc,24,35),(0x9fdbad5,25,47),(0x1063a4ab,25,52),(0x1794e57,25,54),(0x8872db0,25,58),(0x1160dc3c,25,66),(0x8625d69,30,58),(0x8d5dc2ea,32,36),(0xf27c36,32,45),(0x137b9eee,32,51),(0x98667b1,32,56),(0x20a67f26,32,58),(0x2ad07ac,32,59),(0x2d7c5530,32,64),(0x6675991,33,56),(0xc584cf5f,35,36),(0x530586a,35,43),(0x43204481,35,58),(0xf7157c4,35,64),(0x4eb0666c,35,66),(0x572e80d,36,43),(0x77ab417b,36,47),(0x4793b758,39,54),(0x19ca94,40,43),(0x9bdf3c,40,47),(0x423bbfd,40,52),(0x3323a23,43,44),(0x64a2c1,43,55),(0x22be527,43,57),(0x22986b7,43,62),(0x71886e8,46,58),(0x234549f3,47,55),(0x2b9955f7,47,56),(0x19f7f3e9,49,52),(0x2e1874b6,50,52),(0x898a22a,50,56),(0x10feb8df,50,64),(0x1f6eef2d,51,52),(0x4e9a520a,51,65),(0x5d65da15,52,56),(0x11ed7d99,54,60),(0x4c52464,54,63),(0x26af8665,54,65),(0x13f11557,58,61),(0x3269c315,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23861,![12,15,-11,0,-12,9,0,-28,40,36,14,-39,-11]),(0x1515d7,![1,-11,-4,0,-3,4,0,-25,40,34,-14,-25,-5]),(0xb84d9,![7,-33,-21,0,26,-8,0,-33,34,-40,29,30,-9]),(0xb3b86,![1,2,-24,0,-5,13,0,0,32,21,7,-32,-40]),(45063,![31,27,20,0,-40,-35,0,10,0,18,23,-11,7]),(0xd114e,![3,-40,-8,0,9,-8,0,-6,-17,26,38,4,2]),(0x8ab40,![28,24,40,0,-26,-3,0,5,-27,-21,-2,-1,-10]),(0x119117,![2,-21,3,0,-7,-8,0,-23,10,-14,40,29,-34]),(0x5d8ce,![4,-1,7,0,-2,-28,0,14,-21,-38,28,40,4]),(0x245b39,![23,40,14,0,-26,-14,0,5,17,-12,-9,-12,-1]),(60708,![5,0,24,0,-20,-3,0,11,-40,33,7,-8,10])]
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
theorem conclusion : AffineWireTree.Solves t5098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5098

namespace W113Vega13.C08.N5099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x3d0bf8d0fc86c1efb495e6,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xbf011b84f860acd51f9398,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xc09cb6c1bd01ae87fb692,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x554682fb5008fafac539b6,0x121000010011,[.raw 2 0x377fdf5 8 0x13e020136020604]⟩,⟨2,0x2f0fe2929d97c22f07b93c,0x101021010011,[.raw 2 0x377ddf5 10 0x13c0135013206013602]⟩,⟨2,0x13f274c7cac98b0536d92e,0x210110101100,[.raw 2 0x3dd775f 32 0x19411940323f323c19374b33032802260a1f141e0a160a100a0f01e11b013202]⟩,⟨2,0x3243ce8893fc0b9d22762a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x4c4e95a7cdd2d0e81ac11a,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13602013c0135013206]⟩,⟨2,0x31424a43e86dde0b5eac72,0x1010110102100,[.raw 2 0x1dd77df 6 0x13602013a02]⟩,⟨2,0x343b27db76ee187a784208,0x2110101100,[.raw 2 0x3fd775f 12 0x140013a0136060132020a04]⟩,⟨2,0x6f4cbef5d8790f055312,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xb5d1f079b0e35abc3cb20,0x2111101100,[.raw 2 0x3fd575f 14 0x140013a0136020608013e020c04]⟩,⟨2,0x9faef1926af1ad482e41c,0x1020111101100,[.raw 2 0x1fd575f 8 0x136020604013e02]⟩,⟨2,0x1458329c98fe6fcaca8624,0x210110100100,[.raw 2 0x3dd77df 30 0x4b4001c83f193c643901c838042801261e1e0a10140f02f715013a020c04]⟩,⟨2,0x110f64b14a0982a3d58766,0x1010211101100,[.raw 2 0x1df575f 31 0x1360206040f410a40053e0a3b14371e341e320530012b141d061802103c19]⟩,⟨2,0x89f4863042786e53aa8fd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x853d90985fa926755b9218,0x200101111100,[.raw 2 0x3fdd55f 21 0x541053c05320420021f021902110f0f0137020c04]⟩,⟨2,0xbfdb822b738bb61994b2a,0x1200101111100,[.raw 2 0x1fdd55f 25 0x1941193d32343232012b01261e200a170a11640c6415013702]⟩,⟨2,0xfe3fafd382eeebbef9a0a,0x1002110100100,[.raw 2 0x1fd77df 10 0x140020c04013a020a04]⟩,⟨2,0x52fb55987bd7deb2de62de,0x110200010011,[.raw 2 0x35ffdf5 10 0x13e0224040131020604]⟩,⟨2,0x18e81ade8410b494c9b6a2,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x14eb7b1a208de0e910924a,0x1211100100,[.raw 2 0x3f757df 16 0x140020604013e013a01360224020c0a]⟩,⟨2,0x3ee8bbbb0189c84498b8d2,0x110100200100,[.raw 2 0x35dffdf 21 0x13802233a0a361934012801260a2118190a163c11]⟩,⟨2,0x261ff39e761c95552b417a,0x110101200100,[.raw 2 0x35ddfdf 27 0x138020604193e323a19361934012b012814190a180a160a104b15]⟩,⟨2,0x537f1d42dec6b9c6ab0768,0x100101201100,[.raw 2 0x37ddf5f 27 0x141020604323e1936022b02290a201e19141614140a0f0a0d7d15]⟩,⟨2,0x115266df686d05d154951a,0x1001010211011,[.raw 2 0x1f77d75 27 0x193e323a19361934012b012814190a180a160a104b150138020604]⟩,⟨2,0x11afab1eeedb0511e34eb2,0x1011010001211,[.raw 2 0x1d77f75 18 0x13a0136012f020c08013c01380132020608]⟩,⟨2,0x36c42369b534b781d08a36,0x11010101102,[.raw 2 0x3d7775f 25 0x193a193619331931322f012b01283223320632130132022404]⟩,⟨2,0x2fca6ffe8673b40b32eb06,0x1011010100102,[.raw 2 0x1d777df 23 0x19381931322f012b01283223640c32063211013a022404]⟩,⟨2,0x4292a8b6ca2d74814a930,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5099.length) := [(0x6992369ec353f7fef517f0,3,38),(0x42bf964578d14ec36b0fa0,6,30),(0xe38784cfe0b5c4b960a9b2,6,41),(0xc11e0685b6587fd04b3cd0,12,15),(0xe4cf296de42f90ca9a3958,13,13),(0x1a3c919c0066ae30ab2ec0,13,43),(0x245df2515e77269b36459d2,13,58),(0xcf859094541d59ec04367a,15,54),(0xf362657746fc1a50bc4df6,15,65),(0xe79ea74078f004acd2e96,17,43),(0x1c5e9a5fd66f61e766bfa8,17,47),(0x445e9c02197f86b08cb19c,17,65),(0xe97a2c7efcad30bcb46c24,19,65),(0xa763939ac56b32c55ca078,20,23),(0x13447d8423b8cbaa70bfca4,20,29),(0x25b664fa92fa57212d1e50,20,43),(0x12eec74d2db7892883a40e4,20,65),(0x3bd864e7331d8694124c12,21,47),(0xa6f640fca9ca023e1d6de0,21,52),(0x1693b5b46e520a63a0825e,22,43),(0x26e64e0f5d676223acb59ee,22,47),(0x567316b0de171a9982269a0,22,52),(0x3b1c37ab7648d6912c4ec4,23,32),(0xc1b795a0ae443fe0fae822,23,47),(0x4744f6b782910755a90eca,23,58),(0x2396fbf6933364f7d8c382c,24,25),(0xb3b776fe9b137f2065111e,24,49),(0x44c6293ea29876f39f93410,24,65),(0x295033154a27cbb0a8b5ec,25,25),(0x890f61e68c426115852a48,25,32),(0xca2a94adbd9d7ebb854b8,25,43),(0xcf65f6d5d555f94c5ec018,25,57),(0x27b8d1d6479efa3568aaaee,25,65),(0x7af722089ba99bfb96e96,26,43),(0xd40e864b738257bc888a2e,26,58),(0x314b5b13adb8e92b84de91e,26,65),(0x68a4f38974625f23a5864,28,43),(0x2142695297fdbc07a2fdc3a,28,47),(0x387da0afac93296349aad4,29,29),(0x1dfeb67c8e813ca7eeaeec,31,58),(0x1d094883c168ffa171b9a8,32,40),(0x98d323b4dd648b7f2be3a,32,43),(0x23bd8aa8fc81bf191ebd72a,32,53),(0x4eb3e805eed20798bb6a9de,32,65),(0x2188c9f3982ed6a1e66b098,33,36),(0xbb836e896d8921734c1d6,33,43),(0x18817e4cf7a1463df368fe,33,54),(0x3fd4dedc0f18f21300572c2,33,65),(0x175cfbf10053ca068a595,38,38),(0x27204b01f1b454f747dee,38,43),(0x40edf8c7e4e4f1f4c0308d,38,47),(0x5b34fdfae453cd02279efe,38,54),(0x3f7f46212597b23b8f018,40,43),(0xa089b7b79b05c04bdb09c,40,50),(0x44caa51f65304cd2496d11,40,52),(0x31cc1e9581d268a6656089,40,58),(0x2b2b40c2395e4c954ad86,41,43),(0x50ca0df3422be44ff35b70,41,65),(0x4f6b159e41eebf6b9820a,42,52),(0x3a84c7c09e532f1eb4bc5,43,43),(0x2fe37486e0b4e2fbf1fc39,61,61),(0x3de13ce16edcb7598ed9d6e,63,63)]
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
theorem conclusion : AffineWireTree.Solves t5099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5099

namespace W113Vega13.C08.N5100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1155cfe4cfaeb8506dc3e0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,0xa4059b95dfbfa3398410,0x100100211100,[.raw 2 0x37dfd5f 18 0x13002013f013601350132012f022402230e]⟩,⟨2,0x1019b2bfb32c6e5e2072c0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x169623110a915d93ff6f00,0x100100110200,[.raw 2 0x37df5ff 20 0x13c0138013206013f013d013a02360132012f0c]⟩,⟨2,0x1158048f9517a0319ae40,0x1001120111000,[.raw 2 0x1f5f57f 15 0x193f19371934012b0126190b013d02]⟩,⟨2,0xedeaf345536f4b4af92d0,0x1001101211000,[.raw 2 0x1f5dd7f 27 0x13f024b3d64386437092b042a01c823321e281a28100a0e02ac15]⟩,⟨2,0x7911621c0aaefa063c010,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x13b68dfce782d6a5ee1250,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x72246c7cf94fffa35ecb0,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x3c1caf2baea91a27af10,0x1101001210001,[.raw 2 0x177ddfd 21 0x193f193d193832321931012b012832233211012702]⟩,⟨2,0xdb68583e7154d8bfa210,0x1012110100100,[.raw 2 0x1dd77df 30 0x7d3f01963901e13832377d364b2f062b01281e1846145a0e02f717013a02]⟩,⟨2,0x36fddee43d157d047a9b0,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13602013c0135013206]⟩,⟨2,0x3d86683a455dddfac670,0x12110101100,[.raw 2 0x3dd775f 27 0x4b3f193c4b33323101af2f192c0328322702260a1e01c815013202]⟩,⟨2,0x3823a631756557c8333a0,0x1001211110000,[.raw 2 0x1f755ff 16 0x13902013a013601330132012f02240c]⟩,⟨2,0x130c1c27fd12f52a9f7d0,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0xe5963d71de4e67a52ac0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xa2651b4ef23b802e51150,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201360134012e06]⟩,⟨2,0xa782a2b75e57d65135360,0x1110011001211,[.raw 2 0x15f5f75 20 0x13d013a0236013208013f013c01380132012f0a]⟩,⟨2,0x10439cda7338fc911a3ba0,0x110210000111,[.raw 2 0x35f7fd5 27 0x14380a371434012b081f041d021b04180210040e040d2317013f02]⟩,⟨2,0x12cb8ef22d0316034b9760,0x1001010210011,[.raw 2 0x1f77df5 33 0xa3e053b05380a370532012b161908180416021402130a103c19013f013d013306]⟩,⟨2,0xa9a9de2c740b592c4160,0x1011010200011,[.raw 2 0x1d77ff5 22 0x13f013701360132012f022402230e013f013d013006]⟩,⟨2,0x145a9172d35a08e4c7ff0,0x1011011200011,[.raw 2 0x1d75ff5 18 0x13f013601350132012f022402230e013002]⟩,⟨2,0x322ba2b692f2fc4fc54d0,0x1100100111002,[.raw 2 0x17df57f 19 0x193419331932012b0128190b013f013d012f06]⟩,⟨2,0xad20e2955072c3b73370,0x110100200100,[.raw 2 0x35dffdf 21 0x13802233a0a361934012801260a2118190a163c11]⟩,⟨2,0x59cbf7a82afe6838d33d0,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x5c14bf4eca73868bed110,0x10110201110,[.raw 2 0x3dd7f57 21 0x12702193f193d193832321931012b012832233211]⟩,⟨2,0x20b23c835452af5370a80,0x10210101110,[.raw 2 0x3df7757 10 0x1270201360132012d06]⟩,⟨2,0x1d9ba6a39c0be9f056880,0x1010210101110,[.raw 2 0x1df7757 10 0x1360134012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5100.length) := [(0xf027d1792ce77468f04c0,3,40),(0x193d59eaf331ec0bb40de0,13,14),(0x1d62f95ca4332d0a6506,13,43),(0x31205eec1b116a66122c50,13,55),(0xd19a75706ac66b32ee6d0,14,55),(0x346d419bdf5325324df68,15,43),(0x8a39ff1a2bbfa91bb02b0,15,52),(0x1bb92fcfbcdfb35b756e60,16,16),(0x53fd5755dabb634f2fd18,16,43),(0x249198409a97820d7b8400,16,52),(0x1008199aa2a17d18f0b7c0,17,50),(0x11619d309ebcf6fbad0be,18,43),(0x4d79e693454e702a10aa8,19,43),(0x20485630e04c81bcaf2e40,21,47),(0x1ec6a3629b21b9843685e0,22,52),(0x785e90c40f2cb208b3c0,23,25),(0x1625d3b4c1b81648abe9a0,24,35),(0x191d51e6e7d018606d3e0,24,43),(0x54903b0a7f3e27f4d2330,24,51),(0x6b96f32da4aaf465b7260,25,25),(0x113ed836bb757beb6a1e80,25,45),(0x417550179febc1df71840,25,47),(0x10ae847505b5bdb854f940,28,52),(0x16ba444dfdf42e2dd457a0,28,63),(0x953683b39613c428a6600,30,31),(0x340d4e0b68372cb393ee90,30,56),(0x16ba444dfdf42e2dd457a0,31,53),(0x236aa97d1983f04fc92750,31,61),(0x7930a0c9d44e834c89b0,32,42),(0x487b8bf23a4b5913c36ed0,32,45),(0x589e6d252bb0bf0629c40,32,56),(0x19f800a947587da92ce20,33,51),(0x5f3190041c0ce413d04e0,33,55),(0x11be673c19da4fc0d65610,33,56),(0x12a9876ccfdee60b4bb4a0,33,58),(0x6f423799bac5bb858090,33,59),(0x477e4fc165d112437ec30,35,38),(0x4434dc7f1350191752720,36,38),(0x47d66d35523587d1f87e0,36,41),(0x57467a4344b17e6592858,38,51),(0x6bc8b7ca80bd51eaba528,38,56),(0xf9d1513882af17f849ad8,38,63),(0x6bc3b969d8d507decda1,40,43),(0x6ab650de27425f4712cb8,40,47),(0x17f6f8796e717324c2838,40,52),(0x3747fd75eac2d53d4fe18,40,54),(0x9e612d70cdd849bcbcd00,40,61),(0x145ff10ff5fe6c3f52fc0,40,63),(0x54b1b7b8aae3511e33a8,41,52),(0x6da3ea63e8e0c37e786e8,41,56),(0x38474fa0d598bb67d7720,41,58),(0x9a89ffe2d338e0d82ad60,41,63),(0x172fc7a04c1f9ccd705c,42,43),(0xb51169173c9c630f3d2d8,42,47),(0x9a430ad683b6c1009fcd0,42,52),(0x12815e4988b765f8e220,42,56),(0x5394a48061639b992e4d0,42,58),(0xc22665bb62c58df9cdc8,42,61),(0x2a36b29c1b11d57b5b518,42,63),(0x14b31219b17dceb8c5b0,43,43),(0x13688e40f188f16562b21,43,50),(0x2ae93de15dc1c0a8c28b0,43,55),(0x10d705c4005004e4fc8d8,43,59),(0x3ed2c5d30923248b4f908,43,62)]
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
theorem conclusion : AffineWireTree.Solves t5100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5100

namespace W113Vega13.C08.N5101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x14bc82ed471fa5e19dd706,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,0x3ba19fcea17b250c4afda,0x2101111100,[.raw 2 0x3fdd55f 37 0x643d2d3c323a2d381e340531692f052d012b10200219141102d40601821b01370136013206]⟩,⟨2,0x1576ea7e18078ded86f9e,0x100100210100,[.raw 2 0x37dfddf 26 0x13c0138013206013d013a023601350132012f02240223020612]⟩,⟨2,0x1874f56315abb2fbd3112,0x100100211100,[.raw 2 0x37dfd5f 20 0x13002013d013601350132012f02240223020610]⟩,⟨2,0x78cb2ad2348e1dafd6990,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13d02193a192f012b012632230a1e141b140e6411]⟩,⟨2,0x7c1997964e156a41d0552,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x34eab2d1c7391f270de0e,0x1001211110000,[.raw 2 0x1f755ff 16 0x13902013a013601330132012f02240c]⟩,⟨2,0x1209fad45a5120d00daa34,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x226db6e2a44462aafe62c,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xb40b65e46d41c3f2ba922,0x100100110200,[.raw 2 0x37df5ff 18 0x13c0138013206013a02360132012f02060a]⟩,⟨2,0x5163e7cfd85acb6b05182,0x1100100110200,[.raw 2 0x17df5ff 21 0x193819341932012b0126190b013a0136012f020608]⟩,⟨2,0x492dfa45af4507460002,0x201001011011,[.raw 2 0x3f7dd75 35 0x13a0201af384b374b360196344b32042b0228072601962432230a19280e0a0d01e11b]⟩,⟨2,0x103c94f88f6804910be048,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13d02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x3044ac6ce0926ab0eac24,0x1012110100100,[.raw 2 0x1dd77df 25 0x1e3d1e391e381e361e2f012b012a01260a140c0e5515013a02]⟩,⟨2,0x186738d0b3933d7ecc93a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xfb72c132dcc61f001b2e,0x101000010211,[.raw 2 0x377fdf5 12 0x1320130012f060136020604]⟩,⟨2,0x1204437eb29e4d44b8456,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0x24f76be3b82a4489c02e4,0x1011010200011,[.raw 2 0x1d77ff5 20 0x13d013601350132012f022402230e0130020604]⟩,⟨2,0x10d2ef60dd56c603e4b64c,0x1001010210011,[.raw 2 0x1f77df5 32 0x4b3d4b380196374b32092b0429461a0196191e181e143c1004a6170133020604]⟩,⟨2,0xe5093801d0bd70f234b6,0x1201010010011,[.raw 2 0x1f77df5 17 0x193719341932012b0126190b0133020604]⟩,⟨2,0x847f4c730948774c0b44,0x1001010010211,[.raw 2 0x1f77df5 17 0x19341932192f012b0126190b0133020604]⟩,⟨2,0x269cb27145ef9054a0c2,0x1100100111002,[.raw 2 0x17df57f 17 0x193419331932012b0128190b012f020604]⟩,⟨2,0xa88742903092cae66d6ec,0x110211000111,[.raw 2 0x35f5fd5 34 0x19391934172b022a012907e8241421141f01dc1e01dc1b0a0f01dc0e08fe19013d02]⟩,⟨2,0x9b93fc5b16d295d8365d6,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013d02]⟩,⟨2,0xa8ab4d691457a7e3b3fd6,0x110100200100,[.raw 2 0x35dffdf 21 0x13802233a0a361934012801260a2118190a163c11]⟩,⟨2,0x812c0922a4d78a7833376,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020132020704]⟩,⟨2,0x385ab3679798b5b9d9f60,0x110210000111,[.raw 2 0x35f7fd5 29 0x14380a371434012b081f041d021b04180210040e040d2317013d020604]⟩,⟨2,0x182527ea3558542a811ea,0x10210101110,[.raw 2 0x3df7757 10 0x1270201360132012d06]⟩,⟨2,0x22f5b02c3761bdadcb36,0x1000210101110,[.raw 2 0x1ff7757 26 0x13402323d32361935192f4b2d022b02281e20281d1e0e01af15]⟩,⟨2,0x31ff4c13bb26e618f0d4a,0x1000211101110,[.raw 2 0x1ff5757 38 0x13402060401e13d02933b02933801e13701e136152b01280a2601c81d1414640e0a0d068719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5101.length) := [(0x1363a178b1d1a9c53c3efc,6,40),(0x74d8c2cdffac0b2c81ecc,6,41),(0x40b608f8d341e94c971984,13,14),(0xc461214eaee2367956b4,13,40),(0x14cf0cd85f0fa1e165d28,13,43),(0x4b6dec2e09262325c21e6,14,55),(0xd72ff3ae5ee87faf8c30,15,43),(0xaa49c760500cb7e818038,16,16),(0x62d89f798eaaae915dc14,16,31),(0x508d5c374afef13415a14,16,43),(0x42a3eec3c29adde26c974,17,32),(0x5d9e4021638c690ccc2a,17,61),(0x36bbb883de467a20ff454,18,32),(0xc4d38be2a6dad2dbc076,18,43),(0x3f550ecfaba97ce8dcdc0,18,52),(0x4f44133b8c030660da9e4,19,32),(0x122eed58c29f9a7c8c8b6,19,43),(0x3b2994a2e0025ab98a68c,21,25),(0x19912a5263cd5b636bb806,21,47),(0x30e935dfab87de860150,22,22),(0x28c5b6f60d7934998b6dd0,22,52),(0xef10c367b08cbfb86d34a,22,54),(0xc7bafe915406bef879a48,23,25),(0x9ad69e492d80b60936f1c,24,25),(0x56334cb568d7112744990,25,29),(0x61c3d9f1a3db0fe911184,25,45),(0x18d311568becaa07a4f4b6,25,61),(0xc344dd1793ba4ce58200,26,43),(0x1d0518469ae1597a7cf954,26,52),(0x6ddbd8bdf4f02ce670a98,26,54),(0x26d540b331d9865a3170a,28,43),(0x3f5cf46aa34b460b4fe1c,28,52),(0x18b25ebb80a8606017c824,30,31),(0x3f1648aecfa70baf60f1c,31,31),(0xb7c87fe0390137828d872,31,55),(0x3a21c04f37e94a15c9518,32,42),(0x15a3b6461ccc0f091dfe64,32,45),(0x17089cdbb8b9cd505efcb8,33,51),(0x373d45161e37ba5d4ba5e,35,38),(0x21f6d1a80e7d6b36834fe,35,42),(0x584ba38963514c11562b0,36,38),(0x48814019be340a587a63e,36,40),(0xafcaf4b6d805b55e3704c,36,41),(0x972939c9aed35ba0aa5fe,38,51),(0x68b846edf8d66c2ff6016,38,56),(0xc4fbdfb40e303ec9efe20,38,61),(0x91842c7ac1a21529dbe89,40,47),(0x91b6f82ecb8eff68803e,40,50),(0x167b1c27d2c812479654f,40,52),(0x34c7a45d2277b0df8e25b,40,54),(0x21a32108312dcc9da72b,41,43),(0x46b30a0c0f44fa990900e,41,56),(0x3b5f995f2513f1b8a0926,41,58),(0x294ca48096384229825b2,41,61),(0x6095aae09717a21bea2,42,43),(0xf9378acc2da68eed4d62e,42,47),(0xe0db9559ac5746d7a98d5,42,52),(0x390429b7158df12d5a63d,42,56),(0x73e2fa8c72e809433f50e,42,58),(0x1e65b37f64a2ab0ef678,43,43),(0x200566ce549ed81d47d27,43,55),(0x41cc68c041812b981b8f1,43,59)]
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
theorem conclusion : AffineWireTree.Solves t5101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5101

namespace W113Vega13.C08.N5102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a82f22ead3cc3d68a524,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xd371447cc1b1a98688f0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x1b3297bd61c9422764cbc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13c020704013002]⟩,⟨2,0x9e998296ab625dff930,0x211010000011,[.raw 2 0x3d77ff5 10 0x137020130020c020606]⟩,⟨2,0x2eec5f65d559cce7f1e0,0x211011000011,[.raw 2 0x3d75ff5 8 0x135020130020c04]⟩,⟨2,0x377c8f8e167d8e4a4b990,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002013c020704]⟩,⟨2,0x31a09858adc898aec777e,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x698300805e83a064ca72,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0xf81927f0fa7e833c9b74,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0xdcff1972cdceada93c94,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x7df1e2ea7c7cb62eb89a,0x1101001210001,[.raw 2 0x177ddfd 19 0x193832321931012b012832233206320f012702]⟩,⟨2,0x2a98026b4b06e69b6a0,0x201001011011,[.raw 2 0x3f7dd75 34 0x13a0201af384b37019634042b0228072601962432230a19280e0a0d01960c01e119]⟩,⟨2,0x8b2ce2100a2531c53b8,0x102001011011,[.raw 2 0x37fdd75 25 0x13a021e3c1e391e381e361e2f012b012a01260c180a145515]⟩,⟨2,0x4c63cc2492acdc3d2ea,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x605f163e98403787c67e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x584d9bb5531e817e9098,0x101201010001,[.raw 2 0x377ddfd 27 0x12d02193c1e363234012b192702210a2002190c1402100a0d5517]⟩,⟨2,0x39f5aa81f52115c4251ba,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩,⟨2,0x480d5a55168fd88d15de,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x648f933267bff34bc93e,0x1010210101110,[.raw 2 0x1df7757 27 0x193c1e363234012b192702210a2002190c1402100a0d5517012d02]⟩,⟨2,0x514e3fc6e863e191a7d4,0x2000110101110,[.raw 2 0x3fd7757 11 0x13402193c012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5102.length) := [(0x18c317b01bf100a114bc0,3,38),(0x60d8460f7deee46eecf6,6,38),(0xfae59a62c7daa7f6a3c4,13,31),(0x467612dd468742703e0f8,13,54),(0x2fe9407a313a3d36e7bc8,13,55),(0x1d24beecbfc85ae9a1a4a,13,59),(0xa70a82ec9352b6aa97082,13,60),(0x255b18808726eaa18a158,15,52),(0x29746b5563e3583c47ec,15,60),(0x12397a44764657659ab72,16,43),(0x48a7f7c9609f801014ad6,16,51),(0xa4ba0a445992981a21cea,16,52),(0x1bfdebc0a54f6c8884f26,16,60),(0xd55252a27b7f2079a0f8,18,24),(0x45914812f3b38227e2ae,18,43),(0xdb88b84f03887e03ea,19,43),(0x198111fb105608ae1bb6a,19,52),(0x2dd681c1804976c4c930,20,43),(0xcf5175cafbf56f5da49a,20,47),(0x53e5a29c24f18c217dfa,20,59),(0x288d7f66aa88abea8b384,21,47),(0x741cdacd954a88c2352,22,43),(0x105366f4962dbc753d0cc,22,47),(0x80a07a6df06451e8d0ad2,22,52),(0x18861842f8a72fb0eab68,23,24),(0xe89d6d2afbf7e9952940,23,29),(0x1125c73b4137212726ddc,23,32),(0x9d7f468be655cc9851a,23,38),(0x2ff6f9db4abfa2fa0de46,23,47),(0x1b181b359a53c4834a42,23,57),(0xf15915f28b2aaffa2d10,24,25),(0x4574d8b1ee6604fcb2fe4,24,60),(0x35f0fd6b9153be4e40ac,25,38),(0x54d6aeadce9d2d5a6970,25,43),(0x272db559460ae1f0dd05a,25,44),(0x296089549cbb9a38ca0de,25,59),(0x2410e6a6e41087a653ef0,26,58),(0x9dfbddbcf1b8e5a2af854,26,60),(0x1c1bc7eb7072801606982,27,60),(0x651c6ba28f91426c56ea,28,39),(0x3c3b245d01ba9445283a,28,43),(0x1b1a7aa4ad63602d84e7a,28,52),(0xc4221fe2d0518a8aef18,29,45),(0x21fb6bd5315575a4e40b2,29,47),(0x46445ef4b59072f01b86e,29,49),(0xba5c2ef5fe29a39a471c,31,31),(0x2180cc573c33f6ef7834,31,39),(0x33418e33e036461e97b6,31,47),(0x7719abb7f0d5f0f0e28dc,31,55),(0x18b3ce8910196e2affd58,32,32),(0x5b644bee8f655666879dc,32,44),(0x2597bfc43570a57203e4a,32,45),(0x75076180f5056eef7c54e,32,56),(0xa0676d7842f8cec3d230,33,52),(0x3c952aa33e1ab8f7b1d20,33,58),(0x868d8262575ff8addd4fe,33,60),(0x5b6046a39dce123be3d,38,40),(0x8b573752db7cf63cbd4,38,49),(0xda43b4c715c46e67faf6,38,54),(0x4574eb3df6248d4b5a6,40,47),(0x34dc804b63163ad9539c,40,54),(0x6eb4c5ccf8638db99a66,40,58),(0x4bab2e2cd8031a25b1d,41,43),(0x32d569688d0bd087a2b5,41,56),(0x3836efda905afce6093,41,58),(0xb2293296bbd1dd0df024,41,60),(0x4228cf0bd860ed7ef132,42,47),(0xbc037454463c39595c4c,42,52),(0x784a3ac8e5712adcb67a,42,58),(0x14eb3e733abd5d63f34a,43,43),(0x59a3b9d6b70b29e54c86,43,58),(0x87fd0fe9fedcfd8c81da,43,60)]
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
theorem conclusion : AffineWireTree.Solves t5102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5102

namespace W113Vega13.C08.N5104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x138d30b7e7d4532f698c6,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0xef59e12d820f936ba404,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x2fb469ecbd182ece5bb46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013502]⟩,⟨2,0x3a88c1665b9f16ca31d00,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x2c9682fffb71ed4a60b9a,0x1101001010012,[.raw 2 0x177ddf7 25 0x13202053814362333142f012b081f021e06190a1702162d15]⟩,⟨2,0x352363739c77bc0c47d04,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0xc2d22a412f6a5ec22e98,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013a02]⟩,⟨2,0x37ad4d44c9cae7b71627e,0x1001010111002,[.raw 2 0x1f7757f 16 0x13b02070401330132012f022402060a]⟩,⟨2,0x27fb95345c96de436f34,0x210110100100,[.raw 2 0x3dd77df 10 0x1380207040132020304]⟩,⟨2,0x1a15ee291555ea023f90a,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13b02070401380206020106]⟩,⟨2,0x1c60d8bf11ad43122e878,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x1337ec0d44261d86351e,0x1001011211001,[.raw 2 0x1f75d7d 12 0x13b02070206060138020104]⟩,⟨2,0x14ebc2d4207555e707df4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x461a841e8476e83e10f20,0x1001010210011,[.raw 2 0x1f77df5 32 0xf3b0f382d371e320f30032b01290a1a30190c181214121001a0190133020604]⟩,⟨2,0xf2e9c5a6bb3705d4161a,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x14b5b4e9af1d45dc2ebc4,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0x4ef7c3f50fb058432a84,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x466019f2fdc96b5bddc34,0x1211010000011,[.raw 2 0x1d77ff5 10 0x137020c040130020604]⟩,⟨2,0xee2b84b33144b64fc170,0x1001211110000,[.raw 2 0x1f755ff 14 0x1390201330132012f022402030a]⟩,⟨2,0x20889fb24c3a4a7de3b2c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x20fc96eff1223d237b26,0x110101200110,[.raw 2 0x35ddfd7 12 0x1380206020106013b020704]⟩,⟨2,0x60fc7ace4f5ccf274738,0x110111200110,[.raw 2 0x35d5fd7 25 0x5391438053404210a1e021b06190218020e040d1e15013b02]⟩,⟨2,0xbde0beeee7aa755bd17e,0x110110000112,[.raw 2 0x35d7fd7 29 0x14380a371434012b081f041d021b04180210040e040d2317013b020604]⟩,⟨2,0x2703aa523aa6dfc62ec8a,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5104.length) := [(0x2ad59c75675d22f383bb6,3,40),(0x676bfd0746474e0e05a98,6,24),(0x67eb8a325244ffafd6686,6,38),(0x12e28480d40a021ea4198,6,41),(0x2e951fd9886408b998f60,6,43),(0x3457be73c8e461cc8147c,12,16),(0x5beb61351d5e8b9d5924,13,14),(0x460d176be7f744e7b80ec,13,31),(0x8be5d820fc2733b3e0888,13,55),(0xe69f90c92335171c98f6e,13,59),(0x39aafd65da3108b8ab590,14,14),(0x1a9e7580b056faff03e48,14,50),(0x3b4d4b6072d28ba0cb3a4,14,55),(0x1d1183b37013e86492a46,16,52),(0x7fd379a898d087d79a086,16,54),(0x824284f829e843fe9a7f4,17,50),(0x10763416888e411d567836,18,52),(0xbd0900def4de067e60d8,19,50),(0x1b5ffdcbba8994b7e8ace,20,59),(0x2e3193b25a004b5137694,21,29),(0x1c99a041a57da14aa542,21,43),(0x85b4a04f06479fbcd88a,21,47),(0xd50767ebb7ded7218031c,22,52),(0x13b0af329298676277aade,23,47),(0xa55d53dbfc360d401494e,24,56),(0x1311950e48e1dca7ed0dca,24,59),(0x379f1d3d7ca19f1924268,25,44),(0x8bf3a6480478c9328a07a,25,45),(0xf78c3891e8328050b87b0,25,59),(0x2bd1468f3001ad9fd3a6c,26,36),(0x868e8cd25267f9599779e,26,59),(0x290d2db44e57b9695dc1a,28,52),(0x1d5fb48d268ea23a74680,29,29),(0x10f1a56709ed3b0591d688,29,45),(0x74e442791b47c4b679b60,29,47),(0x70c77776b5a4e949f4ade,29,56),(0x38d74f178d1920e72a86,31,43),(0x2aafa82b6dc55c0c1ee80,31,55),(0x230f45be99d3f39928a60,32,32),(0xff54010c24d1ddac42c20,32,36),(0xbf7d67ddaaafe4bfaa4e8,32,44),(0xccc25f0f60c4d0f4dfbe,32,45),(0xa87477ea1ef93ae7e2a2c,32,51),(0x184c230b335658efa7dfa,32,56),(0x21d7334c5aaf36e86792,33,43),(0x4deb6b29dd568ce2197a0,33,52),(0x6f936665a2fc9807f1c08,33,59),(0x109f6d937ea878ab6364,35,43),(0x303807bb11b4625a16bc2,36,38),(0x5d4a17c221dbd6182f5ea,36,43),(0xe27afab1399f72c0cb00,38,45),(0x21e7f7dd32833c9f63ef0,38,53),(0x34d47d8991aa46d5ed27,38,56),(0x1e75abd2cb8d5e4017f61,38,58),(0x3cc00e848d65ed5592642,38,59),(0x9a31667585eafcdd649e,40,52),(0x18794924deaf2acb95537,41,59),(0x1554fa583e1cf8c251707,42,47),(0x2a4f8d08ff6539102a2ed,42,52),(0xa61d4938c38605e9d0b,42,58),(0x3d935ff07ecf134f30909,43,50),(0x443735aabb1195827518f,43,51),(0x2c151c51ff182b9b3d7ab,43,53),(0x14076b46d3b92c700b9bd,43,54),(0xd0cf677c2174f0e02cc9,43,58),(0x399ddfef8f5a26df4d55d,43,59),(0xa5a4dfa4528f65999a8b7,47,47),(0xf03b06a5d3dc710d97f7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5104

namespace W113Vega13.C08.N5107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,55647,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0136013206012c02]⟩,⟨2,8858,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,72184,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13202013c0136012c06]⟩,⟨2,81064,0x1201001011011,[.raw 2 0x1f7dd75 12 0x132020304013c0139013306]⟩,⟨2,30177,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3a86d,0x110020000111,[.raw 2 0x35fffd5 8 0x13c020139020304]⟩,⟨2,72981,0x2010110100100,[.raw 2 0x3dd77df 8 0x13a020132020304]⟩,⟨2,42133,0x1020110100100,[.raw 2 0x1fd77df 8 0x13a02012e020304]⟩,⟨2,68919,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,58719,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1360132012f020608013002]⟩,⟨2,71526,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,85330,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360132012f020608]⟩,⟨2,7873,0x1001210101100,[.raw 2 0x1f7775f 22 0x1310201963d062b012902ac240a213c1e781d03db0f]⟩,⟨2,39367,0x110201010011,[.raw 2 0x35fddf5 22 0x1963d062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,13880,0x1010210101110,[.raw 2 0x1df7757 23 0x193d1e361934012b02210a1e0219161402105513012d02]⟩,⟨2,33907,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,17711,0x1021011010011,[.raw 2 0x1f75df5 12 0x13d0139012f020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5107.length) := [(24790,0,0),(48990,0,1),(49036,0,2),(48994,0,3),(49406,0,4),(49133,0,5),(48764,0,6),(49082,0,7),(49086,0,8),(48839,0,9),(49163,0,10),(48792,0,11),(49117,0,12),(24959,1,1),(49526,1,2),(49068,1,3),(48368,1,4),(48903,1,5),(49476,1,6),(48758,1,7),(49296,1,8),(49683,1,9),(48711,1,10),(49908,1,11),(48481,1,12),(24582,2,2),(49146,2,3),(48936,2,4),(49003,2,5),(49421,2,6),(49072,2,7),(49112,2,8),(49351,2,9),(48885,2,10),(49428,2,11),(49073,2,12),(24591,3,3),(49112,3,4),(49163,3,5),(49207,3,6),(49164,3,7),(49162,3,8),(49173,3,9),(49187,3,10),(49200,3,11),(49143,3,12),(7098,3,38),(87274,3,39),(42774,3,40),(0x97561,3,47),(0xf701b,3,54),(0x44533,3,58),(0x148cc2,3,60),(24829,4,4),(49363,4,5),(48600,4,6),(49280,4,7),(49090,4,8),(48591,4,9),(49539,4,10),(48444,4,11),(49447,4,12),(24584,5,5),(49111,5,6),(49239,5,7),(49073,5,8),(49042,5,9),(49328,5,10),(48975,5,11),(49266,5,12),(24690,6,6),(48990,6,7),(49299,6,8),(49477,6,9),(49030,6,10),(49605,6,11),(48863,6,12),(0x170c65,6,25),(0xde1dc,6,29),(0x4cf419,6,39),(0x1a11bc,6,55),(0x146ceb,6,59),(24658,7,7),(49128,7,8),(48975,7,9),(49411,7,10),(48918,7,11),(49311,7,12),(24570,8,8),(49235,8,9),(49023,8,10),(49274,8,11),(49135,8,12),(24791,9,9),(48882,9,10),(49655,9,11),(48942,9,12),(24695,10,10),(48711,10,11),(49602,10,12),(24924,11,11),(48801,11,12),(24627,12,12),(0x256d7e,12,52),(0x4aa6e,12,61),(29275,14,61),(1977,20,43),(0x46026,20,52),(67088,23,25),(7558,24,43),(0x2c738,24,51),(0x20f00,24,52),(0x2de7d,25,45),(52714,25,47),(53658,25,49),(0x2e0e3,25,51),(0x5c7cb,25,54),(0x33ee5,25,56),(51338,29,45),(0x609e6,32,51),(31242,35,43),(0x1d5db6,35,52),(0x27fb8,35,55),(0xad066,36,39),(185,38,43),(54000,38,47),(20990,38,52),(51445,39,43),(0x42c35,39,45),(62728,43,44),(20106,43,51),(10080,43,54),(80968,43,55),(56857,43,58),(39061,43,61),(0x526a3,44,56),(0x83b1d,45,47),(0xded15,45,61),(0x361f7,47,49),(0xc0bc6,47,50),(0x1e8c2d,47,52),(0x139fa6,47,53),(0x1c340a,47,55),(0xf03f1,47,57),(83583,49,52),(0x122900,49,61),(0x99f32,50,50),(0xbd815,51,52),(0x1e6bee,51,55),(0x1cc5d2,51,59),(0x926f4,51,61),(0x8203c,52,52),(0x20497c,52,55),(0x12a594,52,56),(0x4fb66,52,58),(0xa1642,53,55),(88944,53,61),(0xfe616,55,61),(0x2d02e,56,59),(0x415c0,58,61),(0x1ecb21,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88925,![2,1,-2,0,-1,1,0,-3,4,3,2,-4,1]),(528,![9,-40,-14,0,33,11,-20,15,-6,-24,23,-34,21]),(60358,![3,0,-3,0,1,1,-3,-1,3,-3,-3,2,-4]),(2695,![23,37,-27,0,25,-11,19,6,-19,0,-33,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t5107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5107

namespace W113Vega13.C08.N5109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4243f5402396380,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x43c67e173b8b126,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x132024b3d643c193732364b33323004280126281e140f02ac15]⟩,⟨2,0x33803417203d91e,0x1201001011011,[.raw 2 0x1f7dd75 33 0x1320203044b3d02933c323a01af3901fa381937323004280126281e140f03db17]⟩,⟨2,0x7ce7a1c3deeb108,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xc4f300aa3f6d4f0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x135c23b735d49d14,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0x7d3179f495f96fc,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04012c02]⟩,⟨2,0xfb4d119d2a0d1aa,0x110020000111,[.raw 2 0x35fffd5 8 0x13c020139020304]⟩,⟨2,0xb89f73e14b575f0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0x3476393e306af38,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020c04013002]⟩,⟨2,0x12401ee39621194,0x110200000111,[.raw 2 0x35fffd5 14 0x1330132012f0224080139020304]⟩,⟨2,0x8636dd2e14c61ea,0x110020001111,[.raw 2 0x35fff55 8 0x13c020304013902]⟩,⟨2,0x1c81b675ec41d8e,0x110201010011,[.raw 2 0x35fddf5 28 0x1963e4b3b4b38062b012902ac240a211e1e781d1e1903db15013102]⟩,⟨2,0x397814d3978a43a,0x110201011011,[.raw 2 0x35fdd75 37 0x2ac3e193401962c062b012801962701fa240a213c1f781d01fa0304d817013d013a013206]⟩,⟨2,0x22edd0110e120f0,0x1110201010001,[.raw 2 0x15fddfd 14 0x13e013a012d06013d0134012e06]⟩,⟨2,0xe1577c9336fc2c0,0x1010210101110,[.raw 2 0x1df7757 23 0x53e053a05360534052702210219041402101913012d02]⟩,⟨2,0x2dbdea360f24038,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0xecbf47522a3416,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013302]⟩,⟨2,0x5bbb6a9c1fa436,0x1001011211011,[.raw 2 0x1f75d75 26 0x323e322c0126141f141a34190a170a160a143c03019b15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5109.length) := [(0x574af4dfbcc7760,3,38),(0x9f160c8d72cdefe,3,40),(0x37b1e5070720ae,3,41),(0xfb32eed8d2565e78,6,6),(0x57e41b1a9c909cd8,6,20),(0x3b7d6448336b1208,6,25),(0x6b4763265e622588,6,29),(0xf928b007ba9bfe8,6,30),(0xa69a7c146239e69c,6,39),(0x1266c18085de6853c,6,44),(0x60d42520d9f48428,6,53),(0x13fdc3dd5b53661a,13,62),(0x34c753936a93dcc4,15,62),(0x2474cc3ef9db4a28,16,52),(0x6fb203a5960e84c,20,47),(0x26f5c875104a21ac,20,61),(0x38848858efcad234,22,52),(0x93ad11fcb6c8cb6,24,52),(0x2ead20f1feb59f40,25,36),(0x45c5790ebad94a4,25,43),(0x1345ce30ec9cb028,25,54),(0x1a3cfb7937737e60,25,58),(0x1ac67f07c9c0e51e,25,61),(0x23d72c202a24b910,27,62),(0x1136ac6b16fa5768,29,29),(0x1c0ef51e7be440a8,29,36),(0x307972cc9cb15fa,29,51),(0xab4593b2685ce5a,29,61),(0x67c919c11ddcb80,32,35),(0x5134c33ecabd2250,32,61),(0x28f7eafe13b1c598,35,48),(0x1d46e4370d010a7c,35,50),(0x544ffed4ec16ec0c,35,59),(0x3c148bc059fe7b8,36,43),(0x14da9ab6cfd8ae7,38,61),(0x371013b48d423dfc,39,54),(0x39e8831fc47c9a,40,43),(0x2ae241b0c0c3cfc,40,47),(0x118ad5e9bca73f0,40,52),(0xe657c2ee58ac00,40,61),(0x1c9243d36ff31e8,41,52),(0x5b757cba68d96bd,41,61),(0x5d7e78fce8cff5,42,52),(0x283d9ccced4c919,42,62),(0x97f542b52e864,43,43),(0xb6e16e20f8b5408,43,44),(0xcb06407c9843429,43,51),(0xff93e27d1f180a,43,52),(0x3db12ba23b759ac,43,55),(0x46155dd9e8a1a5,43,56),(0x3ff0ac532e66b26,43,58),(0x61195e9125021a1,43,62),(0x4e922cec00faa0b5,44,51),(0x428aeec84ed6ed54,44,56),(0x41b6a9c23add40e8,45,47),(0x36b1fa667f8e0d82,45,56),(0x6142c321e385a860,47,49),(0x2080b87d82036502,47,50),(0x3e5625f1dbe40e08,47,53),(0x73ba0251f55df102,47,55),(0x3493e8dff33e0600,47,57),(0x4cac9d55bce6b1f,48,56),(0x5d2313ee47b6b5fb,50,52),(0x5469577cb21c0aef,51,51),(0x3037c4997816e7d2,51,55),(0x838bf9452ba51e13,51,59),(0xda6988121aba6dc,52,55),(0x3bce883c13fea713,52,56),(0x24035b162709f91,52,58),(0x4d7895936bf97ef0,54,58),(0x6139eaa2f1ab5ff8,55,62),(0x7719bdaba5a8283a,59,60),(0x2aa3b142f0d34868,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5109

namespace W113Vega13.C08.N5111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,58641,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,91429,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x132024b3d643c193732364b33323004280126281e140f02ac15]⟩,⟨2,92925,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,83114,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,21111,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,31968,0x1010210101100,[.raw 2 0x1df775f 21 0x13602053d05340a320530052d021f061d02191411]⟩,⟨2,34581,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,52670,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360132013006013502]⟩,⟨2,3776,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1360132012f020608013002]⟩,⟨2,3080,0x1001210100100,[.raw 2 0x1f777df 17 0x13e013a013201310209012e0224020306]⟩,⟨2,66680,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,21154,0x1001011111002,[.raw 2 0x1f7557f 17 0x193f012b0128190701330132012f022408]⟩,⟨2,76101,0x1001011211001,[.raw 2 0x1f75d7d 15 0x193f012b0128190701380134012e06]⟩,⟨2,0x1ab6d,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360132012f020608]⟩,⟨2,91157,0x110100000112,[.raw 2 0x35dffd7 17 0x1330132012f022408193f012b01281907]⟩,⟨2,70045,0x110100010201,[.raw 2 0x35dfdfd 36 0x193c01af3b193802933602ac3302c5327d2f4b2d122b03260a211e1d1e1802de1b013f02]⟩,⟨2,5666,0x1001011101210,[.raw 2 0x1f75777 36 0x13f02193c01af3b193802933602ac3302c5327d2f4b2d122b03260a211e1d1e1802de1b]⟩,⟨2,63371,0x110020000111,[.raw 2 0x35fffd5 8 0x13c020139020304]⟩,⟨2,20878,0x110020001111,[.raw 2 0x35fff55 8 0x13c020304013902]⟩,⟨2,2231,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0136013206012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5111.length) := [(13632,0,0),(25967,0,1),(25826,0,2),(26756,0,3),(27176,0,4),(26699,0,5),(26907,0,6),(27049,0,7),(26611,0,8),(26839,0,9),(26867,0,10),(26962,0,11),(26885,0,12),(13381,1,1),(27103,1,2),(26813,1,3),(26207,1,4),(27110,1,5),(26416,1,6),(26840,1,7),(26502,1,8),(26786,1,9),(26746,1,10),(26907,1,11),(27272,1,12),(0x3591d,1,51),(13556,2,2),(26880,2,3),(26094,2,4),(26989,2,5),(26775,2,6),(26819,2,7),(26918,2,8),(26676,2,9),(26649,2,10),(26884,2,11),(26699,2,12),(13318,3,3),(26814,3,4),(26629,3,5),(26601,3,6),(26587,3,7),(26604,3,8),(26564,3,9),(26601,3,10),(26630,3,11),(26573,3,12),(0xbe5e2,3,13),(0x1347f2,3,16),(0x281554,3,35),(0x1f5d5,3,39),(0x2d197,3,63),(13189,4,4),(26199,4,5),(27477,4,6),(27083,4,7),(26870,4,8),(27382,4,9),(27615,4,10),(26982,4,11),(26967,4,12),(13010,5,5),(27338,5,6),(26944,5,7),(26648,5,8),(26696,5,9),(27248,5,10),(26985,5,11),(26286,5,12),(12816,6,6),(26292,6,7),(26387,6,8),(26459,6,9),(26002,6,10),(26271,6,11),(27174,6,12),(0x44383,6,39),(0x754bb,6,46),(0x2ca04,6,55),(12865,7,7),(27226,7,8),(27088,7,9),(26404,7,10),(25821,7,11),(26670,7,12),(12904,8,8),(26106,8,9),(26611,8,10),(27308,8,11),(27008,8,12),(12847,9,9),(26065,9,10),(27112,9,11),(26242,9,12),(12829,10,10),(26419,10,11),(26434,10,12),(12894,11,11),(26695,11,12),(40148,11,43),(12788,12,12),(7891,12,43),(0x26a012,12,52),(18600,13,43),(0x510f1,13,51),(4683,18,43),(0x19c79,20,45),(43545,20,51),(0x5f289,20,56),(0x2a08a,24,50),(0x1c86d,24,56),(0x61b59,25,63),(49609,29,63),(0x69873,32,36),(10170,32,43),(0x3fc6d,32,45),(0xb24ae,32,51),(0x53847,35,36),(0x19200,35,45),(25210,35,59),(62655,36,43),(0x1a0da4,36,47),(9667,38,52),(0x85d75,39,45),(3039,40,43),(899,43,44),(6595,43,45),(5354,43,48),(39676,43,50),(83039,43,51),(5636,43,56),(0x48791,45,46),(62778,45,63),(0x7f7cd,46,61),(0x2944d,47,47),(0x1eb3b,47,53),(0x20208,47,55),(0x1cc357,50,50),(0x164741,50,51),(0x1e195,50,56),(0x120de7,50,59),(0xafde2,50,60),(0x6be9a,50,62),(65163,50,63),(0x1c31f0,51,52),(0x17557e,51,59),(37715,52,52),(0xb5bbf,52,54),(79629,52,59),(0x672a9,52,60),(0x1e769,54,54),(0x6db16,54,55),(0x26af6,55,56),(0x18b66,55,58),(0x72dbd,56,59),(56866,58,61),(0x2ba38,58,62),(0x8314f,60,60),(0x32a40,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(505,![8,10,4,0,-11,-1,5,-38,39,40,12,-38,1]),(1648,![4,-14,-7,0,33,34,-40,-19,-1,-7,-35,-20,15]),(1658,![1,16,-8,0,13,-2,13,-1,19,-17,-21,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t5111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5111

namespace W113Vega13.C08.N5112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3035845f24f4d82e,0x1201001010011,[.raw 2 0x1f7ddf5 26 0x132024b3d643c193732364b33323004280126281e140f02ac15]⟩,⟨2,0xdc1bcf641eab71c,0x1201001011011,[.raw 2 0x1f7dd75 34 0x132020304193f4b3e643c193b193a6438193003280226141e14190a100a0f01fa1b]⟩,⟨2,0x3c6f0ba87d538498,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x129c8844f3c4d3ce4,0x110201010001,[.raw 2 0x35fddfd 27 0x13f0206040f3d14340f32052c021f021a02180a140213020e2d15]⟩,⟨2,0xcc5409fe32868ad2,0x110201011001,[.raw 2 0x35fdd7d 29 0x13f0206020306323e193b193832344b32012b012a0a190a181e147d15]⟩,⟨2,0xafa6c9be5bbcaf0,0x1001010100112,[.raw 2 0x1f777d7 32 0x2ac3e02ac3402ac320c2b072a02ac230a1a78163c0e04f113013f0206020306]⟩,⟨2,0x98b24776279078f0,0x1001010101112,[.raw 2 0x1f77757 30 0x6e3d6e346e32032b6e230e1f061a3a160e12160e280301eb17013f020604]⟩,⟨2,0x48827dd8d29ec1b8,0x12110100100,[.raw 2 0x3dd77df 12 0x13a012f012c060132020304]⟩,⟨2,0x10b8add3823f63a22,0x210110100100,[.raw 2 0x3dd77df 34 0x193f4b3e643c193b193a6438193003280226141e14190a100a0f01fa1b0132020304]⟩,⟨2,0x407a1b05736048da,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013202]⟩,⟨2,0x2807777492e20db8,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x6143fcdb1fe3094a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602012e02]⟩,⟨2,0xbe94db3c0435673a,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360132012f020608]⟩,⟨2,0x4dae173964ea0500,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401360132012f06]⟩,⟨2,0x6e4091bd512c782c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201360135013206]⟩,⟨2,0xd6f2968b372ba272,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360132013006013502]⟩,⟨2,0x417a470822f229ee,0x1001210100110,[.raw 2 0x1f777d7 29 0x323e193b193832344b32012b012a0a190a181e147d15013f0206020306]⟩,⟨2,0xf370c00cffe69df6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360135013206013002]⟩,⟨2,0xdcbddbb9b3fcae4,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201360132012f06]⟩,⟨2,0x286cbd68c8e3cb80,0x110100200100,[.raw 2 0x35dffdf 31 0x1380201281421141e141a5c190a170a160a140a120a11140d02e80301ff19]⟩,⟨2,0x3ab8176a8357782a,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c0201360132012c06]⟩,⟨2,0xef1ab1b9b5ffe604,0x110020000111,[.raw 2 0x35fffd5 8 0x13c020139020304]⟩,⟨2,0x550c54b7dda7ae2a,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x8eb7976dde954aa,0x1001010211011,[.raw 2 0x1f77d75 43 0x2f73701c83402f73201af2c252b07280390233c1a02a219501801dc14018c100eba0309fb1b0138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5112.length) := [(0x7bc7ddffe6050fee4,3,13),(0x4a0be588c97b539a,3,43),(0x10147f7f88a51c8bc,6,13),(0x3fc300bff18a0933c,6,21),(0x1dc81501a1ac5db5c,6,22),(0x2612cec6093088250,6,29),(0x96fbcc7c40a983660,6,32),(0xc1a3774308e9ed44,6,41),(0x303f0155fcef41cc,6,43),(0xb9c3d77b948c234a,14,54),(0x13d882205ee512dcc,17,56),(0x8cdb08644790d294,20,45),(0x650afb3c454110c1a,20,52),(0x205d508ee5893320e,20,62),(0x13cfe00f7f793e1ea,21,54),(0x10d1867a54f24488e,22,50),(0x1af9bc4afee400e3e,22,54),(0x3769b4131b4b4ca,25,43),(0x21c6800213e915c18,25,52),(0xdd846d10cfb48a66,25,61),(0x43cf21af3900b4772,25,62),(0x3f731b704388c5026,26,52),(0x59d66e2c2ed3af2c,29,29),(0xc6f5da6e5109f554,29,36),(0x7094ce4f9f86f2c8,29,63),(0x78c3164a0d582682,31,54),(0x5c80867df67442bd4,32,36),(0xdd13ef7ed48d2410,32,45),(0x3545fc616cb25ce02,32,51),(0x5a6e14a8d9ad31382,32,52),(0x1237a7f020e82f644,32,53),(0x3ce26684786b07646,32,61),(0x16cc9dca276dc3192,32,62),(0x10b8f7fcd224cf530,33,50),(0x152c65726548d1044,33,51),(0xc86c849370e6fc16,35,38),(0x1c5afda9d951cc9f2,35,43),(0x3700d9c869815fcde,35,48),(0x87004bd51da8fe128,35,52),(0x466689edbaef1833e,35,60),(0x16029ee1dd900fe00,36,43),(0x42531d59a6b28e0a,38,52),(0x2da42398b85b55545,39,45),(0x4175253e4fb9999,40,43),(0x4901c050992fdba0,40,47),(0x26b6e8e6ea28e125,40,54),(0x4a6dae6da617615,40,58),(0xeb18aac3e71522f,42,58),(0x39cc5aca7bd7d88f,43,44),(0x18f8fcf06ac1c8c7,43,63),(0x3dd5474a1c6d06bde,45,46),(0xa9d633666cec1e3c,45,63),(0x7ab596e7789082f1b,46,61),(0x9bb71f183e1610efd,47,53),(0xa3db41284fb15c55f,50,50),(0x24662ce93bebd23bc,50,52),(0x15ec0b8335d160e1d,50,60),(0x548a6ca2a00619eb7,52,56),(0x12d567091a210938d,53,59),(0x6fb821746fecff90a,54,55),(0x1928182698f018c82,54,58),(0x24bf17de6204a3fd5,55,59),(0x436fa023488e68bd,58,61),(0x191ce4ca77804062d,58,62),(0x9c1956a2b21e085f,59,59),(0x281c19ded36180a5e,59,60),(0x6368522bce4ef2182,60,60),(0x2745bbb736e665165,63,63)]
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
theorem conclusion : AffineWireTree.Solves t5112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5112

namespace W113Vega13.C08.N5113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x12e60e5a7ef3fba4d6604,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13a01320130060135020304]⟩,⟨2,0x838e4a2826b27201fe454,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020135020c04]⟩,⟨2,0xb5367e089fcb58599df0a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x197696683eb59a48e9920,0x1002100111100,[.raw 2 0x1fdf55f 27 0x283c143428332832282f012b0820101802140211280c4117013502]⟩,⟨2,0x2dcf5641c798399b1bbe2,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013502]⟩,⟨2,0x11246dba5328eedd11e18,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x8d263440be918c09955b6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x10d025a51a14ad0ce2c46,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013a02]⟩,⟨2,0x11b5ba45ed7492e519e6e,0x1002101111000,[.raw 2 0x1fdd57f 24 0x13c02193869373730372f01260a210a1b141a200e01b913]⟩,⟨2,0x20399b83f2bfb44bd7b10,0x1001101211000,[.raw 2 0x1f5dd7f 30 0x13c0201fa3801fa374b341b2b072a03f42301aa1e461a4610640e05a315]⟩,⟨2,0x1b44464f4fbcb9f6cb280,0x2010110100100,[.raw 2 0x3dd77df 8 0x13a020132020304]⟩,⟨2,0x1b8c5ca36c2b0676ab3b8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0xf7abcc2f80a7c55bc60,0x1001210111000,[.raw 2 0x1f7757f 23 0x193c19371934012b0126190b01330132012f022402060a]⟩,⟨2,0x1ac5c05d5c02101ea8dba,0x1101001210001,[.raw 2 0x177ddfd 19 0x193832321931012b012832233206320f012702]⟩,⟨2,0x192a231ce9ea0982172f4,0x110100200100,[.raw 2 0x35dffdf 29 0x13802323c01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x8eae0b1d8e7d892a187c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,0xa5105cbbffc53008bb3e8,0x110210000111,[.raw 2 0x35f7fd5 31 0xa3b053a0a380a370f340f2f142d022b061f021d061b1210040e411b013c02]⟩,⟨2,0x1830133fa1cbd95d87958,0x112010000111,[.raw 2 0x35f7fd5 24 0x193869373730372f01260a210a1b141a200e01b913013c02]⟩,⟨2,0x48211c9f0d81588228044,0x1001010210011,[.raw 2 0x1f77df5 29 0x4b374b32062b01290196220a1a5a191e181e141e1002c5150133020604]⟩,⟨2,0x2775b01ada41389e2af80,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x1533a98c8820de0e754e0,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2398d44867be87e41409e,0x1001211110000,[.raw 2 0x1f755ff 14 0x1390201330132012f022402030a]⟩,⟨2,0x1647959257d9040fd6bd6,0x12110100100,[.raw 2 0x3dd77df 27 0xa3c193919380f3705360f31282f05270820021732150132020304]⟩,⟨2,0x1c2a8d3b101ab2dee9afa,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13c0135012f02240223020c0c013002]⟩,⟨2,0x52511635f15c5b4fbcf60,0x1010210100110,[.raw 2 0x1df77d7 10 0x13a020104012d020304]⟩,⟨2,0x2badfe87fdd1f786f44a4,0x1001200110001,[.raw 2 0x1f7f5fd 41 0x3c23c01af3a01e13801e13701af3401e132019631192d182b042a281d3216141203f41b013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5113.length) := [(0xc739ec1eb1556cf68cac0,13,14),(0x62ceb65f2ed7701189da,13,43),(0xe6c893864d5093bbd29d6,13,55),(0x132ec3993d535ccae9b82,14,50),(0xa0f97fe6e6e78003beade,14,55),(0x29b899e233c3a8b19588,15,43),(0x10659a98e21069ac8b499c,16,16),(0x39f0059f84428bc0d53d2,16,43),(0x92aa4e3fdacc36a55b9d4,17,50),(0x1e7a2774ea01f22aa31dc,18,43),(0x9acc4d847c532377b05ce,18,50),(0x8d893c1dd70db508ffba,19,50),(0x93d62fb10b61943d2dabc,20,60),(0x12b36d4b1b1720a66803fe,21,47),(0x66f9d722a785fcc9a2596,22,47),(0x19230abd458f8073022994,22,52),(0x1110bddceddb10c00cf34,23,25),(0x33ccc444527fa24ff142e,23,47),(0x78e4cfb2d4db577af64e8,24,35),(0x231dff37b250bf4998638,24,60),(0x12fdb701c2c159c854adc,25,25),(0x2af1212f26a633886e43e,25,44),(0x443cd36a9efdba6dc5886,25,45),(0xbc93e4dc711c12a1e77a,26,43),(0x48d2e33e0fca92c64462c,26,52),(0x5ce5f517b8c93be8cfcc,27,43),(0x947698d3d6617aca01b2c,27,56),(0x5630517f0a4d8b62a4d8,28,43),(0xc0ea1e00427afdd8aa7a,28,52),(0x147e6ad48dd90c1921560c,28,60),(0x431fa084fad49d736ce4,29,43),(0x2877759db66f09d966150,29,56),(0x839a4248b9ee7f4c3119c,30,31),(0x65ad594a51a07f52004ea,30,56),(0xbc478f771a9f35a2a464,31,32),(0x26c08bdba1dfb3a0e0226,31,46),(0x4ff9a77065b9e7ba47d1a,31,47),(0x181d6060b92d626865f304,31,53),(0xc53037a38a8d420edff0,31,55),(0x14c289e6381a59f8f1d60,31,59),(0x2727815e9625d078864f92,32,45),(0x26da87987732cd84ada58,32,56),(0x29d642261dff5105286,33,43),(0x7b0130afcf89941b091a4,33,51),(0x7a09d3208f16622c8ad6c,33,55),(0x396d7cb55531a6f1bd680,35,38),(0x164800e0c0f51f1ccffcc,36,38),(0x4ba6e41da1ff354eaa9d8,38,51),(0x13f3e3b0e8040ec8665c6,38,52),(0x11d894e79e1a880591c29,38,54),(0x4252a33db90510ca0be55,38,60),(0x18967c6d2d830f9fe370,40,43),(0x36c542f8fd94e0b60b4f3,40,47),(0xc94dd2bc7022a6557da7,40,58),(0x29e5fcc3e7ede1d06f15,40,59),(0x1177428ab8ebe64ec260,41,43),(0x5beb043faee9cd48c01,41,51),(0x2571d11fb16987c8ace7,41,52),(0x4b3996ccec9a7605604b,41,56),(0x127dbc6c58de35398fa21,41,60),(0x452292fe41ebf6f618501,42,47),(0x47d7edcb612327389abb1,42,52),(0x12db978aa1f90c5d6f3a,42,59),(0x1e08020e4cd5baf81f002,42,60),(0x14166a4004532fc7e469,43,43),(0x131395923cb8128bcda1a,43,55)]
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
theorem conclusion : AffineWireTree.Solves t5113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5113

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5113 : AffineWireTree.Solves t5113 goal := N5113.conclusion
theorem solve5112 : AffineWireTree.Solves t5112 goal := N5112.conclusion
theorem solve5111 : AffineWireTree.Solves t5111 goal := N5111.conclusion
theorem solve5110 : AffineWireTree.Solves t5110 goal := AffineWireTree.combine t5110 l5110 goal solve5111 solve5112
theorem solve5109 : AffineWireTree.Solves t5109 goal := N5109.conclusion
theorem solve5108 : AffineWireTree.Solves t5108 goal := AffineWireTree.combine t5108 l5108 goal solve5109 solve5110
theorem solve5107 : AffineWireTree.Solves t5107 goal := N5107.conclusion
theorem solve5106 : AffineWireTree.Solves t5106 goal := AffineWireTree.combine t5106 l5106 goal solve5107 solve5108
theorem solve5105 : AffineWireTree.Solves t5105 goal := AffineWireTree.combine t5105 l5105 goal solve5106 solve5113
theorem solve5104 : AffineWireTree.Solves t5104 goal := N5104.conclusion
theorem solve5103 : AffineWireTree.Solves t5103 goal := AffineWireTree.combine t5103 l5103 goal solve5104 solve5105
theorem solve5102 : AffineWireTree.Solves t5102 goal := N5102.conclusion
theorem solve5101 : AffineWireTree.Solves t5101 goal := N5101.conclusion
theorem solve5100 : AffineWireTree.Solves t5100 goal := N5100.conclusion
theorem solve5099 : AffineWireTree.Solves t5099 goal := N5099.conclusion
theorem solve5098 : AffineWireTree.Solves t5098 goal := N5098.conclusion
theorem solve5097 : AffineWireTree.Solves t5097 goal := N5097.conclusion
theorem solve5096 : AffineWireTree.Solves t5096 goal := AffineWireTree.combine t5096 l5096 goal solve5097 solve5098
theorem solve5095 : AffineWireTree.Solves t5095 goal := AffineWireTree.combine t5095 l5095 goal solve5096 solve5099
theorem solve5094 : AffineWireTree.Solves t5094 goal := N5094.conclusion
theorem solve5093 : AffineWireTree.Solves t5093 goal := AffineWireTree.combine t5093 l5093 goal solve5094 solve5095
theorem solve5092 : AffineWireTree.Solves t5092 goal := AffineWireTree.combine t5092 l5092 goal solve5093 solve5100
theorem solve5091 : AffineWireTree.Solves t5091 goal := N5091.conclusion
theorem solve5090 : AffineWireTree.Solves t5090 goal := AffineWireTree.combine t5090 l5090 goal solve5091 solve5092
theorem solve5089 : AffineWireTree.Solves t5089 goal := AffineWireTree.combine t5089 l5089 goal solve5090 solve5101
theorem solve5088 : AffineWireTree.Solves t5088 goal := AffineWireTree.combine t5088 l5088 goal solve5089 solve5102
theorem solve5087 : AffineWireTree.Solves t5087 goal := N5087.conclusion
theorem solve5086 : AffineWireTree.Solves t5086 goal := AffineWireTree.combine t5086 l5086 goal solve5087 solve5088
theorem solve5085 : AffineWireTree.Solves t5085 goal := AffineWireTree.combine t5085 l5085 goal solve5086 solve5103
theorem solve5084 : AffineWireTree.Solves t5084 goal := N5084.conclusion
theorem solve5083 : AffineWireTree.Solves t5083 goal := AffineWireTree.combine t5083 l5083 goal solve5084 solve5085
theorem solve5082 : AffineWireTree.Solves t5082 goal := N5082.conclusion
theorem solve5081 : AffineWireTree.Solves t5081 goal := AffineWireTree.combine t5081 l5081 goal solve5082 solve5083
theorem solve5080 : AffineWireTree.Solves t5080 goal := N5080.conclusion
theorem solve5079 : AffineWireTree.Solves t5079 goal := N5079.conclusion
theorem solve5078 : AffineWireTree.Solves t5078 goal := AffineWireTree.combine t5078 l5078 goal solve5079 solve5080
theorem solve5077 : AffineWireTree.Solves t5077 goal := N5077.conclusion
theorem solve5076 : AffineWireTree.Solves t5076 goal := AffineWireTree.combine t5076 l5076 goal solve5077 solve5078
theorem solve5075 : AffineWireTree.Solves t5075 goal := N5075.conclusion
theorem solve5074 : AffineWireTree.Solves t5074 goal := N5074.conclusion
theorem solve5073 : AffineWireTree.Solves t5073 goal := N5073.conclusion
theorem solve5072 : AffineWireTree.Solves t5072 goal := AffineWireTree.combine t5072 l5072 goal solve5073 solve5074
theorem solve5071 : AffineWireTree.Solves t5071 goal := N5071.conclusion
theorem solve5070 : AffineWireTree.Solves t5070 goal := AffineWireTree.combine t5070 l5070 goal solve5071 solve5072
theorem solve5069 : AffineWireTree.Solves t5069 goal := AffineWireTree.combine t5069 l5069 goal solve5070 solve5075
theorem solve5068 : AffineWireTree.Solves t5068 goal := AffineWireTree.combine t5068 l5068 goal solve5069 solve5076
theorem solve5067 : AffineWireTree.Solves t5067 goal := N5067.conclusion
theorem solve5066 : AffineWireTree.Solves t5066 goal := N5066.conclusion
theorem solve5065 : AffineWireTree.Solves t5065 goal := N5065.conclusion
theorem solve5064 : AffineWireTree.Solves t5064 goal := AffineWireTree.combine t5064 l5064 goal solve5065 solve5066
theorem solve5063 : AffineWireTree.Solves t5063 goal := AffineWireTree.combine t5063 l5063 goal solve5064 solve5067
theorem solve5062 : AffineWireTree.Solves t5062 goal := AffineWireTree.combine t5062 l5062 goal solve5063 solve5068
theorem solve5061 : AffineWireTree.Solves t5061 goal := AffineWireTree.combine t5061 l5061 goal solve5062 solve5081
theorem solve5060 : AffineWireTree.Solves t5060 goal := N5060.conclusion
theorem solve5059 : AffineWireTree.Solves t5059 goal := N5059.conclusion
theorem solve5058 : AffineWireTree.Solves t5058 goal := N5058.conclusion
theorem solve5057 : AffineWireTree.Solves t5057 goal := N5057.conclusion
theorem solve5056 : AffineWireTree.Solves t5056 goal := AffineWireTree.combine t5056 l5056 goal solve5057 solve5058
theorem solve5055 : AffineWireTree.Solves t5055 goal := AffineWireTree.combine t5055 l5055 goal solve5056 solve5059
theorem solve5054 : AffineWireTree.Solves t5054 goal := N5054.conclusion
theorem solve5053 : AffineWireTree.Solves t5053 goal := AffineWireTree.combine t5053 l5053 goal solve5054 solve5055
theorem solve5052 : AffineWireTree.Solves t5052 goal := N5052.conclusion
theorem solve5051 : AffineWireTree.Solves t5051 goal := N5051.conclusion
theorem solve5050 : AffineWireTree.Solves t5050 goal := N5050.conclusion
theorem solve5049 : AffineWireTree.Solves t5049 goal := N5049.conclusion
theorem solve5048 : AffineWireTree.Solves t5048 goal := AffineWireTree.combine t5048 l5048 goal solve5049 solve5050
theorem solve5047 : AffineWireTree.Solves t5047 goal := AffineWireTree.combine t5047 l5047 goal solve5048 solve5051
theorem solve5046 : AffineWireTree.Solves t5046 goal := N5046.conclusion
theorem solve5045 : AffineWireTree.Solves t5045 goal := N5045.conclusion
theorem solve5044 : AffineWireTree.Solves t5044 goal := AffineWireTree.combine t5044 l5044 goal solve5045 solve5046
theorem solve5043 : AffineWireTree.Solves t5043 goal := N5043.conclusion
theorem solve5042 : AffineWireTree.Solves t5042 goal := AffineWireTree.combine t5042 l5042 goal solve5043 solve5044
theorem solve5041 : AffineWireTree.Solves t5041 goal := AffineWireTree.combine t5041 l5041 goal solve5042 solve5047
theorem solve5040 : AffineWireTree.Solves t5040 goal := N5040.conclusion
theorem solve5039 : AffineWireTree.Solves t5039 goal := AffineWireTree.combine t5039 l5039 goal solve5040 solve5041
theorem solve5038 : AffineWireTree.Solves t5038 goal := AffineWireTree.combine t5038 l5038 goal solve5039 solve5052
theorem solve5037 : AffineWireTree.Solves t5037 goal := N5037.conclusion
theorem solve5036 : AffineWireTree.Solves t5036 goal := N5036.conclusion
theorem solve5035 : AffineWireTree.Solves t5035 goal := N5035.conclusion
theorem solve5034 : AffineWireTree.Solves t5034 goal := AffineWireTree.combine t5034 l5034 goal solve5035 solve5036
theorem solve5033 : AffineWireTree.Solves t5033 goal := N5033.conclusion
theorem solve5032 : AffineWireTree.Solves t5032 goal := AffineWireTree.combine t5032 l5032 goal solve5033 solve5034
theorem solve5031 : AffineWireTree.Solves t5031 goal := AffineWireTree.combine t5031 l5031 goal solve5032 solve5037
theorem solve5030 : AffineWireTree.Solves t5030 goal := N5030.conclusion
theorem solve5029 : AffineWireTree.Solves t5029 goal := AffineWireTree.combine t5029 l5029 goal solve5030 solve5031
theorem solve5028 : AffineWireTree.Solves t5028 goal := AffineWireTree.combine t5028 l5028 goal solve5029 solve5038
theorem solve5027 : AffineWireTree.Solves t5027 goal := AffineWireTree.combine t5027 l5027 goal solve5028 solve5053
theorem solve5026 : AffineWireTree.Solves t5026 goal := AffineWireTree.combine t5026 l5026 goal solve5027 solve5060
theorem solve5025 : AffineWireTree.Solves t5025 goal := N5025.conclusion
theorem solve5024 : AffineWireTree.Solves t5024 goal := AffineWireTree.combine t5024 l5024 goal solve5025 solve5026
theorem solve5023 : AffineWireTree.Solves t5023 goal := N5023.conclusion
theorem solve5022 : AffineWireTree.Solves t5022 goal := N5022.conclusion
theorem solve5021 : AffineWireTree.Solves t5021 goal := N5021.conclusion
theorem solve5020 : AffineWireTree.Solves t5020 goal := N5020.conclusion
theorem solve5019 : AffineWireTree.Solves t5019 goal := N5019.conclusion
theorem solve5018 : AffineWireTree.Solves t5018 goal := AffineWireTree.combine t5018 l5018 goal solve5019 solve5020
theorem solve5017 : AffineWireTree.Solves t5017 goal := N5017.conclusion
theorem solve5016 : AffineWireTree.Solves t5016 goal := N5016.conclusion
theorem solve5015 : AffineWireTree.Solves t5015 goal := AffineWireTree.combine t5015 l5015 goal solve5016 solve5017
theorem solve5014 : AffineWireTree.Solves t5014 goal := AffineWireTree.combine t5014 l5014 goal solve5015 solve5018
theorem solve5013 : AffineWireTree.Solves t5013 goal := AffineWireTree.combine t5013 l5013 goal solve5014 solve5021
theorem solve5012 : AffineWireTree.Solves t5012 goal := AffineWireTree.combine t5012 l5012 goal solve5013 solve5022
theorem solve5011 : AffineWireTree.Solves t5011 goal := AffineWireTree.combine t5011 l5011 goal solve5012 solve5023
theorem solve5010 : AffineWireTree.Solves t5010 goal := N5010.conclusion
theorem solve5009 : AffineWireTree.Solves t5009 goal := AffineWireTree.combine t5009 l5009 goal solve5010 solve5011
theorem solve5008 : AffineWireTree.Solves t5008 goal := AffineWireTree.combine t5008 l5008 goal solve5009 solve5024
theorem solve5007 : AffineWireTree.Solves t5007 goal := N5007.conclusion
theorem solve5006 : AffineWireTree.Solves t5006 goal := AffineWireTree.combine t5006 l5006 goal solve5007 solve5008
theorem solve5005 : AffineWireTree.Solves t5005 goal := N5005.conclusion
theorem solve5004 : AffineWireTree.Solves t5004 goal := N5004.conclusion
theorem solve5003 : AffineWireTree.Solves t5003 goal := AffineWireTree.combine t5003 l5003 goal solve5004 solve5005
theorem solve5002 : AffineWireTree.Solves t5002 goal := AffineWireTree.combine t5002 l5002 goal solve5003 solve5006
theorem solve5001 : AffineWireTree.Solves t5001 goal := AffineWireTree.combine t5001 l5001 goal solve5002 solve5061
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
    have v5001 : Valid t5001 x := by
      refine push_valid 38 t4897 ⟨negLinear l4897, true⟩ x v4897 ?_
      change 0 < evalLinear (negLinear l4897) x
      rw [evalLinear_neg, e4897]
      exact neg_pos.mpr (hneg 4412 (by decide))
    exact solve5001 x (fun j => hw.nonneg _) (weights_mass w hw) v5001
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
